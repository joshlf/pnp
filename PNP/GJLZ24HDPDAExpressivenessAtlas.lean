/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.CS63DyckAndCFGCore
import PNP.Ogden68ParseTreeBranchCore
import PNP.Ogden68OgdensLemmaCore
import PNP.RS59FiniteAutomataCore
import PNP.GJLZ24HDPDAAndExpressivenessCore
import PNP.GJLZ24AmbiguityAndClosureCore
import PNP.GJLZ24SuccinctnessAndVPAThm

/-!
# History-Deterministic Pushdown Automata Expressiveness, Ambiguity, Succinctness, and Closure Atlas (GJLZ24)

Master atlas for Sections 2, 3.1, 4, 5, 6.1, and 7 of Shibashis Guha, Ismaël Jecker,
Karoliina Lehtinen, and Martin Zimmermann, *"A Bit of Nondeterminism Makes Pushdown Automata
Expressive and Succinct"* (*Logical Methods in Computer Science*, Vol. 20, Issue 1, Art. 3,
pp. 3:1–3:39, 2024, `https://doi.org/10.46298/lmcs-20(1:3)2024`; preliminary version in
*MFCS 2021*, LIPIcs Vol. 202, Art. 53, `https://doi.org/10.4230/LIPIcs.MFCS.2021.53`;
`https://arxiv.org/abs/2105.02611`).
-/

set_option autoImplicit false

namespace PNP.GJLZ24

open PNP.Ogden68
open PNP.CS63DyckAndCFGCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Inherently Ambiguous HD-CFL `B` (`Lemma 4.7`) and `Theorem 4.5` -/

/-- The language `B = {a^i b^j c^k | i, j, k ≥ 1, k ≤ max(i, j)}` over `{a, b, c}` (Theorem 4.5,
Lemma 4.7). -/
def langB (w : List Ogden68.Alpha3) : Prop :=
  ∃ i j k : ℕ, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ k ≤ max i j ∧ w = Ogden68.word3 i j k

/-- Control states of the 6-state HD-PDA `pdaB` recognizing `B`. -/
inductive BState where
  -- Initial state requiring at least one `a`.
  | qa0 : BState
  -- Reading remaining `a`'s (`i ≥ 1`).
  | qa : BState
  -- Reading `b`'s (`j ≥ 1`).
  | qb : BState
  -- Erasing `b`-markers to expose the `a`-block when `j < i`.
  | perase : BState
  -- Final state matching `c`'s against the `a`-block.
  | pa : BState
  -- Final state matching `c`'s against the `b`-block.
  | pb : BState
deriving DecidableEq, Repr

/-- Equivalence `BState ≃ Fin 6`, supplying `Fintype BState`. -/
def BState.equivFin6 : BState ≃ Fin 6 where
  toFun | .qa0 => 0 | .qa => 1 | .qb => 2 | .perase => 3 | .pa => 4 | .pb => 5
  invFun | ⟨0, _⟩ => .qa0 | ⟨1, _⟩ => .qa | ⟨2, _⟩ => .qb | ⟨3, _⟩ => .perase
         | ⟨4, _⟩ => .pa | ⟨5, _⟩ => .pb
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl
            | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl

/-- Finite-type instance for `BState`. -/
instance BState.instFintype : Fintype BState := Fintype.ofEquiv _ BState.equivFin6.symm

/-- Stack symbols `{sa, sb}` for `pdaB`. -/
inductive BStack where
  -- Stack marker for an `a`.
  | sa : BStack
  -- Stack marker for a `b`.
  | sb : BStack
deriving DecidableEq, Repr

/-- Equivalence `BStack ≃ Bool`, supplying `Fintype BStack`. -/
def BStack.equivBool : BStack ≃ Bool where
  toFun | .sa => false | .sb => true
  invFun | false => .sa | true => .sb
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Finite-type instance for `BStack`. -/
instance BStack.instFintype : Fintype BStack := Fintype.ofEquiv _ BStack.equivBool.symm

/-- Explicit 6-state HD-PDA recognizing `B = {a^i b^j c^k | i, j, k ≥ 1, k ≤ max(i, j)}`. -/
def pdaB : PDA BState Ogden68.Alpha3 BStack where
  qI := .qa0
  trans τ :=
    τ = ⟨.qa0, none, some .a, .qa, .pushBot .sa⟩ ∨
    τ = ⟨.qa, some .sa, some .a, .qa, .push .sa .sa⟩ ∨
    τ = ⟨.qa, some .sa, some .b, .qb, .push .sb .sa⟩ ∨
    τ = ⟨.qb, some .sb, some .b, .qb, .push .sb .sb⟩ ∨
    τ = ⟨.qb, some .sb, some .c, .pb, .pop⟩ ∨
    τ = ⟨.qb, some .sb, none, .perase, .pop⟩ ∨
    τ = ⟨.perase, some .sb, none, .perase, .pop⟩ ∨
    τ = ⟨.perase, some .sa, some .c, .pa, .pop⟩ ∨
    τ = ⟨.pa, some .sa, some .c, .pa, .pop⟩ ∨
    τ = ⟨.pb, some .sb, some .c, .pb, .pop⟩
  wf := by
    intro τ hτ; rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  final q := q = .pa ∨ q = .pb

/-- Positional resolver for `pdaB`: at `qb` with next letter `c`, compares the `b`-block height `j`
against the `a`-block height `i` stored on the stack. -/
def pdaBResolver : Resolver BState Ogden68.Alpha3 BStack := fun ρ next =>
  let c := evalRunConfig pdaB.initConfig ρ; match c.1, next with
  | .qa0, .a => ⟨.qa0, none, some .a, .qa, .pushBot .sa⟩
  | .qa, .a => ⟨.qa, some .sa, some .a, .qa, .push .sa .sa⟩
  | .qa, .b => ⟨.qa, some .sa, some .b, .qb, .push .sb .sa⟩
  | .qb, .b => ⟨.qb, some .sb, some .b, .qb, .push .sb .sb⟩
  | .qb, .c =>
      let j := (c.2.takeWhile (· == .sb)).length; let i := (c.2.dropWhile (· == .sb)).length
      if j < i then ⟨.qb, some .sb, none, .perase, .pop⟩
      else ⟨.qb, some .sb, some .c, .pb, .pop⟩
  | .perase, .c =>
      match c.2.head? with
      | some .sb => ⟨.perase, some .sb, none, .perase, .pop⟩
      | _ => ⟨.perase, some .sa, some .c, .pa, .pop⟩
  | .pa, .c => ⟨.pa, some .sa, some .c, .pa, .pop⟩
  | .pb, .c => ⟨.pb, some .sb, some .c, .pb, .pop⟩
  | _, _ => defaultPDATrans .qa0

/-- `B ∈ HD-CFL`: witnessed by the 6-state HD-PDA `pdaB` and resolver `pdaBResolver`. -/
theorem langB_isHDCFL : IsHDCFL langB := by
  have hs_pop : ∀ (q : BState) (sym : BStack),
      ((q = .pa ∧ sym = .sa) ∨ (q = .pb ∧ sym = .sb)) →
      ∀ ρ m rest c_end, (rest = [] ∨ rest.head? ≠ some sym) →
        pdaB.IsRunFrom (q, List.replicate m sym ++ rest) ρ c_end → pdaB.final c_end.1 →
        ∃ k ≤ m, runLabel ρ = List.replicate k .c := by
    intro q sym hqs ρ; induction ρ with
    | nil => intro m _ _ _ _ _; exact ⟨0, Nat.zero_le m, rfl⟩
    | cons τ ρ ih =>
        intro m rest c_end hrest ⟨c₁, hst, htl⟩ hf
        have hstep_pop : τ = ⟨q, some sym, some .c, q, .pop⟩ := by
          rcases hqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          · rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            all_goals try (have h := hst.2.1; cases h)
            rfl
        subst hstep_pop; cases m with
        | zero =>
            have ht := hst.2.2.1; rcases hrest with rfl | hne
            · simp at ht
            · exact absurd ht.symm hne
        | succ m' =>
            have hc1 : c₁ = (q, List.replicate m' sym ++ rest) := by
              simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
            rcases ih m' rest c_end hrest (hc1 ▸ htl) hf with ⟨k, hkm, hl⟩
            exact ⟨k + 1, Nat.succ_le_succ hkm, by simp [List.replicate_succ, hl]⟩
  have hs_er : ∀ ρ j i c_end,
      pdaB.IsRunFrom (.perase, List.replicate j .sb ++ List.replicate i .sa) ρ c_end →
      pdaB.final c_end.1 → ∃ k, 1 ≤ k ∧ k ≤ i ∧ runLabel ρ = List.replicate k .c := by
    intro ρ; induction ρ with
    | nil =>
        intro j i c_end h hf; simp only [PDA.isRunFrom_nil] at h; rw [← h] at hf; rcases hf with h1 | h1 <;> cases h1
    | cons τ ρ ih =>
        intro j i c_end ⟨c₁, hst, htl⟩ hf; rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; cases h)
        · cases j with
          | zero => cases i <;> (have h := hst.2.2.1; simp [List.replicate_succ] at h)
          | succ j' =>
              have hc1 : c₁ = (.perase, List.replicate j' .sb ++ List.replicate i .sa) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              rcases ih j' i c_end (hc1 ▸ htl) hf with ⟨k, hk1, hki, hl⟩
              exact ⟨k, hk1, hki, by simpa [runLabel] using hl⟩
        · cases j with
          | succ j' => have h := hst.2.2.1; simp [List.replicate_succ] at h
          | zero =>
              cases i with
              | zero => have h := hst.2.2.1; simp at h
              | succ i' =>
                  have hc1 : c₁ = (.pa, List.replicate i' .sa ++ []) := by
                    simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
                  rcases hs_pop .pa .sa (Or.inl ⟨rfl, rfl⟩) ρ i' [] c_end (Or.inl rfl)
                    (hc1 ▸ htl) hf with ⟨k, hki, hl⟩
                  exact ⟨k + 1, Nat.succ_pos _, Nat.succ_le_succ hki, by simp [List.replicate_succ, hl]⟩
  have hs_qb : ∀ ρ j i c_end, 1 ≤ j → 1 ≤ i →
      pdaB.IsRunFrom (.qb, List.replicate j .sb ++ List.replicate i .sa) ρ c_end →
      pdaB.final c_end.1 → ∃ j' k, 1 ≤ k ∧ k ≤ max i (j + j') ∧
        runLabel ρ = List.replicate j' .b ++ List.replicate k .c := by
    intro ρ; induction ρ with
    | nil =>
        intro j i c_end _ _ h hf; simp only [PDA.isRunFrom_nil] at h; rw [← h] at hf
        rcases hf with h1 | h1 <;> cases h1
    | cons τ ρ ih =>
        intro j i c_end hj hi ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; cases h)
        · cases j with
          | zero => omega
          | succ j' =>
              have hc1 : c₁ = (.qb, List.replicate (j' + 2) .sb ++ List.replicate i .sa) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              rcases ih (j' + 2) i c_end (by omega) hi (hc1 ▸ htl) hf with ⟨j'', k, hk1, hkm, hl⟩
              exact ⟨j'' + 1, k, hk1, by omega, by simp [List.replicate_succ, hl]⟩
        · cases j with
          | zero => omega
          | succ j' =>
              have hc1 : c₁ = (.pb, List.replicate j' .sb ++ List.replicate i .sa) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              have hne : (List.replicate i BStack.sa).head? ≠ some .sb := by
                cases i with | zero => omega | succ i' => simp [List.replicate_succ]
              rcases hs_pop .pb .sb (Or.inr ⟨rfl, rfl⟩) ρ j' (List.replicate i .sa) c_end
                (Or.inr hne) (hc1 ▸ htl) hf with ⟨k, hkj, hl⟩
              exact ⟨0, k + 1, Nat.succ_pos _, by omega, by simp [List.replicate_succ, hl]⟩
        · cases j with
          | zero => omega
          | succ j' =>
              have hc1 : c₁ = (.perase, List.replicate j' .sb ++ List.replicate i .sa) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              rcases hs_er ρ j' i c_end (hc1 ▸ htl) hf with ⟨k, hk1, hki, hl⟩
              exact ⟨0, k, hk1, by omega, by simpa [runLabel] using hl⟩
  have hs_qa : ∀ ρ i c_end, 1 ≤ i → pdaB.IsRunFrom (.qa, List.replicate i .sa) ρ c_end →
      pdaB.final c_end.1 → ∃ i' j k, 1 ≤ j ∧ 1 ≤ k ∧ k ≤ max (i + i') j ∧
        runLabel ρ = List.replicate i' .a ++ List.replicate j .b ++ List.replicate k .c := by
    intro ρ; induction ρ with
    | nil =>
        intro i c_end _ h hf; simp only [PDA.isRunFrom_nil] at h; rw [← h] at hf; rcases hf with h1 | h1 <;> cases h1
    | cons τ ρ ih =>
        intro i c_end hi ⟨c₁, hst, htl⟩ hf; rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals try (have h := hst.2.1; cases h)
        · cases i with
          | zero => omega
          | succ i' =>
              have hc1 : c₁ = (.qa, List.replicate (i' + 2) .sa) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              rcases ih (i' + 2) c_end (by omega) (hc1 ▸ htl) hf with ⟨i'', j, k, hj, hk1, hkm, hl⟩
              exact ⟨i'' + 1, j, k, hj, hk1, by omega, by simp [List.replicate_succ, hl]⟩
        · cases i with
          | zero => omega
          | succ i' =>
              have hc1 : c₁ = (.qb, List.replicate 1 .sb ++ List.replicate (i' + 1) .sa) := by
                simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
              rcases hs_qb ρ 1 (i' + 1) c_end (le_refl 1) (by omega) (hc1 ▸ htl) hf with ⟨j', k, hk1, hkm, hl⟩
              exact ⟨0, j' + 1, k, Nat.succ_pos _, hk1, by omega, by simp [List.replicate_succ, hl]⟩
  -- Compact resolver-run builder for `pdaB` (`-240` LoC via `hcons_some` + `hcons_eps`!)
  let ResB (c : Config BState BStack) (ρ_pre : List (PDATransition BState Ogden68.Alpha3 BStack))
      (w : List Ogden68.Alpha3) (c_end : Config BState BStack) : Prop :=
    ∃ ρ, pdaB.IsRunFrom c ρ c_end ∧ NoTrailingEps ρ ∧ runLabel ρ = w ∧
      ∀ (idx : ℕ) (hidx : idx < ρ.length) (x : Ogden68.Alpha3),
        w[(runLabel (ρ.take idx)).length]? = some x → ρ[idx]'hidx = pdaBResolver (ρ_pre ++ ρ.take idx) x
  have hcons_some : ∀ {c c₁ c_end} {τ : PDATransition BState Ogden68.Alpha3 BStack} {ρ_pre ch w},
      pdaB.step c τ c₁ → τ.lbl = some ch → τ = pdaBResolver ρ_pre ch → ResB c₁ (ρ_pre ++ [τ]) w c_end →
      ResB c ρ_pre (ch :: w) c_end := by
    rintro c c₁ c_end τ ρ_pre ch w hst hlbl hreq ⟨ρ, hr, hnte, hl, hres⟩
    refine ⟨τ :: ρ, ⟨_, hst, hr⟩, ?_, by rw [runLabel_cons_some _ _ ch hlbl, hl], ?_⟩
    · cases h : ρ with
      | nil => exact noTrailingEps_singleton_some hlbl
      | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (h ▸ hnte)
    · intro idx hidx x hx; cases idx with
      | zero => simp at hx; subst hx; simpa using hreq
      | succ idx' =>
          have hx' : w[(runLabel (ρ.take idx')).length]? = some x := by
            simpa [List.take_succ_cons, runLabel_cons_some _ _ ch hlbl] using hx
          simpa [List.append_assoc] using hres idx' (Nat.lt_of_succ_lt_succ hidx) x hx'
  have hcons_eps : ∀ {c c₁ c_end} {τ : PDATransition BState Ogden68.Alpha3 BStack} {ρ_pre ch w},
      pdaB.step c τ c₁ → τ.lbl = none → τ = pdaBResolver ρ_pre ch → ResB c₁ (ρ_pre ++ [τ]) (ch :: w) c_end →
      ResB c ρ_pre (ch :: w) c_end := by
    rintro c c₁ c_end τ ρ_pre ch w hst hlbl hreq ⟨ρ, hr, hnte, hl, hres⟩
    have hne : ρ ≠ [] := by intro h; rw [h] at hl; simp at hl
    refine ⟨τ :: ρ, ⟨_, hst, hr⟩, noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) hne hnte,
      by rw [runLabel_cons_none _ _ hlbl, hl], ?_⟩
    intro idx hidx x hx; cases idx with
    | zero => simp at hx; subst hx; simpa using hreq
    | succ idx' =>
        have hx' : (ch :: w)[(runLabel (ρ.take idx')).length]? = some x := by
          simpa [List.take_succ_cons, runLabel_cons_none _ _ hlbl] using hx
        simpa [List.append_assoc] using hres idx' (Nat.lt_of_succ_lt_succ hidx) x hx'
  have hloop_push : ∀ (q : BState) (sym : BStack) (ch : Ogden68.Alpha3),
      pdaB.trans ⟨q, some sym, some ch, q, .push sym sym⟩ →
      (∀ ρ s, evalRunConfig pdaB.initConfig ρ = (q, sym :: s) →
        pdaBResolver ρ ch = ⟨q, some sym, some ch, q, .push sym sym⟩) →
      ∀ n s ρ_pre w c_end, evalRunConfig pdaB.initConfig ρ_pre = (q, sym :: s) →
        (∀ ρ', evalRunConfig pdaB.initConfig (ρ_pre ++ ρ') = (q, List.replicate n sym ++ sym :: s) →
          ResB (q, List.replicate n sym ++ sym :: s) (ρ_pre ++ ρ') w c_end) →
        ResB (q, sym :: s) ρ_pre (List.replicate n ch ++ w) c_end := by
    intro q sym ch htr hres0 n; induction n with
    | zero => intro s ρ_pre w c_end hpre hcont; simpa using hcont [] (by simpa using hpre)
    | succ n ih =>
        intro s ρ_pre w c_end hpre hcont
        let τ : PDATransition BState Ogden68.Alpha3 BStack := ⟨q, some sym, some ch, q, .push sym sym⟩
        have hst : pdaB.step (q, sym :: s) τ (q, sym :: sym :: s) := ⟨htr, rfl, rfl, by simp [τ, StackOp.toPush]⟩
        have hpre' : evalRunConfig pdaB.initConfig (ρ_pre ++ [τ]) = (q, sym :: sym :: s) := by
          rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp [τ, StackOp.toPush]
        have hrep : List.replicate n sym ++ sym :: sym :: s = List.replicate (n + 1) sym ++ sym :: s := by
          rw [List.replicate_succ', List.append_assoc]; rfl
        rw [List.replicate_succ, List.cons_append]
        refine hcons_some hst rfl (by simpa [τ] using (hres0 ρ_pre s hpre).symm)
          (ih (sym :: s) (ρ_pre ++ [τ]) w c_end hpre' fun ρ' h' => ?_)
        simpa [hrep, List.append_assoc] using hcont (τ :: ρ') (by simpa [hrep, List.append_assoc] using h')
  have hloop_pop : ∀ (q : BState) (sym : BStack),
      pdaB.trans ⟨q, some sym, some .c, q, .pop⟩ →
      (∀ ρ s, evalRunConfig pdaB.initConfig ρ = (q, sym :: s) → pdaBResolver ρ .c = ⟨q, some sym, some .c, q, .pop⟩) →
      ∀ n m rest ρ_pre, n ≤ m → evalRunConfig pdaB.initConfig ρ_pre = (q, List.replicate m sym ++ rest) →
        ResB (q, List.replicate m sym ++ rest) ρ_pre (List.replicate n .c) (q, List.replicate (m - n) sym ++ rest) := by
    intro q sym htr hres0 n; induction n with
    | zero => intro m rest _ _ _; exact ⟨[], rfl, noTrailingEps_nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ n ih =>
        intro m rest ρ_pre hnm hpre; cases m with
        | zero => omega
        | succ m' =>
            let τ : PDATransition BState Ogden68.Alpha3 BStack := ⟨q, some sym, some .c, q, .pop⟩
            have hst : pdaB.step (q, List.replicate (m' + 1) sym ++ rest) τ (q, List.replicate m' sym ++ rest) :=
              ⟨htr, rfl, by simp [τ, List.replicate_succ], by simp [τ, List.replicate_succ, StackOp.toPush]⟩
            have hpre' : evalRunConfig pdaB.initConfig (ρ_pre ++ [τ]) = (q, List.replicate m' sym ++ rest) := by
              rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
              simp [τ, List.replicate_succ, StackOp.toPush]
            rw [List.replicate_succ]
            exact hcons_some hst rfl
              (by simpa [τ] using (hres0 ρ_pre _ (by simpa [List.replicate_succ] using hpre)).symm)
              (by simpa using ih m' rest (ρ_pre ++ [τ]) (by omega) hpre')
  have herase_run : ∀ j i k' ρ_pre, k' < i →
      evalRunConfig pdaB.initConfig ρ_pre = (.perase, List.replicate j .sb ++ List.replicate i .sa) →
      ResB (.perase, List.replicate j .sb ++ List.replicate i .sa) ρ_pre
        (List.replicate (k' + 1) .c) (.pa, List.replicate (i - 1 - k') .sa ++ []) := by
    intro j; induction j with
    | zero =>
        intro i k' ρ_pre hki hpre; cases i with
        | zero => omega
        | succ i' =>
            let τ : PDATransition BState Ogden68.Alpha3 BStack := ⟨.perase, some .sa, some .c, .pa, .pop⟩
            have hst : pdaB.step (.perase, List.replicate (i' + 1) .sa) τ (.pa, List.replicate i' .sa ++ []) :=
              ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
                rfl, by simp [τ, List.replicate_succ], by simp [τ, List.replicate_succ, StackOp.toPush]⟩
            have hpre' : evalRunConfig pdaB.initConfig (ρ_pre ++ [τ]) = (.pa, List.replicate i' .sa ++ []) := by
              rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
              simp [τ, List.replicate_succ, StackOp.toPush]
            have hpop := hloop_pop .pa .sa
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
              (fun ρ s h => by simp [pdaBResolver, h]) k' i' [] (ρ_pre ++ [τ]) (by omega) hpre'
            have hres : τ = pdaBResolver ρ_pre .c := by simp [pdaBResolver, hpre, List.replicate_succ, τ]
            have h0 : ResB (.perase, List.replicate (i' + 1) .sa) ρ_pre (.c :: List.replicate k' .c)
                (.pa, List.replicate (i' - k') .sa ++ []) :=
              hcons_some hst rfl hres hpop
            simpa [List.replicate_succ] using h0
    | succ j ih =>
        intro i k' ρ_pre hki hpre
        let τ : PDATransition BState Ogden68.Alpha3 BStack := ⟨.perase, some .sb, none, .perase, .pop⟩
        have hst : pdaB.step (.perase, List.replicate (j + 1) .sb ++ List.replicate i .sa) τ
            (.perase, List.replicate j .sb ++ List.replicate i .sa) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
            rfl, by simp [τ, List.replicate_succ], by simp [τ, List.replicate_succ, StackOp.toPush]⟩
        have hpre' : evalRunConfig pdaB.initConfig (ρ_pre ++ [τ]) =
            (.perase, List.replicate j .sb ++ List.replicate i .sa) := by
          rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp [τ, List.replicate_succ, StackOp.toPush]
        rw [List.replicate_succ]
        exact hcons_eps hst rfl (by simp [pdaBResolver, hpre, List.replicate_succ, τ])
          (by simpa [List.replicate_succ] using ih i k' (ρ_pre ++ [τ]) hki hpre')
  have hcomplete : ∀ w, langB w →
      ∃ ρ c_end, pdaB.IsRun ρ c_end ∧ pdaB.final c_end.1 ∧ FollowsResolver pdaBResolver w ρ := by
    rintro w ⟨i, j, k, hi, hj, hk, hkm, rfl⟩; cases i with | zero => omega | succ i' =>
    cases j with | zero => omega | succ j' =>
    cases k with | zero => omega | succ k' =>
    have hcounts : ∀ m n,
        ((List.replicate m BStack.sb ++ List.replicate n BStack.sa).takeWhile (· == BStack.sb)).length = m ∧
        ((List.replicate m BStack.sb ++ List.replicate n BStack.sa).dropWhile (· == BStack.sb)).length = n := by
      intro m n; induction m with
      | zero => cases n <;> simp [List.replicate_succ]
      | succ m _ => exact ⟨by simp [List.replicate_succ], by simp [List.replicate_succ]⟩
    have hmain : ∃ c_end, pdaB.final c_end.1 ∧
        ResB pdaB.initConfig [] (Ogden68.word3 (i' + 1) (j' + 1) (k' + 1)) c_end := by
      let τa0 : PDATransition BState Ogden68.Alpha3 BStack := ⟨.qa0, none, some .a, .qa, .pushBot .sa⟩
      have hsa0 : pdaB.step pdaB.initConfig τa0 (.qa, [.sa]) := ⟨Or.inl rfl, rfl, rfl, rfl⟩
      have hea0 : evalRunConfig pdaB.initConfig [τa0] = (.qa, [.sa]) := rfl
      have hres_all : ∃ c_end, pdaB.final c_end.1 ∧
          ResB (.qa, [.sa]) [τa0]
            (List.replicate i' .a ++ (List.replicate (j' + 1) .b ++ List.replicate (k' + 1) .c)) c_end := by
        let c_end : Config BState BStack :=
          if j' + 1 < i' + 1 then (.pa, List.replicate (i' - k') .sa ++ [])
          else (.pb, List.replicate (j' - k') .sb ++ List.replicate (i' + 1) .sa)
        refine ⟨c_end, by dsimp [c_end]; split_ifs <;> simp [pdaB], ?_⟩
        refine hloop_push .qa .sa .a (Or.inr (Or.inl rfl)) (fun ρ s h => by simp [pdaBResolver, h])
          i' [] [τa0] _ c_end hea0 fun ρa hea => ?_
        have hrep_a : List.replicate i' BStack.sa ++ [.sa] = List.replicate (i' + 1) .sa := List.replicate_succ'.symm
        let τb0 : PDATransition BState Ogden68.Alpha3 BStack := ⟨.qa, some .sa, some .b, .qb, .push .sb .sa⟩
        have hsb0 : pdaB.step (.qa, List.replicate i' .sa ++ [.sa]) τb0 (.qb, .sb :: List.replicate (i' + 1) .sa) := by
          rw [hrep_a]; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl, by simp [τb0, List.replicate_succ],
            by simp [τb0, List.replicate_succ, StackOp.toPush]⟩
        have heb0 : evalRunConfig pdaB.initConfig (([τa0] ++ ρa) ++ [τb0]) =
            (.qb, .sb :: List.replicate (i' + 1) .sa) := by
          rw [evalRunConfig_append, hea, hrep_a, evalRunConfig, evalRunConfig]
          simp [τb0, List.replicate_succ, StackOp.toPush]
        rw [List.replicate_succ, List.cons_append]
        refine hcons_some hsb0 rfl
          (by unfold pdaBResolver; dsimp only; rw [show τa0 :: ([] ++ ρa) = [τa0] ++ ρa from rfl, hea]) ?_
        refine hloop_push .qb .sb .b (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (fun ρ s h => by simp [pdaBResolver, h])
          j' (List.replicate (i' + 1) .sa) (([τa0] ++ ρa) ++ [τb0]) _ c_end heb0 fun ρb heb => ?_
        have hrep_b : List.replicate j' BStack.sb ++ .sb :: List.replicate (i' + 1) .sa =
            List.replicate (j' + 1) .sb ++ List.replicate (i' + 1) .sa := by
          rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ']
        rw [hrep_b] at heb ⊢; by_cases hji : j' + 1 < i' + 1
        · let τe : PDATransition BState Ogden68.Alpha3 BStack := ⟨.qb, some .sb, none, .perase, .pop⟩
          have hse : pdaB.step (.qb, List.replicate (j' + 1) .sb ++ List.replicate (i' + 1) .sa) τe
              (.perase, List.replicate j' .sb ++ List.replicate (i' + 1) .sa) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl, by simp [τe, List.replicate_succ],
              by simp [τe, List.replicate_succ, StackOp.toPush]⟩
          have hee : evalRunConfig pdaB.initConfig (((([τa0] ++ ρa) ++ [τb0]) ++ ρb) ++ [τe]) =
              (.perase, List.replicate j' .sb ++ List.replicate (i' + 1) .sa) := by
            rw [evalRunConfig_append, heb, evalRunConfig, evalRunConfig]; simp [τe, List.replicate_succ, StackOp.toPush]
          have hreq : τe = pdaBResolver ((([τa0] ++ ρa) ++ [τb0]) ++ ρb) .c := by
            unfold pdaBResolver; dsimp only; rw [heb]; dsimp only
            rw [(hcounts (j' + 1) (i' + 1)).1, (hcounts (j' + 1) (i' + 1)).2]; simp [hji, τe]
          simp only [c_end, hji, ↓reduceIte]; rw [List.replicate_succ]
          exact hcons_eps hse rfl hreq (by simpa [List.replicate_succ] using herase_run j' (i' + 1) k' _ (by omega) hee)
        · let τc0 : PDATransition BState Ogden68.Alpha3 BStack := ⟨.qb, some .sb, some .c, .pb, .pop⟩
          have hsc0 : pdaB.step (.qb, List.replicate (j' + 1) .sb ++ List.replicate (i' + 1) .sa) τc0
              (.pb, List.replicate j' .sb ++ List.replicate (i' + 1) .sa) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl, by simp [τc0, List.replicate_succ],
              by simp [τc0, List.replicate_succ, StackOp.toPush]⟩
          have hec0 : evalRunConfig pdaB.initConfig (((([τa0] ++ ρa) ++ [τb0]) ++ ρb) ++ [τc0]) =
              (.pb, List.replicate j' .sb ++ List.replicate (i' + 1) .sa) := by
            rw [evalRunConfig_append, heb, evalRunConfig, evalRunConfig]
            simp [τc0, List.replicate_succ, StackOp.toPush]
          have hreq : τc0 = pdaBResolver ((([τa0] ++ ρa) ++ [τb0]) ++ ρb) .c := by
            unfold pdaBResolver; dsimp only; rw [heb]; dsimp only
            rw [(hcounts (j' + 1) (i' + 1)).1, (hcounts (j' + 1) (i' + 1)).2]; simp [hji, τc0]
          simp only [c_end, hji, ↓reduceIte]; rw [List.replicate_succ]
          exact hcons_some hsc0 rfl hreq (hloop_pop .pb .sb
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
            (fun ρ s h => by simp [pdaBResolver, h]) k' j' (List.replicate (i' + 1) .sa) _ (by omega) hec0)
      rcases hres_all with ⟨c_end, hfc, hrun⟩
      have hw_eq : Ogden68.word3 (i' + 1) (j' + 1) (k' + 1) =
          .a :: (List.replicate i' .a ++ (List.replicate (j' + 1) .b ++ List.replicate (k' + 1) .c)) := by
        simp [Ogden68.word3, List.replicate_succ, List.append_assoc]
      exact ⟨c_end, hfc, hw_eq ▸ hcons_some hsa0 rfl rfl hrun⟩
    rcases hmain with ⟨c_end, hfc, ρ, hr, hnte, hl, hres⟩
    exact ⟨ρ, c_end, hr, hfc, hnte, hl, fun idx hidx x hx => by simpa using hres idx hidx x hx⟩
  have hiff : ∀ w, pdaB.Accepts w ↔ langB w := by
    intro w; constructor
    · rintro ⟨ρ, c_end, hr, rfl, hf⟩; cases ρ with
      | nil => simp only [PDA.IsRun, PDA.isRunFrom_nil] at hr; rw [← hr] at hf
               rcases hf with h | h <;> cases h
      | cons τ ρ =>
          rcases hr with ⟨c₁, hst, htl⟩; rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          all_goals try (have h := hst.2.1; cases h)
          have hc1 : c₁ = (.qa, List.replicate 1 .sa) := by simpa [PDA.initConfig, pdaB, StackOp.toPush] using hst.2.2.2
          rcases hs_qa ρ 1 c_end (le_refl 1) (hc1 ▸ htl) hf with ⟨i', j, k, hj, hk1, hkm, hl⟩
          exact ⟨1 + i', j, k, by omega, hj, hk1, hkm,
            by simp [Ogden68.word3, Nat.add_comm 1 i', List.replicate_succ, hl]⟩
    · intro hw; rcases hcomplete w hw with ⟨ρ, c_end, hr, hf, hfol⟩; exact ⟨ρ, c_end, hr, hfol.2.1, hf⟩
  exact ⟨BState, BStack, inferInstance, inferInstance, inferInstance, inferInstance, pdaB,
    ⟨pdaBResolver, fun w hw => hcomplete w ((hiff w).mp hw)⟩, hiff⟩

/-- Unambiguous 3-nonterminal CFG generating `{a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0}`
(first half of Theorem 4.5). -/
def cfgAnBnUnionAnB2n : Ogden68.OgdenCFG (Fin 3) AlphaAB where
  start := 0
  rules := [
    (0, []),
    (0, [.nt 1]),
    (0, [.nt 2]),
    (1, [.tm .a, .tm .b]),
    (1, [.tm .a, .nt 1, .tm .b]),
    (2, [.tm .a, .tm .b, .tm .b]),
    (2, [.tm .a, .nt 2, .tm .b, .tm .b])
  ]

/-- Canonical parse tree for `a^{n+1} b^{n+1}` rooted at nonterminal `1`. -/
private def treeAnBn : ℕ → Ogden68.RawTree (Fin 3) AlphaAB
  | 0 => .node 1 [.leaf .a, .leaf .b]
  | n + 1 => .node 1 [.leaf .a, treeAnBn n, .leaf .b]

/-- Canonical parse tree for `a^{n+1} b^{2(n+1)}` rooted at nonterminal `2`. -/
private def treeAnB2n : ℕ → Ogden68.RawTree (Fin 3) AlphaAB
  | 0 => .node 2 [.leaf .a, .leaf .b, .leaf .b]
  | n + 1 => .node 2 [.leaf .a, treeAnB2n n, .leaf .b, .leaf .b]

/-- `{a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0} ∈ uCFL` (first half of Theorem 4.5). -/
theorem langAnBnUnionAnB2n_isUnambiguousCFL : Ogden68.IsUnambiguousCFL langAnBnUnionAnB2n := by
  have ht1 : ∀ n, (treeAnBn n).Valid cfgAnBnUnionAnB2n ∧ (treeAnBn n).rootSym = .nt 1 ∧
      (treeAnBn n).yield = List.replicate (n + 1) .a ++ List.replicate (n + 1) .b := by
    intro n; induction n with
    | zero =>
        exact ⟨by simp [treeAnBn, Ogden68.RawTree.Valid, cfgAnBnUnionAnB2n, Ogden68.RawTree.rootSym],
          rfl, by simp [treeAnBn, Ogden68.RawTree.yield]⟩
    | succ n ih =>
        refine ⟨?_, rfl, ?_⟩
        · simp only [treeAnBn, Ogden68.RawTree.Valid]; refine ⟨?_, fun c hc => ?_⟩
          · simp only [List.map_cons, List.map_nil, ih.2.1]; simp [Ogden68.RawTree.rootSym, cfgAnBnUnionAnB2n]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl
            · simp [Ogden68.RawTree.Valid]
            · exact ih.1
            · simp [Ogden68.RawTree.Valid]
        · rw [treeAnBn, Ogden68.RawTree.yield]
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.nil_append, ih.2.2, Ogden68.RawTree.yield, List.replicate_succ, List.cons_append, List.append_assoc]
          congr 1; congr 1; rw [← List.replicate_succ', List.replicate_succ]
  have ht2 : ∀ n, (treeAnB2n n).Valid cfgAnBnUnionAnB2n ∧ (treeAnB2n n).rootSym = .nt 2 ∧
      (treeAnB2n n).yield = List.replicate (n + 1) .a ++ List.replicate (2 * (n + 1)) .b := by
    intro n; induction n with
    | zero =>
        exact ⟨by simp [treeAnB2n, Ogden68.RawTree.Valid, cfgAnBnUnionAnB2n, Ogden68.RawTree.rootSym],
          rfl, by simp [treeAnB2n, Ogden68.RawTree.yield]⟩
    | succ n ih =>
        have h2 : 2 * (n + 1 + 1) = 2 * (n + 1) + 1 + 1 := by omega
        refine ⟨?_, rfl, ?_⟩
        · simp only [treeAnB2n, Ogden68.RawTree.Valid]; refine ⟨?_, fun c hc => ?_⟩
          · simp only [List.map_cons, List.map_nil, ih.2.1]; simp [Ogden68.RawTree.rootSym, cfgAnBnUnionAnB2n]
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl | rfl | rfl
            · simp [Ogden68.RawTree.Valid]
            · exact ih.1
            · simp [Ogden68.RawTree.Valid]
            · simp [Ogden68.RawTree.Valid]
        · rw [treeAnB2n, Ogden68.RawTree.yield]
          simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
            ih.2.2, Ogden68.RawTree.yield, List.replicate_succ, List.cons_append, List.append_assoc]
          congr 1; rw [h2, List.replicate_succ', List.replicate_succ']; simp [List.append_assoc]
  have hchar : ∀ t : Ogden68.RawTree (Fin 3) AlphaAB, t.Valid cfgAnBnUnionAnB2n →
      (t.rootSym = .nt 1 → ∃ n, t = treeAnBn n) ∧
      (t.rootSym = .nt 2 → ∃ n, t = treeAnB2n n) := by
    intro t
    refine Ogden68.RawTree.ind (P := fun t => t.Valid cfgAnBnUnionAnB2n →
        (t.rootSym = .nt 1 → ∃ n, t = treeAnBn n) ∧
        (t.rootSym = .nt 2 → ∃ n, t = treeAnB2n n)) ?_ ?_ t
    · intro _ _
      exact ⟨fun h => by simp [Ogden68.RawTree.rootSym] at h, fun h => by simp [Ogden68.RawTree.rootSym] at h⟩
    · intro A cs ih hv; simp only [Ogden68.RawTree.Valid] at hv; constructor
      · intro hr; have hA : A = 1 := Ogden68.Sym.nt.inj hr; subst hA
        have hmem := hv.1; simp only [cfgAnBnUnionAnB2n, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (cases h)
        · rcases cs with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at h
          cases c1 <;> cases c2 <;> simp [Ogden68.RawTree.rootSym] at h
          rcases h with ⟨rfl, rfl⟩; exact ⟨0, rfl⟩
        · rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩ <;> simp at h
          cases c1 <;> cases c3 <;> simp [Ogden68.RawTree.rootSym] at h
          rcases h with ⟨rfl, hr2, rfl⟩; rcases (ih c2 (by simp) (hv.2 c2 (by simp))).1 hr2 with ⟨n, rfl⟩
          exact ⟨n + 1, rfl⟩
      · intro hr; have hA : A = 2 := Ogden68.Sym.nt.inj hr; subst hA
        have hmem := hv.1; simp only [cfgAnBnUnionAnB2n, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        all_goals try (cases h)
        · rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | _⟩⟩⟩ <;> simp at h
          cases c1 <;> cases c2 <;> cases c3 <;> simp [Ogden68.RawTree.rootSym] at h
          rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨0, rfl⟩
        · rcases cs with _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | _⟩⟩⟩⟩ <;> simp at h
          cases c1 <;> cases c3 <;> cases c4 <;> simp [Ogden68.RawTree.rootSym] at h
          rcases h with ⟨rfl, hr2, rfl, rfl⟩; rcases (ih c2 (by simp) (hv.2 c2 (by simp))).2 hr2 with ⟨n, rfl⟩
          exact ⟨n + 1, rfl⟩
  have hparse_char : ∀ t : Ogden68.ParseTree cfgAnBnUnionAnB2n,
      t.tree = .node 0 [] ∨ (∃ n, t.tree = .node 0 [treeAnBn n]) ∨
        (∃ n, t.tree = .node 0 [treeAnB2n n]) := by
    intro t; cases ht : t.tree with
    | leaf _ => have hr := t.root_eq; rw [ht] at hr; cases hr
    | node A cs =>
        have hA : A = 0 := Ogden68.Sym.nt.inj (ht ▸ t.root_eq); subst hA
        have hv := t.valid; rw [ht] at hv; simp only [Ogden68.RawTree.Valid] at hv
        have hmem := hv.1; simp only [cfgAnBnUnionAnB2n, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        all_goals try (cases h)
        · left; have hnil : cs = [] := List.map_eq_nil_iff.mp h; rw [hnil]
        · right; left
          rcases cs with _ | ⟨c1, _ | _⟩ <;> simp at h
          rcases (hchar c1 (hv.2 c1 (by simp))).1 h with ⟨n, rfl⟩; exact ⟨n, rfl⟩
        · right; right
          rcases cs with _ | ⟨c1, _ | _⟩ <;> simp at h
          rcases (hchar c1 (hv.2 c1 (by simp))).2 h with ⟨n, rfl⟩; exact ⟨n, rfl⟩
  refine ⟨Fin 3, inferInstance, inferInstance, cfgAnBnUnionAnB2n, ?_, ?_⟩
  · intro t₁ t₂ hy; have h1 := hparse_char t₁; have h2 := hparse_char t₂; have hy' : t₁.tree.yield = t₂.tree.yield := hy
    rcases h1 with h1 | ⟨n₁, h1⟩ | ⟨n₁, h1⟩ <;> rcases h2 with h2 | ⟨n₂, h2⟩ | ⟨n₂, h2⟩
    · exact Ogden68.ParseTree.ext (h1.trans h2.symm)
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht1 n₂).2.2] at hy'
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht2 n₂).2.2] at hy'
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht1 n₁).2.2] at hy'
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht1 n₁).2.2, (ht1 n₂).2.2] at hy'
      have ha := congrArg (List.count AlphaAB.a) hy'; simp [List.count_replicate] at ha
      exact Ogden68.ParseTree.ext (by rw [h1, h2, ha])
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht1 n₁).2.2, (ht2 n₂).2.2] at hy'
      have ha := congrArg (List.count AlphaAB.a) hy'; have hb := congrArg (List.count AlphaAB.b) hy'
      simp [List.count_replicate] at ha hb; omega
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht2 n₁).2.2] at hy'
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht2 n₁).2.2, (ht1 n₂).2.2] at hy'
      have ha := congrArg (List.count AlphaAB.a) hy'; have hb := congrArg (List.count AlphaAB.b) hy'
      simp [List.count_replicate] at ha hb; omega
    · rw [h1, h2] at hy'; simp [Ogden68.RawTree.yield, (ht2 n₁).2.2, (ht2 n₂).2.2] at hy'
      have ha := congrArg (List.count AlphaAB.a) hy'; simp [List.count_replicate] at ha
      exact Ogden68.ParseTree.ext (by rw [h1, h2, ha])
  · intro w; constructor
    · rintro ⟨t, rfl⟩; rcases hparse_char t with h | ⟨n, h⟩ | ⟨n, h⟩
      · left; exact ⟨0, by simp [Ogden68.ParseTree.yield, h, Ogden68.RawTree.yield]⟩
      · left; exact ⟨n + 1, by simp [Ogden68.ParseTree.yield, h, Ogden68.RawTree.yield, (ht1 n).2.2]⟩
      · right; exact ⟨n + 1, by simp [Ogden68.ParseTree.yield, h, Ogden68.RawTree.yield, (ht2 n).2.2]⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · cases n with
        | zero =>
            exact ⟨⟨.node 0 [], rfl, by simp [Ogden68.RawTree.Valid, cfgAnBnUnionAnB2n]⟩,
              by simp [Ogden68.ParseTree.yield, Ogden68.RawTree.yield]⟩
        | succ n' =>
            refine ⟨⟨.node 0 [treeAnBn n'], rfl, ?_⟩,
              by simp [Ogden68.ParseTree.yield, Ogden68.RawTree.yield, (ht1 n').2.2]⟩
            simp only [Ogden68.RawTree.Valid]
            exact ⟨by simp [cfgAnBnUnionAnB2n, (ht1 n').2.1], fun c hc => by simp at hc; subst hc; exact (ht1 n').1⟩
      · cases n with
        | zero =>
            exact ⟨⟨.node 0 [], rfl, by simp [Ogden68.RawTree.Valid, cfgAnBnUnionAnB2n]⟩,
              by simp [Ogden68.ParseTree.yield, Ogden68.RawTree.yield]⟩
        | succ n' =>
            refine ⟨⟨.node 0 [treeAnB2n n'], rfl, ?_⟩,
              by simp [Ogden68.ParseTree.yield, Ogden68.RawTree.yield, (ht2 n').2.2]⟩
            simp only [Ogden68.RawTree.Valid]
            exact ⟨by simp [cfgAnBnUnionAnB2n, (ht2 n').2.1], fun c hc => by simp at hc; subst hc; exact (ht2 n').1⟩

/-- Helper: `HasLoop G A v x` holds when `G` has a valid context `c : A →* A` with yields `(v, x)`. -/
def HasLoop {N T : Type} (G : Ogden68.OgdenCFG N T) (A : N) (v x : List T) : Prop :=
  ∃ c : Ogden68.RawCtx N T, c.Valid G (.nt A) ∧ c.rootSym (.nt A) = .nt A ∧
    c.leftYield = v ∧ c.rightYield = x

/-- Type-3 nonterminal (Lemma 4.7): admits a loop `(a^ℓ, c^r)` with `0 < r ≤ ℓ`. -/
def IsType3 {N : Type} (G : Ogden68.OgdenCFG N Ogden68.Alpha3) (A : N) : Prop :=
  ∃ ℓ r : ℕ, 0 < r ∧ r ≤ ℓ ∧ HasLoop G A (List.replicate ℓ .a) (List.replicate r .c)

/-- Type-4 nonterminal (Lemma 4.7): admits a loop `(b^ℓ, c^r)` with `0 < r ≤ ℓ`. -/
def IsType4 {N : Type} (G : Ogden68.OgdenCFG N Ogden68.Alpha3) (A : N) : Prop :=
  ∃ ℓ r : ℕ, 0 < r ∧ r ≤ ℓ ∧ HasLoop G A (List.replicate ℓ .b) (List.replicate r .c)

/-- **`Lemma 4.7` (Inherent ambiguity of `B`, GJLZ24, `[GJLZ24-E6]`):** The language
`B = {a^i b^j c^k | i, j, k ≥ 1, k ≤ max(i, j)}` is inherently ambiguous. -/
theorem gjlz24_lemma_4_7 : Ogden68.IsInherentlyAmbiguous langB := by
  refine ⟨isPDA_CFL_imp_ogden_isCFL (gjlz24_lemma_3_1_hdcfl_subset_cfl langB_isHDCFL), ?_⟩
  intro N₀ hFN₀ hDN₀ G₀ hL₀; rw [Ogden68.isAmbiguous_iff_not_isUnambiguous]; intro hunamb₀; classical
  rcases gjlz24_lemma_4_6 G₀ hunamb₀ with ⟨N, hFN, hDN, G, hunamb, halm, hLG_eq⟩
  have hLG : ∀ w, Ogden68.Lang G w ↔ langB w := fun w => (hLG_eq w).trans (hL₀ w)
  have hneB : ∃ w, Ogden68.Lang G w :=
    ⟨Ogden68.word3 1 1 1, (hLG _).mpr ⟨1, 1, 1, le_refl 1, le_refl 1, le_refl 1, le_refl 1, rfl⟩⟩
  have hred : ∀ A : N, UsefulNT G A := fun A => halm.1.1 A hneB
  have hword3_eq : ∀ {w : List Ogden68.Alpha3} {a1 b1 c1 : ℕ}, w = Ogden68.word3 a1 b1 c1 →
      w.count .a = a1 ∧ w.count .b = b1 ∧ w.count .c = c1 := fun heq => by
    rw [heq]; exact Ogden68.word3_counts _ _ _
  -- Any loop of any variable `A` containing `c` must be Type 3 or Type 4!
  have hloop_c : ∀ (A : N) (v x : List Ogden68.Alpha3), HasLoop G A v x →
      0 < (v ++ x).count .c → IsType3 G A ∨ IsType4 G A := by
    intro A v x ⟨c, hcv, hcr, hcl, hcr'⟩ hpos_c; rcases hred A with ⟨t₀, hA⟩
    rcases rawTreeHasNT_exists_ctx hA with ⟨outer, inner, hplug, hroot⟩
    have hv_all := Ogden68.RawCtx.valid_of_plug_valid (hplug.symm ▸ t₀.valid)
    have houter_v : outer.Valid G (.nt A) := hroot ▸ hv_all.1
    have houter_r : outer.rootSym (.nt A) = .nt G.start := by
      have := congrArg Ogden68.RawTree.rootSym hplug
      rw [Ogden68.RawCtx.plug_rootSym, hroot, t₀.root_eq] at this; exact this
    have hpump : ∀ q : ℕ, langB (outer.leftYield ++ Ogden68.repeatList q v ++ inner.yield ++
        Ogden68.repeatList q x ++ outer.rightYield) := fun q =>
      (hLG _).mp ⟨Ogden68.pumpTree outer c inner houter_v houter_r hcv hcr hv_all.2 hroot q,
        by simpa [hcl, hcr'] using Ogden68.pumpTree_yield outer c inner houter_v houter_r hcv hcr hv_all.2 hroot q⟩
    rcases hpump 2 with ⟨i2, j2, k2, _, _, _, _, heq2⟩
    have hrs2 : Ogden68.RankSorted Ogden68.Alpha3.rank
        (outer.leftYield ++ Ogden68.repeatList 2 v ++ inner.yield ++ Ogden68.repeatList 2 x ++ outer.rightYield) :=
      heq2 ▸ Ogden68.word3_rankSorted i2 j2 k2
    rcases Ogden68.rankSorted_pump2_monochromatic Ogden68.alpha3_rank_injective hrs2 with ⟨hv_mono, hx_mono⟩
    have hmono_rep : ∀ (l : List Ogden68.Alpha3), (∀ x₁ ∈ l, ∀ x₂ ∈ l, x₁ = x₂) →
        l = [] ∨ ∃ s, 0 < l.length ∧ l = List.replicate l.length s := fun l hm => by
      cases l with
      | nil => exact Or.inl rfl
      | cons s ts =>
          right; refine ⟨s, Nat.succ_pos _, List.ext_getElem (by simp) fun idx h1 _ => ?_⟩
          simp [hm _ (List.getElem_mem h1) s List.mem_cons_self]
    have hrep_c_gen : ∀ (q : ℕ) (s : Ogden68.Alpha3) (l : List Ogden68.Alpha3),
        (Ogden68.repeatList q l).count s = q * l.count s := fun q s l => by
      induction q with
      | zero => simp [Ogden68.repeatList]
      | succ q ihq => simp only [Ogden68.repeatList, List.count_append, ihq, Nat.succ_mul]; omega
    have hcnt_pump : ∀ q : ℕ, ∃ i j k, 1 ≤ i ∧ 1 ≤ j ∧ 1 ≤ k ∧ k ≤ max i j ∧
        i = (outer.leftYield ++ inner.yield ++ outer.rightYield).count .a + q * (v.count .a + x.count .a) ∧
        j = (outer.leftYield ++ inner.yield ++ outer.rightYield).count .b + q * (v.count .b + x.count .b) ∧
        k = (outer.leftYield ++ inner.yield ++ outer.rightYield).count .c + q * (v.count .c + x.count .c) := by
      intro q; rcases hpump q with ⟨i, j, k, hi, hj, hk, hkm, heq⟩; rcases hword3_eq heq with ⟨ha, hb, hc⟩
      simp only [List.count_append, hrep_c_gen] at ha hb hc
      refine ⟨i, j, k, hi, hj, hk, hkm, ?_, ?_, ?_⟩ <;> (simp only [List.count_append, Nat.mul_add]; omega)
    have hab_pos : 0 < (v.count .a + x.count .a) + (v.count .b + x.count .b) := by
      by_contra h0; let base := outer.leftYield ++ inner.yield ++ outer.rightYield
      rcases hcnt_pump (base.count .a + base.count .b + 1) with ⟨i, j, k, _, _, _, hkm, hi, hj, hk⟩
      rw [List.count_append] at hpos_c
      have h3 := Nat.mul_le_mul_left (base.count .a + base.count .b + 1) (show 1 ≤ v.count .c + x.count .c by omega)
      rw [show v.count .a + x.count .a = 0 by omega, Nat.mul_zero] at hi
      rw [show v.count .b + x.count .b = 0 by omega, Nat.mul_zero] at hj
      rw [Nat.mul_one] at h3; dsimp only [base] at h3 hk; omega
    have hno_inv : ∀ (sa sx : Ogden68.Alpha3), sa ∈ v → sx ∈ x → sa.rank ≤ sx.rank := fun sa sx hsa hsx => by
      have hmem_v : sa ∈ outer.leftYield ++ Ogden68.repeatList 2 v :=
        List.mem_append_right _ (by simp [Ogden68.repeatList, hsa])
      have hmem_x : sx ∈ inner.yield ++ Ogden68.repeatList 2 x ++ outer.rightYield :=
        List.mem_append_left _ (List.mem_append_right _ (by simp [Ogden68.repeatList, hsx]))
      exact ((Ogden68.rankSorted_append_iff _ _ _).mp (by simpa [List.append_assoc] using hrs2)).2.2 sa hmem_v sx hmem_x
    rcases hmono_rep v hv_mono with hv0 | ⟨sv, hvl, hveq⟩ <;>
    rcases hmono_rep x hx_mono with hx0 | ⟨sx, hxl, hxeq⟩
    · simp [hv0, hx0] at hpos_c
    · have hx_cnt : ∀ s, x.count s = if sx = s then x.length else 0 := fun s => by
        rw [hxeq, List.count_replicate]; by_cases h : sx = s <;> simp [h]
      rw [List.count_append, hv0] at hpos_c; rw [hv0] at hab_pos
      simp only [List.count_nil, Nat.zero_add, hx_cnt] at hpos_c hab_pos; cases sx <;> simp at hpos_c hab_pos
    · have hv_cnt : ∀ s, v.count s = if sv = s then v.length else 0 := fun s => by
        rw [hveq, List.count_replicate]; by_cases h : sv = s <;> simp [h]
      rw [List.count_append, hx0] at hpos_c; rw [hx0] at hab_pos
      simp only [List.count_nil, Nat.add_zero, hv_cnt] at hpos_c hab_pos; cases sv <;> simp at hpos_c hab_pos
    · have hle_rk : sv.rank ≤ sx.rank :=
        hno_inv sv sx (by rw [hveq]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩)
          (by rw [hxeq]; exact List.mem_replicate.mpr ⟨by omega, rfl⟩)
      have hv_cnt : ∀ s, v.count s = if sv = s then v.length else 0 := fun s => by
        rw [hveq, List.count_replicate]; by_cases h : sv = s <;> simp [h]
      have hx_cnt : ∀ s, x.count s = if sx = s then x.length else 0 := fun s => by
        rw [hxeq, List.count_replicate]; by_cases h : sx = s <;> simp [h]
      have hrx_of : ∀ (s0 : Ogden68.Alpha3), (s0 = .a ∨ s0 = .b) → sv = s0 → sx = .c → x.length ≤ v.length := by
        intro s0 hs0 hsv hsx; subst hsv; subst hsx; by_contra hgt
        let base := outer.leftYield ++ inner.yield ++ outer.rightYield
        let Q := base.count .a + base.count .b + base.count .c + 1
        have hQ : base.count .a + base.count .b + base.count .c < Q := by dsimp only [Q]; omega
        rcases hcnt_pump Q with ⟨i, j, k, _, _, _, hkm, hi, hj, hk⟩; simp only [hv_cnt, hx_cnt] at hi hj hk
        have hmul : Q * v.length + Q ≤ Q * x.length := by
          have := Nat.mul_le_mul_left Q (by omega : v.length + 1 ≤ x.length); rwa [Nat.mul_add, Nat.mul_one] at this
        change i = base.count .a + _ at hi; change j = base.count .b + _ at hj; change k = base.count .c + _ at hk
        rcases hs0 with rfl | rfl <;> (simp at hi hj hk; omega)
      cases sv <;> cases sx
      all_goals try (simp [Ogden68.Alpha3.rank] at hle_rk)
      all_goals try (rw [List.count_append, hv_cnt, hx_cnt] at hpos_c; simp at hpos_c)
      all_goals try (rw [hv_cnt, hx_cnt, hv_cnt, hx_cnt] at hab_pos; simp at hab_pos)
      · exact Or.inl ⟨v.length, x.length, hxl, hrx_of .a (Or.inl rfl) rfl rfl,
          c, hcv, hcr, hcl.trans hveq, hcr'.trans hxeq⟩
      · exact Or.inr ⟨v.length, x.length, hxl, hrx_of .b (Or.inr rfl) rfl rfl,
          c, hcv, hcr, hcl.trans hveq, hcr'.trans hxeq⟩
  -- Choose `p := (t + 1) * t! * M` (`[GJLZ24-E6]`)
  let t : ℕ := Ogden68.ogdenConst G; have ht1 : 1 ≤ t := Ogden68.one_le_ogdenConst G
  let ell3 : N → ℕ := fun A => if h : IsType3 G A then Classical.choose h else 1
  let ell4 : N → ℕ := fun A => if h : IsType4 G A then Classical.choose h else 1
  have hell3_pos : ∀ A, 1 ≤ ell3 A := fun A => by
    simp only [ell3]; split_ifs with h
    · rcases Classical.choose_spec h with ⟨r, hr, hrl, _⟩; omega
    · exact le_refl 1
  have hell4_pos : ∀ A, 1 ≤ ell4 A := fun A => by
    simp only [ell4]; split_ifs with h
    · rcases Classical.choose_spec h with ⟨r, hr, hrl, _⟩; omega
    · exact le_refl 1
  have hlistProd : ∀ (l : List N) (f : N → ℕ), (∀ A, 1 ≤ f A) → 1 ≤ (l.map f).prod ∧ ∀ A ∈ l, f A ∣ (l.map f).prod := by
    intro l f hf; induction l with
    | nil => exact ⟨le_refl 1, fun _ h => by simp at h⟩
    | cons B l ih =>
        refine ⟨Nat.mul_pos (hf B) ih.1, fun A hA => ?_⟩
        simp only [List.map_cons, List.prod_cons]; rcases List.mem_cons.mp hA with rfl | hA'
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (ih.2 A hA') _
  let univL : List N := (Finset.univ : Finset N).toList
  have hunivL : ∀ A : N, A ∈ univL := fun A => Finset.mem_toList.mpr (Finset.mem_univ A)
  let M : ℕ := (univL.map ell3).prod * (univL.map ell4).prod
  have hM_pos : 1 ≤ M := Nat.mul_pos (hlistProd univL ell3 hell3_pos).1 (hlistProd univL ell4 hell4_pos).1
  let p : ℕ := (t + 1) * Nat.factorial t * M
  have hp_ge_t : t ≤ p := by
    have h1 : t + 1 ≤ (t + 1) * Nat.factorial t := Nat.le_mul_of_pos_right _ (Nat.factorial_pos t)
    have h2 : (t + 1) * Nat.factorial t ≤ p := Nat.le_mul_of_pos_right _ hM_pos; omega
  have hp1 : 1 ≤ p := le_trans ht1 hp_ge_t
  have hdvd_fact : ∀ k, 1 ≤ k → k ≤ t → k ∣ p := fun k hk1 hkt =>
    dvd_trans (dvd_trans (Nat.dvd_factorial hk1 hkt) (dvd_mul_left _ _)) (dvd_mul_right _ _)
  have hdvd_ell3 : ∀ A, ell3 A ∣ p := fun A =>
    dvd_trans ((hlistProd univL ell3 hell3_pos).2 A (hunivL A))
      (dvd_trans (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hdvd_ell4 : ∀ A, ell4 A ∣ p := fun A =>
    dvd_trans ((hlistProd univL ell4 hell4_pos).2 A (hunivL A))
      (dvd_trans (dvd_mul_left _ _) (dvd_mul_left _ _))
  -- Shared helpers for `repeatList` symbol counts and `word3` pumping!
  have hrep_c : ∀ (q : ℕ) (s : Ogden68.Alpha3) (l : List Ogden68.Alpha3),
      (Ogden68.repeatList q l).count s = q * l.count s := by
    intro q s l; induction q with
    | zero => simp [Ogden68.repeatList]
    | succ n ihn => simp only [Ogden68.repeatList, List.count_append, ihn, Nat.succ_mul]; omega
  -- Unique trees `Ta` for `a^p b^{2p} c^{2p}` and `Tb` for `a^{2p} b^p c^{2p}`
  rcases (hLG (Ogden68.word3 p (2 * p) (2 * p))).mpr
      ⟨p, 2 * p, 2 * p, by omega, by omega, by omega, by omega, rfl⟩ with ⟨Ta, hTa_y⟩
  rcases (hLG (Ogden68.word3 (2 * p) p (2 * p))).mpr
      ⟨2 * p, p, 2 * p, by omega, by omega, by omega, by omega, rfl⟩ with ⟨Tb, hTb_y⟩
  -- Shared exclusion lemma: pumping `(s^ℓ, c^r)` (`r > 0`, `ℓ ∣ p`) into `a^i0 b^j0 c^{2p}` fails.
  have hno_loop_on : ∀ (T₀ : Ogden68.ParseTree G) (i0 j0 : ℕ) (hTy : T₀.yield = Ogden68.word3 i0 j0 (2 * p))
      (sym : Ogden68.Alpha3) (hsym : (sym = .a ∧ i0 = p ∧ j0 = 2 * p) ∨ (sym = .b ∧ i0 = 2 * p ∧ j0 = p))
      (A : N) (hA : rawTreeHasNT A T₀.tree) (ℓ r : ℕ), 0 < r → r ≤ ℓ → ℓ ∣ p →
      HasLoop G A (List.replicate ℓ sym) (List.replicate r .c) → False := by
    intro T₀ i0 j0 hTy sym hsym A hA ℓ r hr hrl hℓ_dvd ⟨c, hcv, hcr, hcl, hcr'⟩
    rcases rawTreeHasNT_exists_ctx hA with ⟨outer, inner, hplug, hroot⟩
    have hv_all := Ogden68.RawCtx.valid_of_plug_valid (hplug.symm ▸ T₀.valid)
    have houter_r : outer.rootSym (.nt A) = .nt G.start := by
      have := congrArg Ogden68.RawTree.rootSym hplug
      rw [Ogden68.RawCtx.plug_rootSym, hroot, T₀.root_eq] at this; exact this
    let q := p / ℓ; have hq_mul : q * ℓ = p := Nat.div_mul_cancel hℓ_dvd; have hp1 : 1 ≤ p := le_trans ht1 hp_ge_t
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by rw [hq0, Nat.zero_mul] at hq_mul; omega
    have hmem := (hLG _).mp ⟨Ogden68.pumpTree outer c inner (hroot ▸ hv_all.1) houter_r
      hcv hcr hv_all.2 hroot q, Ogden68.pumpTree_yield outer c inner (hroot ▸ hv_all.1) houter_r
      hcv hcr hv_all.2 hroot q⟩
    rcases hmem with ⟨i', j', k', _, _, _, hkm, heq⟩
    have horig : outer.leftYield ++ inner.yield ++ outer.rightYield = Ogden68.word3 i0 j0 (2 * p) := by
      have := congrArg Ogden68.RawTree.yield hplug; rw [Ogden68.RawCtx.plug_yield] at this; exact this.trans hTy
    rcases hword3_eq heq with ⟨ha, hb, hc⟩; rcases hword3_eq horig with ⟨ha0, hb0, hc0⟩
    simp only [List.count_append, hrep_c, hcl, hcr', List.count_replicate] at ha hb hc ha0 hb0 hc0
    have hqr : 1 ≤ q * r := Nat.mul_pos hq_pos hr; rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · simp at ha hb hc; rw [hq_mul] at ha; omega
    · simp at ha hb hc; rw [hq_mul] at hb; omega
  -- Claim A & B: `Ta` has NO Type-3 node, `Tb` has NO Type-4 node (`[GJLZ24-E6]`)!
  have hTa_no3 : ∀ A, rawTreeHasNT A Ta.tree → ¬ IsType3 G A := fun A hA h3 => by
    rcases Classical.choose_spec h3 with ⟨r, hr, hrl, hloop⟩
    exact hno_loop_on Ta p (2 * p) hTa_y .a (Or.inl ⟨rfl, rfl, rfl⟩) A hA (Classical.choose h3) r
      hr hrl (by simpa [ell3, h3] using hdvd_ell3 A) hloop
  have hTb_no4 : ∀ A, rawTreeHasNT A Tb.tree → ¬ IsType4 G A := fun A hA h4 => by
    rcases Classical.choose_spec h4 with ⟨r, hr, hrl, hloop⟩
    exact hno_loop_on Tb (2 * p) p hTb_y .b (Or.inr ⟨rfl, rfl, rfl⟩) A hA (Classical.choose h4) r
      hr hrl (by simpa [ell4, h4] using hdvd_ell4 A) hloop
  -- Helper: mask count equals symbol count when `mask = w.map (· == s)` (by direct induction).
  have hmask_cnt : ∀ (s : Ogden68.Alpha3) (u v : List Ogden68.Alpha3) (mu mv : List Bool),
      mu ++ mv = (u ++ v).map (· == s) → mu.length = u.length →
      mu.count true = u.count s ∧ mv = v.map (· == s) := by
    intro s u; induction u with
    | nil => intro v mu mv heq hlen; cases mu with | nil => exact ⟨rfl, by simpa using heq⟩ | cons _ _ => simp at hlen
    | cons ch u ih =>
        intro v mu mv heq hlen; cases mu with
        | nil => simp at hlen
        | cons b mu' =>
            simp only [List.cons_append, List.map_cons, List.cons.injEq] at heq
            rcases ih v mu' mv heq.2 (by simp at hlen; omega) with ⟨hc, hmv⟩
            refine ⟨?_, hmv⟩; rw [heq.1]; by_cases h : ch = s <;> simp [h, hc]
  have hmap_cnt : ∀ (s : Ogden68.Alpha3) (l : List Ogden68.Alpha3), (l.map (· == s)).count true = l.count s := by
    intro s l; induction l with | nil => rfl | cons x xs ih => by_cases h : x = s <;> simp [h, ih]
  have hdecomp_mask : ∀ {T_p : Ogden68.ParseTree G} {s : Ogden68.Alpha3}
      (d : Ogden68.OgdenDecomp G T_p (T_p.yield.map (· == s)) t),
      d.maskV.count true = d.v.count s ∧ d.maskX.count true = d.x.count s ∧
      rawTreeHasNT d.nt T_p.tree := by
    intro T_p s d
    have hmeq : d.maskU ++ (d.maskV ++ d.maskW ++ d.maskX ++ d.maskY) =
        (d.u ++ (d.v ++ d.w ++ d.x ++ d.y)).map (· == s) := by
      have h1 := d.mask_eq; have h2 := congrArg (List.map (· == s)) d.yield_eq
      simpa [List.append_assoc] using h1.trans h2.symm
    rcases hmask_cnt s d.u (d.v ++ d.w ++ d.x ++ d.y) d.maskU _ hmeq d.lenU with ⟨_, h1⟩
    rcases hmask_cnt s d.v (d.w ++ d.x ++ d.y) d.maskV _ (by simpa [List.append_assoc] using h1) d.lenV
      with ⟨hv_c, h2⟩
    rcases hmask_cnt s d.w (d.x ++ d.y) d.maskW _ (by simpa [List.append_assoc] using h2) d.lenW
      with ⟨_, h3⟩
    rcases hmask_cnt s d.x d.y d.maskX _ h3 d.lenX with ⟨hx_c, _⟩
    have hnt : rawTreeHasNT d.nt T_p.tree := by
      rw [← d.tree_eq, rawTreeHasNT_plug, rawTreeHasNT_plug]; right; right; cases h : d.inner with
      | leaf _ => have := d.inner_root; rw [h] at this; cases this
      | node B _ => exact Or.inl (Ogden68.Sym.nt.inj (h ▸ d.inner_root))
    exact ⟨hv_c, hx_c, hnt⟩
  -- Claim C: `Tb` has a Type-3 node `A3` (by Ogden's lemma marking `c`'s!)
  have hTb_has3 : ∃ A3, rawTreeHasNT A3 Tb.tree ∧ IsType3 G A3 := by
    let mc := Tb.yield.map (· == Ogden68.Alpha3.c)
    have hmc_cnt : mc.count true = 2 * p := by rw [hmap_cnt, hTb_y, (Ogden68.word3_counts (2 * p) p (2 * p)).2.2]
    rcases Ogden68.ogden68_ogdens_lemma G Tb mc (by simp [mc]) (by omega) with ⟨dc⟩
    rcases hdecomp_mask dc with ⟨hv_c, hx_c, hnt_c⟩
    have hpos : 0 < (dc.v ++ dc.x).count .c := by rw [List.count_append, ← hv_c, ← hx_c]; have := dc.vx_marked; omega
    rcases hloop_c dc.nt dc.v dc.x ⟨dc.mid, dc.mid_valid, dc.mid_root, rfl, rfl⟩ hpos with h3 | h4
    · exact ⟨dc.nt, hnt_c, h3⟩
    · exact absurd h4 (hTb_no4 dc.nt hnt_c)
  rcases hTb_has3 with ⟨A3, hA3_Tb, hA3_type3⟩
  -- Unified pumping lemma for both `Ta` (on `.a`) and `Tb` (on `.b`) to `word3 (2*p) (2*p) (2*p)`,
  -- preserving the EXACT set of nonterminals appearing in the tree (`q ≥ 1`).
  have hPumpHalf : ∀ (T₀ : Ogden68.ParseTree G) (i0 j0 : ℕ) (hTy : T₀.yield = Ogden68.word3 i0 j0 (2 * p))
      (sym : Ogden68.Alpha3) (hsym : (sym = .a ∧ i0 = p ∧ j0 = 2 * p) ∨ (sym = .b ∧ i0 = 2 * p ∧ j0 = p)),
      (∀ A, rawTreeHasNT A T₀.tree → if sym = .a then ¬ IsType3 G A else ¬ IsType4 G A) →
      ∃ T' : Ogden68.ParseTree G, T'.yield = Ogden68.word3 (2 * p) (2 * p) (2 * p) ∧
        ∀ A, rawTreeHasNT A T'.tree ↔ rawTreeHasNT A T₀.tree := by
    intro T₀ i0 j0 hTy sym hsym hno_type; let ms := T₀.yield.map (· == sym)
    have hms_cnt : ms.count true = p := by
      rw [hmap_cnt, hTy]; rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact (Ogden68.word3_counts p (2 * p) (2 * p)).1
      · exact (Ogden68.word3_counts (2 * p) p (2 * p)).2.1
    rcases Ogden68.ogden68_ogdens_lemma G T₀ ms (by simp [ms]) (by omega) with ⟨d⟩
    rcases hdecomp_mask d with ⟨hv_s, hx_s, hnt_d⟩; let ks := d.v.count sym + d.x.count sym
    have hks_pos : 1 ≤ ks := by have := d.vx_marked; omega
    have hks_le : ks ≤ t := by have := d.vwx_marked_le; omega
    have hd_c0 : d.v.count .c + d.x.count .c = 0 := by
      by_contra hc_ne
      rcases (hLG _).mp (d.pumped_mem 2) with ⟨i2, j2, k2, _, _, _, _, heq2⟩
      have hrs2 : Ogden68.RankSorted Ogden68.Alpha3.rank
          (d.u ++ Ogden68.repeatList 2 d.v ++ d.w ++ Ogden68.repeatList 2 d.x ++ d.y) :=
        heq2 ▸ Ogden68.word3_rankSorted i2 j2 k2
      rcases Ogden68.rankSorted_pump2_monochromatic Ogden68.alpha3_rank_injective hrs2 with ⟨hvm, hxm⟩
      have hv_ne_c : d.v.count .c = 0 := by
        by_contra hvc
        have hxs : 0 < d.x.count sym := by
          have : d.v.count sym = 0 := List.count_eq_zero.mpr fun hm => by
            have := hvm .c (List.count_pos_iff.mp (Nat.pos_of_ne_zero hvc)) sym hm
            rcases hsym with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> cases this
          omega
        have hrs' : Ogden68.RankSorted Ogden68.Alpha3.rank
            ((d.u ++ Ogden68.repeatList 2 d.v) ++ (d.w ++ Ogden68.repeatList 2 d.x ++ d.y)) := by
          simpa [List.append_assoc] using hrs2
        have hrk := ((Ogden68.rankSorted_append_iff _ _ _).mp hrs').2.2 .c
          (List.mem_append_right _ (by simp [Ogden68.repeatList, List.count_pos_iff.mp (Nat.pos_of_ne_zero hvc)]))
          sym (List.mem_append_left _ (List.mem_append_right _
            (by simp [Ogden68.repeatList, List.count_pos_iff.mp hxs])))
        rcases hsym with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp [Ogden68.Alpha3.rank] at hrk
      have hvs_pos : 0 < d.v.count sym := by
        have : d.x.count sym = 0 := List.count_eq_zero.mpr fun hm => by
          have := hxm .c (List.count_pos_iff.mp (by omega)) sym hm
          rcases hsym with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> cases this
        omega
      have hveq : d.v = List.replicate d.v.length sym := by
        apply List.ext_getElem (by simp)
        intro idx hi _; simp [hvm _ (List.getElem_mem hi) sym (List.count_pos_iff.mp hvs_pos)]
      have hxeq : d.x = List.replicate d.x.length .c := by
        apply List.ext_getElem (by simp)
        intro idx hi _; simp [hxm _ (List.getElem_mem hi) .c (List.count_pos_iff.mp (by omega))]
      have hrx : d.x.length ≤ d.v.length := by
        by_contra hgt
        rcases (hLG _).mp (d.pumped_mem (4 * p + 2)) with ⟨iq, jq, kq, _, _, _, hkm, heqq⟩
        have hv_cnt : ∀ s, d.v.count s = if sym = s then d.v.length else 0 := fun s => by
          rw [hveq, List.count_replicate]; by_cases h : sym = s <;> simp [h]
        have hx_cnt : ∀ s, d.x.count s = if .c = s then d.x.length else 0 := fun s => by
          rw [hxeq, List.count_replicate]; by_cases h : Ogden68.Alpha3.c = s <;> simp [h]
        rcases hword3_eq heqq with ⟨ha, hb, hc⟩; rcases hword3_eq (d.yield_eq.trans hTy) with ⟨ha0, hb0, hc0⟩
        simp only [List.count_append, hrep_c, hv_cnt, hx_cnt] at ha hb hc ha0 hb0 hc0
        have hmul : (4 * p + 1) * (d.v.length + 1) ≤ (4 * p + 1) * d.x.length := Nat.mul_le_mul_left _ (by omega)
        have hv1 : (4 * p + 2) * d.v.length = (4 * p + 1) * d.v.length + d.v.length := by rw [Nat.succ_mul]
        have hx1 : (4 * p + 2) * d.x.length = (4 * p + 1) * d.x.length + d.x.length := by rw [Nat.succ_mul]
        rw [Nat.mul_add, Nat.mul_one] at hmul
        rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> (simp at ha hb hc ha0 hb0 hc0; omega)
      have hxpos : 0 < d.x.length := by have := List.count_le_length (a := Ogden68.Alpha3.c) (l := d.x); omega
      have hnt_forb := hno_type d.nt hnt_d; rcases hsym with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
      · exact (show ¬ IsType3 G d.nt by simpa using hnt_forb)
          ⟨d.v.length, d.x.length, hxpos, hrx, d.mid, d.mid_valid, d.mid_root, hveq, hxeq⟩
      · exact (show ¬ IsType4 G d.nt by simpa using hnt_forb)
          ⟨d.v.length, d.x.length, hxpos, hrx, d.mid, d.mid_valid, d.mid_root, hveq, hxeq⟩
    have hd_oth0 : (sym = .a → d.v.count .b + d.x.count .b = 0) ∧ (sym = .b → d.v.count .a + d.x.count .a = 0) := by
      have hp0 : ∀ (s' : Ogden68.Alpha3), (sym = .a ∧ s' = .b) ∨ (sym = .b ∧ s' = .a) →
          d.v.count s' + d.x.count s' = 0 := by
        intro s' hs'; by_contra hne
        rcases (hLG _).mp (d.pumped_mem 0) with ⟨i', j', k', _, _, _, hkm, heq0⟩
        rcases hword3_eq heq0 with ⟨ha, hb, hc⟩; rcases hword3_eq (d.yield_eq.trans hTy) with ⟨ha0, hb0, hc0⟩
        simp only [Ogden68.repeatList, List.append_nil, List.count_append] at ha hb hc ha0 hb0 hc0
        rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          rcases hs' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> first | exact Ogden68.Alpha3.noConfusion h1 | omega
      exact ⟨fun h => hp0 .b (Or.inl ⟨h, rfl⟩), fun h => hp0 .a (Or.inr ⟨h, rfl⟩)⟩
    let qs := p / ks + 1; have hqs_mul : (qs - 1) * ks = p := Nat.div_mul_cancel (hdvd_fact ks hks_pos hks_le)
    refine ⟨d.pumpedTree qs, ?_, ?_⟩
    · rcases (hLG _).mp (d.pumped_mem qs) with ⟨i', j', k', _, _, _, _, heq⟩; rw [d.pumpedTree_yield, heq]
      rcases hword3_eq heq with ⟨ha, hb, hc⟩; rcases hword3_eq (d.yield_eq.trans hTy) with ⟨ha0, hb0, hc0⟩
      simp only [List.count_append, hrep_c] at ha hb hc ha0 hb0 hc0
      have hqs_ks : qs * ks = p + ks := by
        have : qs = (qs - 1) + 1 := Nat.eq_add_of_sub_eq (Nat.succ_pos _) rfl
        rw [this, Nat.add_mul, Nat.one_mul, hqs_mul]
      have hqs_split : qs * d.v.count sym + qs * d.x.count sym = qs * ks := by rw [← Nat.mul_add]
      have hk'_eq : k' = 2 * p := by
        have h1 : d.v.count .c = 0 := by omega
        have h2 : d.x.count .c = 0 := by omega
        rw [h1, h2] at hc hc0; omega
      rcases hsym with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · have h1 : d.v.count .b = 0 := by have := hd_oth0.1 rfl; omega
        have h2 : d.x.count .b = 0 := by have := hd_oth0.1 rfl; omega
        rw [h1, h2] at hb hb0; rw [show i' = 2 * p by omega, show j' = 2 * p by omega, hk'_eq]
      · have h1 : d.v.count .a = 0 := by have := hd_oth0.2 rfl; omega
        have h2 : d.x.count .a = 0 := by have := hd_oth0.2 rfl; omega
        rw [h1, h2] at ha ha0; rw [show i' = 2 * p by omega, show j' = 2 * p by omega, hk'_eq]
    · intro A; change rawTreeHasNT A (d.outer.plug ((d.mid.iter qs).plug d.inner)) ↔ rawTreeHasNT A T₀.tree
      rw [rawTreeHasNT_plug, rawTreeHasNT_plug, rawCtxHasNT_iter, ← d.tree_eq, rawTreeHasNT_plug, rawTreeHasNT_plug]
      exact ⟨fun h => by rcases h with h | ⟨_, h⟩ | h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h),
        fun h => by
          rcases h with h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨Nat.succ_pos _, h⟩)
          · exact Or.inr (Or.inr h)⟩
  rcases hPumpHalf Ta p (2 * p) hTa_y .a (Or.inl ⟨rfl, rfl, rfl⟩) (fun A hA => by simpa using hTa_no3 A hA) with
    ⟨T1, hT1_y, hT1_iff⟩
  rcases hPumpHalf Tb (2 * p) p hTb_y .b (Or.inr ⟨rfl, rfl, rfl⟩) (fun A hA => by simpa using hTb_no4 A hA) with
    ⟨T2, hT2_y, hT2_iff⟩
  have heq : T1 = T2 := hunamb T1 T2 (hT1_y.trans hT2_y.symm)
  exact hTa_no3 A3 ((hT1_iff A3).mp (heq ▸ (hT2_iff A3).mpr hA3_Tb)) hA3_type3

/-- **`Theorem 4.5` (`uCFL` and `HD-CFL` are incomparable, GJLZ24):** `{a^n b^n} ∪ {a^n b^{2n}}` is
an unambiguous CFL outside `HD-CFL`, whereas `B = {a^i b^j c^k | i, j, k ≥ 1, k ≤ max(i, j)}` is
an inherently ambiguous language in `HD-CFL`. -/
theorem gjlz24_theorem_4_5 :
    (Ogden68.IsUnambiguousCFL langAnBnUnionAnB2n ∧ ¬ IsHDCFL langAnBnUnionAnB2n) ∧
    (IsHDCFL langB ∧ Ogden68.IsInherentlyAmbiguous langB) :=
  ⟨⟨langAnBnUnionAnB2n_isUnambiguousCFL, gjlz24_lemma_4_4⟩, ⟨langB_isHDCFL, gjlz24_lemma_4_7⟩⟩


/-! ## Section 2: `O(log n)` PDA Upper Bound (`Lemma 5.5`) and `Theorem 5.1` -/

/-- **`Lemma 5.5` (`O(log n)` PDA Upper Bound for `L_n`, GJLZ24):** For every `n ≥ 1`, `L_n` is
recognized by a PDA with at most `3 * Nat.log 2 n + 6` control states and `2` stack symbols
(`size = O(log n)`). -/
theorem gjlz24_lemma_5_5 {n : ℕ} (hn : 1 ≤ n) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q Bool Γ),
      (∀ w, P.Accepts w ↔ langLn n w) ∧
      Fintype.card Q ≤ 3 * Nat.log 2 n + 6 ∧ Fintype.card Γ = 2 := by
  by_cases hn1 : n = 1
  · subst hn1
    let P1 : PDA Bool Bool Bool :=
      { qI := false
        trans := fun τ => (∃ b : Bool, τ = ⟨false, none, some b, false, .keepBot⟩) ∨
          τ = ⟨false, none, some true, true, .keepBot⟩
        wf := fun _ hτ => by rcases hτ with ⟨_, rfl⟩ | rfl <;> exact trivial
        final := fun q => q = true }
    refine ⟨Bool, Bool, inferInstance, inferInstance, inferInstance, inferInstance, P1, ?_, by simp, by simp⟩
    intro w; rw [langLn_iff (le_refl 1)]; induction w with
    | nil =>
        constructor
        · rintro ⟨ρ, c, hr, hl, hf⟩; cases ρ with
          | nil => simp only [PDA.IsRun, PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact Bool.noConfusion hf
          | cons τ' _ => rcases hr with ⟨_, hst', _⟩; rcases hst'.1 with ⟨_, rfl⟩ | rfl <;> simp [runLabel] at hl
        · rintro ⟨u, _, h, _⟩; cases u <;> simp at h
    | cons a w' ih =>
        constructor
        · rintro ⟨ρ, c, hr, hl, hf⟩; cases ρ with
          | nil => simp only [PDA.IsRun, PDA.isRunFrom_nil] at hr; rw [← hr] at hf; exact Bool.noConfusion hf
          | cons τ' ρ' =>
              rcases hr with ⟨c₁, hst', htl⟩; rcases hst'.1 with ⟨b', rfl⟩ | rfl
              · have hc1 : c₁ = (false, []) := hst'.2.2.2; rw [runLabel_cons_some _ _ b' rfl] at hl
                rcases List.cons.inj hl with ⟨_, hl2⟩
                have hr' : P1.IsRun ρ' c := by change P1.IsRunFrom (false, []) ρ' c; rw [← hc1]; exact htl
                rcases ih.mp ⟨ρ', c, hr', hl2, hf⟩ with ⟨u, v, hw', hv⟩; exact ⟨a :: u, v, by simp [hw'], hv⟩
              · have hc1 : c₁ = (true, []) := hst'.2.2.2; rw [runLabel_cons_some _ _ true rfl] at hl
                rcases List.cons.inj hl with ⟨hl1, hl2⟩; cases ρ' with
                | nil => exact ⟨[], [], by simp [hl1, hl2.symm], rfl⟩
                | cons τ'' _ =>
                    rcases hc1 ▸ htl with ⟨_, hst'', _⟩
                    rcases hst''.1 with ⟨_, rfl⟩ | rfl <;> (have h := hst''.2.1; cases h)
        · rintro ⟨u, v, heq, hv⟩; have hv0 : v = [] := List.eq_nil_of_length_eq_zero hv; subst hv0; cases u with
          | nil =>
              simp only [List.nil_append, List.append_nil, List.cons.injEq] at heq
              rcases heq with ⟨ha, hw'⟩; subst ha; subst hw'
              exact ⟨[⟨false, none, some true, true, .keepBot⟩], (true, []),
                (PDA.isRunFrom_singleton _ _ _ _).mpr ⟨Or.inr rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
          | cons x u' =>
              simp only [List.cons_append, List.append_nil, List.cons.injEq] at heq
              rcases heq with ⟨ha, hw'⟩; subst ha; subst hw'
              rcases ih.mpr ⟨u', [], by simp, rfl⟩ with ⟨ρ, c, hr, hl, hf⟩
              exact ⟨⟨false, none, some a, false, .keepBot⟩ :: ρ, c,
                ⟨_, ⟨Or.inl ⟨a, rfl⟩, rfl, rfl, rfl⟩, hr⟩,
                by rw [runLabel_cons_some _ _ a rfl, hl], hf⟩
  · have hn2 : 2 ≤ n := by omega
    have hlog : Nat.log 2 (n - 2) ≤ Nat.log 2 n := Nat.log_mono_right (by omega)
    refine ⟨LnState (Nat.log 2 (n - 2) + 1), Bool, inferInstance, inferInstance,
      inferInstance, inferInstance, pdaLnGe2 n, pdaLnGe2_accepts hn2, ?_, by simp⟩
    rw [card_lnState]; omega


/-- **`Theorem 5.1` (Exponential HD-PDA vs DPDA and Double-Exponential PDA vs HD-PDA Succinctness,
GJLZ24):** Combines `Lemmas 5.2, 5.3, 5.5, 5.6` for every `n ≥ 1`. -/
theorem gjlz24_theorem_5_1 {n : ℕ} (hn : 1 ≤ n) :
    (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q CounterSym Γ),
      (∃ r : Resolver Q CounterSym Γ, IsResolver P r) ∧ (∀ w, P.Accepts w ↔ langCn n w) ∧
      Fintype.card Q = 9 * n + 12 ∧ Fintype.card Γ = 3) ∧
    (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] (D : PDA Q CounterSym Γ),
      D.IsDeterministic → (∀ w, D.Accepts w ↔ langCn n w) →
      2 ^ (n - 1) ≤ (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1)) ∧
    (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q Bool Γ),
      (∀ w, P.Accepts w ↔ langLn n w) ∧
      Fintype.card Q ≤ 3 * Nat.log 2 n + 6 ∧ Fintype.card Γ = 2) ∧
    (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] (P : PDA Q Bool Γ),
      (∃ r : Resolver Q Bool Γ, IsResolver P r) → (∀ w, P.Accepts w ↔ langLn n w) →
      2 ^ (n - 1) ≤ n * (Fintype.card Q * (Fintype.card Γ + 1))) :=
  ⟨gjlz24_lemma_5_2 hn,
   fun _ _ _ _ _ _ D hdet hL => (gjlz24_lemma_5_3 hn D hdet hL).1,
   gjlz24_lemma_5_5 hn,
   fun _ _ _ _ P hHD hL => gjlz24_lemma_5_6 hn P hHD hL⟩

/-! ## Section 3: Visibly Pushdown Succinctness (`Section 6.1`: `Theorem 6.1`, `Lemmas 6.2–6.5`, `Remark 6.4`) -/

/-- Visibly pushdown partition for `C'_n`: `0, 1, $` are calls and `#` is a return (Lemma 6.2). -/
def counterVPAPart : CounterSym → VPASymKind
  | .hash => .ret
  | _ => .call

/-- Bad-counter VPA language `C'_n = {w | w ≠ c_n #^{2^n(n+1)}}` (Lemma 6.2). -/
def langC'n (n : ℕ) (w : List CounterSym) : Prop :=
  w ≠ counterWord n ++ List.replicate (2 ^ n * (n + 1)) .hash

/-- Four-symbol stack alphabet `{s0, s1, sd, sd0}` for the `O(n)` HD-VPA recognizing `C'_n`
(`sd0` uniquely tags the bottom `$` pushed from `.initDol`). -/
inductive CounterStack4 where
  -- Bit `0` on stack.
  | s0 : CounterStack4
  -- Bit `1` on stack.
  | s1 : CounterStack4
  -- Non-initial delimiter `$` on stack.
  | sd : CounterStack4
  -- Initial delimiter `$` at stack bottom.
  | sd0 : CounterStack4
deriving DecidableEq, Repr

/-- Equivalence `CounterStack4 ≃ Fin 4`. -/
def CounterStack4.equivFin4 : CounterStack4 ≃ Fin 4 where
  toFun | .s0 => 0 | .s1 => 1 | .sd => 2 | .sd0 => 3
  invFun | ⟨0, _⟩ => .s0 | ⟨1, _⟩ => .s1 | ⟨2, _⟩ => .sd | ⟨3, _⟩ => .sd0
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl

/-- Finite-type instance for `CounterStack4`. -/
instance CounterStack4.instFintype : Fintype CounterStack4 :=
  Fintype.ofEquiv _ CounterStack4.equivFin4.symm

/-- Projection forgetting the initial-bottom tag (`sd0 ↦ sd`). -/
def CounterStack4.toStack3 : CounterStack4 → CounterStack
  | .s0 => .s0 | .s1 => .s1 | .sd => .sd | .sd0 => .sd

/-- Mapping input calls to non-bottom stack symbols. -/
def symToStack4 : CounterSym → CounterStack4
  | .b0 => .s0 | .b1 => .s1 | _ => .sd

/-- Control states of the `O(n)` HD-VPA `pdaC'n` recognizing `C'_n` (`9n + 11` states). -/
inductive C'nState (n : ℕ) where
  -- Deterministic push phase (final).
  | push (q : PushPhaseState n) : C'nState n
  -- Return-driven check loop while stack is non-empty (final).
  | checkLoop : C'nState n
  -- Return-driven 3-phase increment verifier (final while stack is non-empty).
  | verify (bit : Bool) (step : Fin (n + 1)) (phase : Fin 3) : C'nState n
  -- Unique non-final state entered upon popping the bottom marker `sd0` without error.
  | finalReject : C'nState n
  -- Final absorbing VPA sink state.
  | accSink : C'nState n
deriving DecidableEq, Repr

/-- Equivalence proving `Fintype.card (C'nState n) = 9 * n + 11`. -/
def C'nState.equiv (n : ℕ) :
    C'nState n ≃ PushPhaseState n ⊕ (Bool × Fin (n + 1) × Fin 3) ⊕ Fin 3 where
  toFun
    | .push q => .inl q
    | .verify b s p => .inr (.inl (b, s, p))
    | .checkLoop => .inr (.inr 0)
    | .finalReject => .inr (.inr 1)
    | .accSink => .inr (.inr 2)
  invFun
    | .inl q => .push q
    | .inr (.inl (b, s, p)) => .verify b s p
    | .inr (.inr ⟨0, _⟩) => .checkLoop
    | .inr (.inr ⟨1, _⟩) => .finalReject
    | .inr (.inr ⟨2, _⟩) => .accSink
  left_inv q := by cases q <;> rfl
  right_inv x := by
    rcases x with q | ⟨b, s, p⟩ | ⟨i, hi⟩
    · rfl
    · rfl
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> rfl

/-- Finite-type instance for `C'nState n`. -/
instance C'nState.instFintype (n : ℕ) : Fintype (C'nState n) :=
  Fintype.ofEquiv _ (C'nState.equiv n).symm

/-- Exact state count `Fintype.card (C'nState n) = 9 * n + 11`. -/
theorem card_c'nState (n : ℕ) : Fintype.card (C'nState n) = 9 * n + 11 := by
  rw [Fintype.card_congr (C'nState.equiv n)]; simp [card_pushPhaseState]; omega

/-- VPA stack operation for a return symbol `#`: pop on `some _`, keep `⊥` on `none`. -/
def vpaRetOp {Γ : Type} : Option Γ → StackOp Γ
  | none => .keepBot
  | some _ => .pop

/-- `vpaRetOp top` is always compatible with `top`. -/
theorem vpaRetOp_compat {Γ : Type} (top : Option Γ) : StackOp.compat top (vpaRetOp top) := by
  cases top <;> exact trivial

/-- Explicit `O(n)` HD-VPA (`0` `ε`-transitions) recognizing `C'_n` (`Lemma 6.2`). -/
def pdaC'n (n : ℕ) (hn : 1 ≤ n) : PDA (C'nState n) CounterSym CounterStack4 where
  qI := .push .initDol
  trans τ :=
    (∃ (q : PushPhaseState n) (top : Option CounterStack4) (a : CounterSym) (q' : PushPhaseState n),
      pushStep hn q a = .cont q' ∧
      τ = ⟨.push q, top, some a, .push q',
        StackOp.pushOn top (if q = .initDol then .sd0 else symToStack4 a)⟩) ∨
    (∃ (q : PushPhaseState n) (top : Option CounterStack4) (a : CounterSym),
      pushStep hn q a = .enterCheck ∧
      τ = ⟨.push q, top, some a, .checkLoop, StackOp.pushOn top (symToStack4 a)⟩) ∨
    (∃ (q : PushPhaseState n) (top : Option CounterStack4) (a : CounterSym),
      pushStep hn q a = .toAcc ∧
      τ = ⟨.push q, top, some a, .accSink,
        if a = .hash then vpaRetOp top else StackOp.pushOn top .sd⟩) ∨
    (∃ (x : CounterStack4), x ≠ .sd0 ∧ τ = ⟨.checkLoop, some x, some .hash, .checkLoop, .pop⟩) ∨
    (τ = ⟨.checkLoop, some .s0, some .hash, .verify false ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩) ∨
    (τ = ⟨.checkLoop, some .s1, some .hash, .verify true ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩) ∨
    (τ = ⟨.checkLoop, some .sd0, some .hash, .finalReject, .pop⟩) ∨
    (τ = ⟨.checkLoop, none, some .hash, .accSink, .keepBot⟩) ∨
    (∃ (top : Option CounterStack4) (a : CounterSym), a ≠ .hash ∧
      τ = ⟨.checkLoop, top, some a, .accSink, StackOp.pushOn top .sd⟩) ∨
    (∃ (b : Bool) (step : Fin (n + 1)) (hlt : step.1 < n) (ph : Fin 3) (x : CounterStack4),
      x ≠ .sd0 ∧
      τ = ⟨.verify b step ph, some x, some .hash,
        .verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x.toStack3 ph), .pop⟩) ∨
    (∃ (b : Bool) (step : Fin (n + 1)) (ph : Fin 3),
      τ = ⟨.verify b step ph, some .sd0, some .hash, .finalReject, .pop⟩) ∨
    (∃ (b : Bool) (step : Fin (n + 1)) (ph : Fin 3),
      τ = ⟨.verify b step ph, none, some .hash, .accSink, .keepBot⟩) ∨
    (∃ (b : Bool) (ph : Fin 3) (x : CounterStack4),
      isIncMismatch b ph x.toStack3 ∧
      τ = ⟨.verify b ⟨n, Nat.lt_succ_self n⟩ ph, some x, some .hash, .accSink, .pop⟩) ∨
    (∃ (b : Bool) (step : Fin (n + 1)) (ph : Fin 3) (top : Option CounterStack4) (a : CounterSym),
      a ≠ .hash ∧ τ = ⟨.verify b step ph, top, some a, .accSink, StackOp.pushOn top .sd⟩) ∨
    (∃ (top : Option CounterStack4) (a : CounterSym),
      τ = ⟨.finalReject, top, some a, .accSink,
        if a = .hash then vpaRetOp top else StackOp.pushOn top .sd⟩) ∨
    (∃ (top : Option CounterStack4) (a : CounterSym),
      τ = ⟨.accSink, top, some a, .accSink,
        if a = .hash then vpaRetOp top else StackOp.pushOn top .sd⟩)
  wf := by
    intro τ hτ
    rcases hτ with ⟨_, top, _, _, _, rfl⟩ | ⟨_, top, _, _, rfl⟩ | ⟨_, top, a, _, rfl⟩ |
      ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | ⟨top, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
      ⟨_, _, _, top, _, _, rfl⟩ | ⟨top, a, rfl⟩ | ⟨top, a, rfl⟩
    all_goals first | exact trivial | exact StackOp.compat_pushOn top _ |
      (split_ifs; exact vpaRetOp_compat top; exact StackOp.compat_pushOn top _)
  final
    | .finalReject => False
    | _ => True

/-- `pdaC'n n hn` is a valid VPA with respect to `counterVPAPart` (`0` `ε`-transitions). -/
theorem pdaC'n_isVPA {n : ℕ} (hn : 1 ≤ n) : (pdaC'n n hn).IsVPA counterVPAPart := by
  have hpush_ne_hash : ∀ q a q', pushStep hn q a = .cont q' → a ≠ .hash := by
    intro q a q' h; cases q <;> cases a <;> simp [pushStep] at h <;> decide
  have henter_ne_hash : ∀ q a, pushStep hn q a = .enterCheck → a ≠ .hash := by
    intro q a h; cases q <;> cases a <;> simp [pushStep] at h <;> decide
  have hcall_push : ∀ (top : Option CounterStack4) (Z : CounterStack4),
      (∃ Z', top = none ∧ StackOp.pushOn top Z = .pushBot Z') ∨
      (∃ X Z', top = some X ∧ StackOp.pushOn top Z = .push Z' X) := fun top Z => by
    cases top with | none => exact Or.inl ⟨Z, rfl, rfl⟩ | some X => exact Or.inr ⟨X, Z, rfl, rfl⟩
  have hret_op : ∀ top : Option CounterStack4,
      (top = none ∧ vpaRetOp top = .keepBot) ∨ (∃ X, top = some X ∧ vpaRetOp top = .pop) := fun top => by
    cases top with | none => exact Or.inl ⟨rfl, rfl⟩ | some X => exact Or.inr ⟨X, rfl, rfl⟩
  have hany_op : ∀ (top : Option CounterStack4) (a : CounterSym),
      match counterVPAPart a with
      | .call => (∃ Z, top = none ∧ (if a = .hash then vpaRetOp top else StackOp.pushOn top .sd) = .pushBot Z) ∨
          (∃ X Z, top = some X ∧ (if a = .hash then vpaRetOp top else StackOp.pushOn top .sd) = .push Z X)
      | .ret => (top = none ∧ (if a = .hash then vpaRetOp top else StackOp.pushOn top .sd) = .keepBot) ∨
          (∃ X, top = some X ∧ (if a = .hash then vpaRetOp top else StackOp.pushOn top .sd) = .pop)
      | .internal => (top = none ∧ (if a = .hash then vpaRetOp top else StackOp.pushOn top .sd) = .keepBot) ∨
          (∃ X, top = some X ∧ (if a = .hash then vpaRetOp top else StackOp.pushOn top .sd) = .rep X) := fun top a => by
    cases a <;> simp only [counterVPAPart, reduceCtorEq, ↓reduceIte]
    · exact hcall_push top _
    · exact hcall_push top _
    · exact hcall_push top _
    · exact hret_op top
  intro τ hτ
  rcases hτ with ⟨q, top, a, q', hst, rfl⟩ | ⟨q, top, a, hst, rfl⟩ | ⟨_, top, a, _, rfl⟩ |
    ⟨x, _, rfl⟩ | rfl | rfl | rfl | rfl | ⟨top, a, ha, rfl⟩ |
    ⟨_, _, _, _, x, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, x, _, rfl⟩ |
    ⟨_, _, _, top, a, ha, rfl⟩ | ⟨top, a, rfl⟩ | ⟨top, a, rfl⟩
  · refine ⟨a, rfl, ?_⟩; have ha := hpush_ne_hash q a q' hst
    cases a <;> first | exact absurd rfl ha | exact hcall_push top _
  · refine ⟨a, rfl, ?_⟩; have ha := henter_ne_hash q a hst
    cases a <;> first | exact absurd rfl ha | exact hcall_push top _
  · exact ⟨a, rfl, hany_op top a⟩
  · exact ⟨.hash, rfl, Or.inr ⟨x, rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inr ⟨.s0, rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inr ⟨.s1, rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inr ⟨.sd0, rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨a, rfl, ?_⟩; cases a <;> first | exact absurd rfl ha | exact hcall_push top _
  · exact ⟨.hash, rfl, Or.inr ⟨x, rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inr ⟨.sd0, rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨.hash, rfl, Or.inr ⟨x, rfl, rfl⟩⟩
  · refine ⟨a, rfl, ?_⟩; cases a <;> first | exact absurd rfl ha | exact hcall_push top _
  · exact ⟨a, rfl, hany_op top a⟩
  · exact ⟨a, rfl, hany_op top a⟩

/-- Stack-positional resolver for `pdaC'n n hn`. -/
noncomputable def pdaC'nResolver (n : ℕ) (hn : 1 ≤ n) :
    Resolver (C'nState n) CounterSym CounterStack4 := fun ρ next => by
  classical
  let c := evalRunConfig (pdaC'n n hn).initConfig ρ; exact match c.1 with
  | .push q =>
      match pushStep hn q next with
      | .cont q' => ⟨.push q, c.2.head?, some next, .push q',
          StackOp.pushOn c.2.head? (if q = .initDol then .sd0 else symToStack4 next)⟩
      | .enterCheck => ⟨.push q, c.2.head?, some next, .checkLoop,
          StackOp.pushOn c.2.head? (symToStack4 next)⟩
      | .toAcc => ⟨.push q, c.2.head?, some next, .accSink,
          if next = .hash then vpaRetOp c.2.head? else StackOp.pushOn c.2.head? .sd⟩
  | .checkLoop =>
      if next ≠ .hash then ⟨.checkLoop, c.2.head?, some next, .accSink, StackOp.pushOn c.2.head? .sd⟩
      else if StackBadAt n (c.2.map CounterStack4.toStack3) then
        match c.2.head? with
        | some .s0 => ⟨.checkLoop, some .s0, some .hash, .verify false ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩
        | some .s1 => ⟨.checkLoop, some .s1, some .hash, .verify true ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩
        | _ => ⟨.checkLoop, none, some .hash, .accSink, .keepBot⟩
      else
        match c.2.head? with
        | some .sd0 => ⟨.checkLoop, some .sd0, some .hash, .finalReject, .pop⟩
        | some x => ⟨.checkLoop, some x, some .hash, .checkLoop, .pop⟩
        | none => ⟨.checkLoop, none, some .hash, .accSink, .keepBot⟩
  | .verify b step ph =>
      if next ≠ .hash then ⟨.verify b step ph, c.2.head?, some next, .accSink, StackOp.pushOn c.2.head? .sd⟩
      else if h : step.1 < n then
        match c.2.head? with
        | some .sd0 => ⟨.verify b step ph, some .sd0, some .hash, .finalReject, .pop⟩
        | some x => ⟨.verify b step ph, some x, some .hash,
            .verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x.toStack3 ph), .pop⟩
        | none => ⟨.verify b step ph, none, some .hash, .accSink, .keepBot⟩
      else
        match c.2.head? with
        | some .sd0 => ⟨.verify b step ph, some .sd0, some .hash, .finalReject, .pop⟩
        | some x => ⟨.verify b ⟨n, Nat.lt_succ_self n⟩ ph, some x, some .hash, .accSink, .pop⟩
        | none => ⟨.verify b step ph, none, some .hash, .accSink, .keepBot⟩
  | .finalReject => ⟨.finalReject, c.2.head?, some next, .accSink,
      if next = .hash then vpaRetOp c.2.head? else StackOp.pushOn c.2.head? .sd⟩
  | .accSink => ⟨.accSink, c.2.head?, some next, .accSink,
      if next = .hash then vpaRetOp c.2.head? else StackOp.pushOn c.2.head? .sd⟩

/-- Exact specification of `pdaC'n n hn`: resolver validity and language equality `langC'n n`. -/
theorem pdaC'n_spec {n : ℕ} (hn : 1 ≤ n) :
    IsResolver (pdaC'n n hn) (pdaC'nResolver n hn) ∧
    ∀ w, (pdaC'n n hn).Accepts w ↔ langC'n n w := by
  classical
  let P := pdaC'n n hn; let r := pdaC'nResolver n hn
  have hpush_ne_init : ∀ q a q', pushStep hn q a = .cont q' → q' ≠ .initDol := by
    intro q a q' h; cases q <;> cases a <;> simp [pushStep] at h; all_goals try (split_ifs at h)
    all_goals (try cases h; try (intro h0; cases h0))
  -- Soundness on `c_n ++ replicate |c_n| .hash`!
  have hpush_sound : ∀ (ρ : List (PDATransition (C'nState n) CounterSym CounterStack4))
      (q : PushPhaseState n) (s : List CounterStack4) (c_end : Config (C'nState n) CounterStack4)
      (u v : List CounterSym),
      P.IsRunFrom (.push q, s) ρ c_end → splitLc hn q (runLabel ρ) = some (u, v) →
      (q = .initDol → s = []) → (q ≠ .initDol → ∃ s₀, s = s₀ ++ [.sd0] ∧ CounterStack4.sd0 ∉ s₀) →
      ∃ ρ_v s_u, P.IsRunFrom (.checkLoop, s_u) ρ_v c_end ∧ runLabel ρ_v = v ∧
        s_u.map CounterStack4.toStack3 = u.reverse.map symToStack ++ s.map CounterStack4.toStack3 ∧
        ∃ s₀, s_u = s₀ ++ [.sd0] ∧ CounterStack4.sd0 ∉ s₀ := by
    intro ρ; induction ρ with
    | nil => intro _ _ _ _ _ _ hsp _ _; simp [splitLc] at hsp
    | cons τ ρ ih =>
        intro q s c_end u v ⟨c₁, hst, htl⟩ hsp hinit hne
        rcases hst.1 with ⟨q0, top, a, q', hstep, rfl⟩ | ⟨q0, top, a, hstep, rfl⟩ |
          ⟨q0, top, a, hstep, rfl⟩ | ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        all_goals try (have h := hst.2.1; cases h)
        · have hsrc := hst.2.1; cases hsrc; have htop : top = s.head? := hst.2.2.1
          have hq'_ne : q' ≠ .initDol := hpush_ne_init q a q' hstep
          have hsym_ne : symToStack4 a ≠ .sd0 := by cases a <;> decide
          have hc1 : c₁ = (.push q', (if q = .initDol then .sd0 else symToStack4 a) :: s) := by
            simpa [htop] using hst.2.2.2
          rw [runLabel_cons_some _ _ a rfl] at hsp; simp only [splitLc, hstep, Option.map_eq_some_iff] at hsp
          rcases hsp with ⟨⟨u₁, v₁⟩, hsp1, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hinv' : ∃ s₀, (if q = .initDol then .sd0 else symToStack4 a) :: s = s₀ ++ [.sd0] ∧
              CounterStack4.sd0 ∉ s₀ := by
            by_cases hq0 : q = .initDol
            · exact ⟨[], by simp [hq0, hinit hq0], by simp⟩
            · rcases hne hq0 with ⟨s₀, hs, hns⟩
              exact ⟨symToStack4 a :: s₀, by simp [hq0, hs], by simp [hsym_ne.symm, hns]⟩
          rcases ih q' _ c_end u₁ v₁ (hc1 ▸ htl) hsp1 (fun h => absurd h hq'_ne) (fun _ => hinv') with
            ⟨ρ_v, s_u, hrv, hlv, hmap, hs0⟩
          have htop_map : (if q = .initDol then CounterStack4.sd0 else symToStack4 a).toStack3 = symToStack a := by
            by_cases hq0 : q = .initDol
            · subst hq0; cases a <;> simp [pushStep] at hstep; rfl
            · simp only [hq0, ↓reduceIte]; cases a <;> rfl
          refine ⟨ρ_v, s_u, hrv, hlv, ?_, hs0⟩
          simpa [htop_map, List.append_assoc] using hmap
        · have hsrc := hst.2.1; cases hsrc; have htop : top = s.head? := hst.2.2.1
          have hq_ne : q ≠ .initDol := by intro h; subst h; cases a <;> simp [pushStep] at hstep
          have hsym_ne : symToStack4 a ≠ .sd0 := by cases a <;> decide
          have hc1 : c₁ = (.checkLoop, symToStack4 a :: s) := by simpa [htop] using hst.2.2.2
          rw [runLabel_cons_some _ _ a rfl] at hsp; simp only [splitLc, hstep, Option.some.injEq, Prod.mk.injEq] at hsp
          rcases hsp with ⟨rfl, rfl⟩; rcases hne hq_ne with ⟨s₀, hs, hns⟩
          refine ⟨ρ, symToStack4 a :: s, hc1 ▸ htl, rfl, ?_, symToStack4 a :: s₀,
            by simp [hs], by simp [hsym_ne.symm, hns]⟩
          have hm : (symToStack4 a).toStack3 = symToStack a := by cases a <;> rfl
          simp [hm]
        · have hsrc := hst.2.1; cases hsrc
          rw [runLabel_cons_some _ _ a rfl] at hsp; simp only [splitLc, hstep] at hsp; cases hsp
  have hver_hash : ∀ (ρ : List (PDATransition (C'nState n) CounterSym CounterStack4))
      (b : Bool) (step : Fin (n + 1)) (ph : Fin 3) (s₀ : List CounterStack4)
      (c_end : Config (C'nState n) CounterStack4),
      P.IsRunFrom (.verify b step ph, s₀ ++ [CounterStack4.sd0]) ρ c_end →
      CounterStack4.sd0 ∉ s₀ → runLabel ρ = List.replicate (s₀.length + 1) .hash → P.final c_end.1 →
      ∃ mid x rest, (s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = mid ++ x :: rest ∧
        mid.length = n - step.1 ∧ isIncMismatch b (verifyRunPhase mid ph) x := by
    intro ρ; induction ρ with
    | nil => intro _ _ _ s₀ _ _ _ hl _; simp at hl
    | cons τ ρ ih =>
        intro b step ph s₀ c_end ⟨c₁, hst, htl⟩ hns hl hf
        rcases hst.1 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ |
          ⟨b', st', hlt', ph', x, hne, rfl⟩ | ⟨b', st', ph', rfl⟩ | ⟨b', st', ph', rfl⟩ |
          ⟨b', ph', x, hmis, rfl⟩ | ⟨_, _, _, _, a, ha, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        all_goals try (have h0 := hst.2.1; cases h0)
        · have h0 := hst.2.1; cases h0; cases s₀ with
          | nil => have h := hst.2.2.1; simp at h; exact absurd h hne
          | cons y ys =>
              have hxy : x = y := Option.some.inj hst.2.2.1; subst hxy
              have hc1 : c₁ = (.verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x.toStack3 ph),
                  ys ++ [CounterStack4.sd0]) := by
                simpa [StackOp.toPush] using hst.2.2.2
              rw [runLabel_cons_some _ _ .hash rfl] at hl
              have hl' : runLabel ρ = List.replicate (ys.length + 1) .hash := by
                simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at hl; exact hl
              rcases ih b ⟨step.1 + 1, by omega⟩ (verifyStepPhase x.toStack3 ph) ys c_end
                (hc1 ▸ htl) (fun hm => hns (List.mem_cons_of_mem _ hm)) hl' hf with ⟨mid, xm, rest, heq, hml, hm⟩
              exact ⟨x.toStack3 :: mid, xm, rest, by simpa using congrArg (x.toStack3 :: ·) heq,
                by simp [hml]; omega, hm⟩
        · have h0 := hst.2.1; cases h0; cases s₀ with
          | nil =>
              have hc1 : c₁ = (.finalReject, []) := by simpa [StackOp.toPush] using hst.2.2.2
              rw [runLabel_cons_some _ _ .hash rfl] at hl
              have hl' : runLabel ρ = [] := by
                simp only [List.length_nil, List.replicate_succ, List.replicate_zero,
                  List.cons.injEq, true_and] at hl; exact hl
              cases ρ with
              | nil => simp only [PDA.isRunFrom_nil] at htl; rw [← htl, hc1] at hf; exact False.elim hf
              | cons τ'' _ =>
                  rcases hc1 ▸ htl with ⟨_, hst'', _⟩; rcases pdaC'n_isVPA hn τ'' hst''.1 with ⟨a'', ha'', _⟩
                  rw [runLabel_cons_some _ _ a'' ha''] at hl'; simp at hl'
          | cons _ _ => have h := hst.2.2.1; simp at h; exact absurd h (fun h1 => hns (h1 ▸ List.mem_cons_self))
        · have h := hst.2.2.1; cases s₀ <;> simp at h
        · have h0 := hst.2.1; cases h0; cases s₀ with
          | nil => have h := hst.2.2.1; simp at h; subst h; simp [CounterStack4.toStack3, isIncMismatch] at hmis
          | cons y ys =>
              have hxy : x = y := Option.some.inj hst.2.2.1; subst hxy
              exact ⟨[], x.toStack3, (ys ++ [CounterStack4.sd0]).map CounterStack4.toStack3, by simp, by simp, hmis⟩
        · rw [runLabel_cons_some _ _ a rfl] at hl
          simp only [List.replicate_succ, List.cons.injEq] at hl; exact absurd hl.1 ha
  have hchk_hash : ∀ (ρ : List (PDATransition (C'nState n) CounterSym CounterStack4))
      (s₀ : List CounterStack4) (c_end : Config (C'nState n) CounterStack4),
      P.IsRunFrom (.checkLoop, s₀ ++ [CounterStack4.sd0]) ρ c_end →
      CounterStack4.sd0 ∉ s₀ → runLabel ρ = List.replicate (s₀.length + 1) .hash → P.final c_end.1 →
      ∃ pref suf, (s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = pref ++ suf ∧ StackBadAt n suf := by
    intro ρ; induction ρ with
    | nil => intro s₀ _ _ _ hl _; simp at hl
    | cons τ ρ ih =>
        intro s₀ c_end ⟨c₁, hst, htl⟩ hns hl hf
        rcases hst.1 with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨x, hne, rfl⟩ | rfl | rfl | rfl | rfl | ⟨_, a, ha, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        all_goals try (have h0 := hst.2.1; cases h0)
        · cases s₀ with
          | nil => have h := hst.2.2.1; simp at h; exact absurd h hne
          | cons y ys =>
              have hxy : x = y := Option.some.inj hst.2.2.1; subst hxy
              have hc1 : c₁ = (.checkLoop, ys ++ [CounterStack4.sd0]) := by simpa [StackOp.toPush] using hst.2.2.2
              rw [runLabel_cons_some _ _ .hash rfl] at hl
              have hl' : runLabel ρ = List.replicate (ys.length + 1) .hash := by
                simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at hl; exact hl
              rcases ih ys c_end (hc1 ▸ htl) (fun hm => hns (List.mem_cons_of_mem _ hm)) hl' hf with
                ⟨pref, suf, heq, hbad⟩
              exact ⟨x.toStack3 :: pref, suf, by simpa using congrArg (x.toStack3 :: ·) heq, hbad⟩
        · cases s₀ with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys =>
              have hy : y = .s0 := (Option.some.inj hst.2.2.1).symm; subst hy
              have hc1 : c₁ = (.verify false ⟨0, Nat.zero_lt_succ n⟩ 0, ys ++ [CounterStack4.sd0]) := by
                simpa [StackOp.toPush] using hst.2.2.2
              rw [runLabel_cons_some _ _ .hash rfl] at hl
              have hl' : runLabel ρ = List.replicate (ys.length + 1) .hash := by
                simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at hl; exact hl
              rcases hver_hash ρ false ⟨0, Nat.zero_lt_succ n⟩ 0 ys c_end (hc1 ▸ htl)
                (fun hm => hns (List.mem_cons_of_mem _ hm)) hl' hf with ⟨mid, xm, rest, heq, hml, hm⟩
              exact ⟨[], (CounterStack4.s0 :: ys ++ [CounterStack4.sd0]).map CounterStack4.toStack3, rfl,
                ⟨false, mid, xm, rest, by rw [List.cons_append, List.map_cons, heq]; rfl, by simpa using hml, hm⟩⟩
        · cases s₀ with
          | nil => have h := hst.2.2.1; simp at h
          | cons y ys =>
              have hy : y = .s1 := (Option.some.inj hst.2.2.1).symm; subst hy
              have hc1 : c₁ = (.verify true ⟨0, Nat.zero_lt_succ n⟩ 0, ys ++ [CounterStack4.sd0]) := by
                simpa [StackOp.toPush] using hst.2.2.2
              rw [runLabel_cons_some _ _ .hash rfl] at hl
              have hl' : runLabel ρ = List.replicate (ys.length + 1) .hash := by
                simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] at hl; exact hl
              rcases hver_hash ρ true ⟨0, Nat.zero_lt_succ n⟩ 0 ys c_end (hc1 ▸ htl)
                (fun hm => hns (List.mem_cons_of_mem _ hm)) hl' hf with ⟨mid, xm, rest, heq, hml, hm⟩
              exact ⟨[], (CounterStack4.s1 :: ys ++ [CounterStack4.sd0]).map CounterStack4.toStack3, rfl,
                ⟨true, mid, xm, rest, by rw [List.cons_append, List.map_cons, heq]; rfl, by simpa using hml, hm⟩⟩
        · cases s₀ with
          | nil =>
              have hc1 : c₁ = (.finalReject, []) := by simpa [StackOp.toPush] using hst.2.2.2
              rw [runLabel_cons_some _ _ .hash rfl] at hl
              have hl' : runLabel ρ = [] := by
                simp only [List.length_nil, List.replicate_succ, List.replicate_zero,
                  List.cons.injEq, true_and] at hl; exact hl
              cases ρ with
              | nil => simp only [PDA.isRunFrom_nil] at htl; rw [← htl, hc1] at hf; exact False.elim hf
              | cons τ'' _ =>
                  rcases hc1 ▸ htl with ⟨_, hst'', _⟩; rcases pdaC'n_isVPA hn τ'' hst''.1 with ⟨a'', ha'', _⟩
                  rw [runLabel_cons_some _ _ a'' ha''] at hl'; simp at hl'
          | cons _ _ => have h := hst.2.2.1; simp at h; exact absurd h (fun h1 => hns (h1 ▸ List.mem_cons_self))
        · have h := hst.2.2.1; cases s₀ <;> simp at h
        · rw [runLabel_cons_some _ _ a rfl] at hl
          simp only [List.replicate_succ, List.cons.injEq] at hl; exact absurd hl.1 ha
  -- Completeness via resolver `r`: compact `hcons_step` builder eliminates `NoTrailingEps`/index boilerplate!
  let ResRun (c : Config (C'nState n) CounterStack4)
      (ρ_pre : List (PDATransition (C'nState n) CounterSym CounterStack4))
      (w : List CounterSym) (c_end : Config (C'nState n) CounterStack4) : Prop :=
    ∃ ρ, P.IsRunFrom c ρ c_end ∧ NoTrailingEps ρ ∧ runLabel ρ = w ∧
      ∀ (k : ℕ) (hk : k < ρ.length) (ch : CounterSym),
        w[(runLabel (ρ.take k)).length]? = some ch → ρ[k]'hk = r (ρ_pre ++ ρ.take k) ch
  have hnil_run : ∀ c ρ_pre, ResRun c ρ_pre [] c := fun c _ =>
    ⟨[], rfl, noTrailingEps_nil, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hcons_run : ∀ {c c₁ c_end : Config (C'nState n) CounterStack4}
      {τ : PDATransition (C'nState n) CounterSym CounterStack4} {ρ_pre} {a w},
      P.step c τ c₁ → τ.lbl = some a → τ = r ρ_pre a → ResRun c₁ (ρ_pre ++ [τ]) w c_end →
      ResRun c ρ_pre (a :: w) c_end := by
    rintro c c₁ c_end τ ρ_pre a w hst hlbl hreq ⟨ρ, hr, hnte, hl, hres⟩
    refine ⟨τ :: ρ, ⟨_, hst, hr⟩, ?_, by rw [runLabel_cons_some _ _ a hlbl, hl], ?_⟩
    · cases h : ρ with
      | nil => exact noTrailingEps_singleton_some hlbl
      | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) (by simp) (h ▸ hnte)
    · intro k hk ch hch; cases k with
      | zero => simp at hch; subst hch; simpa using hreq
      | succ k' =>
          have hch' : w[(runLabel (ρ.take k')).length]? = some ch := by
            simpa [List.take_succ_cons, runLabel_cons_some _ _ a hlbl] using hch
          simpa [List.append_assoc] using hres k' (Nat.lt_of_succ_lt_succ hk) ch hch'
  have hacc_run : ∀ w s ρ_pre, evalRunConfig P.initConfig ρ_pre = (.accSink, s) →
      ∃ c_end, P.final c_end.1 ∧ ResRun (.accSink, s) ρ_pre w c_end := by
    intro w; induction w with
    | nil => intro s ρ_pre _; exact ⟨(.accSink, s), trivial, hnil_run _ _⟩
    | cons a w ih =>
        intro s ρ_pre hpre; let op := if a = .hash then vpaRetOp s.head? else StackOp.pushOn s.head? .sd
        let τ : PDATransition (C'nState n) CounterSym CounterStack4 := ⟨.accSink, s.head?, some a, .accSink, op⟩
        have hst : P.step (.accSink, s) τ (.accSink, op.toPush ++ s.tail) :=
          ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s.head?, a, rfl⟩)))))))))))))), rfl, rfl, rfl⟩
        have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, op.toPush ++ s.tail) := by
          rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
        rcases ih _ (ρ_pre ++ [τ]) hpre' with ⟨c_end, hf, hrun⟩
        exact ⟨c_end, hf, hcons_run hst rfl (by unfold r pdaC'nResolver; dsimp only; rw [hpre]) hrun⟩
  have hpush_run : ∀ w q s ρ_pre, evalRunConfig P.initConfig ρ_pre = (.push q, s) →
      (q = .initDol → s = []) → (q ≠ .initDol → ∃ s₀, s = s₀ ++ [.sd0] ∧ .sd0 ∉ s₀) →
      (splitLc hn q w = none → ∃ c_end, P.final c_end.1 ∧ ResRun (.push q, s) ρ_pre w c_end) ∧
      (∀ u v, splitLc hn q w = some (u, v) →
        ∃ s_u, s_u.map CounterStack4.toStack3 = u.reverse.map symToStack ++ s.map CounterStack4.toStack3 ∧
          (∃ s₀, s_u = s₀ ++ [.sd0] ∧ .sd0 ∉ s₀) ∧ ResRun (.push q, s) ρ_pre u (.checkLoop, s_u)) := by
    intro w; induction w with
    | nil =>
        intro q s ρ_pre _ _ _
        exact ⟨fun _ => ⟨(.push q, s), trivial, hnil_run _ _⟩, fun _ _ h => by simp [splitLc] at h⟩
    | cons a w ih =>
        intro q s ρ_pre hpre hinit hne; cases hstep : pushStep hn q a with
        | cont q' =>
            let sym := if q = .initDol then CounterStack4.sd0 else symToStack4 a
            let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
              ⟨.push q, s.head?, some a, .push q', StackOp.pushOn s.head? sym⟩
            have hst : P.step (.push q, s) τ (.push q', sym :: s) :=
              ⟨Or.inl ⟨q, s.head?, a, q', hstep, rfl⟩, rfl, rfl, by simp only [τ, StackOp.toPush_pushOn_append_tail]⟩
            have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.push q', sym :: s) := by
              rw [evalRunConfig_append, hpre]; simp only [evalRunConfig, τ, StackOp.toPush_pushOn_append_tail]
            have hreq : τ = r ρ_pre a := by unfold r pdaC'nResolver; dsimp only; rw [hpre]; simp [hstep, τ, sym]
            have hinv' : ∃ s₀, sym :: s = s₀ ++ [.sd0] ∧ .sd0 ∉ s₀ := by
              by_cases hq0 : q = .initDol
              · exact ⟨[], by simp [sym, hq0, hinit hq0], by simp⟩
              · rcases hne hq0 with ⟨s₀, hs, hns⟩; have hsne : symToStack4 a ≠ .sd0 := by cases a <;> decide
                exact ⟨symToStack4 a :: s₀, by simp [sym, hq0, hs], by simp [hsne.symm, hns]⟩
            have hsym_map : sym.toStack3 = symToStack a := by
              by_cases hq0 : q = .initDol
              · subst hq0; cases a <;> simp [pushStep] at hstep; rfl
              · simp only [sym, hq0, ↓reduceIte]; cases a <;> rfl
            have hih := ih q' (sym :: s) (ρ_pre ++ [τ]) hpre'
              (fun h => absurd h (hpush_ne_init q a q' hstep)) (fun _ => hinv')
            constructor
            · intro hnone; rcases hih.1 (by simpa [splitLc, hstep] using hnone) with ⟨c_end, hf, hrun⟩
              exact ⟨c_end, hf, hcons_run hst rfl hreq hrun⟩
            · intro u v hsome; simp only [splitLc, hstep, Option.map_eq_some_iff] at hsome
              rcases hsome with ⟨⟨u₁, v₁⟩, hsp1, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              rcases hih.2 u₁ v₁ hsp1 with ⟨s_u, hmap, hs0, hrun⟩
              exact ⟨s_u, by simpa [hsym_map, List.append_assoc] using hmap, hs0, hcons_run hst rfl hreq hrun⟩
        | enterCheck =>
            let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
              ⟨.push q, s.head?, some a, .checkLoop, StackOp.pushOn s.head? (symToStack4 a)⟩
            have hst : P.step (.push q, s) τ (.checkLoop, symToStack4 a :: s) :=
              ⟨Or.inr (Or.inl ⟨q, s.head?, a, hstep, rfl⟩), rfl, rfl,
                by simp only [τ, StackOp.toPush_pushOn_append_tail]⟩
            have hreq : τ = r ρ_pre a := by unfold r pdaC'nResolver; dsimp only; rw [hpre]; simp [hstep, τ]
            have hq_ne : q ≠ .initDol := by intro h; subst h; cases a <;> simp [pushStep] at hstep
            have hsne : symToStack4 a ≠ .sd0 := by cases a <;> decide
            have hsym_map : (symToStack4 a).toStack3 = symToStack a := by cases a <;> rfl
            constructor
            · intro hnone; simp [splitLc, hstep] at hnone
            · intro u v hsome
              simp only [splitLc, hstep, Option.some.injEq, Prod.mk.injEq] at hsome; rcases hsome with ⟨rfl, rfl⟩
              rcases hne hq_ne with ⟨s₀, hs, hns⟩
              exact ⟨symToStack4 a :: s, by simp [hsym_map],
                ⟨symToStack4 a :: s₀, by simp [hs], by simp [hsne.symm, hns]⟩,
                hcons_run hst rfl hreq (hnil_run _ _)⟩
        | toAcc =>
            let op := if a = .hash then vpaRetOp s.head? else StackOp.pushOn s.head? .sd
            let τ : PDATransition (C'nState n) CounterSym CounterStack4 := ⟨.push q, s.head?, some a, .accSink, op⟩
            have hst : P.step (.push q, s) τ (.accSink, op.toPush ++ s.tail) :=
              ⟨Or.inr (Or.inr (Or.inl ⟨q, s.head?, a, hstep, rfl⟩)), rfl, rfl, rfl⟩
            have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, op.toPush ++ s.tail) := by
              rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
            have hreq : τ = r ρ_pre a := by unfold r pdaC'nResolver; dsimp only; rw [hpre]; simp [hstep, τ, op]
            constructor
            · intro _; rcases hacc_run w _ (ρ_pre ++ [τ]) hpre' with ⟨c_end, hf, hrun⟩
              exact ⟨c_end, hf, hcons_run hst rfl hreq hrun⟩
            · intro _ _ hsome; simp [splitLc, hstep] at hsome
  have hver_run : ∀ v b (step : Fin (n + 1)) ph mid x rest ρ_pre,
      mid.length = n - step.1 → .sd0 ∉ mid → x ≠ .sd0 →
      isIncMismatch b (verifyRunPhase (mid.map CounterStack4.toStack3) ph) x.toStack3 →
      evalRunConfig P.initConfig ρ_pre = (.verify b step ph, mid ++ x :: rest) →
      ∃ c_end, P.final c_end.1 ∧ ResRun (.verify b step ph, mid ++ x :: rest) ρ_pre v c_end := by
    intro v; induction v with
    | nil =>
        intro b step ph mid x rest ρ_pre _ _ _ _ _
        exact ⟨(.verify b step ph, mid ++ x :: rest), trivial, hnil_run _ _⟩
    | cons a v ih =>
        intro b step ph mid x rest ρ_pre hml hnm hxne hmis hpre; by_cases ha : a ≠ .hash
        · let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
            ⟨.verify b step ph, (mid ++ x :: rest).head?, some a, .accSink, StackOp.pushOn (mid ++ x :: rest).head? .sd⟩
          have hst : P.step (.verify b step ph, mid ++ x :: rest) τ (.accSink, .sd :: (mid ++ x :: rest)) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr (Or.inr (Or.inl ⟨b, step, ph, _, a, ha, rfl⟩))))))))))))),
              rfl, rfl, by simp only [τ, StackOp.toPush_pushOn_append_tail]⟩
          have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, .sd :: (mid ++ x :: rest)) := by
            rw [evalRunConfig_append, hpre]; simp only [evalRunConfig, τ, StackOp.toPush_pushOn_append_tail]
          rcases hacc_run v _ (ρ_pre ++ [τ]) hpre' with ⟨c_end, hf, hrun⟩
          exact ⟨c_end, hf, hcons_run hst rfl (by unfold r pdaC'nResolver; dsimp only; rw [hpre]; simp [ha, τ]) hrun⟩
        · push Not at ha; subst ha
          cases mid with
          | nil =>
              have hst_fin : step = ⟨n, Nat.lt_succ_self n⟩ :=
                Fin.ext (by have hlt := step.isLt; dsimp only; simp at hml; omega); subst hst_fin
              let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
                ⟨.verify b ⟨n, Nat.lt_succ_self n⟩ ph, some x, some .hash, .accSink, .pop⟩
              have hst : P.step (.verify b ⟨n, Nat.lt_succ_self n⟩ ph, x :: rest) τ (.accSink, rest) :=
                ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inl ⟨b, ph, x, hmis, rfl⟩)))))))))))), rfl, rfl, rfl⟩
              have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, rest) := by
                rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; rfl
              rcases hacc_run v rest (ρ_pre ++ [τ]) hpre' with ⟨c_end, hf, hrun⟩
              exact ⟨c_end, hf, hcons_run hst rfl
                (by unfold r pdaC'nResolver; dsimp only; rw [hpre]; cases x <;> simp [τ] at hxne ⊢) hrun⟩
          | cons y mid' =>
              have hlt : step.1 < n := by simp only [List.length_cons] at hml; omega
              have hyne : y ≠ .sd0 := fun h => hnm (h ▸ List.mem_cons_self)
              let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
                ⟨.verify b step ph, some y, some .hash,
                  .verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y.toStack3 ph), .pop⟩
              have hst : P.step (.verify b step ph, y :: (mid' ++ x :: rest)) τ
                  (.verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y.toStack3 ph), mid' ++ x :: rest) :=
                ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨b, step, hlt, ph, y, hyne, rfl⟩))))))))), rfl, rfl, rfl⟩
              have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) =
                  (.verify b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y.toStack3 ph), mid' ++ x :: rest) := by
                rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; rfl
              rcases ih b ⟨step.1 + 1, by omega⟩ (verifyStepPhase y.toStack3 ph) mid' x rest (ρ_pre ++ [τ])
                (by dsimp; simp only [List.length_cons] at hml; omega)
                (fun hm => hnm (List.mem_cons_of_mem _ hm)) hxne hmis hpre' with ⟨c_end, hf, hrun⟩
              exact ⟨c_end, hf, hcons_run hst rfl
                (by unfold r pdaC'nResolver; dsimp only; rw [hpre]; cases y <;> simp [hlt, τ] at hyne ⊢) hrun⟩
  have hchk_run : ∀ v s₀ ρ_pre, CounterStack4.sd0 ∉ s₀ →
      (v ≠ List.replicate (s₀.length + 1) .hash ∨
        ∃ pref suf, (s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = pref ++ suf ∧ StackBadAt n suf) →
      evalRunConfig P.initConfig ρ_pre = (.checkLoop, s₀ ++ [CounterStack4.sd0]) →
      ∃ c_end, P.final c_end.1 ∧ ResRun (.checkLoop, s₀ ++ [CounterStack4.sd0]) ρ_pre v c_end := by
    intro v; induction v with
    | nil => intro s₀ ρ_pre _ _ _; exact ⟨(.checkLoop, s₀ ++ [CounterStack4.sd0]), trivial, hnil_run _ _⟩
    | cons a v ih =>
        intro s₀ ρ_pre hns hcond hpre; by_cases ha : a ≠ .hash
        · let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
            ⟨.checkLoop, (s₀ ++ [CounterStack4.sd0]).head?, some a, .accSink,
              StackOp.pushOn (s₀ ++ [CounterStack4.sd0]).head? .sd⟩
          have hst : P.step (.checkLoop, s₀ ++ [CounterStack4.sd0]) τ (.accSink, .sd :: (s₀ ++ [CounterStack4.sd0])) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, a, ha, rfl⟩)))))))),
              rfl, rfl, by simp only [τ, StackOp.toPush_pushOn_append_tail]⟩
          have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.accSink, .sd :: (s₀ ++ [CounterStack4.sd0])) := by
            rw [evalRunConfig_append, hpre]; simp only [evalRunConfig, τ, StackOp.toPush_pushOn_append_tail]
          rcases hacc_run v _ (ρ_pre ++ [τ]) hpre' with ⟨c_end, hf, hrun⟩
          exact ⟨c_end, hf, hcons_run hst rfl (by unfold r pdaC'nResolver; dsimp only; rw [hpre]; simp [ha, τ]) hrun⟩
        · push Not at ha; subst ha
          by_cases hbad : StackBadAt n ((s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3)
          · rcases hbad with ⟨b, mid3, x3, rest3, hsp3, hml3, hmis3⟩; cases s₀ with
            | nil =>
                simp only [List.nil_append, List.map_singleton] at hsp3
                cases b <;> simp [CounterStack4.toStack3] at hsp3
            | cons y ys =>
                have hy3 : y.toStack3 = if b then .s1 else .s0 := (List.cons.inj hsp3).1
                have hys3 : (ys ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = mid3 ++ x3 :: rest3 :=
                  (List.cons.inj hsp3).2
                have hy_eq : y = if b then .s1 else .s0 := by
                  cases y <;> cases b <;> simp [CounterStack4.toStack3] at hy3 ⊢
                have hlen_lt : mid3.length < (ys ++ [CounterStack4.sd0]).length := by
                  have h1 := congrArg List.length hys3
                  simp only [List.length_map, List.length_append, List.length_cons, List.length_nil] at h1 ⊢; omega
                let mid4 := (ys ++ [CounterStack4.sd0]).take mid3.length
                let x4 := (ys ++ [CounterStack4.sd0])[mid3.length]'hlen_lt
                let rest4 := (ys ++ [CounterStack4.sd0]).drop (mid3.length + 1)
                have hsplit4 : ys ++ [CounterStack4.sd0] = mid4 ++ x4 :: rest4 := by
                  have h1 := List.take_append_drop mid3.length (ys ++ [CounterStack4.sd0])
                  rw [List.drop_eq_getElem_cons hlen_lt] at h1; exact h1.symm
                have hmid4_map : mid4.map CounterStack4.toStack3 = mid3 := by
                  have h1 := congrArg (List.take mid3.length) hys3; rw [List.take_left, ← List.map_take] at h1; exact h1
                have hx4_map : x4.toStack3 = x3 := by
                  have h1 := congrArg (fun l => l[mid3.length]?) hys3
                  simp only [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
                    List.getElem?_map, List.getElem?_eq_getElem hlen_lt, Option.map_some, Option.some.injEq] at h1
                  exact h1
                have hx4_ne : x4 ≠ .sd0 := fun h => by
                  rw [h] at hx4_map; rw [← hx4_map] at hmis3; simp [CounterStack4.toStack3, isIncMismatch] at hmis3
                have hmid4_ns : CounterStack4.sd0 ∉ mid4 := fun hm => by
                  have hlen_lt_ys : mid3.length < ys.length := by
                    by_contra hge; have hlast : mid3.length = ys.length := by simp at hlen_lt; omega
                    exact hx4_ne (by
                      simp only [x4, hlast, List.getElem_append_right (le_refl _), Nat.sub_self,
                        List.getElem_cons_zero])
                  have hm' : CounterStack4.sd0 ∈ ys.take mid3.length := by
                    have htk : mid4 = ys.take mid3.length := List.take_append_of_le_length (le_of_lt hlen_lt_ys)
                    rwa [htk] at hm
                  exact hns (List.mem_cons_of_mem _ (List.mem_of_mem_take hm'))
                let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
                  ⟨.checkLoop, some y, some .hash, .verify b ⟨0, Nat.zero_lt_succ n⟩ 0, .pop⟩
                have hst : P.step (.checkLoop, y :: (ys ++ [CounterStack4.sd0])) τ
                    (.verify b ⟨0, Nat.zero_lt_succ n⟩ 0, mid4 ++ x4 :: rest4) := by
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte] at hy_eq; subst hy_eq
                    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl, rfl,
                      by simp [τ, StackOp.toPush, hsplit4]⟩
                  · simp only [↓reduceIte] at hy_eq; subst hy_eq
                    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), rfl, rfl,
                      by simp [τ, StackOp.toPush, hsplit4]⟩
                have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) =
                    (.verify b ⟨0, Nat.zero_lt_succ n⟩ 0, mid4 ++ x4 :: rest4) := by
                  rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp [τ, StackOp.toPush, hsplit4]
                rcases hver_run v b ⟨0, Nat.zero_lt_succ n⟩ 0 mid4 x4 rest4 (ρ_pre ++ [τ])
                  (by dsimp only [mid4]; rw [List.length_take, Nat.min_eq_left (le_of_lt hlen_lt), hml3]
                      exact (Nat.sub_zero n).symm)
                  hmid4_ns hx4_ne (by rw [hmid4_map, hx4_map]; exact hmis3) hpre' with ⟨c_end, hf, hrun⟩
                have hreq : τ = r ρ_pre .hash := by
                  unfold r pdaC'nResolver; dsimp only; rw [hpre]; dsimp only
                  have hbad' : StackBadAt n ((y :: (ys ++ [CounterStack4.sd0])).map CounterStack4.toStack3) := by
                    rw [← List.cons_append]; exact ⟨b, mid3, x3, rest3, hsp3, hml3, hmis3⟩
                  split_ifs with h1 h2
                  · exact absurd rfl h1
                  · cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hy_eq; subst hy_eq; rfl)
                  · exact absurd hbad' h2
                exact ⟨c_end, hf, hcons_run hst rfl hreq hrun⟩
          · cases s₀ with
            | nil =>
                cases v with
                | nil =>
                    rcases hcond with hne | ⟨pref, suf, hsp, _, _, _, _, hsuf, _, _⟩
                    · exact absurd rfl hne
                    · simp only [List.nil_append, List.map_singleton] at hsp; cases pref with
                      | nil => rw [List.nil_append, hsuf] at hsp; simp at hsp
                      | cons _ p' => rw [List.cons_append, List.cons.injEq] at hsp; cases p' <;> simp [hsuf] at hsp
                | cons b v' =>
                    let τ₁ : PDATransition (C'nState n) CounterSym CounterStack4 :=
                      ⟨.checkLoop, some .sd0, some .hash, .finalReject, .pop⟩
                    let op₂ := if b = .hash then vpaRetOp (none : Option CounterStack4)
                      else StackOp.pushOn (none : Option CounterStack4) .sd
                    let τ₂ : PDATransition (C'nState n) CounterSym CounterStack4 :=
                      ⟨.finalReject, none, some b, .accSink, op₂⟩
                    have hst1 : P.step (.checkLoop, [CounterStack4.sd0]) τ₁ (.finalReject, []) :=
                      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), rfl, rfl, rfl⟩
                    have hst2 : P.step (.finalReject, []) τ₂ (.accSink, op₂.toPush) :=
                      ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨none, b, rfl⟩)))))))))))))), rfl, rfl, by simp [τ₂]⟩
                    have hpre1 : evalRunConfig P.initConfig (ρ_pre ++ [τ₁]) = (.finalReject, []) := by
                      rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; rfl
                    have hpre2 : evalRunConfig P.initConfig ((ρ_pre ++ [τ₁]) ++ [τ₂]) = (.accSink, op₂.toPush) := by
                      rw [evalRunConfig_append, hpre1, evalRunConfig, evalRunConfig]; simp [τ₂]
                    rcases hacc_run v' op₂.toPush ((ρ_pre ++ [τ₁]) ++ [τ₂]) hpre2 with ⟨c_end, hf, hrun⟩
                    have hreq1 : τ₁ = r ρ_pre .hash := by
                      unfold r pdaC'nResolver; dsimp only; rw [hpre]; dsimp only
                      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hbad]; rfl
                    have hreq2 : τ₂ = r (ρ_pre ++ [τ₁]) b := by
                      unfold r pdaC'nResolver; dsimp only; rw [hpre1]; simp [τ₂, op₂]
                    exact ⟨c_end, hf, hcons_run hst1 rfl hreq1 (hcons_run hst2 rfl hreq2 hrun)⟩
            | cons y ys =>
                have hyne : y ≠ .sd0 := fun h => hns (h ▸ List.mem_cons_self)
                have hcond' : v ≠ List.replicate (ys.length + 1) .hash ∨
                    ∃ pref suf, (ys ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = pref ++ suf ∧
                      StackBadAt n suf := by
                  rcases hcond with hne | ⟨pref, suf, hsp, hsb⟩
                  · exact Or.inl fun hv => hne (by simp [hv, List.replicate_succ])
                  · cases pref with
                    | nil => simp only [List.nil_append] at hsp; exact absurd (by rw [hsp]; exact hsb) hbad
                    | cons _ p' => exact Or.inr ⟨p', suf, (List.cons.inj hsp).2, hsb⟩
                let τ : PDATransition (C'nState n) CounterSym CounterStack4 :=
                  ⟨.checkLoop, some y, some .hash, .checkLoop, .pop⟩
                have hst : P.step (.checkLoop, y :: (ys ++ [CounterStack4.sd0])) τ
                    (.checkLoop, ys ++ [CounterStack4.sd0]) :=
                  ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨y, hyne, rfl⟩))), rfl, rfl, rfl⟩
                have hpre' : evalRunConfig P.initConfig (ρ_pre ++ [τ]) = (.checkLoop, ys ++ [CounterStack4.sd0]) := by
                  rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; rfl
                rcases ih ys (ρ_pre ++ [τ]) (fun hm => hns (List.mem_cons_of_mem _ hm)) hcond' hpre' with
                  ⟨c_end, hf, hrun⟩
                have hreq : τ = r ρ_pre .hash := by
                  unfold r pdaC'nResolver; dsimp only; rw [hpre]; dsimp only
                  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                  rw [ite_eq_right_iff.mpr fun h => absurd (by simpa [List.cons_append] using h) hbad]
                  cases y <;> first | rfl | exact absurd rfl hyne
                exact ⟨c_end, hf, hcons_run hst rfl hreq hrun⟩
  have hcomplete : ∀ w, langC'n n w → ∃ ρ c_end, P.IsRun ρ c_end ∧ P.final c_end.1 ∧ FollowsResolver r w ρ := by
    intro w hne_cw; cases hsp : splitLc hn .initDol w with
    | none =>
        rcases (hpush_run w .initDol [] [] rfl (fun _ => rfl) (fun h => absurd rfl h)).1 hsp with
          ⟨c_end, hfp, ρ_p, hrp, hntep, hlp, hresp⟩
        exact ⟨ρ_p, c_end, hrp, hfp, hntep, hlp, fun k hk ch hch => by simpa using hresp k hk ch hch⟩
    | some uv =>
        rcases uv with ⟨u, v⟩; rcases (splitLc_initDol_iff hn w u v).mp hsp with ⟨rfl, hu_lc⟩
        rcases (hpush_run (u ++ v) .initDol [] [] rfl (fun _ => rfl) (fun h => absurd rfl h)).2 u v hsp with
          ⟨s_u, hmap, ⟨s₀, rfl, hns⟩, ρ_u, hru, hnteu, hlu, hresu⟩
        have he_u : evalRunConfig P.initConfig ρ_u = (.checkLoop, s₀ ++ [CounterStack4.sd0]) :=
          evalRunConfig_eq_of_isRunFrom hru
        have hmap' : (s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = u.reverse.map symToStack := by
          simpa using hmap
        have hcond : v ≠ List.replicate (s₀.length + 1) .hash ∨
            ∃ pref suf, (s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = pref ++ suf ∧ StackBadAt n suf := by
          by_cases hu : u = counterWord n
          · left; intro hv; apply hne_cw
            have hlen : s₀.length + 1 = u.length := by have h1 := congrArg List.length hmap'; simp at h1; exact h1
            rw [hu, hv, hlen, hu, counterWord_length]
          · right; rw [hmap']; exact (inLc_stack_bad_iff hn hu_lc).mpr hu
        rcases hchk_run v s₀ ρ_u hns hcond he_u with ⟨c_end, hfc, ρ_c, hrc, hntec, hlc, hresc⟩
        have hres_all := followsResolver_append hnteu hlu hresu (by simpa using hresc)
        have hnte_all : NoTrailingEps (ρ_u ++ ρ_c) := by
          cases h : ρ_c with
          | nil => simpa [h] using hnteu
          | cons _ _ => exact noTrailingEps_append_of_ne_nil (by simp) (h ▸ hntec)
        refine ⟨ρ_u ++ ρ_c, c_end, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hru, hrc⟩, hfc,
          hnte_all, by simp [hlu, hlc], fun k hk ch hch => by simpa using hres_all k hk ch hch⟩
  have hiff : ∀ w, P.Accepts w ↔ langC'n n w := by
    intro w; constructor
    · rintro ⟨ρ, c_end, hr, rfl, hf⟩ heq_cw
      have hsp : splitLc hn .initDol (runLabel ρ) =
          some (counterWord n, List.replicate (2 ^ n * (n + 1)) .hash) :=
        (splitLc_initDol_iff hn _ _ _).mpr ⟨heq_cw, counterWord_inLc n⟩
      rcases hpush_sound ρ .initDol [] c_end _ _ hr hsp (fun _ => rfl) (fun h => absurd rfl h) with
        ⟨ρ_v, s_u, hrv, hlv, hmap, s₀, rfl, hns⟩
      have hmap' : (s₀ ++ [CounterStack4.sd0]).map CounterStack4.toStack3 = (counterWord n).reverse.map symToStack := by
        simpa using hmap
      have hlen : s₀.length + 1 = 2 ^ n * (n + 1) := by
        have h1 := congrArg List.length hmap'; simp [counterWord_length] at h1; exact h1
      have hex := hchk_hash ρ_v s₀ c_end hrv hns (by rw [hlen]; exact hlv) hf; rw [hmap'] at hex
      exact (inLc_stack_bad_iff hn (counterWord_inLc n)).mp hex rfl
    · intro hw; rcases hcomplete w hw with ⟨ρ, c_end, hr, hf, hfol⟩; exact ⟨ρ, c_end, hr, hfol.2.1, hf⟩
  exact ⟨fun w hw => hcomplete w ((hiff w).mp hw), hiff⟩

/-- **`Lemma 6.2` (Exponential HD-VPA vs DVPA Succinctness, GJLZ24):** For every `n ≥ 1`, `C'_n`
is recognized by an `O(n)` HD-VPA (`9n + 11` states, `4` stack symbols), while every DVPA (in
fact, every DPDA under any partition) recognizing `C'_n` satisfies
`2^(n - 1) ≤ (3 * |Q| + 7)^2 * (|Γ| + 1)`. -/
theorem gjlz24_lemma_6_2 {n : ℕ} (hn : 1 ≤ n) :
    (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q CounterSym Γ),
      P.IsHDVPA counterVPAPart ∧ (∀ w, P.Accepts w ↔ langC'n n w) ∧
      Fintype.card Q = 9 * n + 11 ∧ Fintype.card Γ = 4) ∧
    (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (part : CounterSym → VPASymKind) (D : PDA Q CounterSym Γ),
      D.IsDVPA part → (∀ w, D.Accepts w ↔ langC'n n w) →
      2 ^ (n - 1) ≤ (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1)) := by
  constructor
  · have hs := pdaC'n_spec hn
    exact ⟨C'nState n, CounterStack4, inferInstance, inferInstance, inferInstance, inferInstance,
      pdaC'n n hn, ⟨pdaC'n_isVPA hn, pdaC'nResolver n hn, hs.1⟩, hs.2, card_c'nState n,
      by rw [Fintype.card_congr CounterStack4.equivFin4]; simp⟩
  · intro Q Γ _ _ _ _ _ D hdvpa hL; have hcomp := dpdaComplement_spec hdvpa.2
    have hDc : ∀ w, (dpdaComplement D).Accepts w ↔ w = counterWord n ++ List.replicate (2 ^ n * (n + 1)) .hash := by
      intro w; rw [hcomp.2 w, hL w, langC'n, Classical.not_not]
    have hlb := (gjlz24_claim_5_4 hn (suf := List.replicate (2 ^ n * (n + 1)) .hash)
      (fun s hs => by rcases List.mem_replicate.mp hs with ⟨_, rfl⟩; exact ⟨by decide, by decide⟩)
      (dpdaComplement D) hDc).1
    rw [dpdaComplement_card] at hlb; have heq : 3 * (Fintype.card Q + 2) + 1 = 3 * Fintype.card Q + 7 := by omega
    rwa [heq] at hlb

/-- Alternating-pair regular filter `(01 + 10)* (ε + 0 + 1)` for `L'_n` (Section 6.1). -/
def InAltPairs : List Bool → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≠ b ∧ InAltPairs rest

/-- `InAltPairs` is closed under taking prefixes. -/
theorem inAltPairs_prefix {u v : List Bool} (h : InAltPairs (u ++ v)) : InAltPairs u := by
  induction u using List.twoStepInduction with
  | nil => trivial
  | singleton _ => trivial
  | cons_cons a b u ih => exact ⟨h.1, ih h.2⟩

/-- `InAltPairs` is closed under appending after an even-length prefix. -/
theorem inAltPairs_append_even {u v : List Bool} (he : u.length % 2 = 0)
    (hu : InAltPairs u) (hv : InAltPairs v) : InAltPairs (u ++ v) := by
  induction u using List.twoStepInduction with
  | nil => simpa using hv
  | singleton _ => simp at he
  | cons_cons a b u ih => exact ⟨hu.1, ih (by simp at he; omega) hu.2⟩

/-- Repeated alternating pairs `[a, !a]^k` satisfy `InAltPairs`. -/
theorem inAltPairs_repPair (a : Bool) (k : ℕ) :
    InAltPairs (List.replicate k [a, !a]).flatten := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨by cases a <;> decide, ih⟩

/-- The alternating-pair `n`-th-from-end language `L'_n = (01 + 10)*(ε + 0 + 1) ∩ L_n` (Section 6.1). -/
def langL'n (n : ℕ) (w : List Bool) : Prop :=
  InAltPairs w ∧ langLn n w

/-- Length-`n` alternating-pair prefix encoding `m = (n + 1) / 2` independent bits (Remark 6.4,
Lemma 6.5). -/
def altEnc (n : ℕ) (f : Fin ((n + 1) / 2) → Bool) : List Bool :=
  ((List.ofFn fun k : Fin ((n + 1) / 2) => [f k, !(f k)]).flatten).take n

/-- Exact properties of `altEnc`: length `n`, `InAltPairs`, extension into `L'_n`, and pairwise
Myhill–Nerode separation for all `n ≥ 1`. -/
theorem altEnc_properties {n : ℕ} (hn : 1 ≤ n) :
    (∀ f : Fin ((n + 1) / 2) → Bool, ∃ suf, langL'n n (altEnc n f ++ suf)) ∧
    (∀ f g : Fin ((n + 1) / 2) → Bool, f ≠ g → ∃ suf,
      (langL'n n (altEnc n f ++ suf) ∧ ¬ langL'n n (altEnc n g ++ suf)) ∨
      (¬ langL'n n (altEnc n f ++ suf) ∧ langL'n n (altEnc n g ++ suf))) := by
  let m := (n + 1) / 2; have hm_pos : 1 ≤ m := by dsimp only [m]; omega
  let pairExp (l : List Bool) : List Bool := (l.map fun b => [b, !b]).flatten
  have hpair_len : ∀ l : List Bool, (pairExp l).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp only [pairExp, List.map_cons, List.flatten_cons, List.length_append,
        List.length_cons, List.length_nil] at ih ⊢; omega
  have hpair_alt : ∀ l : List Bool, InAltPairs (pairExp l) := by
    intro l; induction l with | nil => trivial | cons b _ ih => exact ⟨by cases b <;> decide, ih⟩
  have hpair_get : ∀ (l : List Bool) (j : ℕ) (hj : j < l.length),
      (pairExp l)[2 * j]'(by rw [hpair_len]; omega) = l[j]'hj ∧
      (pairExp l)[2 * j + 1]'(by rw [hpair_len]; omega) = !(l[j]'hj) := by
    intro l; induction l with
    | nil => intro _ hj; simp at hj
    | cons b l ih =>
        intro j hj; cases j with
        | zero => exact ⟨rfl, rfl⟩
        | succ j' =>
            rcases ih j' (by simp at hj; omega) with ⟨h0, h1⟩
            exact ⟨by simpa [pairExp, Nat.mul_succ] using h0, by simpa [pairExp, Nat.mul_succ] using h1⟩
  let full (f : Fin m → Bool) : List Bool := pairExp (List.ofFn f)
  have hfull_eq : ∀ f, (List.ofFn fun k : Fin m => [f k, !(f k)]).flatten = full f := fun f => by
    simp [full, pairExp, List.map_ofFn, Function.comp_def]
  have hfull_len : ∀ f, (full f).length = 2 * m := fun f => by rw [hpair_len, List.length_ofFn]
  have hfull_alt : ∀ f, InAltPairs (full f) := fun f => hpair_alt _
  have henc_eq : ∀ f, altEnc n f = (full f).take n := fun f => by unfold altEnc; rw [hfull_eq]
  have henc_len : ∀ f, (altEnc n f).length = n := fun f => by
    rw [henc_eq, List.length_take_of_le (by rw [hfull_len]; dsimp only [m]; omega)]
  have henc_alt : ∀ f, InAltPairs (altEnc n f) := fun f =>
    inAltPairs_prefix (by rw [henc_eq, List.take_append_drop]; exact hfull_alt f)
  have henc_get : ∀ (f : Fin m → Bool) (k : Fin m),
      (altEnc n f)[2 * k.1]'(by rw [henc_len]; dsimp only [m] at k; omega) = f k := fun f k => by
    have h1 := (hpair_get (List.ofFn f) k.1 (by simp)).1; simp only [List.getElem_ofFn] at h1
    have h2 : (altEnc n f)[2 * k.1]'(by rw [henc_len]; dsimp only [m] at k; omega) =
        ((full f).take n)[2 * k.1]'(by
          rw [List.length_take_of_le (by rw [hfull_len]; dsimp only [m]; omega)]; dsimp only [m] at k; omega) := by
      congr 1; exact henc_eq f
    rw [h2, List.getElem_take]; exact h1
  have hodd_pair : ∀ (f : Fin m → Bool), n % 2 = 1 → altEnc n f ++ [!(f ⟨m - 1, by omega⟩)] = full f := by
    intro f hodd; have h2m : 2 * m = n + 1 := by dsimp only [m]; omega
    have hlast_idx : n < (full f).length := by rw [hfull_len]; omega
    have hlast_val : (full f)[n]'hlast_idx = !(f ⟨m - 1, by omega⟩) := by
      have h1 := (hpair_get (List.ofFn f) (m - 1) (by simp; omega)).2; simp only [List.getElem_ofFn] at h1
      have hidx_eq : 2 * (m - 1) + 1 = n := by omega
      simpa [full, hidx_eq] using h1
    have hsp := List.take_append_drop n (full f)
    have hdr : (full f).drop n = [(full f)[n]'hlast_idx] := by
      rw [List.drop_eq_getElem_cons hlast_idx, List.drop_of_length_le (by rw [hfull_len]; omega)]
    rw [henc_eq, ← hlast_val, ← hdr]; exact hsp
  have hrep_len : ∀ (a b : Bool) (k : ℕ), (List.replicate k [a, b]).flatten.length = 2 * k := by
    intro a b k; induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]; omega
  have hrep_get : ∀ (a : Bool) (k i : ℕ) (hi : i < 2 * k),
      ((List.replicate k [a, !a]).flatten)[i]'(by rw [hrep_len]; exact hi) =
      if i % 2 = 0 then a else !a := by
    intro a k; induction k with
    | zero => intro _ hi; simp at hi
    | succ k ih =>
        intro i hi; cases i with
        | zero => rfl
        | succ i' =>
            cases i' with
            | zero => rfl
            | succ i'' =>
                have hmod : (i'' + 2) % 2 = i'' % 2 := by omega
                simpa [List.replicate_succ, hmod] using ih i'' (by omega)
  constructor
  · intro f; by_cases hpar : n % 2 = 0
    · let suf := (List.replicate n [true, false]).flatten; have hsuf_len : suf.length = 2 * n := hrep_len true false n
      refine ⟨suf, inAltPairs_append_even (by rw [henc_len]; exact hpar) (henc_alt f)
        (inAltPairs_repPair true n), by rw [List.length_append, henc_len, hsuf_len]; omega, ?_⟩
      have hidx : (altEnc n f ++ suf).length - n = n + n := by rw [List.length_append, henc_len, hsuf_len]; omega
      have hlt : n < suf.length := by rw [hsuf_len]; omega
      rw [hidx, List.getElem?_append_right (by rw [henc_len]; omega), henc_len,
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hlt, Option.some.injEq]
      simpa [suf, hpar] using hrep_get true n n (by omega)
    · have hodd : n % 2 = 1 := by omega
      let b0 := !(f ⟨m - 1, by omega⟩)
      let suf := b0 :: (List.replicate n [false, true]).flatten
      have hpref : altEnc n f ++ suf = full f ++ (List.replicate n [false, true]).flatten := by
        dsimp only [suf, b0]; rw [← List.singleton_append, ← List.append_assoc, hodd_pair f hodd]
      refine ⟨suf, ?_, by rw [hpref, List.length_append, hfull_len, hrep_len]; omega, ?_⟩
      · rw [hpref]; exact inAltPairs_append_even (by rw [hfull_len]; omega) (hfull_alt f) (inAltPairs_repPair false n)
      · rw [hpref]; have hlen_f : (full f).length = n + 1 := by rw [hfull_len]; dsimp only [m]; omega
        have hidx : (full f ++ (List.replicate n [false, true]).flatten).length - n = (full f).length + n := by
          rw [List.length_append, hlen_f, hrep_len]; omega
        have hlt : n < (List.replicate n [false, true]).flatten.length := by rw [hrep_len]; omega
        rw [hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem hlt, Option.some.injEq]
        simpa [hodd] using hrep_get false n n (by omega)
  · intro f g hne; have hex : ∃ k : Fin m, f k ≠ g k := by by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨k, hk⟩
    have hsep1 : ∀ (a b : Fin m → Bool), a k = true → b k = false →
        ∃ suf, langL'n n (altEnc n a ++ suf) ∧ ¬ langL'n n (altEnc n b ++ suf) := by
      intro a b ha hb
      have hchk_suf : ∀ (suf : List Bool), suf.length = 2 * k.1 → InAltPairs (altEnc n a ++ suf) →
          langL'n n (altEnc n a ++ suf) ∧ ¬ langL'n n (altEnc n b ++ suf) := by
        intro suf hsl halt
        have hidx : ∀ u : Fin m → Bool, (altEnc n u ++ suf).length - n = 2 * k.1 := fun u => by
          rw [List.length_append, henc_len, hsl]; omega
        have hlt : ∀ u : Fin m → Bool, 2 * k.1 < (altEnc n u).length := fun u => by
          rw [henc_len]; dsimp only [m] at k; omega
        refine ⟨⟨halt, by rw [List.length_append, henc_len]; omega, ?_⟩, fun hL => ?_⟩
        · rw [hidx a, List.getElem?_append_left (hlt a), List.getElem?_eq_getElem (hlt a), Option.some.injEq,
            henc_get a k, ha]
        · have hget := hL.2.2
          rw [hidx b, List.getElem?_append_left (hlt b), List.getElem?_eq_getElem (hlt b), Option.some.injEq,
            henc_get b k, hb] at hget
          exact Bool.noConfusion hget
      by_cases hpar : n % 2 = 0
      · exact ⟨(List.replicate k.1 [true, false]).flatten, hchk_suf _ (hrep_len true false k.1)
          (inAltPairs_append_even (by rw [henc_len]; exact hpar) (henc_alt a) (inAltPairs_repPair true k.1))⟩
      · have hodd : n % 2 = 1 := by omega
        cases hk0 : k.1 with
        | zero => exact ⟨[], hchk_suf [] (by simp [hk0]) (by simpa using henc_alt a)⟩
        | succ k' =>
            let b0 : Bool := !(a ⟨m - 1, by omega⟩)
            let suf : List Bool := b0 :: ((List.replicate k' [true, false]).flatten ++ [true])
            have hsuf_len : suf.length = 2 * k.1 := by
              simp only [suf, List.length_cons, List.length_append, List.length_nil, hrep_len true false k']; omega
            refine ⟨suf, hchk_suf suf hsuf_len ?_⟩
            have h1 : altEnc n a ++ suf = full a ++ ((List.replicate k' [true, false]).flatten ++ [true]) := by
              dsimp only [suf, b0]; rw [← List.singleton_append, ← List.append_assoc, hodd_pair a hodd]
            rw [h1]
            exact inAltPairs_append_even (by rw [hfull_len]; omega) (hfull_alt a)
              (inAltPairs_append_even (by rw [hrep_len]; omega) (inAltPairs_repPair true k') trivial)
    cases hf : f k <;> cases hg : g k
    · exact absurd (hf.trans hg.symm) hk
    · rcases hsep1 g f hg hf with ⟨suf, h1, h2⟩; exact ⟨suf, Or.inr ⟨h2, h1⟩⟩
    · rcases hsep1 f g hf hg with ⟨suf, h1, h2⟩; exact ⟨suf, Or.inl ⟨h1, h2⟩⟩
    · exact absurd (hf.trans hg.symm) hk

/-- **`Remark 6.4` (DFA Myhill–Nerode Lower Bound for `L'_n`, GJLZ24):** Every `RS59DFA` recognizing
`L'_n` (`n ≥ 1`) has at least `2 ^ ((n + 1) / 2)` states. -/
theorem gjlz24_remark_6_4 {n : ℕ} (hn : 1 ≤ n) {S : Type} [Fintype S] (A : RS59DFA S Bool)
    (hL : ∀ w, A.accepts w ↔ langL'n n w) :
    2 ^ ((n + 1) / 2) ≤ Fintype.card S := by
  let N : HDNFA S Bool :=
    { init := A.start, trans := fun s a s' => A.step s a = s', accept := fun s => A.accept s = true }
  have hrun : ∀ (s : S) (w : List Bool) (s' : S), N.RunFrom s w s' ↔ A.evalFrom s w = s' := by
    intro s w; induction w generalizing s with
    | nil => intro s'; rfl
    | cons a w ih =>
        intro s'; constructor
        · rintro ⟨s₁, rfl, h⟩; exact (ih _ _).mp h
        · intro h; exact ⟨A.step s a, rfl, (ih _ _).mpr h⟩
  have hNacc : ∀ w, N.Accepts w ↔ langL'n n w := fun w => by
    constructor
    · rintro ⟨s, hr, ha⟩
      exact (hL w).mp (by change A.accept (A.eval w) = true; rw [RS59DFA.eval, (hrun _ _ _).mp hr]; exact ha)
    · intro hw; exact ⟨A.eval w, (hrun _ _ _).mpr rfl, (hL w).mpr hw⟩
  have hHD : N.IsHD := ⟨A.eval, rfl, fun u a _ _ => by simp [N, RS59DFA.eval, RS59DFA.evalFrom_append],
    fun w hw => (hL w).mpr ((hNacc w).mp hw)⟩
  rcases altEnc_properties hn with ⟨hext, hsep⟩
  have hlb := hdNFA_myhill_nerode_lb N hHD (altEnc n)
    (fun f => by rcases hext f with ⟨suf, hs⟩; exact ⟨suf, (hNacc _).mpr hs⟩)
    (fun f g hne => by
      rcases hsep f g hne with ⟨suf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨suf, Or.inl ⟨(hNacc _).mpr h1, fun h => h2 ((hNacc _).mp h)⟩⟩
      · exact ⟨suf, Or.inr ⟨fun h => h1 ((hNacc _).mp h), (hNacc _).mpr h2⟩⟩)
  rwa [card_fin_to_bool] at hlb

/-- Stack height bound for VPA with at least one return symbol on `InAltPairs` (`[GJLZ24-E4]`):
after every even-length `InAltPairs` word the stack height is `≤ 1`, and after every `InAltPairs`
word the stack height is `≤ 2`. -/
theorem vpa_alt_stack_le_two {Q Γ : Type} {part : Bool → VPASymKind}
    {P : PDA Q Bool Γ} (hvpa : P.IsVPA part)
    (hret : part false = .ret ∨ part true = .ret)
    {w : List Bool} (halt : InAltPairs w)
    {ρ : List (PDATransition Q Bool Γ)} {c : Config Q Γ}
    (hrun : P.IsRun ρ c) (hlab : runLabel ρ = w) :
    c.2.length ≤ 2 ∧ (w.length % 2 = 0 → c.2.length ≤ 1) := by
  have hstep_len : ∀ {c₁ c₂ : Config Q Γ} {τ : PDATransition Q Bool Γ} {a : Bool},
      P.step c₁ τ c₂ → τ.lbl = some a →
      (part a = .call → c₂.2.length = c₁.2.length + 1) ∧
      (part a = .ret → c₂.2.length = c₁.2.length - 1) ∧
      (part a = .internal → c₂.2.length = c₁.2.length) := by
    intro c₁ c₂ τ a hst hlbl; rcases hvpa τ hst.1 with ⟨a', ha', hkind⟩
    have hae : a' = a := Option.some.inj (ha'.symm.trans hlbl); subst hae
    have hst_eq := congrArg (fun x : Config Q Γ => x.2.length) hst.2.2.2
    refine ⟨fun hc => ?_, fun hr => ?_, fun hi => ?_⟩
    · rw [hc] at hkind; rcases hkind with ⟨Z, htop, hop⟩ | ⟨X, Z, htop, hop⟩
      · cases hs : c₁.2 with
        | nil => simp [hs, hop, StackOp.toPush] at hst_eq; exact hst_eq
        | cons _ _ => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
      · cases hs : c₁.2 with
        | nil => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
        | cons _ _ => simp [hs, hop, StackOp.toPush] at hst_eq; omega
    · rw [hr] at hkind; rcases hkind with ⟨htop, hop⟩ | ⟨X, htop, hop⟩
      · cases hs : c₁.2 with
        | nil => simp [hs, hop, StackOp.toPush] at hst_eq; simp [hst_eq]
        | cons _ _ => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
      · cases hs : c₁.2 with
        | nil => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
        | cons _ _ => simp [hs, hop, StackOp.toPush] at hst_eq; simp; omega
    · rw [hi] at hkind; rcases hkind with ⟨htop, hop⟩ | ⟨X, htop, hop⟩
      · cases hs : c₁.2 with
        | nil => simp [hs, hop, StackOp.toPush] at hst_eq; simp [hst_eq]
        | cons _ _ => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
      · cases hs : c₁.2 with
        | nil => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
        | cons _ _ => simp [hs, hop, StackOp.toPush] at hst_eq; omega
  have haux : ∀ (u : List Bool) (c₀ c₁ : Config Q Γ) (ρ' : List (PDATransition Q Bool Γ)),
      c₀.2.length ≤ 1 → InAltPairs u → P.IsRunFrom c₀ ρ' c₁ → runLabel ρ' = u →
      c₁.2.length ≤ 2 ∧ (u.length % 2 = 0 → c₁.2.length ≤ 1) := by
    intro u; induction u using List.twoStepInduction with
    | nil =>
        intro c₀ c₁ ρ' hc0 _ hr hl; cases ρ' with
        | nil => simp only [PDA.isRunFrom_nil] at hr; rw [← hr]; exact ⟨by omega, fun _ => hc0⟩
        | cons τ _ => rcases hr with ⟨_, hst, _⟩; rcases hvpa τ hst.1 with ⟨a, ha, _⟩; simp [runLabel, ha] at hl
    | singleton a =>
        intro c₀ c₁ ρ' hc0 _ hr hl; cases ρ' with
        | nil => simp at hl
        | cons τ ρ'' =>
            rcases hr with ⟨cm, hst, htl⟩; rcases hvpa τ hst.1 with ⟨a', ha', _⟩
            simp only [runLabel_cons_some _ _ a' ha', List.cons.injEq] at hl; rcases hl with ⟨rfl, hl''⟩; cases ρ'' with
            | nil =>
                simp only [PDA.isRunFrom_nil] at htl; rw [← htl]; have hsl := hstep_len hst ha'
                have hle : cm.2.length ≤ 2 := by
                  cases hp : part a'
                  · have := hsl.1 hp; omega
                  · have := hsl.2.1 hp; omega
                  · have := hsl.2.2 hp; omega
                exact ⟨hle, fun h => by simp at h⟩
            | cons τ₂ _ =>
                rcases htl with ⟨_, hst₂, _⟩; rcases hvpa τ₂ hst₂.1 with ⟨a₂, ha₂, _⟩; simp [runLabel, ha₂] at hl''
    | cons_cons a b u ih =>
        intro c₀ c₁ ρ' hc0 ⟨hab, hu⟩ hr hl; cases ρ' with
        | nil => simp at hl
        | cons τ₁ ρ₁ =>
            rcases hr with ⟨cm₁, hst₁, htl₁⟩; rcases hvpa τ₁ hst₁.1 with ⟨a', ha', _⟩
            simp only [runLabel_cons_some _ _ a' ha', List.cons.injEq] at hl; rcases hl with ⟨rfl, hl₁⟩; cases ρ₁ with
            | nil => simp at hl₁
            | cons τ₂ ρ₂ =>
                rcases htl₁ with ⟨cm₂, hst₂, htl₂⟩; rcases hvpa τ₂ hst₂.1 with ⟨b', hb', _⟩
                simp only [runLabel_cons_some _ _ b' hb', List.cons.injEq] at hl₁; rcases hl₁ with ⟨rfl, hl₂⟩
                have hpair_le : ∀ {x y : Bool} {c_a c_b c_c : Config Q Γ} {τ_a τ_b : PDATransition Q Bool Γ},
                    c_a.2.length ≤ 1 → x ≠ y → P.step c_a τ_a c_b → τ_a.lbl = some x →
                    P.step c_b τ_b c_c → τ_b.lbl = some y → c_c.2.length ≤ 1 := by
                  intro x y c_a c_b c_c τ_a τ_b hca hne h1 hl1 h2 hl2
                  have hs1 := hstep_len h1 hl1; have hs2 := hstep_len h2 hl2
                  have hret_xy : part x = .ret ∨ part y = .ret := by
                    cases x <;> cases y <;> first | exact absurd rfl hne | exact hret | exact hret.symm
                  have hle1 : c_b.2.length ≤ c_a.2.length + 1 := by
                    cases h : part x; · exact le_of_eq (hs1.1 h)
                    · rw [hs1.2.1 h]; omega
                    · rw [hs1.2.2 h]; omega
                  have hle2 : c_c.2.length ≤ c_b.2.length + 1 := by
                    cases h : part y; · exact le_of_eq (hs2.1 h)
                    · rw [hs2.2.1 h]; omega
                    · rw [hs2.2.2 h]; omega
                  rcases hret_xy with hrx | hry
                  · have := hs1.2.1 hrx; omega
                  · have := hs2.2.1 hry; omega
                have hcm2 : cm₂.2.length ≤ 1 := hpair_le hc0 hab hst₁ ha' hst₂ hb'
                have hres := ih cm₂ c₁ ρ₂ hcm2 hu htl₂ hl₂; exact ⟨hres.1, fun h => hres.2 (by simp at h; omega)⟩
  exact haux w P.initConfig c ρ (by simp [PDA.initConfig]) halt hrun hlab

/-- **`Lemma 6.5` (Exponential HD-VPA Lower Bound for `L'_n`, GJLZ24, `[GJLZ24-E4, E5, P2-5]`):**
Under ANY VPA partition `part : Bool → VPASymKind`, every HD-VPA `P = (Q, Bool, Γ, ...)`
recognizing `L'_n` (`n ≥ 1`) satisfies `2 ^ ((n + 1) / 2) ≤ (|Q| + |Γ| + 1) ^ 3` (proved via all
3 partition cases and the `0`-BB `hdNFA_myhill_nerode_lb`). -/
theorem gjlz24_lemma_6_5 {n : ℕ} (hn : 1 ≤ n)
    {Q Γ : Type} [Fintype Q] [Fintype Γ]
    (part : Bool → VPASymKind) (P : PDA Q Bool Γ)
    (hHDVPA : P.IsHDVPA part) (hL : ∀ w, P.Accepts w ↔ langL'n n w) :
    2 ^ ((n + 1) / 2) ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 3 := by
  classical
  rcases hHDVPA with ⟨hvpa, r, hr⟩
  -- For any `ε`-free VPA, `runLabel ρ = w` fixes `ρ.length = w.length` and every step reads `w[k]`.
  have hvpa_len : ∀ ρ : List (PDATransition Q Bool Γ), (∀ τ ∈ ρ, P.trans τ) → (runLabel ρ).length = ρ.length := by
    intro ρ; induction ρ with
    | nil => intro _; rfl
    | cons τ ρ ih =>
        intro h; rcases hvpa τ (h τ List.mem_cons_self) with ⟨a, ha, _⟩
        simp [runLabel_cons_some _ _ a ha, ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
  have hvpa_run_trans : ∀ {c c'} {ρ}, P.IsRunFrom c ρ c' → ∀ τ ∈ ρ, P.trans τ := by
    intro c c' ρ; induction ρ generalizing c with
    | nil => intro _ _ h; simp at h
    | cons τ ρ ih =>
        intro ⟨c₁, hst, htl⟩ t ht; rcases List.mem_cons.mp ht with rfl | ht'
        · exact hst.1
        · exact ih htl t ht'
  -- Helper: canonical resolver end-configuration on any accepted prefix `u` (`∃ suf, P.Accepts (u ++ suf)`).
  let resCfg (u : List Bool) : Config Q Γ :=
    if h : ∃ suf, P.Accepts (u ++ suf) then
      let w := u ++ Classical.choose h; let ρ := Classical.choose (hr w (Classical.choose_spec h))
      evalRunConfig P.initConfig (ρ.take u.length)
    else P.initConfig
  have hresCfg_spec : ∀ u suf, P.Accepts (u ++ suf) → ∃ ρ_u, P.IsRun ρ_u (resCfg u) ∧ FollowsResolver r u ρ_u := by
    intro u suf hacc; have hex : ∃ s, P.Accepts (u ++ s) := ⟨suf, hacc⟩; let w := u ++ Classical.choose hex
    have hw : P.Accepts w := Classical.choose_spec hex; let ρ := Classical.choose (hr w hw)
    rcases Classical.choose_spec (hr w hw) with ⟨c_end, hrρ, _, hfolρ⟩
    rcases followsResolver_take_prefix hfolρ with ⟨k, hk, hfol_k⟩
    have hk_eq : k = u.length := by
      have h1 := hvpa_len (ρ.take k) (fun t ht => hvpa_run_trans hrρ t (List.mem_of_mem_take ht))
      rw [hfol_k.2.1, List.length_take_of_le hk] at h1; exact h1.symm
    subst hk_eq; rcases P.isRunFrom_take hrρ u.length with ⟨c_k, hr_k, _⟩
    have heq_ck : evalRunConfig P.initConfig (ρ.take u.length) = c_k := evalRunConfig_eq_of_isRunFrom hr_k
    have hcfg : resCfg u = c_k := by simp only [resCfg, hex, ↓reduceDIte]; exact heq_ck
    exact ⟨ρ.take u.length, hcfg ▸ hr_k, hfol_k⟩
  have hresCfg_step : ∀ u a v, P.Accepts (u ++ a :: v) →
      ∃ τ, P.step (resCfg u) τ (resCfg (u ++ [a])) ∧ τ.lbl = some a := by
    intro u a v hacc; rcases hresCfg_spec u (a :: v) hacc with ⟨ρ_u, hr_u, hfol_u⟩
    rcases hresCfg_spec (u ++ [a]) v (by simpa [List.append_assoc] using hacc) with ⟨ρ_ua, hr_ua, hfol_ua⟩
    rcases followsResolver_take_prefix hfol_ua with ⟨k, hk, hfol_k⟩
    have hρu_eq : ρ_u = ρ_ua.take k := followsResolver_unique hfol_u hfol_k
    have hlen_u : ρ_u.length = u.length := by rw [← hvpa_len ρ_u (hvpa_run_trans hr_u), hfol_u.2.1]
    have hlen_ua : ρ_ua.length = u.length + 1 := by rw [← hvpa_len ρ_ua (hvpa_run_trans hr_ua), hfol_ua.2.1]; simp
    have hk_eq : k = u.length := by rw [← hlen_u, hρu_eq, List.length_take_of_le hk]
    have hsp : ρ_ua = ρ_u ++ [ρ_ua[u.length]'(by omega)] := by
      have h1 := List.take_succ_eq_append_getElem (by omega : u.length < ρ_ua.length)
      rw [← hlen_ua, List.take_length] at h1; rw [hρu_eq, hk_eq]; exact h1
    rcases (PDA.isRunFrom_append _ _ _ _ _).mp (hsp ▸ hr_ua) with ⟨cm, hr1, hr2⟩
    have hcm : cm = resCfg u := P.isRunFrom_unique_end hr1 hr_u; subst hcm
    have hst : P.step (resCfg u) (ρ_ua[u.length]'(by omega)) (resCfg (u ++ [a])) :=
      (PDA.isRunFrom_singleton _ _ _ _).mp hr2
    have hlbl : (ρ_ua[u.length]'(by omega)).lbl = some a := by
      have h1 := congrArg runLabel hsp; rw [runLabel_append, hfol_ua.2.1, hfol_u.2.1] at h1
      rcases hvpa _ hst.1 with ⟨a', ha', _⟩
      have h2 : runLabel [ρ_ua[u.length]'(by omega)] = [a'] := by simp [runLabel, ha']
      rw [h2, List.append_cancel_left_eq] at h1; have : a = a' := (List.cons.inj h1).1; rw [this, ha']
    exact ⟨_, hst, hlbl⟩
  have hresCfg_final : ∀ w, P.Accepts w → P.final (resCfg w).1 := by
    intro w hw; rcases hresCfg_spec w [] (by simpa using hw) with ⟨ρ_w, hr_w, hfol_w⟩
    rcases hr w hw with ⟨ρ', c', hr', hf', hfol'⟩; have hEq := followsResolver_unique hfol_w hfol'; subst hEq
    have hcEq := P.isRunFrom_unique_end hr_w hr'; exact hcEq ▸ hf'
  have hresCfg_nil : resCfg [] = P.initConfig := by
    by_cases hex : ∃ s, P.Accepts ([] ++ s)
    · simp only [resCfg, hex, ↓reduceDIte, List.length_nil, List.take_zero, evalRunConfig]
    · simp only [resCfg, hex, ↓reduceDIte]
  rcases altEnc_properties hn with ⟨hext, hsep⟩
  -- Helper: finish from an `HDNFA S Bool` equivalent to `P` with `|S| ≤ (|Q| + |Γ| + 1)^3`!
  have hfinish : ∀ {S : Type} [Fintype S] (A : HDNFA S Bool),
      A.IsHD → (∀ w, A.Accepts w ↔ P.Accepts w) →
      Fintype.card S ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 3 →
      2 ^ ((n + 1) / 2) ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 3 := by
    intro S _ A hAHD hAeq hScard
    have hlb := hdNFA_myhill_nerode_lb A hAHD (altEnc n)
      (fun f => by rcases hext f with ⟨suf, hs⟩; exact ⟨suf, (hAeq _).mpr ((hL _).mpr hs)⟩)
      (fun f g hne => by
        rcases hsep f g hne with ⟨suf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨suf, Or.inl ⟨(hAeq _).mpr ((hL _).mpr h1), fun h => h2 ((hL _).mp ((hAeq _).mp h))⟩⟩
        · exact ⟨suf, Or.inr ⟨fun h => h1 ((hL _).mp ((hAeq _).mp h)), (hAeq _).mpr ((hL _).mpr h2)⟩⟩)
    rw [card_fin_to_bool] at hlb; exact hlb.trans hScard
  -- Case split on `part false` and `part true`: covers ALL 9 combinations in 2 unified branches!
  by_cases hno_ret : part false ≠ .ret ∧ part true ≠ .ret
  · -- Branch A (Cases 1 & 2 unified!): neither `false` nor `true` is `.ret`, so `P` NEVER pops!
    -- Therefore `(q, top) : Q × Option Γ` is a complete finite-state abstraction (`|Q|*(|Γ|+1) ≤ (|Q|+|Γ|+1)^3`)!
    let topAfter (op : StackOp Γ) : Option Γ :=
      match op with | .keepBot => none | .pushBot Z => some Z | .rep Y => some Y | .push Z _ => some Z | .pop => none
    have htop_eq : ∀ {c₁ c₂ : Config Q Γ} {τ : PDATransition Q Bool Γ},
        P.step c₁ τ c₂ → c₂.2.head? = topAfter τ.op := by
      intro c₁ c₂ τ hst; rcases hvpa τ hst.1 with ⟨a, _, hkind⟩
      have hne_ret : part a ≠ .ret := by cases a; exact hno_ret.1; exact hno_ret.2
      have h2 := congrArg List.head? (congrArg Prod.snd hst.2.2.2); cases hp : part a with
      | ret => exact absurd hp hne_ret
      | call =>
          rw [hp] at hkind
          rcases hkind with ⟨Z, _, hop⟩ | ⟨X, Z, _, hop⟩ <;> simpa [hop, StackOp.toPush, topAfter] using h2
      | internal =>
          rw [hp] at hkind; rcases hkind with ⟨htop, hop⟩ | ⟨X, _, hop⟩
          · cases hs : c₁.2 with
            | nil => simpa [hs, hop, StackOp.toPush, topAfter] using h2
            | cons _ _ => have h1 := hst.2.2.1; rw [hs, htop] at h1; simp at h1
          · simpa [hop, StackOp.toPush, topAfter] using h2
    let A : HDNFA (Q × Option Γ) Bool :=
      { init := (P.qI, none)
        trans := fun s a s' => ∃ τ, P.trans τ ∧ τ.src = s.1 ∧ τ.top = s.2 ∧ τ.lbl = some a ∧
          τ.dst = s'.1 ∧ topAfter τ.op = s'.2
        accept := fun s => P.final s.1 }
    have hAeq : ∀ w, A.Accepts w ↔ P.Accepts w := by
      intro w; constructor
      · rintro ⟨s_end, hrA, hfA⟩
        have hlift : ∀ (u : List Bool) (q : Q) (stk : List Γ) (s_f : Q × Option Γ),
            A.RunFrom (q, stk.head?) u s_f →
            ∃ ρ stk_f, P.IsRunFrom (q, stk) ρ (s_f.1, stk_f) ∧ runLabel ρ = u ∧ stk_f.head? = s_f.2 := by
          intro u; induction u with
          | nil => intro q stk s_f h; cases h; exact ⟨[], stk, rfl, rfl, rfl⟩
          | cons a u ih =>
              intro q stk s_f ⟨s₁, ⟨τ, htr, hsrc, htop, hlbl, hdst, htop'⟩, htl⟩; let stk₁ := τ.op.toPush ++ stk.tail
              have hst : P.step (q, stk) τ (s₁.1, stk₁) := ⟨htr, hsrc, htop, by simp [hdst, stk₁]⟩
              have hstk1_hd : stk₁.head? = s₁.2 := (htop_eq hst).trans htop'
              rcases ih s₁.1 stk₁ s_f (hstk1_hd ▸ htl) with ⟨ρ', stk_f, hr', hl', hhd'⟩
              exact ⟨τ :: ρ', stk_f, ⟨_, hst, hr'⟩, by simp [runLabel_cons_some _ _ a hlbl, hl'], hhd'⟩
        rcases hlift w P.qI [] s_end hrA with ⟨ρ, stk_f, hrP, hlP, _⟩; exact ⟨ρ, (s_end.1, stk_f), hrP, hlP, hfA⟩
      · rintro ⟨ρ, c_end, hrP, rfl, hfP⟩
        have hproj : ∀ {c₁ c₂ : Config Q Γ} {ρ' : List (PDATransition Q Bool Γ)},
            P.IsRunFrom c₁ ρ' c₂ → A.RunFrom (c₁.1, c₁.2.head?) (runLabel ρ') (c₂.1, c₂.2.head?) := by
          intro c₁ c₂ ρ'; induction ρ' generalizing c₁ with
          | nil => intro h; rw [h]; rfl
          | cons τ ρ' ih =>
              intro ⟨cm, hst, htl⟩; rcases hvpa τ hst.1 with ⟨a, ha, _⟩; rw [runLabel_cons_some _ _ a ha]
              exact ⟨(cm.1, cm.2.head?),
                ⟨τ, hst.1, hst.2.1, hst.2.2.1, ha, (congrArg Prod.fst hst.2.2.2).symm, (htop_eq hst).symm⟩,
                ih htl⟩
        exact ⟨(c_end.1, c_end.2.head?), hproj hrP, hfP⟩
    have hAHD : A.IsHD := by
      refine ⟨fun u => ((resCfg u).1, (resCfg u).2.head?), by simp [hresCfg_nil, PDA.initConfig, A], ?_,
        fun w hw => hresCfg_final w ((hAeq w).mp hw)⟩
      intro u a v hacc; rcases hresCfg_step u a v ((hAeq _).mp hacc) with ⟨τ, hst, hlbl⟩
      exact ⟨τ, hst.1, hst.2.1, hst.2.2.1, hlbl, (congrArg Prod.fst hst.2.2.2).symm, (htop_eq hst).symm⟩
    refine hfinish A hAHD hAeq ?_
    rw [Fintype.card_prod, Fintype.card_option]
    have h1 : Fintype.card Q ≤ Fintype.card Q + Fintype.card Γ + 1 := by omega
    have h2 : Fintype.card Γ + 1 ≤ Fintype.card Q + Fintype.card Γ + 1 := by omega
    have h3 : 1 ≤ Fintype.card Q + Fintype.card Γ + 1 := by omega
    calc Fintype.card Q * (Fintype.card Γ + 1)
        = Fintype.card Q * (Fintype.card Γ + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (Fintype.card Q + Fintype.card Γ + 1) * (Fintype.card Q + Fintype.card Γ + 1) *
            (Fintype.card Q + Fintype.card Γ + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
      _ = (Fintype.card Q + Fintype.card Γ + 1) ^ 3 := by
          rw [pow_succ, pow_succ, pow_one]
  · -- Branch B (`[GJLZ24-E4]`): some letter is `.ret`, so stack height `≤ 2` on all `InAltPairs` prefixes.
    have hret : part false = .ret ∨ part true = .ret := by
      cases h0 : part false <;> cases h1 : part true <;> simp [h0, h1] at hno_ret ⊢
    let Stk2 := Unit ⊕ Γ ⊕ (Γ × Γ)
    let decStk : Stk2 → List Γ
      | .inl () => []
      | .inr (.inl x) => [x]
      | .inr (.inr (x, y)) => [x, y]
    let encStk : List Γ → Stk2
      | [] => .inl ()
      | [x] => .inr (.inl x)
      | x :: y :: _ => .inr (.inr (x, y))
    have hdec_enc : ∀ s : List Γ, s.length ≤ 2 → decStk (encStk s) = s := by
      intro s hs; rcases s with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp [decStk, encStk] at hs ⊢
    let A : HDNFA (Q × Stk2) Bool :=
      { init := (P.qI, .inl ())
        trans := fun s a s' => ∃ τ, P.step (s.1, decStk s.2) τ (s'.1, decStk s'.2) ∧ τ.lbl = some a
        accept := fun s => P.final s.1 }
    have hAeq : ∀ w, A.Accepts w ↔ P.Accepts w := by
      intro w; constructor
      · rintro ⟨s_end, hrA, hfA⟩
        have hlift : ∀ (u : List Bool) (s s_f : Q × Stk2), A.RunFrom s u s_f →
            ∃ ρ, P.IsRunFrom (s.1, decStk s.2) ρ (s_f.1, decStk s_f.2) ∧ runLabel ρ = u := by
          intro u; induction u with
          | nil => intro s s_f h; cases h; exact ⟨[], rfl, rfl⟩
          | cons a u ih =>
              intro s s_f ⟨s₁, ⟨τ, hst, hlbl⟩, htl⟩; rcases ih s₁ s_f htl with ⟨ρ', hr', hl'⟩
              exact ⟨τ :: ρ', ⟨_, hst, hr'⟩, by simp [runLabel_cons_some _ _ a hlbl, hl']⟩
        rcases hlift w (P.qI, .inl ()) s_end hrA with ⟨ρ, hrP, hlP⟩; exact ⟨ρ, (s_end.1, decStk s_end.2), hrP, hlP, hfA⟩
      · intro hPacc; have halt_w : InAltPairs w := ((hL w).mp hPacc).1; rcases hPacc with ⟨ρ, c_end, hrP, rfl, hfP⟩
        have hproj : ∀ (k : ℕ) (hk : k ≤ ρ.length),
            let c_k := evalRunConfig P.initConfig (ρ.take k)
            A.RunFrom (P.qI, .inl ()) (runLabel (ρ.take k)) (c_k.1, encStk c_k.2) ∧ c_k.2.length ≤ 2 := by
          intro k; induction k with
          | zero => intro _; exact ⟨by simp [PDA.initConfig, encStk]; rfl, by simp [PDA.initConfig, evalRunConfig]⟩
          | succ k ih =>
              intro hk; have hk_lt : k < ρ.length := by omega
              rcases ih (by omega) with ⟨hr_k, hle_k⟩
              have htk : ρ.take (k + 1) = ρ.take k ++ [ρ[k]'hk_lt] := List.take_succ_eq_append_getElem hk_lt
              rcases P.isRunFrom_take hrP (k + 1) with ⟨c_k1, hr_k1, _⟩
              have hc_k1 : evalRunConfig P.initConfig (ρ.take (k + 1)) = c_k1 := evalRunConfig_eq_of_isRunFrom hr_k1
              rcases (PDA.isRunFrom_append _ _ _ _ _).mp (htk ▸ hr_k1) with ⟨c_k', hr_k', hr_step⟩
              have hc_k' : evalRunConfig P.initConfig (ρ.take k) = c_k' := evalRunConfig_eq_of_isRunFrom hr_k'
              have hst : P.step c_k' (ρ[k]'hk_lt) c_k1 := (PDA.isRunFrom_singleton _ _ _ _).mp hr_step
              rcases hvpa _ hst.1 with ⟨a, ha, _⟩
              have halt_k1 : InAltPairs (runLabel (ρ.take (k + 1))) := by
                have h1 := congrArg runLabel (List.take_append_drop (k + 1) ρ)
                rw [runLabel_append] at h1; exact inAltPairs_prefix (h1.symm ▸ halt_w)
              have hle_k1 : c_k1.2.length ≤ 2 := (vpa_alt_stack_le_two hvpa hret halt_k1 hr_k1 rfl).1
              have hstepA : A.trans (c_k'.1, encStk c_k'.2) a (c_k1.1, encStk c_k1.2) :=
                ⟨ρ[k]'hk_lt, by rw [hdec_enc c_k'.2 (hc_k' ▸ hle_k), hdec_enc c_k1.2 hle_k1]; exact hst, ha⟩
              refine ⟨?_, hc_k1 ▸ hle_k1⟩
              rw [hc_k1, htk, runLabel_append, show runLabel [ρ[k]'hk_lt] = [a] by simp [runLabel, ha]]
              exact A.runFrom_append (hc_k' ▸ hr_k) ⟨_, hstepA, rfl⟩
        have hfull := hproj ρ.length (le_refl _); rw [List.take_length] at hfull
        exact ⟨(c_end.1, encStk c_end.2), (evalRunConfig_eq_of_isRunFrom hrP) ▸ hfull.1, hfP⟩
    have hAHD : A.IsHD := by
      have hcfg_le2 : ∀ u suf, P.Accepts (u ++ suf) → (resCfg u).2.length ≤ 2 := by
        intro u suf hacc; rcases hresCfg_spec u suf hacc with ⟨ρ_u, hr_u, hfol_u⟩
        exact (vpa_alt_stack_le_two hvpa hret (inAltPairs_prefix ((hL _).mp hacc).1) hr_u hfol_u.2.1).1
      refine ⟨fun u => ((resCfg u).1, encStk (resCfg u).2),
        by simp [hresCfg_nil, PDA.initConfig, A, encStk], ?_,
        fun w hw => hresCfg_final w ((hAeq w).mp hw)⟩
      intro u a v hacc; have hPacc : P.Accepts (u ++ a :: v) := (hAeq _).mp hacc
      rcases hresCfg_step u a v hPacc with ⟨τ, hst, hlbl⟩
      exact ⟨τ, by rw [hdec_enc _ (hcfg_le2 u (a :: v) hPacc),
        hdec_enc _ (hcfg_le2 (u ++ [a]) v (by simpa [List.append_assoc] using hPacc))]; exact hst, hlbl⟩
    refine hfinish A hAHD hAeq ?_
    have hcardS : Fintype.card (Q × Stk2) =
        Fintype.card Q * (1 + Fintype.card Γ + Fintype.card Γ * Fintype.card Γ) := by
      simp [Stk2, Fintype.card_prod, Fintype.card_sum]; omega
    rw [hcardS]
    have hsq : 1 + Fintype.card Γ + Fintype.card Γ * Fintype.card Γ ≤
        (Fintype.card Q + Fintype.card Γ + 1) * (Fintype.card Q + Fintype.card Γ + 1) := by
      have h2 := Nat.mul_le_mul (Nat.le_add_left (Fintype.card Γ) (Fintype.card Q))
        (Nat.le_add_left (Fintype.card Γ) (Fintype.card Q))
      have h3 : (Fintype.card Q + Fintype.card Γ + 1) * (Fintype.card Q + Fintype.card Γ + 1) =
          (Fintype.card Q + Fintype.card Γ) * (Fintype.card Q + Fintype.card Γ) +
          2 * (Fintype.card Q + Fintype.card Γ) + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
    calc Fintype.card Q * (1 + Fintype.card Γ + Fintype.card Γ * Fintype.card Γ)
        ≤ (Fintype.card Q + Fintype.card Γ + 1) *
            ((Fintype.card Q + Fintype.card Γ + 1) * (Fintype.card Q + Fintype.card Γ + 1)) :=
          Nat.mul_le_mul (by omega) hsq
      _ = (Fintype.card Q + Fintype.card Γ + 1) ^ 3 := by
          rw [pow_succ, pow_succ, pow_one, Nat.mul_assoc]

/-- Control states of the `O(n)` VPA recognizing `L'_n` for any partition (`3n + 3` states). -/
inductive L'nState (n : ℕ) where
  -- Scanning alternating pairs before guessing the `n`-th bit from the end.
  | scan (prev : Option Bool) : L'nState n
  -- Counting `rem` remaining letters after guessing `true` as the `n`-th bit from the end.
  | count (prev : Option Bool) (rem : Fin n) : L'nState n
deriving DecidableEq, Repr

/-- Equivalence proving `Fintype.card (L'nState n) = 3 * n + 3`. -/
def L'nState.equiv (n : ℕ) : L'nState n ≃ Option Bool ⊕ (Option Bool × Fin n) where
  toFun | .scan p => .inl p | .count p r => .inr (p, r)
  invFun | .inl p => .scan p | .inr (p, r) => .count p r
  left_inv q := by cases q <;> rfl
  right_inv x := by rcases x with p | ⟨p, r⟩ <;> rfl

/-- Finite-type instance for `L'nState n`. -/
instance L'nState.instFintype (n : ℕ) : Fintype (L'nState n) :=
  Fintype.ofEquiv _ (L'nState.equiv n).symm

/-- VPA stack operation on `Unit` matching any `VPASymKind`. -/
def unitVPAOp (k : VPASymKind) (top : Option Unit) : StackOp Unit :=
  match k with
  | .call => StackOp.pushOn top ()
  | .ret => vpaRetOp top
  | .internal => StackOp.stay top

/-- Explicit `O(n)` VPA recognizing `L'_n` under any partition `part : Bool → VPASymKind`
(`3n + 3` states, `1` stack symbol). -/
def pdaL'n (n : ℕ) (hn : 1 ≤ n) (part : Bool → VPASymKind) : PDA (L'nState n) Bool Unit where
  qI := .scan none
  trans τ :=
    let nextPrev (p : Option Bool) (b : Bool) : Option Bool := match p with | none => some b | some _ => none
    let okBit (p : Option Bool) (b : Bool) : Prop := match p with | none => True | some x => x ≠ b
    (∃ (p : Option Bool) (b : Bool) (top : Option Unit), okBit p b ∧
      τ = ⟨.scan p, top, some b, .scan (nextPrev p b), unitVPAOp (part b) top⟩) ∨
    (∃ (p : Option Bool) (top : Option Unit), okBit p true ∧
      τ = ⟨.scan p, top, some true, .count (nextPrev p true) ⟨n - 1, by omega⟩,
        unitVPAOp (part true) top⟩) ∨
    (∃ (p : Option Bool) (r : Fin n) (hr : 0 < r.1) (b : Bool) (top : Option Unit), okBit p b ∧
      τ = ⟨.count p r, top, some b, .count (nextPrev p b) ⟨r.1 - 1, by omega⟩,
        unitVPAOp (part b) top⟩)
  wf := by
    intro τ hτ; rcases hτ with ⟨_, b, top, _, rfl⟩ | ⟨_, top, _, rfl⟩ | ⟨_, _, _, b, top, _, rfl⟩
    · cases part b with
      | call => exact StackOp.compat_pushOn top ()
      | ret => exact vpaRetOp_compat top
      | internal => exact StackOp.compat_stay top
    · cases part true with
      | call => exact StackOp.compat_pushOn top ()
      | ret => exact vpaRetOp_compat top
      | internal => exact StackOp.compat_stay top
    · cases part b with
      | call => exact StackOp.compat_pushOn top ()
      | ret => exact vpaRetOp_compat top
      | internal => exact StackOp.compat_stay top
  final
    | .count _ r => r.1 = 0
    | _ => False

/-- **`Lemma 6.3` (Exponential VPA vs HD-VPA Succinctness, GJLZ24):** For every `n ≥ 1` and every
VPA partition `part`, `L'_n` is recognized by a VPA of size `(3n + 3, 1) = O(n)`, while every
HD-VPA recognizing `L'_n` satisfies `2 ^ ((n + 1) / 2) ≤ (|Q| + |Γ| + 1) ^ 3`. -/
theorem gjlz24_lemma_6_3 {n : ℕ} (hn : 1 ≤ n) (part : Bool → VPASymKind) :
    (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q Bool Γ),
      P.IsVPA part ∧ (∀ w, P.Accepts w ↔ langL'n n w) ∧
      Fintype.card Q = 3 * n + 3 ∧ Fintype.card Γ = 1) ∧
    (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] (P : PDA Q Bool Γ),
      P.IsHDVPA part → (∀ w, P.Accepts w ↔ langL'n n w) →
      2 ^ ((n + 1) / 2) ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 3) := by
  refine ⟨?_, fun _ _ _ _ P hHD hL => gjlz24_lemma_6_5 hn part P hHD hL⟩
  let P := pdaL'n n hn part
  have hvpa : P.IsVPA part := by
    intro τ hτ; rcases hτ with ⟨_, b, top, _, rfl⟩ | ⟨_, top, _, rfl⟩ | ⟨_, _, _, b, top, _, rfl⟩
    all_goals
      refine ⟨_, rfl, ?_⟩
      cases part _ <;> cases top <;> simp [unitVPAOp, StackOp.pushOn, vpaRetOp, StackOp.stay]
  -- Helper predicate `InAltFrom p u`: `u` extends an alternating-pair prefix with pending `p`.
  let InAltFrom : Option Bool → List Bool → Prop
    | none, u => InAltPairs u
    | some x, u => match u with | [] => True | b :: rest => x ≠ b ∧ InAltPairs rest
  have halt_step : ∀ (p : Option Bool) (b : Bool) (u' : List Bool),
      InAltFrom p (b :: u') ↔
        (match p with | none => True | some x => x ≠ b) ∧
        InAltFrom (match p with | none => some b | some _ => none) u' := fun p b u' => by
    cases p with
    | none => cases u' <;> simp [InAltFrom, InAltPairs]
    | some x => simp [InAltFrom]
  have hcnt : ∀ (rval : ℕ) (hr : rval < n) (p : Option Bool) (s : List Unit) (u : List Bool),
      (∃ ρ c, P.IsRunFrom (.count p ⟨rval, hr⟩, s) ρ c ∧ runLabel ρ = u ∧ P.final c.1) ↔
      (InAltFrom p u ∧ u.length = rval) := by
    intro rval; induction rval with
    | zero =>
        intro hr p s u; constructor
        · rintro ⟨ρ, c, hrP, rfl, hf⟩; cases ρ with
          | nil => exact ⟨by cases p <;> trivial, rfl⟩
          | cons τ _ =>
              rcases hrP with ⟨_, hst, _⟩
              rcases hst.1 with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, r', hr', _, _, _, rfl⟩
              all_goals try (have h := hst.2.1; cases h)
              have hsrc := hst.2.1; cases hsrc; dsimp at hr'; omega
        · rintro ⟨_, hlen⟩; have hu : u = [] := List.eq_nil_of_length_eq_zero hlen; subst hu
          exact ⟨[], (.count p ⟨0, hr⟩, s), rfl, rfl, by simp [P, pdaL'n]⟩
    | succ rval ih =>
        intro hr p s u; cases u with
        | nil =>
            simp only [List.length_nil, Nat.zero_ne_add_one, and_false, iff_false]; rintro ⟨ρ, c, hrP, hl, hf⟩
            cases ρ with
            | nil => simp only [PDA.isRunFrom_nil] at hrP; rw [← hrP] at hf; simp [P, pdaL'n] at hf
            | cons τ _ => rcases hrP with ⟨_, hst, _⟩; rcases hvpa τ hst.1 with ⟨a, ha, _⟩; simp [runLabel, ha] at hl
        | cons b u' =>
            let p' : Option Bool := match p with | none => some b | some _ => none
            rw [halt_step, List.length_cons, Nat.add_right_cancel_iff]; constructor
            · rintro ⟨ρ, c, hrP, hl, hf⟩; cases ρ with
              | nil =>
                  simp only [PDA.isRunFrom_nil] at hrP; rw [← hrP] at hf; exact False.elim (by simp [P, pdaL'n] at hf)
              | cons τ ρ' =>
                  rcases hrP with ⟨c₁, hst, htl⟩
                  rcases hst.1 with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨p0, r0, hr0, b0, top0, hok, rfl⟩
                  all_goals try (have h := hst.2.1; cases h)
                  have hsrc := hst.2.1; cases hsrc
                  dsimp only [runLabel] at hl; rcases List.cons.inj hl with ⟨hb0, hl'⟩; subst hb0
                  have hc1 : c₁ = (.count p' ⟨rval, by omega⟩, (unitVPAOp (part b0) top0).toPush ++ s.tail) := hst.2.2.2
                  rcases (ih (by omega) p' _ u').mp ⟨ρ', c, hc1 ▸ htl, hl', hf⟩ with ⟨ha', hlen'⟩
                  exact ⟨⟨hok, ha'⟩, hlen'⟩
            · rintro ⟨⟨hok, ha'⟩, hlen'⟩
              rcases (ih (by omega) p' ((unitVPAOp (part b) s.head?).toPush ++ s.tail) u').mpr ⟨ha', hlen'⟩ with
                ⟨ρ', c, hr', hl', hf'⟩
              let τ : PDATransition (L'nState n) Bool Unit :=
                ⟨.count p ⟨rval + 1, hr⟩, s.head?, some b, .count p' ⟨rval, by omega⟩,
                  unitVPAOp (part b) s.head?⟩
              have hst : P.step (.count p ⟨rval + 1, hr⟩, s) τ
                  (.count p' ⟨rval, by omega⟩, (unitVPAOp (part b) s.head?).toPush ++ s.tail) :=
                ⟨Or.inr (Or.inr ⟨p, ⟨rval + 1, hr⟩, Nat.succ_pos _, b, s.head?, hok, rfl⟩), rfl, rfl, rfl⟩
              exact ⟨τ :: ρ', c, ⟨_, hst, hr'⟩, by simp [τ, hl'], hf'⟩
  have hscan : ∀ (u : List Bool) (p : Option Bool) (s : List Unit),
      (∃ ρ c, P.IsRunFrom (.scan p, s) ρ c ∧ runLabel ρ = u ∧ P.final c.1) ↔
      (InAltFrom p u ∧ ∃ u₁ v, u = u₁ ++ [true] ++ v ∧ v.length = n - 1) := by
    intro u; induction u with
    | nil =>
        intro p s; constructor
        · rintro ⟨ρ, c, hrP, hl, hf⟩; cases ρ with
          | nil => simp only [PDA.isRunFrom_nil] at hrP; rw [← hrP] at hf; simp [P, pdaL'n] at hf
          | cons τ _ => rcases hrP with ⟨_, hst, _⟩; rcases hvpa τ hst.1 with ⟨a, ha, _⟩; simp [runLabel, ha] at hl
        · rintro ⟨_, u₁, _, h, _⟩; cases u₁ <;> simp at h
    | cons b u' ih =>
        intro p s; let p' : Option Bool := match p with | none => some b | some _ => none
        rw [halt_step]; constructor
        · rintro ⟨ρ, c, hrP, hl, hf⟩; cases ρ with
          | nil => simp only [PDA.isRunFrom_nil] at hrP; rw [← hrP] at hf; simp [P, pdaL'n] at hf
          | cons τ ρ' =>
              rcases hrP with ⟨c₁, hst, htl⟩
              rcases hst.1 with ⟨p0, b0, top0, hok, rfl⟩ | ⟨p0, top0, hok, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
              all_goals try (have h := hst.2.1; cases h)
              · have hsrc := hst.2.1; cases hsrc
                dsimp only [runLabel] at hl; rcases List.cons.inj hl with ⟨hb0, hl'⟩; subst hb0
                have hc1 : c₁ = (.scan p', (unitVPAOp (part b0) top0).toPush ++ s.tail) := hst.2.2.2
                rcases (ih p' _).mp ⟨ρ', c, hc1 ▸ htl, hl', hf⟩ with ⟨ha', u₁, v, rfl, hv⟩
                exact ⟨⟨hok, ha'⟩, b0 :: u₁, v, rfl, hv⟩
              · have hsrc := hst.2.1; cases hsrc
                dsimp only [runLabel] at hl; rcases List.cons.inj hl with ⟨hb, hl'⟩; subst hb
                have hc1 : c₁ = (.count p' ⟨n - 1, by omega⟩, (unitVPAOp (part true) top0).toPush ++ s.tail) :=
                  hst.2.2.2
                rcases (hcnt (n - 1) (by omega) p' _ u').mp ⟨ρ', c, hc1 ▸ htl, hl', hf⟩ with ⟨ha', hlen'⟩
                exact ⟨⟨hok, ha'⟩, [], u', rfl, hlen'⟩
        · rintro ⟨⟨hok, ha'⟩, u₁, v, heq, hv⟩; cases u₁ with
          | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨hb_eq, hu_eq⟩; subst hb_eq; subst hu_eq
              rcases (hcnt (n - 1) (by omega) p' ((unitVPAOp (part true) s.head?).toPush ++ s.tail) u').mpr
                ⟨ha', hv⟩ with ⟨ρ', c, hr', hl', hf'⟩
              let τ : PDATransition (L'nState n) Bool Unit :=
                ⟨.scan p, s.head?, some true, .count p' ⟨n - 1, by omega⟩, unitVPAOp (part true) s.head?⟩
              have hst : P.step (.scan p, s) τ
                  (.count p' ⟨n - 1, by omega⟩, (unitVPAOp (part true) s.head?).toPush ++ s.tail) :=
                ⟨Or.inr (Or.inl ⟨p, s.head?, hok, rfl⟩), rfl, rfl, rfl⟩
              exact ⟨τ :: ρ', c, ⟨_, hst, hr'⟩, by simp [τ, hl'], hf'⟩
          | cons x u₁' =>
              simp only [List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨hb_eq, hu_eq⟩; subst hb_eq; subst hu_eq
              rcases (ih p' ((unitVPAOp (part b) s.head?).toPush ++ s.tail)).mpr ⟨ha', u₁', v, rfl, hv⟩ with
                ⟨ρ', c, hr', hl', hf'⟩
              let τ : PDATransition (L'nState n) Bool Unit :=
                ⟨.scan p, s.head?, some b, .scan p', unitVPAOp (part b) s.head?⟩
              have hst : P.step (.scan p, s) τ
                  (.scan p', (unitVPAOp (part b) s.head?).toPush ++ s.tail) :=
                ⟨Or.inl ⟨p, b, s.head?, hok, rfl⟩, rfl, rfl, rfl⟩
              exact ⟨τ :: ρ', c, ⟨_, hst, hr'⟩, by simp [τ, hl'], hf'⟩
  refine ⟨L'nState n, Unit, inferInstance, inferInstance, inferInstance, inferInstance, P, hvpa, ?_,
    by rw [Fintype.card_congr (L'nState.equiv n)]; simp; omega, by simp⟩
  intro w; rw [langL'n, langLn_iff hn]; exact hscan w none []

/-- **`Theorem 6.1` (Exponential Succinctness Hierarchy for VPA, HD-VPA, and DVPA, GJLZ24):**
Combines `Lemmas 6.2` and `6.3` for every `n ≥ 1`. -/
theorem gjlz24_theorem_6_1 {n : ℕ} (hn : 1 ≤ n) :
    ((∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (P : PDA Q CounterSym Γ),
      P.IsHDVPA counterVPAPart ∧ (∀ w, P.Accepts w ↔ langC'n n w) ∧
      Fintype.card Q = 9 * n + 11 ∧ Fintype.card Γ = 4) ∧
    (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
      (part : CounterSym → VPASymKind) (D : PDA Q CounterSym Γ),
      D.IsDVPA part → (∀ w, D.Accepts w ↔ langC'n n w) →
      2 ^ (n - 1) ≤ (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1))) ∧
    (∀ part : Bool → VPASymKind,
      (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (P : PDA Q Bool Γ),
        P.IsVPA part ∧ (∀ w, P.Accepts w ↔ langL'n n w) ∧
        Fintype.card Q = 3 * n + 3 ∧ Fintype.card Γ = 1) ∧
      (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] (P : PDA Q Bool Γ),
        P.IsHDVPA part → (∀ w, P.Accepts w ↔ langL'n n w) →
        2 ^ ((n + 1) / 2) ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 3)) :=
  ⟨gjlz24_lemma_6_2 hn, fun part => gjlz24_lemma_6_3 hn part⟩


/-! ## Section 4: Non-Closure of `HD-CFL` (`Section 7`, `Theorem 7.2`) -/

/-- Language concatenation `L₁ · L₂ = {u ++ v | u ∈ L₁, v ∈ L₂}`. -/
def langConcat {α : Type} (L₁ L₂ : List α → Prop) (w : List α) : Prop :=
  ∃ u v, L₁ u ∧ L₂ v ∧ w = u ++ v

/-- Kleene star `L*` (inductive closure under finite concatenation). -/
inductive LangStar {α : Type} (L : List α → Prop) : List α → Prop
  -- Empty word `ε ∈ L*`.
  | nil : LangStar L []
  -- Prepend one factor `u ∈ L` to `v ∈ L*`.
  | cons {u v : List α} : L u → LangStar L v → LangStar L (u ++ v)

/-- Monoid homomorphism image `h(L) = {(u.map h).flatten | u ∈ L}`. -/
def langHom {α β : Type} (h : α → List β) (L : List α → Prop) (w : List β) : Prop :=
  ∃ u, L u ∧ w = (u.map h).flatten

/-- `L₃ = {a^n b^n c^m | n, m ≥ 0}` over `{a, b, c}` (intersection witness 1 in Theorem 7.2). -/
def langAnBnCm (w : List Ogden68.Alpha3) : Prop :=
  ∃ n m : ℕ, w = Ogden68.word3 n n m

/-- `L₄ = {a^m b^n c^n | m, n ≥ 0}` over `{a, b, c}` (intersection witness 2 in Theorem 7.2). -/
def langAmBnCn (w : List Ogden68.Alpha3) : Prop :=
  ∃ m n : ℕ, w = Ogden68.word3 m n n

/-- `L₅ = {c a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0}` over `{a, b, c}` (witness for homomorphism,
concatenation, Kleene star, and via regular filters also union in Theorem 7.2). -/
def langL5 (w : List Ogden68.Alpha3) : Prop :=
  (∃ n : ℕ, w = .c :: List.replicate n .a ++ List.replicate n .b) ∨
  (∃ n : ℕ, w = List.replicate n .a ++ List.replicate (2 * n) .b)

/-- `L₃ = {a^n b^n c^m | n, m ≥ 0} ∈ DCFL ⊆ HD-CFL`. -/
theorem langAnBnCm_isHDCFL : IsHDCFL langAnBnCm := by
  apply gjlz24_lemma_3_1_dcfl_subset_hdcfl
  let P : PDA (Fin 4) Ogden68.Alpha3 Unit :=
    { qI := 0
      trans := fun τ =>
        τ = ⟨0, none, some .a, 1, .pushBot ()⟩ ∨ τ = ⟨0, none, some .c, 3, .keepBot⟩ ∨
        τ = ⟨1, some (), some .a, 1, .push () ()⟩ ∨ τ = ⟨1, some (), some .b, 2, .pop⟩ ∨
        τ = ⟨2, some (), some .b, 2, .pop⟩ ∨ τ = ⟨2, none, none, 3, .keepBot⟩ ∨
        τ = ⟨3, none, some .c, 3, .keepBot⟩
      wf := fun _ h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      final q := q = 0 ∨ q = 3 }
  have hdet : P.IsDeterministic :=
    ⟨fun _ _ h₁ h₂ hs ht hl => by
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs ht hl ⊢,
     fun _ _ h₁ h₂ hs ht hl => by
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs ht hl ⊢⟩
  have h3 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (c : Config (Fin 4) Unit),
      P.IsRunFrom (3, []) ρ c → P.final c.1 → ∃ m, runLabel ρ = List.replicate m .c := by
    intro ρ; induction ρ with
    | nil => intro _ _ _; exact ⟨0, rfl⟩
    | cons τ ρ ih =>
        intro c ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        rcases ih c (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨m, hm⟩
        exact ⟨m + 1, by simp [List.replicate_succ, hm]⟩
  have h2 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 4) Unit),
      P.IsRunFrom (2, List.replicate k ()) ρ c → P.final c.1 →
      ∃ m, runLabel ρ = List.replicate k .b ++ List.replicate m .c := by
    intro ρ; induction ρ with
    | nil => intro _ c hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h <;> cases h
    | cons τ ρ ih =>
        intro k c ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        · cases k with | zero => have h := hst.2.2.1; simp at h | succ k' =>
            rcases ih k' c (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨m, hm⟩
            exact ⟨m, by simp [List.replicate_succ, hm]⟩
        · cases k with | succ _ => have h := hst.2.2.1; simp [List.replicate_succ] at h | zero =>
            rcases h3 ρ c (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨m, hm⟩
            exact ⟨m, by simpa [runLabel] using hm⟩
  have h1 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 4) Unit),
      1 ≤ k → P.IsRunFrom (1, List.replicate k ()) ρ c → P.final c.1 →
      ∃ i m, runLabel ρ = List.replicate i .a ++ List.replicate (k + i) .b ++ List.replicate m .c := by
    intro ρ; induction ρ with
    | nil => intro _ _ _ hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h <;> cases h
    | cons τ ρ ih =>
        intro k c hk ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        · cases k with | zero => omega | succ k' =>
            rcases ih (k' + 2) c (by omega)
              (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, m, hm⟩
            exact ⟨i + 1, m, by rw [show k' + 1 + (i + 1) = k' + 2 + i by omega]; simp [List.replicate_succ, hm]⟩
        · cases k with | zero => omega | succ k' =>
            rcases h2 ρ k' c (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨m, hm⟩
            exact ⟨0, m, by simp [List.replicate_succ, hm]⟩
  have hc_run : ∀ m, ∃ ρ, P.IsRunFrom (3, []) ρ (3, []) ∧ runLabel ρ = List.replicate m .c := by
    intro m; induction m with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ m ih => rcases ih with ⟨ρ, hr, hl⟩; exact ⟨⟨3, none, some .c, 3, .keepBot⟩ :: ρ,
        ⟨(3, []), ⟨by simp [P], rfl, rfl, rfl⟩, hr⟩, by simp [List.replicate_succ, hl]⟩
  have hb_run : ∀ k, ∃ ρ, P.IsRunFrom (2, List.replicate k ()) ρ (3, []) ∧ runLabel ρ = List.replicate k .b := by
    intro k; induction k with
    | zero => exact ⟨[⟨2, none, none, 3, .keepBot⟩], (PDA.isRunFrom_singleton ..).mpr ⟨by simp [P], rfl, rfl, rfl⟩, rfl⟩
    | succ k ih => rcases ih with ⟨ρ, hr, hl⟩; exact ⟨⟨2, some (), some .b, 2, .pop⟩ :: ρ,
        ⟨(2, List.replicate k ()), ⟨by simp [P], rfl, by simp [List.replicate_succ],
          by simp [List.replicate_succ, StackOp.toPush]⟩, hr⟩, by simp [List.replicate_succ, hl]⟩
  have ha_run : ∀ i k, 1 ≤ k → ∃ ρ, P.IsRunFrom (1, List.replicate k ()) ρ (1, List.replicate (k + i) ()) ∧
      runLabel ρ = List.replicate i .a := by
    intro i; induction i with
    | zero => intro k _; exact ⟨[], rfl, rfl⟩
    | succ i ih =>
        intro k hk; cases k with | zero => omega | succ k' =>
        rcases ih (k' + 2) (by omega) with ⟨ρ, hr, hl⟩
        refine ⟨⟨1, some (), some .a, 1, .push () ()⟩ :: ρ,
          ⟨(1, List.replicate (k' + 2) ()), ⟨by simp [P], rfl, by simp [List.replicate_succ],
            by simp [List.replicate_succ, StackOp.toPush]⟩, ?_⟩, by simp [List.replicate_succ, hl]⟩
        simpa [show k' + 2 + i = k' + 1 + (i + 1) by omega] using hr
  refine ⟨Fin 4, Unit, inferInstance, inferInstance, inferInstance, inferInstance, P, hdet, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, c, hr, rfl, hf⟩; cases ρ with
    | nil => exact ⟨0, 0, rfl⟩
    | cons τ ρ =>
        rcases hr with ⟨c₁, hst, htl⟩
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        · rcases h1 ρ 1 c (le_refl 1)
            (by simpa [P, PDA.initConfig, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, m, hm⟩
          exact ⟨i + 1, m, by simp [Ogden68.word3, List.replicate_succ, hm, Nat.add_comm]⟩
        · rcases h3 ρ c (by simpa [P, PDA.initConfig, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨m, hm⟩
          exact ⟨0, m + 1, by simp [Ogden68.word3, List.replicate_succ, hm]⟩
  · rintro ⟨n, m, rfl⟩; cases n with
    | zero => cases m with
      | zero => exact ⟨[], (0, []), rfl, rfl, Or.inl rfl⟩
      | succ m' => rcases hc_run m' with ⟨ρc, hrc, hlc⟩; exact ⟨⟨0, none, some .c, 3, .keepBot⟩ :: ρc, (3, []),
          ⟨_, ⟨by simp [P], rfl, rfl, rfl⟩, hrc⟩, by simp [Ogden68.word3, List.replicate_succ, hlc], Or.inr rfl⟩
    | succ n' =>
        rcases ha_run n' 1 (le_refl 1) with ⟨ρa, hra, hla⟩
        rcases hb_run n' with ⟨ρb, hrb, hlb⟩; rcases hc_run m with ⟨ρc, hrc, hlc⟩
        have hst0 : P.step (0, []) ⟨0, none, some .a, 1, .pushBot ()⟩ (1, [()]) := ⟨by simp [P], rfl, rfl, rfl⟩
        have hstb : P.step (1, List.replicate (1 + n') ()) ⟨1, some (), some .b, 2, .pop⟩ (2, List.replicate n' ()) :=
          ⟨by simp [P], rfl, by rw [Nat.add_comm]; simp [List.replicate_succ],
            by rw [Nat.add_comm]; simp [List.replicate_succ, StackOp.toPush]⟩
        have hfull : P.IsRun _ (3, []) :=
          (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
            (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, (PDA.isRunFrom_append _ _ _ _ _).mpr
              ⟨_, (PDA.isRunFrom_singleton _ _ _ _).mpr hst0, hra⟩,
              (PDA.isRunFrom_singleton _ _ _ _).mpr hstb⟩, hrb⟩, hrc⟩
        exact ⟨_, (3, []), hfull,
          by simp [Ogden68.word3, List.replicate_succ, hla, hlb, hlc, List.append_assoc], Or.inr rfl⟩

/-- `L₄ = {a^m b^n c^n | m, n ≥ 0} ∈ DCFL ⊆ HD-CFL`. -/
theorem langAmBnCn_isHDCFL : IsHDCFL langAmBnCn := by
  apply gjlz24_lemma_3_1_dcfl_subset_hdcfl
  let P : PDA (Fin 4) Ogden68.Alpha3 Unit :=
    { qI := 0
      trans := fun τ =>
        τ = ⟨0, none, some .a, 0, .keepBot⟩ ∨ τ = ⟨0, none, some .b, 1, .pushBot ()⟩ ∨
        τ = ⟨1, some (), some .b, 1, .push () ()⟩ ∨ τ = ⟨1, some (), some .c, 2, .pop⟩ ∨
        τ = ⟨2, some (), some .c, 2, .pop⟩ ∨ τ = ⟨2, none, none, 3, .keepBot⟩
      wf := fun _ h => by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      final q := q = 0 ∨ q = 3 }
  have hdet : P.IsDeterministic :=
    ⟨fun _ _ h₁ h₂ hs ht hl => by
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs ht hl ⊢,
     fun _ _ h₁ h₂ hs ht hl => by
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs ht hl ⊢⟩
  have h3 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (c : Config (Fin 4) Unit),
      P.IsRunFrom (3, []) ρ c → runLabel ρ = [] := fun ρ c hr => by
    cases ρ with
    | nil => rfl
    | cons τ _ =>
        rcases hr with ⟨_, hst, _⟩; rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> (have h := hst.2.1; cases h)
  have h2 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 4) Unit),
      P.IsRunFrom (2, List.replicate k ()) ρ c → P.final c.1 → runLabel ρ = List.replicate k .c := by
    intro ρ; induction ρ with
    | nil => intro _ c hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h <;> cases h
    | cons τ ρ ih =>
        intro k c ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        · cases k with | zero => have h := hst.2.2.1; simp at h | succ k' =>
            simp [List.replicate_succ,
              ih k' c (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf]
        · cases k with | succ _ => have h := hst.2.2.1; simp [List.replicate_succ] at h | zero =>
            simpa [runLabel] using h3 ρ c (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl)
  have h1 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 4) Unit),
      1 ≤ k → P.IsRunFrom (1, List.replicate k ()) ρ c → P.final c.1 →
      ∃ i, runLabel ρ = List.replicate i .b ++ List.replicate (k + i) .c := by
    intro ρ; induction ρ with
    | nil => intro _ _ _ hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h <;> cases h
    | cons τ ρ ih =>
        intro k c hk ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        · cases k with | zero => omega | succ k' =>
            rcases ih (k' + 2) c (by omega)
              (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, hm⟩
            exact ⟨i + 1, by rw [show k' + 1 + (i + 1) = k' + 2 + i by omega]; simp [List.replicate_succ, hm]⟩
        · cases k with | zero => omega | succ k' =>
            exact ⟨0, by
              simp [List.replicate_succ,
                h2 ρ k' c (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf]⟩
  have h0 : ∀ (ρ : List (PDATransition (Fin 4) Ogden68.Alpha3 Unit)) (c : Config (Fin 4) Unit),
      P.IsRunFrom (0, []) ρ c → P.final c.1 → langAmBnCn (runLabel ρ) := by
    intro ρ; induction ρ with
    | nil => intro _ _ _; exact ⟨0, 0, rfl⟩
    | cons τ ρ ih =>
        intro c ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl <;> try (have h := hst.2.1; cases h)
        · rcases ih c (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨m, n, hm⟩
          exact ⟨m + 1, n, by simp [Ogden68.word3, List.replicate_succ, hm]⟩
        · rcases h1 ρ 1 c (le_refl 1) (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, hm⟩
          exact ⟨0, i + 1, by simp [Ogden68.word3, List.replicate_succ, hm, Nat.add_comm]⟩
  have ha_run : ∀ m, ∃ ρ, P.IsRunFrom (0, []) ρ (0, []) ∧ runLabel ρ = List.replicate m .a := by
    intro m; induction m with
    | zero => exact ⟨[], rfl, rfl⟩
    | succ m ih => rcases ih with ⟨ρ, hr, hl⟩; exact ⟨⟨0, none, some .a, 0, .keepBot⟩ :: ρ,
        ⟨(0, []), ⟨by simp [P], rfl, rfl, rfl⟩, hr⟩, by simp [List.replicate_succ, hl]⟩
  have hb_run : ∀ i k, 1 ≤ k → ∃ ρ, P.IsRunFrom (1, List.replicate k ()) ρ (1, List.replicate (k + i) ()) ∧
      runLabel ρ = List.replicate i .b := by
    intro i; induction i with
    | zero => intro k _; exact ⟨[], rfl, rfl⟩
    | succ i ih =>
        intro k hk; cases k with | zero => omega | succ k' =>
        rcases ih (k' + 2) (by omega) with ⟨ρ, hr, hl⟩
        refine ⟨⟨1, some (), some .b, 1, .push () ()⟩ :: ρ,
          ⟨(1, List.replicate (k' + 2) ()), ⟨by simp [P], rfl, by simp [List.replicate_succ],
            by simp [List.replicate_succ, StackOp.toPush]⟩, ?_⟩, by simp [List.replicate_succ, hl]⟩
        simpa [show k' + 2 + i = k' + 1 + (i + 1) by omega] using hr
  have hc_run : ∀ k, ∃ ρ, P.IsRunFrom (2, List.replicate k ()) ρ (3, []) ∧ runLabel ρ = List.replicate k .c := by
    intro k; induction k with
    | zero => exact ⟨[⟨2, none, none, 3, .keepBot⟩], (PDA.isRunFrom_singleton ..).mpr ⟨by simp [P], rfl, rfl, rfl⟩, rfl⟩
    | succ k ih => rcases ih with ⟨ρ, hr, hl⟩; exact ⟨⟨2, some (), some .c, 2, .pop⟩ :: ρ,
        ⟨(2, List.replicate k ()), ⟨by simp [P], rfl, by simp [List.replicate_succ],
          by simp [List.replicate_succ, StackOp.toPush]⟩, hr⟩, by simp [List.replicate_succ, hl]⟩
  refine ⟨Fin 4, Unit, inferInstance, inferInstance, inferInstance, inferInstance, P, hdet, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, c, hr, rfl, hf⟩; exact h0 ρ c hr hf
  · rintro ⟨m, n, rfl⟩; rcases ha_run m with ⟨ρa, hra, hla⟩; cases n with
    | zero => exact ⟨ρa, (0, []), hra, by simp [Ogden68.word3, hla], Or.inl rfl⟩
    | succ n' =>
        rcases hb_run n' 1 (le_refl 1) with ⟨ρb, hrb, hlb⟩; rcases hc_run n' with ⟨ρc, hrc, hlc⟩
        have hst0 : P.step (0, []) ⟨0, none, some .b, 1, .pushBot ()⟩ (1, [()]) := ⟨by simp [P], rfl, rfl, rfl⟩
        have hstc : P.step (1, List.replicate (1 + n') ()) ⟨1, some (), some .c, 2, .pop⟩ (2, List.replicate n' ()) :=
          ⟨by simp [P], rfl, by rw [Nat.add_comm]; simp [List.replicate_succ],
            by rw [Nat.add_comm]; simp [List.replicate_succ, StackOp.toPush]⟩
        have hfull : P.IsRun _ (3, []) :=
          (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_,
            (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, (PDA.isRunFrom_append _ _ _ _ _).mpr
              ⟨_, hra, (PDA.isRunFrom_singleton _ _ _ _).mpr hst0⟩, hrb⟩,
            (PDA.isRunFrom_singleton _ _ _ _).mpr hstc⟩, hrc⟩
        exact ⟨_, (3, []), hfull,
          by simp [Ogden68.word3, List.replicate_succ, hla, hlb, hlc, List.append_assoc], Or.inr rfl⟩

/-- `L₅ = {c a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0} ∈ DCFL ⊆ HD-CFL`. -/
theorem langL5_isHDCFL : IsHDCFL langL5 := by
  apply gjlz24_lemma_3_1_dcfl_subset_hdcfl
  let P : PDA (Fin 8) Ogden68.Alpha3 Unit :=
    { qI := 0
      trans := fun τ =>
        τ = ⟨0, none, some .c, 1, .keepBot⟩ ∨ τ = ⟨0, none, some .a, 4, .pushBot ()⟩ ∨
        τ = ⟨1, none, some .a, 2, .pushBot ()⟩ ∨
        τ = ⟨2, some (), some .a, 2, .push () ()⟩ ∨ τ = ⟨2, some (), some .b, 3, .pop⟩ ∨
        τ = ⟨3, some (), some .b, 3, .pop⟩ ∨ τ = ⟨3, none, none, 7, .keepBot⟩ ∨
        τ = ⟨4, some (), some .a, 4, .push () ()⟩ ∨ τ = ⟨4, some (), some .b, 5, .rep ()⟩ ∨
        τ = ⟨5, some (), some .b, 6, .pop⟩ ∨ τ = ⟨6, some (), some .b, 5, .rep ()⟩ ∨
        τ = ⟨6, none, none, 7, .keepBot⟩
      wf _ h := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      final q := q = 0 ∨ q = 1 ∨ q = 7 }
  have hdet : P.IsDeterministic :=
    ⟨fun _ _ h₁ h₂ hs ht hl => by
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs ht hl ⊢,
     fun _ _ h₁ h₂ hs ht hl => by
        rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hs ht hl ⊢⟩
  have h7 : ∀ (ρ : List (PDATransition (Fin 8) Ogden68.Alpha3 Unit)) (c : Config (Fin 8) Unit),
      P.IsRunFrom (7, []) ρ c → runLabel ρ = [] := fun ρ c hr => by
    cases ρ with
    | nil => rfl
    | cons τ _ =>
        rcases hr with ⟨_, hst, _⟩
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          (have h := hst.2.1; cases h)
  have h3 : ∀ (ρ : List (PDATransition (Fin 8) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 8) Unit),
      P.IsRunFrom (3, List.replicate k ()) ρ c → P.final c.1 → runLabel ρ = List.replicate k .b := by
    intro ρ; induction ρ with
    | nil => intro _ c hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h | h <;> cases h
    | cons τ ρ ih =>
        intro k c ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (have h := hst.2.1; cases h)
        · cases k with | zero => have h := hst.2.2.1; simp at h | succ k' =>
            simp [List.replicate_succ,
              ih k' c (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf]
        · cases k with | succ _ => have h := hst.2.2.1; simp [List.replicate_succ] at h | zero =>
            simpa [runLabel] using h7 ρ c (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl)
  have h2 : ∀ (ρ : List (PDATransition (Fin 8) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 8) Unit),
      1 ≤ k → P.IsRunFrom (2, List.replicate k ()) ρ c → P.final c.1 →
      ∃ i, runLabel ρ = List.replicate i .a ++ List.replicate (k + i) .b := by
    intro ρ; induction ρ with
    | nil => intro _ _ _ hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h | h <;> cases h
    | cons τ ρ ih =>
        intro k c hk ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (have h := hst.2.1; cases h)
        · cases k with | zero => omega | succ k' =>
            rcases ih (k' + 2) c (by omega)
              (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, hm⟩
            exact ⟨i + 1, by rw [show k' + 1 + (i + 1) = k' + 2 + i by omega]; simp [List.replicate_succ, hm]⟩
        · cases k with | zero => omega | succ k' =>
            exact ⟨0, by
              simp [List.replicate_succ,
                h3 ρ k' c (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf]⟩
  have h56 : ∀ (ρ : List (PDATransition (Fin 8) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 8) Unit),
      (P.IsRunFrom (6, List.replicate k ()) ρ c → P.final c.1 → runLabel ρ = List.replicate (2 * k) .b) ∧
      (1 ≤ k → P.IsRunFrom (5, List.replicate k ()) ρ c →
        P.final c.1 → runLabel ρ = List.replicate (2 * k - 1) .b) := by
    intro ρ; induction ρ with
    | nil =>
        intro _ c; constructor
        · intro hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h | h <;> cases h
        · intro _ hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h | h <;> cases h
    | cons τ ρ ih =>
        intro k c; constructor
        · intro ⟨c₁, hst, htl⟩ hf
          rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            try (have h := hst.2.1; cases h)
          · cases k with | zero => have h := hst.2.2.1; simp at h | succ k' =>
              have h5 := (ih (k' + 1) c).2 (Nat.succ_pos _)
                (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf
              rw [show 2 * (k' + 1) = (2 * (k' + 1) - 1) + 1 by omega]; simp [List.replicate_succ, h5]
          · cases k with | succ _ => have h := hst.2.2.1; simp [List.replicate_succ] at h | zero =>
              simpa [runLabel] using h7 ρ c (by simpa [StackOp.toPush] using hst.2.2.2 ▸ htl)
        · intro hk ⟨c₁, hst, htl⟩ hf
          rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            try (have h := hst.2.1; cases h)
          cases k with | zero => omega | succ k' =>
            have h6 := (ih k' c).1 (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf
            rw [show 2 * (k' + 1) - 1 = 2 * k' + 1 by omega]; simp [List.replicate_succ, h6]
  have h4 : ∀ (ρ : List (PDATransition (Fin 8) Ogden68.Alpha3 Unit)) (k : ℕ) (c : Config (Fin 8) Unit),
      1 ≤ k → P.IsRunFrom (4, List.replicate k ()) ρ c → P.final c.1 →
      ∃ i, runLabel ρ = List.replicate i .a ++ List.replicate (2 * (k + i)) .b := by
    intro ρ; induction ρ with
    | nil => intro _ _ _ hr hf; rw [PDA.isRunFrom_nil] at hr; subst hr; rcases hf with h | h | h <;> cases h
    | cons τ ρ ih =>
        intro k c hk ⟨c₁, hst, htl⟩ hf
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (have h := hst.2.1; cases h)
        · cases k with | zero => omega | succ k' =>
            rcases ih (k' + 2) c (by omega)
              (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, hm⟩
            exact ⟨i + 1, by rw [show k' + 1 + (i + 1) = k' + 2 + i by omega]; simp [List.replicate_succ, hm]⟩
        · cases k with | zero => omega | succ k' =>
            have h5 := (h56 ρ (k' + 1) c).2 (Nat.succ_pos _)
              (by simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2 ▸ htl) hf
            exact ⟨0, by rw [show 2 * (k' + 1 + 0) = (2 * (k' + 1) - 1) + 1 by omega]; simp [List.replicate_succ, h5]⟩
  have hpush : ∀ (q : Fin 8), (q = 2 ∨ q = 4) → ∀ i k, 1 ≤ k →
      ∃ ρ, P.IsRunFrom (q, List.replicate k ()) ρ (q, List.replicate (k + i) ()) ∧
        runLabel ρ = List.replicate i .a := by
    intro q hq i; induction i with
    | zero => intro k _; exact ⟨[], rfl, rfl⟩
    | succ i ih =>
        intro k hk; cases k with | zero => omega | succ k' =>
        rcases ih (k' + 2) (by omega) with ⟨ρ, hr, hl⟩
        have htr : P.trans ⟨q, some (), some .a, q, .push () ()⟩ := by rcases hq with rfl | rfl <;> simp [P]
        refine ⟨⟨q, some (), some .a, q, .push () ()⟩ :: ρ,
          ⟨(q, List.replicate (k' + 2) ()), ⟨htr, rfl, by simp [List.replicate_succ],
            by simp [List.replicate_succ, StackOp.toPush]⟩, ?_⟩, by simp [List.replicate_succ, hl]⟩
        simpa [show k' + 2 + i = k' + 1 + (i + 1) by omega] using hr
  have hpop1 : ∀ k, ∃ ρ, P.IsRunFrom (3, List.replicate k ()) ρ (7, []) ∧ runLabel ρ = List.replicate k .b := by
    intro k; induction k with
    | zero => exact ⟨[⟨3, none, none, 7, .keepBot⟩], (PDA.isRunFrom_singleton ..).mpr ⟨by simp [P], rfl, rfl, rfl⟩, rfl⟩
    | succ k ih => rcases ih with ⟨ρ, hr, hl⟩; exact ⟨⟨3, some (), some .b, 3, .pop⟩ :: ρ,
        ⟨(3, List.replicate k ()), ⟨by simp [P], rfl, by simp [List.replicate_succ],
          by simp [List.replicate_succ, StackOp.toPush]⟩, hr⟩, by simp [List.replicate_succ, hl]⟩
  have hpop2 : ∀ k, ∃ ρ, P.IsRunFrom (6, List.replicate k ()) ρ (7, []) ∧ runLabel ρ = List.replicate (2 * k) .b := by
    intro k; induction k with
    | zero => exact ⟨[⟨6, none, none, 7, .keepBot⟩], (PDA.isRunFrom_singleton ..).mpr ⟨by simp [P], rfl, rfl, rfl⟩, rfl⟩
    | succ k ih =>
        rcases ih with ⟨ρ, hr, hl⟩
        have hs1 : P.step (6, List.replicate (k + 1) ())
            ⟨6, some (), some .b, 5, .rep ()⟩ (5, List.replicate (k + 1) ()) :=
          ⟨by simp [P], rfl, by simp [List.replicate_succ], by simp [List.replicate_succ, StackOp.toPush]⟩
        have hs2 : P.step (5, List.replicate (k + 1) ()) ⟨5, some (), some .b, 6, .pop⟩ (6, List.replicate k ()) :=
          ⟨by simp [P], rfl, by simp [List.replicate_succ], by simp [List.replicate_succ, StackOp.toPush]⟩
        exact ⟨⟨6, some (), some .b, 5, .rep ()⟩ :: ⟨5, some (), some .b, 6, .pop⟩ :: ρ, ⟨_, hs1, ⟨_, hs2, hr⟩⟩,
          by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]; simp [List.replicate_succ, hl]⟩
  refine ⟨Fin 8, Unit, inferInstance, inferInstance, inferInstance, inferInstance, P, hdet, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨ρ, c, hr, rfl, hf⟩; cases ρ with
    | nil => exact Or.inr ⟨0, rfl⟩
    | cons τ ρ =>
        rcases hr with ⟨c₁, hst, htl⟩
        rcases hst.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          try (have h := hst.2.1; cases h)
        · have hc1 : c₁ = (1, []) := by simpa [P, PDA.initConfig, StackOp.toPush] using hst.2.2.2
          cases ρ with
          | nil => exact Or.inl ⟨0, rfl⟩
          | cons τ' ρ' =>
              rcases hc1 ▸ htl with ⟨c₂, hst', htl'⟩
              rcases hst'.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                try (have h := hst'.2.1; cases h)
              rcases h2 ρ' 1 c (le_refl 1) (by simpa [StackOp.toPush] using hst'.2.2.2 ▸ htl') hf with ⟨i, hm⟩
              exact Or.inl ⟨i + 1, by simp [List.replicate_succ, hm, Nat.add_comm]⟩
        · rcases h4 ρ 1 c (le_refl 1)
            (by simpa [P, PDA.initConfig, StackOp.toPush] using hst.2.2.2 ▸ htl) hf with ⟨i, hm⟩
          exact Or.inr ⟨i + 1, by simp [List.replicate_succ, hm, Nat.add_comm]⟩
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · cases n with
      | zero => exact ⟨[⟨0, none, some .c, 1, .keepBot⟩], (1, []),
          (PDA.isRunFrom_singleton _ _ _ _).mpr ⟨by simp [P], rfl, rfl, rfl⟩, rfl, Or.inr (Or.inl rfl)⟩
      | succ n' =>
          rcases hpush 2 (Or.inl rfl) n' 1 (le_refl 1) with ⟨ρa, hra, hla⟩; rcases hpop1 n' with ⟨ρb, hrb, hlb⟩
          have hs0 : P.step (0, []) ⟨0, none, some .c, 1, .keepBot⟩ (1, []) := ⟨by simp [P], rfl, rfl, rfl⟩
          have hs1 : P.step (1, []) ⟨1, none, some .a, 2, .pushBot ()⟩ (2, [()]) := ⟨by simp [P], rfl, rfl, rfl⟩
          have hsb : P.step (2, List.replicate (1 + n') ()) ⟨2, some (), some .b, 3, .pop⟩ (3, List.replicate n' ()) :=
            ⟨by simp [P], rfl, by rw [Nat.add_comm]; simp [List.replicate_succ],
              by rw [Nat.add_comm]; simp [List.replicate_succ, StackOp.toPush]⟩
          have hfull : P.IsRun _ (7, []) :=
            (PDA.isRunFrom_append ..).mpr ⟨_, (PDA.isRunFrom_append ..).mpr ⟨_, (PDA.isRunFrom_append ..).mpr
              ⟨_, (PDA.isRunFrom_append ..).mpr ⟨_, (PDA.isRunFrom_singleton ..).mpr hs0,
                (PDA.isRunFrom_singleton ..).mpr hs1⟩, hra⟩, (PDA.isRunFrom_singleton ..).mpr hsb⟩, hrb⟩
          exact ⟨_, (7, []), hfull, by simp [List.replicate_succ, hla, hlb, List.append_assoc], Or.inr (Or.inr rfl)⟩
    · cases n with
      | zero => exact ⟨[], (0, []), rfl, rfl, Or.inl rfl⟩
      | succ n' =>
          rcases hpush 4 (Or.inr rfl) n' 1 (le_refl 1) with ⟨ρa, hra, hla⟩; rcases hpop2 n' with ⟨ρb, hrb, hlb⟩
          have hs0 : P.step (0, []) ⟨0, none, some .a, 4, .pushBot ()⟩ (4, [()]) := ⟨by simp [P], rfl, rfl, rfl⟩
          have hsb1 : P.step (4, List.replicate (1 + n') ())
              ⟨4, some (), some .b, 5, .rep ()⟩ (5, List.replicate (1 + n') ()) :=
            ⟨by simp [P], rfl, by rw [Nat.add_comm]; simp [List.replicate_succ],
              by rw [Nat.add_comm]; simp [List.replicate_succ, StackOp.toPush]⟩
          have hsb2 : P.step (5, List.replicate (1 + n') ()) ⟨5, some (), some .b, 6, .pop⟩ (6, List.replicate n' ()) :=
            ⟨by simp [P], rfl, by rw [Nat.add_comm]; simp [List.replicate_succ],
              by rw [Nat.add_comm]; simp [List.replicate_succ, StackOp.toPush]⟩
          have hfull : P.IsRun _ (7, []) :=
            (PDA.isRunFrom_append ..).mpr ⟨_, (PDA.isRunFrom_append ..).mpr ⟨_, (PDA.isRunFrom_append ..).mpr
              ⟨_, (PDA.isRunFrom_singleton ..).mpr hs0, hra⟩, (PDA.isRunFrom_append ..).mpr
                ⟨_, (PDA.isRunFrom_singleton ..).mpr hsb1, (PDA.isRunFrom_singleton ..).mpr hsb2⟩⟩, hrb⟩
          exact ⟨_, (7, []), hfull, by
            rw [show 2 * (n' + 1) = 2 * n' + 1 + 1 by omega]
            simp [List.replicate_succ, hla, hlb, List.append_assoc], Or.inr (Or.inr rfl)⟩

/-- **`Theorem 7.2` (Non-Closure of `HD-CFL`, GJLZ24, `[GJLZ24-P2-5]`):** `HD-CFL` is NOT closed
under union, intersection, complementation, set difference, concatenation, Kleene star, or
homomorphisms. -/
theorem gjlz24_theorem_7_2 :
    (∃ L₁ L₂ : List AlphaAB → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (fun w => L₁ w ∨ L₂ w)) ∧
    (∃ L₁ L₂ : List Ogden68.Alpha3 → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (fun w => L₁ w ∧ L₂ w)) ∧
    (∃ L : List AlphaB2 → Prop, IsHDCFL L ∧ ¬ IsHDCFL (fun w => ¬ L w)) ∧
    (∃ L₁ L₂ : List AlphaB2 → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (fun w => L₁ w ∧ ¬ L₂ w)) ∧
    (∃ L₁ L₂ : List Ogden68.Alpha3 → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (langConcat L₁ L₂)) ∧
    (∃ L : List Ogden68.Alpha3 → Prop, IsHDCFL L ∧ ¬ IsHDCFL (LangStar L)) ∧
    (∃ (h : Ogden68.Alpha3 → List AlphaAB) (L : List Ogden68.Alpha3 → Prop),
      IsHDCFL L ∧ ¬ IsHDCFL (langHom h L)) := by
  let dfaAb : RS59DFA (Fin 3) Ogden68.Alpha3 :=
    { start := 0
      step := fun q s => match q.1, s with
        | 0, .a => 0 | 0, .b => 1 | 1, .b => 1 | _, _ => 2
      accept := fun q => q = 0 || q = 1 }
  let dfaCAb : RS59DFA (Fin 4) Ogden68.Alpha3 :=
    { start := 0
      step := fun q s => match q.1, s with
        | 0, .c => 1 | 1, .a => 1 | 1, .b => 2 | 2, .b => 2 | _, _ => 3
      accept := fun q => q = 1 || q = 2 }
  have hdfa_ab_gen : ∀ {S : Type} (D : RS59DFA S Ogden68.Alpha3) (qA qB qDead : S),
      D.accept qA = true → D.accept qB = true → D.accept qDead = false →
      D.step qA .a = qA → D.step qA .b = qB → D.step qA .c = qDead →
      D.step qB .a = qDead → D.step qB .b = qB → D.step qB .c = qDead →
      (∀ s, D.step qDead s = qDead) →
      ∀ w, (D.evalFrom qDead w = qDead) ∧
        (D.accept (D.evalFrom qB w) = true ↔ ∃ j, w = List.replicate j .b) ∧
        (D.accept (D.evalFrom qA w) = true ↔ ∃ i j, w = List.replicate i .a ++ List.replicate j .b) := by
    intro S D qA qB qDead hA hB hD hAa hAb hAc hBa hBb hBc hDd w; induction w with
    | nil => exact ⟨rfl, ⟨fun _ => ⟨0, rfl⟩, fun _ => hB⟩, ⟨fun _ => ⟨0, 0, rfl⟩, fun _ => hA⟩⟩
    | cons s w ih =>
        refine ⟨by simp only [RS59DFA.evalFrom_cons, hDd, ih.1], ?_, ?_⟩
        · cases s with
          | a =>
              simp only [RS59DFA.evalFrom_cons, hBa, ih.1, hD]
              exact ⟨(by intro h; cases h), fun ⟨j, hj⟩ => by cases j <;> simp [List.replicate_succ] at hj⟩
          | b =>
              simp only [RS59DFA.evalFrom_cons, hBb, ih.2.1]
              exact ⟨fun ⟨j, hj⟩ => ⟨j + 1, by simp [List.replicate_succ, hj]⟩,
                fun ⟨j, hj⟩ => by
                  cases j with | zero => simp at hj | succ j' => exact ⟨j', by simpa [List.replicate_succ] using hj⟩⟩
          | c =>
              simp only [RS59DFA.evalFrom_cons, hBc, ih.1, hD]
              exact ⟨(by intro h; cases h), fun ⟨j, hj⟩ => by cases j <;> simp [List.replicate_succ] at hj⟩
        · cases s with
          | a =>
              simp only [RS59DFA.evalFrom_cons, hAa, ih.2.2]
              exact ⟨fun ⟨i, j, h⟩ => ⟨i + 1, j, by simp [List.replicate_succ, h]⟩,
                fun ⟨i, j, h⟩ => by
                  cases i with
                  | zero => cases j <;> simp [List.replicate_succ] at h
                  | succ i' => exact ⟨i', j, by simpa [List.replicate_succ] using h⟩⟩
          | b =>
              simp only [RS59DFA.evalFrom_cons, hAb, ih.2.1]
              exact ⟨fun ⟨j, h⟩ => ⟨0, j + 1, by simp [List.replicate_succ, h]⟩,
                fun ⟨i, j, h⟩ => by
                  cases i with
                  | succ _ => simp [List.replicate_succ] at h
                  | zero =>
                      cases j with | zero => simp at h | succ j' => exact ⟨j', by simpa [List.replicate_succ] using h⟩⟩
          | c =>
              simp only [RS59DFA.evalFrom_cons, hAc, ih.1, hD]
              exact ⟨(by intro h; cases h), fun ⟨i, j, h⟩ => by cases i <;> cases j <;> simp [List.replicate_succ] at h⟩
  have hdfaAb : ∀ w, dfaAb.accepts w ↔ ∃ i j, w = List.replicate i .a ++ List.replicate j .b := fun w =>
    (hdfa_ab_gen dfaAb 0 1 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s => by cases s <;> rfl) w).2.2
  have hdfaCAb : ∀ w, dfaCAb.accepts w ↔ ∃ i j, w = .c :: List.replicate i .a ++ List.replicate j .b := by
    have haux := hdfa_ab_gen dfaCAb 1 2 3 rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun s => by cases s <;> rfl)
    intro w; cases w with
    | nil => exact ⟨(by intro h; cases h), fun ⟨_, _, h⟩ => by cases h⟩
    | cons s w => cases s with
      | a =>
          change dfaCAb.accept (dfaCAb.evalFrom 3 w) = true ↔ _; rw [(haux w).1]
          exact ⟨(by intro h; cases h), fun ⟨_, _, h⟩ => by cases h⟩
      | b =>
          change dfaCAb.accept (dfaCAb.evalFrom 3 w) = true ↔ _; rw [(haux w).1]
          exact ⟨(by intro h; cases h), fun ⟨_, _, h⟩ => by cases h⟩
      | c =>
          change dfaCAb.accept (dfaCAb.evalFrom 1 w) = true ↔ _; rw [(haux w).2.2]
          exact ⟨fun ⟨i, j, h⟩ => ⟨i, j, congrArg (.c :: ·) h⟩, fun ⟨i, j, h⟩ => ⟨i, j, (List.cons.inj h).2⟩⟩
  let langAnBn : List AlphaAB → Prop := fun w => ∃ n, w = List.replicate n .a ++ List.replicate n .b
  let langAnB2n : List AlphaAB → Prop := fun w => ∃ n, w = List.replicate n .a ++ List.replicate (2 * n) .b
  have hAnBn_hd : IsHDCFL langAnBn := by
    apply stripPrefix_hdcfl [.c] ⟨0, rfl⟩
    have h1 := (gjlz24_theorem_7_1.1 langL5_isHDCFL dfaCAb).2.1
    have heq : (fun w => langL5 w ∧ dfaCAb.accepts w) = (fun w => ∃ u, langAnBn u ∧ w = [.c] ++ u.map embAB) := by
      funext w; apply propext; rw [hdfaCAb]; constructor
      · rintro ⟨⟨n, rfl⟩ | ⟨n, rfl⟩, _, _, hcab⟩
        · exact ⟨List.replicate n .a ++ List.replicate n .b, ⟨n, rfl⟩, by simp [embAB]⟩
        · cases n <;> simp [List.replicate_succ] at hcab
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨Or.inl ⟨n, by simp [embAB]⟩, n, n, by simp [embAB]⟩
    exact heq ▸ h1
  have hAnB2n_hd : IsHDCFL langAnB2n := by
    apply stripPrefix_hdcfl [] ⟨0, rfl⟩
    have h1 := (gjlz24_theorem_7_1.1 langL5_isHDCFL dfaAb).2.1
    have heq : (fun w => langL5 w ∧ dfaAb.accepts w) = (fun w => ∃ u, langAnB2n u ∧ w = [] ++ u.map embAB) := by
      funext w; apply propext; rw [hdfaAb]; constructor
      · rintro ⟨⟨n, rfl⟩ | ⟨n, rfl⟩, i, j, hab⟩
        · cases i <;> cases j <;> simp [List.replicate_succ] at hab
        · exact ⟨List.replicate n .a ++ List.replicate (2 * n) .b, ⟨n, rfl⟩, by simp [embAB]⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨Or.inr ⟨n, by simp [embAB]⟩, n, 2 * n, by simp [embAB]⟩
    exact heq ▸ h1
  have hCStar_hd : IsHDCFL (fun w : List Ogden68.Alpha3 => ∃ k, w = List.replicate k .c) := by
    apply gjlz24_lemma_3_1_dcfl_subset_hdcfl
    let P : PDA Unit Ogden68.Alpha3 Unit :=
      { qI := (), trans := fun τ => τ = ⟨(), none, some .c, (), .keepBot⟩,
        wf := fun _ h => by subst h; trivial, final := fun _ => True }
    refine ⟨Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance, P,
      ⟨fun _ _ h1 h2 _ _ _ => h1.trans h2.symm, fun _ _ h1 _ _ _ hl => by subst h1; cases hl⟩, fun w => ⟨?_, ?_⟩⟩
    · rintro ⟨ρ, _, hr, rfl, _⟩; induction ρ with
      | nil => exact ⟨0, rfl⟩
      | cons τ ρ ih =>
          rcases hr with ⟨c₁, hst, htl⟩; have hτ : τ = ⟨(), none, some .c, (), .keepBot⟩ := hst.1; subst hτ
          have hc1 : c₁ = P.initConfig := by simpa [P, PDA.initConfig, StackOp.toPush] using hst.2.2.2
          rw [hc1] at htl; rcases ih htl with ⟨k, hk⟩; exact ⟨k + 1, by simp [List.replicate_succ, hk]⟩
    · rintro ⟨k, rfl⟩; induction k with
      | zero => exact ⟨[], ((), []), rfl, rfl, trivial⟩
      | succ k ih => rcases ih with ⟨ρ, c, hr, hl, hf⟩; exact ⟨⟨(), none, some .c, (), .keepBot⟩ :: ρ, c,
          ⟨_, ⟨rfl, rfl, rfl, rfl⟩, hr⟩, by simp [List.replicate_succ, hl], hf⟩
  have hAllB2_hd : IsHDCFL (fun _ : List AlphaB2 => True) := by
    let D : RS59DFA Unit AlphaB2 := { start := (), step := fun _ _ => (), accept := fun _ => true }
    have h1 := (gjlz24_theorem_7_1.1 gjlz24_lemma_4_2 D).1
    have heq : (fun w : List AlphaB2 => langB2 w ∨ D.accepts w) = fun _ => True := by
      funext w; apply propext; exact ⟨fun _ => trivial, fun _ => Or.inr rfl⟩
    exact heq ▸ h1
  have hno_cUnion : ¬ IsHDCFL (fun w : List Ogden68.Alpha3 =>
      ∃ u, langAnBnUnionAnB2n u ∧ w = [.c] ++ u.map embAB) :=
    fun h => gjlz24_lemma_4_4 (stripPrefix_hdcfl [.c] (Or.inl ⟨0, rfl⟩) h)
  have hallb_of_after_b : ∀ (p q : List Ogden68.Alpha3) (i j : ℕ),
      .b ∈ p → p ++ q = List.replicate i .a ++ List.replicate j .b →
      q = List.replicate q.length .b := by
    intro p q i j hbp heq
    have hrs : Ogden68.RankSorted Ogden68.Alpha3.rank (p ++ q) :=
      heq ▸ (by simpa [Ogden68.word3] using Ogden68.word3_rankSorted i j 0)
    have hqb : ∀ y ∈ q, y = .b := fun y hy => by
      have hr := ((Ogden68.rankSorted_append_iff _ _ _).mp hrs).2.2 .b hbp y hy
      have hnc : y ≠ .c := fun hcy => by
        have hm : Ogden68.Alpha3.c ∈ List.replicate i .a ++ List.replicate j .b :=
          heq ▸ List.mem_append_right _ (hcy ▸ hy)
        simp at hm
      cases y <;> first | rfl | exact absurd rfl hnc | simp [Ogden68.Alpha3.rank] at hr
    exact List.ext_getElem (by simp) fun idx h1 _ => by simp [hqb _ (List.getElem_mem h1)]
  refine ⟨⟨langAnBn, langAnB2n, hAnBn_hd, hAnB2n_hd, gjlz24_lemma_4_4⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨langAnBnCm, langAmBnCn, langAnBnCm_isHDCFL, langAmBnCn_isHDCFL, fun h => ?_⟩
    have heq : (fun w => langAnBnCm w ∧ langAmBnCn w) = Ogden68.L_anbncn := by
      funext w; apply propext; constructor
      · rintro ⟨⟨n, m, rfl⟩, ⟨m', n', heq⟩⟩
        have h1 := Ogden68.word3_counts n n m; have h2 := Ogden68.word3_counts m' n' n'
        have ha := congrArg (List.count Ogden68.Alpha3.a) heq; have hb := congrArg (List.count Ogden68.Alpha3.b) heq
        have hc := congrArg (List.count Ogden68.Alpha3.c) heq
        rw [h1.1, h2.1] at ha; rw [h1.2.1, h2.2.1] at hb; rw [h1.2.2, h2.2.2] at hc
        exact ⟨n, by rw [show m = n by omega]⟩
      · rintro ⟨n, rfl⟩; exact ⟨⟨n, n, rfl⟩, ⟨n, n, rfl⟩⟩
    exact Ogden68.not_isCFL_anbncn (isPDA_CFL_imp_ogden_isCFL (gjlz24_lemma_3_1_hdcfl_subset_cfl (heq ▸ h)))
  · exact ⟨langB2, gjlz24_lemma_4_2, fun h => gjlz24_lemma_4_3 (gjlz24_lemma_3_1_hdcfl_subset_cfl h)⟩
  · refine ⟨fun _ => True, langB2, hAllB2_hd, gjlz24_lemma_4_2, fun h => ?_⟩
    have heq : (fun w : List AlphaB2 => True ∧ ¬ langB2 w) = (fun w => ¬ langB2 w) := by funext w; simp
    exact gjlz24_lemma_4_3 (gjlz24_lemma_3_1_hdcfl_subset_cfl (heq ▸ h))
  · refine ⟨fun w => ∃ k, w = List.replicate k .c, langL5, hCStar_hd, langL5_isHDCFL, fun h => hno_cUnion ?_⟩
    have h1 := (gjlz24_theorem_7_1.1 h dfaCAb).2.1
    have heq : (fun w => langConcat (fun w => ∃ k, w = List.replicate k .c) langL5 w ∧ dfaCAb.accepts w) =
        (fun w => ∃ u, langAnBnUnionAnB2n u ∧ w = [.c] ++ u.map embAB) := by
      funext w; apply propext; rw [hdfaCAb]; constructor
      · rintro ⟨⟨_, _, ⟨k, rfl⟩, hv, rfl⟩, i, j, hcab⟩; cases k with
        | zero =>
            rcases hv with ⟨n, rfl⟩ | ⟨n, rfl⟩
            · exact ⟨List.replicate n .a ++ List.replicate n .b, Or.inl ⟨n, rfl⟩, by simp [embAB]⟩
            · cases n <;> simp [List.replicate_succ] at hcab
        | succ k' =>
            cases k' with
            | zero =>
                rcases hv with ⟨n, rfl⟩ | ⟨n, rfl⟩
                · simp only [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append,
                    List.cons.injEq, true_and] at hcab
                  have hc : Ogden68.Alpha3.c ∈ List.replicate i .a ++ List.replicate j .b := hcab ▸ List.mem_cons_self
                  simp at hc
                · exact ⟨List.replicate n .a ++ List.replicate (2 * n) .b, Or.inr ⟨n, rfl⟩, by simp [embAB]⟩
            | succ _ =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at hcab
                have hc : Ogden68.Alpha3.c ∈ List.replicate i .a ++ List.replicate j .b := hcab ▸ List.mem_cons_self
                simp at hc
      · rintro ⟨_, ⟨n, rfl⟩ | ⟨n, rfl⟩, rfl⟩
        · exact ⟨⟨[], _, ⟨0, rfl⟩, Or.inl ⟨n, by simp [embAB]⟩, rfl⟩, n, n, by simp [embAB]⟩
        · exact ⟨⟨[.c], _, ⟨1, rfl⟩, Or.inr ⟨n, by simp [embAB]⟩, rfl⟩, n, 2 * n, by simp [embAB]⟩
    exact heq ▸ h1
  · refine ⟨langL5, langL5_isHDCFL, fun h => hno_cUnion ?_⟩
    have h1 := (gjlz24_theorem_7_1.1 h dfaCAb).2.1
    have hstar_ab : ∀ w, LangStar langL5 w → (∃ i j, w = List.replicate i .a ++ List.replicate j .b) →
        ∃ n, w = List.replicate n .a ++ List.replicate (2 * n) .b := by
      intro w hst; induction hst with
      | nil => intro _; exact ⟨0, rfl⟩
      | @cons u v hu hv ih =>
          rintro ⟨i, j, heq⟩; rcases hu with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · cases i <;> cases j <;> simp [List.replicate_succ] at heq
          · cases n with | zero => exact ih ⟨i, j, by simpa using heq⟩ | succ n' =>
            cases v with | nil => exact ⟨n' + 1, by simp⟩ | cons x v' =>
              have hbv := hallb_of_after_b _ (x :: v') i j
                (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)) heq
              rcases ih ⟨0, (x :: v').length, hbv⟩ with ⟨m, hm⟩
              cases m with | zero => simp at hm | succ m' =>
                have ha : Ogden68.Alpha3.a ∈ List.replicate (x :: v').length .b :=
                  hbv ▸ hm ▸ List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
                simp at ha
    have hstar_cab : ∀ w, LangStar langL5 w → (∃ i j, w = .c :: List.replicate i .a ++ List.replicate j .b) →
        ∃ u, langAnBnUnionAnB2n u ∧ w = [.c] ++ u.map embAB := by
      intro w hst; induction hst with
      | nil => rintro ⟨_, _, h⟩; cases h
      | @cons u v hu hv ih =>
          rintro ⟨i, j, heq⟩; rcases hu with ⟨n, rfl⟩ | ⟨n, rfl⟩
          · cases n with
            | zero =>
                rcases hstar_ab v hv ⟨i, j, (List.cons.inj heq).2⟩ with ⟨m, rfl⟩
                exact ⟨List.replicate m .a ++ List.replicate (2 * m) .b, Or.inr ⟨m, rfl⟩, by simp [embAB]⟩
            | succ n' => cases v with
              | nil =>
                  exact ⟨List.replicate (n' + 1) .a ++ List.replicate (n' + 1) .b,
                    Or.inl ⟨n' + 1, rfl⟩, by simp [embAB]⟩
              | cons x v' =>
                  have hrest : (List.replicate (n' + 1) .a ++ List.replicate (n' + 1) .b) ++ (x :: v') =
                      List.replicate i .a ++ List.replicate j .b := by
                    simpa [List.cons_append, List.append_assoc] using (List.cons.inj heq).2
                  have hbv := hallb_of_after_b _ (x :: v') i j
                    (List.mem_append_right _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)) hrest
                  rcases hstar_ab (x :: v') hv ⟨0, (x :: v').length, hbv⟩ with ⟨m, hm⟩
                  cases m with | zero => simp at hm | succ m' =>
                    have ha : Ogden68.Alpha3.a ∈ List.replicate (x :: v').length .b :=
                      hbv ▸ hm ▸ List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)
                    simp at ha
          · cases n with | zero => exact ih ⟨i, j, by simpa using heq⟩ | succ _ => simp [List.replicate_succ] at heq
    have heq : (fun w => LangStar langL5 w ∧ dfaCAb.accepts w) =
        (fun w => ∃ u, langAnBnUnionAnB2n u ∧ w = [.c] ++ u.map embAB) := by
      funext w; apply propext; rw [hdfaCAb]; constructor
      · rintro ⟨hst, hcab⟩; exact hstar_cab w hst hcab
      · rintro ⟨_, ⟨n, rfl⟩ | ⟨n, rfl⟩, rfl⟩
        · exact ⟨by simpa using LangStar.cons (Or.inl ⟨n, by simp [embAB]⟩) LangStar.nil, n, n, by simp [embAB]⟩
        · have hv2 : LangStar langL5 ((List.replicate n AlphaAB.a ++ List.replicate (2 * n) AlphaAB.b).map embAB) := by
            simpa using LangStar.cons (Or.inr ⟨n, by simp [embAB]⟩) LangStar.nil
          exact ⟨by simpa using LangStar.cons (Or.inl ⟨0, rfl⟩) hv2, n, 2 * n, by simp [embAB]⟩
    exact heq ▸ h1
  · let hom : Ogden68.Alpha3 → List AlphaAB | .a => [.a] | .b => [.b] | .c => []
    refine ⟨hom, langL5, langL5_isHDCFL, fun h => gjlz24_lemma_4_4 ?_⟩
    have heq : langHom hom langL5 = langAnBnUnionAnB2n := by
      funext w; apply propext; constructor
      · rintro ⟨_, ⟨n, rfl⟩ | ⟨n, rfl⟩, rfl⟩
        · exact Or.inl ⟨n, by simp [hom]⟩
        · exact Or.inr ⟨n, by simp [hom]⟩
      · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
        · exact ⟨.c :: List.replicate n .a ++ List.replicate n .b, Or.inl ⟨n, rfl⟩, by simp [hom]⟩
        · exact ⟨List.replicate n .a ++ List.replicate (2 * n) .b, Or.inr ⟨n, rfl⟩, by simp [hom]⟩
    exact heq ▸ h


/-! ## Section 5: Scope Record, Boundary Controls, and Master Expressiveness Atlas -/

/-- Formal scope record for the GJLZ24 mechanization (`Secs 2, 3.1, 4, 5, 6.1, 7`). -/
structure GJLZ24ScopeRecord where
  -- Inclusion chain `DCFL ⊊ HD-CFL ⊊ CFL` (`Theorem 4.1`, `Lemmas 3.1, 4.2, 4.3, 4.4`).
  expressivenessChain : Prop
  -- Incomparability of `uCFL` and `HD-CFL` (`Theorem 4.5`, `Lemmas 4.6, 4.7`).
  ambiguityIncomparability : Prop
  -- Exponential HD-PDA vs DPDA & double-exponential PDA vs HD-PDA succinctness (`Theorem 5.1`).
  pdaSuccinctness : Prop
  -- Exponential VPA vs HD-VPA vs DVPA succinctness (`Theorem 6.1`, `Remark 6.4`).
  vpaSuccinctness : Prop
  -- Regular closure (`Theorem 7.1`) and 7-operation non-closure (`Theorem 7.2`).
  closureProperties : Prop

/-- Concrete boundary control 1 (`[GJLZ24-E2]`): `n = 3, |Q| = 1, |Γ| = 0` achieves tight equality
`2^(3 - 1) = 4 = (|Q| + 1)^2 * (|Γ| + 1)` in `Claim 5.4`, ruling out `(n)`-exponent sharpening. -/
theorem gjlz24_control_claim_5_4_tight : 2 ^ (3 - 1) = (1 + 1) ^ 2 * (0 + 1) := by decide

/-- Concrete boundary control 2 (`[GJLZ24-E4]`): alternating-pair filter accepts odd-length
`[false, true, false]` (`010 ∈ (01+10)*(ε+0+1)`) and rejects `[false, true, true, true]` (`0111`). -/
theorem gjlz24_control_inAltPairs :
    InAltPairs [false, true, false] ∧ ¬ InAltPairs [false, true, true, true] := by
  exact ⟨⟨by decide, trivial⟩, fun ⟨_, h, _⟩ => h rfl⟩

/-- Concrete boundary control 3 (`[GJLZ24-P2-2]`): all-zero words `0^m` never belong to `L_n` (`n ≥ 1`). -/
theorem gjlz24_control_zeros_not_in_langLn {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ¬ langLn n (List.replicate m false) := by
  intro ⟨hle, hget⟩; rw [List.length_replicate] at hle hget
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_replicate] at hget
  exact Bool.noConfusion (Option.some.inj hget)

/-- Concrete boundary control 4 (`[GJLZ24-P2-4]`): `counterWord 1` (without `#`) is accepted by
`pdaCn 1` immediately at the check-phase entry state with zero trailing `ε`. -/
theorem gjlz24_control_counterWord_accepted : (pdaCn 1 (le_refl 1)).Accepts (counterWord 1) := by
  rw [(pdaCn_spec (le_refl 1)).2]; intro h; have := congrArg List.length h; simp [counterWord_length] at this

/-- **Master GJLZ24 Expressiveness, Ambiguity, Succinctness, and Closure Atlas:** combines
`Theorems 4.1, 4.5, 5.1, 6.1, 7.1, 7.2`, `Lemmas 3.1, 4.2–4.4, 4.6–4.7, 5.2–5.3, 5.5–5.6, 6.2–6.3, 6.5`,
`Claim 5.4`, and `Remark 6.4` for Guha–Jecker–Lehtinen–Zimmermann (*LMCS* 20(1):3, 2024;
*MFCS* 2021) with zero sorrys, zero black-box assumptions, and zero direct `Mathlib` imports in the
atlas module. -/
theorem gjlz24_hd_pda_expressiveness_atlas :
    ((∀ {α : Type} [Fintype α] [DecidableEq α] {L : List α → Prop}, IsDCFL L → IsHDCFL L) ∧
      (∀ {α : Type} {L : List α → Prop}, IsHDCFL L → IsPDA_CFL L) ∧
      (IsHDCFL langB2 ∧ ¬ IsDCFL langB2) ∧
      (IsPDA_CFL langAnBnUnionAnB2n ∧ ¬ IsHDCFL langAnBnUnionAnB2n)) ∧
    ((Ogden68.IsUnambiguousCFL langAnBnUnionAnB2n ∧ ¬ IsHDCFL langAnBnUnionAnB2n) ∧
      (IsHDCFL langB ∧ Ogden68.IsInherentlyAmbiguous langB)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (P : PDA Q CounterSym Γ),
        (∃ r : Resolver Q CounterSym Γ, IsResolver P r) ∧ (∀ w, P.Accepts w ↔ langCn n w) ∧
        Fintype.card Q = 9 * n + 12 ∧ Fintype.card Γ = 3) ∧
      (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
        (D : PDA Q CounterSym Γ),
        D.IsDeterministic → (∀ w, D.Accepts w ↔ langCn n w) →
        2 ^ (n - 1) ≤ (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1)) ∧
      (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (P : PDA Q Bool Γ),
        (∀ w, P.Accepts w ↔ langLn n w) ∧
        Fintype.card Q ≤ 3 * Nat.log 2 n + 6 ∧ Fintype.card Γ = 2) ∧
      (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] (P : PDA Q Bool Γ),
        (∃ r : Resolver Q Bool Γ, IsResolver P r) → (∀ w, P.Accepts w ↔ langLn n w) →
        2 ^ (n - 1) ≤ n * (Fintype.card Q * (Fintype.card Γ + 1)))) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      ((∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
        (P : PDA Q CounterSym Γ),
        P.IsHDVPA counterVPAPart ∧ (∀ w, P.Accepts w ↔ langC'n n w) ∧
        Fintype.card Q = 9 * n + 11 ∧ Fintype.card Γ = 4) ∧
      (∀ (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
        (part : CounterSym → VPASymKind) (D : PDA Q CounterSym Γ),
        D.IsDVPA part → (∀ w, D.Accepts w ↔ langC'n n w) →
        2 ^ (n - 1) ≤ (3 * Fintype.card Q + 7) ^ 2 * (Fintype.card Γ + 1))) ∧
      (∀ part : Bool → VPASymKind,
        (∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
          (P : PDA Q Bool Γ),
          P.IsVPA part ∧ (∀ w, P.Accepts w ↔ langL'n n w) ∧
          Fintype.card Q = 3 * n + 3 ∧ Fintype.card Γ = 1) ∧
        (∀ (Q Γ : Type) [Fintype Q] [Fintype Γ] (P : PDA Q Bool Γ),
          P.IsHDVPA part → (∀ w, P.Accepts w ↔ langL'n n w) →
          2 ^ ((n + 1) / 2) ≤ (Fintype.card Q + Fintype.card Γ + 1) ^ 3))) ∧
    ((∀ {α S : Type} [Fintype S] [DecidableEq S] {L : List α → Prop},
      IsHDCFL L → ∀ (A : RS59DFA S α),
        IsHDCFL (fun w => L w ∨ A.accepts w) ∧
        IsHDCFL (fun w => L w ∧ A.accepts w) ∧
        IsHDCFL (fun w => L w ∧ ¬ A.accepts w)) ∧
      (∃ (A : RS59DFA Unit AlphaB2), IsHDCFL langB2 ∧
        ¬ IsHDCFL (fun w => A.accepts w ∧ ¬ langB2 w))) ∧
    ((∃ L₁ L₂ : List AlphaAB → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (fun w => L₁ w ∨ L₂ w)) ∧
      (∃ L₁ L₂ : List Ogden68.Alpha3 → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (fun w => L₁ w ∧ L₂ w)) ∧
      (∃ L : List AlphaB2 → Prop, IsHDCFL L ∧ ¬ IsHDCFL (fun w => ¬ L w)) ∧
      (∃ L₁ L₂ : List AlphaB2 → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (fun w => L₁ w ∧ ¬ L₂ w)) ∧
      (∃ L₁ L₂ : List Ogden68.Alpha3 → Prop, IsHDCFL L₁ ∧ IsHDCFL L₂ ∧ ¬ IsHDCFL (langConcat L₁ L₂)) ∧
      (∃ L : List Ogden68.Alpha3 → Prop, IsHDCFL L ∧ ¬ IsHDCFL (LangStar L)) ∧
      (∃ (h : Ogden68.Alpha3 → List AlphaAB) (L : List Ogden68.Alpha3 → Prop),
        IsHDCFL L ∧ ¬ IsHDCFL (langHom h L))) :=
  ⟨gjlz24_theorem_4_1, gjlz24_theorem_4_5, fun hn => gjlz24_theorem_5_1 hn,
   fun hn => gjlz24_theorem_6_1 hn, gjlz24_theorem_7_1, gjlz24_theorem_7_2⟩

end PNP.GJLZ24
