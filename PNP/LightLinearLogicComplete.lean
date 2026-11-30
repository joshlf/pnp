/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/
import PNP.LightLinearLogicExpSep
import PNP.HeytingFPBinaryBridge

/-!
# Intuitionistic Light Linear Logic (`LLL2`): Polynomial-Time Completeness (`FP ⊆ LLL2`)

This file proves the completeness direction `BMPolyTimeFn F → InLLLComputable F` for second-order
Intuitionistic Light Linear / Light Affine Logic (`LLL2` / `ILAL2`), formalizing the Girard (1998)
and Asperti–Roversi (2002) representation of polynomial-time binary-machine transducers (`FP`):

1. **Church Words, Numerals, and Exact Duplication (`expandBangTop`, `encodeWordLLL`, `decodeWordLLL`):**
   Binary words at modal depth `d` (`WordLLLAt d := ∀ α, !^d (α ⊸ α) ⊸ !^d (α ⊸ α) ⊸ §^d (α ⊸ α)`,
   with `WordLLL := WordLLLAt 1`), Church unary numerals (`NatLLL d := ∀ α, !(α ⊸ α) ⊸ §^d (α ⊸ α)`),
   and computable word representation `InLLLComputable`.
2. **Multi-Step Reduction and Logical Relations (`ReducesTo`, `TagWrap`, `EvalBangL`, `EvalParaL`):**
   Reduction congruences, `paraProm` / `lightProm` peeling lemmas, `liftLightProm` (`!^k`),
   `liftParaProm` (`§^k`), and tag-preserving invariants `RepresentsNatLLL` / `RepresentsWordLLL`.
3. **Closed Polynomial Clocks (`addNatLLL`, `mulNatLLL`, `polyClockLLL`):**
   Single-pass duplication of a linear input `w : WordLLL` (`d_in = 0`) into linear copies of `w`
   plus independent `!^j (NatLLL 1)` counters at depths `j = 1, ..., d + 1`, multiplied inside
   nested `§`-boxes to produce polynomial transition budgets `(c + 3) * (|w| + 1)^(d + 1) + 2`.
4. **Cell-Conserving 3-Stack `BinaryMachine` Compilation (`ConfigLLL`, `bmProgramLLL`):**
   Direct `LLL2` simulation of arbitrary polynomial-time `BinaryMachine.Program`s without `!`-dereliction,
   proving `bmPolyTimeFn_to_inLLLComputable : BMPolyTimeFn F → InLLLComputable F` (building on
   Girard 1998, Asperti–Roversi 2002, Olivier Laurent's Coq `Yalla`, and Yves Lafont 2004).
-/

namespace PNP.LightLinearLogic

open PNP.BinaryMachine

/-! ## Section 1: Binary Words, Church Numerals, Duplication, and `InLLLComputable` -/

/-- Binary word over `Bool`, matching `BinaryMachine.Word`. -/
abbrev LLLWord := BinaryMachine.Word

/-- Second-order `LLL2` Church binary word type at modal depth `d`:
`∀ α, !^d (α ⊸ α) ⊸ !^d (α ⊸ α) ⊸ §^d (α ⊸ α)`. -/
def WordLLLAt (d : Nat) : LLLTy :=
  .forallTy
    (.lolli (bangIter d (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (bangIter d (.lolli (.tvar 0) (.tvar 0)))
        (paraIter d (.lolli (.tvar 0) (.tvar 0)))))

/-- Standard depth-`1` Church binary word type `WordLLL := WordLLLAt 1`. -/
abbrev WordLLL : LLLTy := WordLLLAt 1

/-- `WordLLLAt 1` is definitionally `WordLLL`. -/
theorem wordLLLAt_one : WordLLLAt 1 = WordLLL := rfl

/-- Second-order `LLL2` Church unary numeral type at paragraph depth `d`:
`∀ α, !(α ⊸ α) ⊸ §^d (α ⊸ α)`. -/
def NatLLL (d : Nat) : LLLTy :=
  .forallTy (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (paraIter d (.lolli (.tvar 0) (.tvar 0))))

private theorem hasLLLType_occCount_le_one {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) (x : Nat) : occCount x t ≤ 1 := by
  have h := (hasLLLType_occ_closed.1 ht).1 x
  cases hgx : Γ[x]? with
  | none => simp [hgx, lllSlotWt] at h; omega
  | some o => cases o <;> simp [hgx, lllSlotWt] at h <;> omega

private theorem hasLLLType_closed_zero {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A) :
    closedAt 0 t = true :=
  (hasLLLType_occ_closed.1 ht).2

private theorem hasLLLType_closed_weaken {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) : HasLLLType Γ t A := by
  have hr := rename_closed0 (hasLLLType_closed_zero ht) (· + Γ.length)
  simpa [List.append_nil, hr] using ht.padPrefix Γ

private theorem hasLLLType_closed_subst {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A)
    (σ : Nat → LLLTerm) : subst σ t = t :=
  subst_closed0 (hasLLLType_closed_zero ht) σ

private theorem hasLLLType_closed_rename {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A)
    (ρ : Nat → Nat) : rename ρ t = t :=
  rename_closed0 (hasLLLType_closed_zero ht) ρ

private theorem ctxSplit_clear_slot : ∀ (Γ : LinCtx) (k : Nat) (A : LLLTy),
    Γ[k]? = some (some A) →
    ∃ Γ₁ Γ₂, CtxSplit Γ₁ Γ₂ Γ ∧ Γ₁[k]? = some (some A) ∧
      Γ₂.length = Γ.length ∧ Γ₂[k]? = some none ∧ (∀ i, i ≠ k → Γ₂[i]? = Γ[i]?)
  | [], _, _, h => by simp at h
  | none :: _, 0, _, h => by simp at h
  | some B :: xs, 0, A, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      exact ⟨some B :: List.replicate xs.length none, none :: xs,
        .cons (.left B) (ctxSplit_none_left xs), rfl, by simp, rfl,
        fun i hi => by cases i with | zero => exact False.elim (hi rfl) | succ _ => rfl⟩
  | x :: xs, k + 1, A, h => by
      obtain ⟨Γ₁, Γ₂, hsp, h1, hlen, hk, hrest⟩ := ctxSplit_clear_slot xs k A h
      cases x with
      | none =>
          exact ⟨none :: Γ₁, none :: Γ₂, .cons .none hsp, h1, congrArg (· + 1) hlen, hk,
            fun i hi => by cases i with | zero => rfl | succ m => exact hrest m (fun e => hi (congrArg (· + 1) e))⟩
      | some B =>
          exact ⟨none :: Γ₁, some B :: Γ₂, .cons (.right B) hsp, h1, congrArg (· + 1) hlen, hk,
            fun i hi => by cases i with | zero => rfl | succ m => exact hrest m (fun e => hi (congrArg (· + 1) e))⟩

private theorem ctxSplit_extract_vars : ∀ (vs : List Nat) (Γ : LinCtx) (As : List LLLTy)
    (hlen : vs.length = As.length),
    vs.Nodup →
    (∀ (k : Nat) (hk : k < vs.length), Γ[vs[k]]? = some (some (As[k]'(hlen ▸ hk)))) →
    ∃ Γ₁ Γ₂, CtxSplit Γ₁ Γ₂ Γ ∧ HasLLLTypeList Γ₁ (vs.map LLLTerm.var) As ∧
      (∀ i, i ∉ vs → Γ₂[i]? = Γ[i]?)
  | [], Γ, [], _, _, _ => ⟨List.replicate Γ.length none, Γ, ctxSplit_none_left Γ, .nil, fun _ _ => rfl⟩
  | v :: vs, Γ, A :: As, hlen, hnd, hget => by
      have hnd' := List.nodup_cons.mp hnd
      have hv : Γ[v]? = some (some A) := hget 0 (Nat.zero_lt_succ _)
      obtain ⟨Γv, Γr, hsp_v, hv1, _, _, hrest_v⟩ := ctxSplit_clear_slot Γ v A hv
      have hlen' : vs.length = As.length := by simpa using hlen
      obtain ⟨Γt, Γ₂, hsp_t, hlt, hrest_t⟩ := ctxSplit_extract_vars vs Γr As hlen' hnd'.2
        fun k hk => by
          have hne : vs[k] ≠ v := fun e => hnd'.1 (e ▸ List.getElem_mem hk)
          rw [hrest_v _ hne]
          exact hget (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨Γ₁, hsp_m, hsp_top⟩ := hsp_t.symm.assoc_right hsp_v.symm
      refine ⟨Γ₁, Γ₂, hsp_top.symm, .cons hsp_m.symm (.var hv1) hlt, fun i hi => ?_⟩
      have hne : i ≠ v := fun e => hi (e ▸ List.mem_cons_self)
      have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
      rw [hrest_t i hni, hrest_v i hne]

/-- Context-extension helper: expanding top `!A` into `k` copies inside `expandBangTop`. -/
def expandCtx : Nat → LLLTy → LinCtx → LinCtx
  | 0, _, Γ => none :: Γ
  | 1, A, Γ => some (.bang A) :: Γ
  | m + 2, A, Γ => expandCtx (m + 1) A (some (.bang A) :: none :: Γ)

/-- De Bruijn index shift across `expandCtx k A Γ`. -/
def expandShift : Nat → Nat
  | 0 => 1
  | 1 => 1
  | m + 2 => expandShift (m + 1) + 2

/-- Distinct variable indices produced by `expandBangTop k` (each holding `some (.bang A)`). -/
def expandVars : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | m + 2 => expandVars (m + 1) ++ [expandShift (m + 1)]

/-- Linearly expand variable `0 : !A` into `k` distinct `!A` variables at indices `expandVars k`. -/
def expandBangTop : Nat → LLLTerm → LLLTerm
  | 0, body => .weakenBang (.var 0) body
  | 1, body => body
  | m + 2, body => .contractBang (.var 0) (expandBangTop (m + 1) body)

private theorem expandCtx_length (k : Nat) (A : LLLTy) :
    ∀ Γ : LinCtx, (expandCtx k A Γ).length = expandShift k + Γ.length := by
  induction k with
  | zero => intro _; simp [expandCtx, expandShift]; omega
  | succ k ih =>
      cases k with
      | zero => intro _; simp [expandCtx, expandShift]; omega
      | succ m =>
          intro Γ
          have h := ih (some (.bang A) :: none :: Γ)
          simp only [expandCtx, expandShift, List.length_cons] at h ⊢
          omega

private theorem expandCtx_outer_getElem :
    ∀ (k : Nat) (A : LLLTy) (Γ : LinCtx) (j : Nat),
      let ecx := expandCtx k A Γ
      ecx[expandShift k + j]? = Γ[j]?
  | 0, _, Γ, j => by
      dsimp only [expandCtx, expandShift]
      rw [Nat.add_comm 1 j]; rfl
  | 1, _, Γ, j => by
      dsimp only [expandCtx, expandShift]
      rw [Nat.add_comm 1 j]; rfl
  | m + 2, A, Γ, j => by
      have h := expandCtx_outer_getElem (m + 1) A (some (.bang A) :: none :: Γ) (j + 2)
      dsimp only [expandCtx, expandShift] at h ⊢
      rw [Nat.add_assoc, Nat.add_comm 2 j]
      exact h

private theorem expandVars_length : ∀ k : Nat, (expandVars k).length = k
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by simp [expandVars, expandVars_length (m + 1)]

private theorem expandVars_lt_shift : ∀ (k : Nat) {v : Nat}, v ∈ expandVars k → v < expandShift k
  | 0, _, h => by simp [expandVars] at h
  | 1, v, h => by simp [expandVars] at h; subst h; decide
  | m + 2, v, h => by
      simp only [expandVars, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · have := expandVars_lt_shift (m + 1) h
        simp [expandShift]; omega
      · simp [expandShift]

private theorem expandVars_nodup : ∀ k : Nat, (expandVars k).Nodup
  | 0 => List.nodup_nil
  | 1 => by decide
  | m + 2 => by
      rw [expandVars, List.nodup_append]
      refine ⟨expandVars_nodup (m + 1), List.nodup_singleton _, fun a ha b hb he => ?_⟩
      simp only [List.mem_singleton] at hb; subst hb
      have := expandVars_lt_shift (m + 1) ha
      omega

private theorem expandVars_getElem (k : Nat) (A : LLLTy) :
    ∀ (Γ : LinCtx) {i : Nat} (hi : i < (expandVars k).length),
      let ecx := expandCtx k A Γ
      let evs := expandVars k
      ecx[evs[i]]? = some (some (.bang A)) := by
  induction k with
  | zero => intro _ _ hi; simp [expandVars] at hi
  | succ k ih =>
      cases k with
      | zero => intro Γ i hi; cases i with | zero => rfl | succ _ => simp [expandVars] at hi
      | succ m =>
          intro Γ i hi
          have hlen : (expandVars (m + 1)).length = m + 1 := expandVars_length (m + 1)
          by_cases hil : i < (expandVars (m + 1)).length
          · simp only [expandVars, List.getElem_append_left hil]
            exact ih (some (.bang A) :: none :: Γ) hil
          · have hi_eq : i = (expandVars (m + 1)).length := by
              simp only [expandVars, List.length_append, List.length_singleton] at hi; omega
            subst hi_eq
            simp only [expandVars, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem_singleton]
            have h := expandCtx_outer_getElem (m + 1) A (some (.bang A) :: none :: Γ) 0
            simpa [expandCtx, Nat.add_zero] using h

private theorem expandBangTop_hasType :
    ∀ (k : Nat) {A C : LLLTy} {Γ : LinCtx} {body : LLLTerm},
      HasLLLType (expandCtx k A Γ) body C →
      HasLLLType (some (.bang A) :: Γ) (expandBangTop k body) C
  | 0, A, _, Γ, _, hb =>
      .weaken (.cons (.left (.bang A)) (ctxSplit_none_left Γ)) (.var rfl) hb
  | 1, _, _, _, _, hb => hb
  | m + 2, A, _, Γ, _, hb =>
      .contract (.cons (.left (.bang A)) (ctxSplit_none_left Γ)) (.var rfl)
        (expandBangTop_hasType (m + 1) hb)

/-- Build the linear Church binary word application chain inside `paraProm` over distinct variable
indices `vars0` (`false` bits) and `vars1` (`true` bits), starting from accumulator `var 0`. -/
def buildWordChain : LLLWord → List Nat → List Nat → LLLTerm
  | [], _, _ => .var 0
  | false :: w, v :: vs0, vs1 => .app (.var (v + 1)) (buildWordChain w vs0 vs1)
  | false :: w, [], vs1 => buildWordChain w [] vs1
  | true :: w, vs0, v :: vs1 => .app (.var (v + 1)) (buildWordChain w vs0 vs1)
  | true :: w, vs0, [] => buildWordChain w vs0 []

private theorem buildWordChain_hasType :
    ∀ (w : LLLWord) (vs0 vs1 : List Nat) (Γ : LinCtx) (X : LLLTy),
      vs0.length = (w.filter (!·)).length →
      vs1.length = (w.filter (·)).length →
      (vs0 ++ vs1).Nodup →
      (∀ v, v ∈ vs0 → Γ[v]? = some (some (.lolli X X))) →
      (∀ v, v ∈ vs1 → Γ[v]? = some (some (.lolli X X))) →
      HasLLLType (some X :: Γ) (buildWordChain w vs0 vs1) X
  | [], [], [], Γ, X, _, _, _, _, _ => .var rfl
  | false :: w, v :: vs0, vs1, Γ, X, h0, h1, hnd, hg0, hg1 => by
      have h0' : vs0.length = (w.filter (!·)).length := by simpa [List.filter] using h0
      have h1' : vs1.length = (w.filter (·)).length := by simpa [List.filter] using h1
      have hnd_cons : ((v :: vs0) ++ vs1).Nodup := hnd
      rw [List.cons_append, List.nodup_cons] at hnd_cons
      obtain ⟨Γv, Γr, hsp_v, hv1, _, _, hrest⟩ :=
        ctxSplit_clear_slot Γ v (.lolli X X) (hg0 v List.mem_cons_self)
      have ih := buildWordChain_hasType w vs0 vs1 Γr X h0' h1' hnd_cons.2
        (fun u hu => by
          rw [hrest u (fun e => hnd_cons.1 (e ▸ List.mem_append_left vs1 hu))]
          exact hg0 u (List.mem_cons_of_mem v hu))
        (fun u hu => by rw [hrest u (fun e => hnd_cons.1 (e ▸ List.mem_append_right vs0 hu))]; exact hg1 u hu)
      exact .lolliE (.cons (.right X) hsp_v) (.var hv1) ih
  | true :: w, vs0, v :: vs1, Γ, X, h0, h1, hnd, hg0, hg1 => by
      have h0' : vs0.length = (w.filter (!·)).length := by simpa [List.filter] using h0
      have h1' : vs1.length = (w.filter (·)).length := by simpa [List.filter] using h1
      have hnd_v : v ∉ vs0 ∧ v ∉ vs1 ∧ (vs0 ++ vs1).Nodup := by
        have hm := List.nodup_append.mp hnd
        have hm1 := List.nodup_cons.mp hm.2.1
        exact ⟨fun hv0 => hm.2.2 v hv0 v List.mem_cons_self rfl, hm1.1,
          List.nodup_append.mpr ⟨hm.1, hm1.2, fun a ha b hb => hm.2.2 a ha b (List.mem_cons_of_mem v hb)⟩⟩
      obtain ⟨Γv, Γr, hsp_v, hv1, _, _, hrest⟩ :=
        ctxSplit_clear_slot Γ v (.lolli X X) (hg1 v List.mem_cons_self)
      have ih := buildWordChain_hasType w vs0 vs1 Γr X h0' h1' hnd_v.2.2
        (fun u hu => by rw [hrest u (fun e => hnd_v.1 (e ▸ hu))]; exact hg0 u hu)
        (fun u hu => by rw [hrest u (fun e => hnd_v.2.1 (e ▸ hu))]; exact hg1 u (List.mem_cons_of_mem v hu))
      exact .lolliE (.cons (.right X) hsp_v) (.var hv1) ih
  | false :: _, [], _, _, _, h0, _, _, _, _ => by simp [List.filter] at h0
  | true :: _, _, [], _, _, _, h1, _, _, _ => by simp [List.filter] at h1

/-- Canonical linear Church binary word term `encodeWordLLL w : WordLLL`. -/
def encodeWordLLL (w : LLLWord) : LLLTerm :=
  let c0 := (w.filter (!·)).length
  let c1 := (w.filter (·)).length
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let vs0 := (expandVars c0).map (· + expandShift c1)
  let vs1 := expandVars c1
  let args := (vs0 ++ vs1).map LLLTerm.var
  let n0 := c0
  let n1 := c1
  .tLam (.lam (.bang F) (expandBangTop c0
    (.lam (.bang F) (expandBangTop c1
      (.paraProm args (.lam (.tvar 0)
        (buildWordChain w (List.range n0) (List.range' n0 n1))))))))

/-- `encodeWordLLL w` has closed type `WordLLL`. -/
theorem encodeWordLLL_hasType (w : LLLWord) : HasLLLType [] (encodeWordLLL w) WordLLL := by
  let c0 := (w.filter (!·)).length
  let c1 := (w.filter (·)).length
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let vs0 := (expandVars c0).map (· + expandShift c1)
  let vs1 := expandVars c1
  let Γw := expandCtx c1 F (expandCtx c0 F [])
  have hnodup : (vs0 ++ vs1).Nodup := by
    rw [List.nodup_append]
    refine ⟨(expandVars_nodup c0).map (fun _ _ h => by omega), expandVars_nodup c1, fun a ha b hb he => ?_⟩
    simp only [vs0, List.mem_map] at ha
    rcases ha with ⟨a', _, rfl⟩
    have := expandVars_lt_shift c1 hb
    omega
  have hlen0 : vs0.length = c0 := by simp [vs0, expandVars_length]
  have hlen1 : vs1.length = c1 := by simp [vs1, expandVars_length]
  have hget : ∀ (k : Nat) (hk : k < (vs0 ++ vs1).length),
      let xs := vs0 ++ vs1
      Γw[xs[k]]? = some (some (.bang F)) := by
    intro k hk
    dsimp only
    by_cases hkl : k < vs0.length
    · rw [List.getElem_append_left hkl]
      simp only [vs0, List.getElem_map]
      dsimp only [Γw]
      rw [Nat.add_comm _ (expandShift c1), expandCtx_outer_getElem c1 F]
      exact expandVars_getElem c0 F [] (by simpa [vs0] using hkl)
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
      exact expandVars_getElem c1 F _ (by
        simp only [List.length_append, hlen0, hlen1] at hk
        simp only [hlen0, expandVars_length]
        omega)
  let Bs := List.replicate (c0 + c1) (true, F)
  have hlen : (vs0 ++ vs1).length = (Bs.map paraOuterTy).length := by
    simp [Bs, hlen0, hlen1]
  obtain ⟨Γargs, Γrem, _, hargs_ty, _⟩ :=
    ctxSplit_extract_vars (vs0 ++ vs1) Γw (Bs.map paraOuterTy) hlen hnodup fun k hk => by
      simpa [Bs, paraOuterTy] using hget k hk
  have hargs_full : HasLLLTypeList Γw ((vs0 ++ vs1).map LLLTerm.var) (Bs.map paraOuterTy) := by
    have hfull := ctxSplit_extract_vars (vs0 ++ vs1) Γw (Bs.map paraOuterTy) hlen hnodup fun k hk => by
      simpa [Bs, paraOuterTy] using hget k hk
    obtain ⟨Γ₁, Γ₂, hsp_f, ht_f, _⟩ := hfull
    exact HasLLLType.weakenSplit_all.2 ht_f hsp_f
  have hchain : HasLLLType (some (.tvar 0) :: Bs.map (fun p => some p.2))
      (buildWordChain w (List.range c0) (List.range' c0 c1)) (.tvar 0) := by
    have hnd_r : (List.range c0 ++ List.range' c0 c1).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_range', fun a ha b hb he => ?_⟩
      simp only [List.mem_range] at ha
      simp only [List.mem_range'] at hb
      omega
    refine buildWordChain_hasType w (List.range c0) (List.range' c0 c1) (Bs.map (fun p => some p.2))
      (.tvar 0) (by dsimp only [c0]; simp) (by dsimp only [c1]; simp) hnd_r ?_ ?_
    · intro v hv
      simp only [List.mem_range] at hv
      simp [Bs, F, show v < c0 + c1 by omega]
    · intro v hv
      simp only [List.mem_range'] at hv
      simp [Bs, F, show v < c0 + c1 by omega]
  refine .forallI (.lolliI (expandBangTop_hasType c0 (.lolliI (expandBangTop_hasType c1 ?_))))
  exact .paraProm (Bs := Bs) hargs_full (.lolliI hchain)

/-- Iteratively wrap a closed `LLLTerm` in `d` `0`-premise `!`-boxes (`lightProm none`). -/
def promoteClosed : Nat → LLLTerm → LLLTerm
  | 0, t => t
  | d + 1, t => .lightProm none (promoteClosed d t)

/-- `promoteClosed d t` has type `bangIter d A` in any context whenever `HasLLLType [] t A`. -/
theorem promoteClosed_hasType : ∀ (d : Nat) {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
    HasLLLType [] t A → HasLLLType Γ (promoteClosed d t) (bangIter d A)
  | 0, _, _, _, ht => hasLLLType_closed_weaken ht
  | d + 1, _, _, _, ht => .lightProm0 (promoteClosed_hasType d ht)

/-- Canonical `!^d`-promoted binary word `promoteWordLLL d w : bangIter d WordLLL`. -/
def promoteWordLLL (d : Nat) (w : LLLWord) : LLLTerm :=
  promoteClosed d (encodeWordLLL w)

/-- `promoteWordLLL d w` has closed type `bangIter d WordLLL`. -/
theorem promoteWordLLL_hasType (d : Nat) (w : LLLWord) :
    HasLLLType [] (promoteWordLLL d w) (bangIter d WordLLL) :=
  promoteClosed_hasType d (encodeWordLLL_hasType w)

/-- Tag-indexed recursive word decoder for normalized `LLL2` word bodies. -/
def decodeWordBody (tags : List (Option Bool)) : LLLTerm → LLLWord
  | .var _ => []
  | .app (.var i) rest =>
      match (tags[i]?).join with
      | some b => b :: decodeWordBody tags rest
      | none => []
  | .lam _ b => decodeWordBody (none :: tags) b
  | .weakenBang _ b => decodeWordBody tags b
  | .contractBang (.var i) b =>
      let tg := (tags[i]?).join
      decodeWordBody (tg :: tg :: tags) b
  | .paraProm args b =>
      let tags' := args.map fun a => match a with | .var j => (tags[j]?).join | _ => none
      decodeWordBody tags' b
  | _ => []

/-- Helper decoder peeling `!`-boxes between the two outer bit lambdas of a Church word term. -/
def decodeWordLam1 (tags : List (Option Bool)) : LLLTerm → LLLWord
  | .weakenBang _ b => decodeWordLam1 tags b
  | .contractBang (.var i) b =>
      let tg := (tags[i]?).join
      decodeWordLam1 (tg :: tg :: tags) b
  | .lam _ b => decodeWordBody (some true :: tags) b
  | _ => []

/-- Decode a normalized `LLL2` term of type `WordLLLAt d` (stripping outer `tLam` and the two
outer bit lambdas, plus any empty `paraProm []` boxes) back into an `LLLWord`. -/
def decodeWordLLL : LLLTerm → LLLWord
  | .tLam (.lam _ body) => decodeWordLam1 [some false] body
  | _ => []

private theorem decodeWordBody_buildWordChain (w : LLLWord) :
    ∀ (vs0 vs1 : List Nat) (tags : List (Option Bool)),
      vs0.length = (w.filter (!·)).length →
      vs1.length = (w.filter (·)).length →
      (∀ v, v ∈ vs0 → (tags[v + 1]?).join = some false) →
      (∀ v, v ∈ vs1 → (tags[v + 1]?).join = some true) →
      decodeWordBody tags (buildWordChain w vs0 vs1) = w := by
  induction w with
  | nil =>
      intro vs0 vs1 _ h0 h1 _ _
      cases vs0 <;> cases vs1
      · rfl
      · simp [List.filter] at h1
      · simp [List.filter] at h0
      · simp [List.filter] at h0
  | cons b w ih =>
      intro vs0 vs1 tags h0 h1 hg0 hg1
      cases b with
      | false =>
          cases vs0 with
          | nil => simp [List.filter] at h0
          | cons v vs0' =>
              have h0' : vs0'.length = (w.filter (!·)).length := by simpa [List.filter] using h0
              have h1' : vs1.length = (w.filter (·)).length := by simpa [List.filter] using h1
              simp only [buildWordChain, decodeWordBody, hg0 v List.mem_cons_self]
              exact congrArg (false :: ·) (ih vs0' vs1 tags h0' h1'
                (fun u hu => hg0 u (List.mem_cons_of_mem v hu)) hg1)
      | true =>
          cases vs1 with
          | nil => simp [List.filter] at h1
          | cons v vs1' =>
              have h0' : vs0.length = (w.filter (!·)).length := by simpa [List.filter] using h0
              have h1' : vs1'.length = (w.filter (·)).length := by simpa [List.filter] using h1
              simp only [buildWordChain, decodeWordBody, hg1 v List.mem_cons_self]
              exact congrArg (true :: ·) (ih vs0 vs1' tags h0' h1'
                hg0 (fun u hu => hg1 u (List.mem_cons_of_mem v hu)))

/-- Decoding `encodeWordLLL w` recovers `w` exactly. -/
theorem decodeWordLLL_encodeWordLLL (w : LLLWord) : decodeWordLLL (encodeWordLLL w) = w := by
  let c0 := (w.filter (!·)).length
  let c1 := (w.filter (·)).length
  let vs0 := (expandVars c0).map (· + expandShift c1)
  let vs1 := expandVars c1
  have hlam1 : ∀ (k : Nat) (b : Bool) (tags0 : List (Option Bool)) (body : LLLTerm)
      (go : List (Option Bool) → LLLTerm → LLLWord),
      (∀ tg body', go tg (.weakenBang (.var 0) body') = go tg body') →
      (∀ tg idx body', go tg (.contractBang (.var idx) body') =
        go ((tg[idx]?).join :: (tg[idx]?).join :: tg) body') →
      (tags0[0]?).join = some b →
      (∀ tags' : List (Option Bool),
        (∀ v, v ∈ expandVars k → (tags'[v]?).join = some b) →
        (∀ j, (tags'[expandShift k + j]?).join = (tags0[j + 1]?).join) →
        go tags' body = w) →
      go tags0 (expandBangTop k body) = w := by
    intro k; induction k with
    | zero =>
        intro b tags0 body go hw _ hb hcont
        rw [expandBangTop, hw]
        exact hcont tags0 (fun _ h => by simp [expandVars] at h) (fun j => by simp [expandShift, Nat.add_comm])
    | succ k ih =>
        cases k with
        | zero =>
            intro b tags0 body go _ _ hb hcont
            exact hcont tags0 (fun v hv => by simp [expandVars] at hv; subst hv; exact hb)
              (fun j => by simp [expandShift, Nat.add_comm])
        | succ m =>
            intro b tags0 body go hw hc hb hcont
            rw [expandBangTop, hc]
            let tags1 := (tags0[0]?).join :: (tags0[0]?).join :: tags0
            have h0 : (tags1[0]?).join = some b := by
              simpa [tags1] using hb
            refine ih b _ body go hw hc h0 fun tags' hvs houter => ?_
            refine hcont tags' ?_ ?_
            · intro v hv
              simp only [expandVars, List.mem_append, List.mem_singleton] at hv
              rcases hv with hv | rfl
              · exact hvs v hv
              · have h0' := houter 0
                simpa [Nat.add_zero, tags1, hb] using h0'
            · intro j
              have h := houter (j + 2)
              dsimp only [expandShift]
              rw [Nat.add_assoc, Nat.add_comm 2 j, h]
              rfl
  dsimp only [encodeWordLLL, decodeWordLLL]
  refine hlam1 c0 false [some false] _ decodeWordLam1 (fun _ _ => rfl) (fun _ _ _ => rfl)
    rfl fun tags0 hvs0 _ => ?_
  dsimp only [decodeWordLam1]
  refine hlam1 c1 true (some true :: tags0) _ decodeWordBody (fun _ _ => rfl) (fun _ _ _ => rfl)
    rfl fun tags1 hvs1 houter1 => by
      dsimp only [decodeWordBody]
      rw [List.map_map]
      refine decodeWordBody_buildWordChain w (List.range c0) (List.range' c0 c1) _
        (by dsimp only [c0]; simp) (by dsimp only [c1]; simp) ?_ ?_
      · intro v hv
        simp only [List.mem_range] at hv
        let ev0 := expandVars c0
        have hlt : v < ev0.length := by simpa [ev0, expandVars_length] using hv
        have hlt0 : v < vs0.length := by simpa [vs0] using hlt
        have hvs0_get : vs0[v]? = some (ev0[v] + expandShift c1) := by
          dsimp only [vs0]
          rw [List.getElem?_map]
          change Option.map (fun x => x + expandShift c1) ev0[v]? = some (ev0[v] + expandShift c1)
          rw [List.getElem?_eq_getElem hlt]
          rfl
        let tags2 := List.map (fun x => (tags1[x]?).join) (vs0 ++ vs1)
        change tags2[v]?.join = some false
        dsimp only [tags2]
        rw [List.getElem?_map, List.getElem?_append_left hlt0, hvs0_get]
        simp only [Option.map_some, Option.join_some]
        rw [Nat.add_comm _ (expandShift c1)]
        have ho := houter1 (ev0[v])
        dsimp only [List.getElem?_cons_succ] at ho
        rw [ho]
        exact hvs0 _ (List.getElem_mem hlt)
      · intro v hv
        simp only [List.mem_range'] at hv
        have hlt1 : v - c0 < vs1.length := by simp [vs1, expandVars_length]; omega
        have hge : ¬ v < vs0.length := by simp [vs0, expandVars_length]; omega
        let tags2 := List.map (fun x => (tags1[x]?).join) (vs0 ++ vs1)
        change tags2[v]?.join = some true
        dsimp only [tags2]
        rw [List.getElem?_map, List.getElem?_append_right (Nat.le_of_not_lt hge),
          show v - vs0.length = v - c0 by simp [vs0, expandVars_length]]
        simp only [vs1, List.getElem?_eq_getElem hlt1, Option.map_some, Option.join_some]
        exact hvs1 _ (List.getElem_mem hlt1)

/-- Second-order Light Linear Logic (`LLL2`) polynomial-time computability predicate for binary
word functions `F : LLLWord → LLLWord`: there exists a closed `LLL2` program `P` mapping
`!^{d_in} WordLLL ⊸ WordLLLAt d_out` that normalizes on every promoted input `promoteWordLLL d_in w`
to a normal form decoding to `F w`. -/
def InLLLComputable (F : LLLWord → LLLWord) : Prop :=
  ∃ (d_in d_out : Nat) (P : LLLTerm),
    HasLLLType [] P (.lolli (bangIter d_in WordLLL) (WordLLLAt d_out)) ∧
    ∀ w : LLLWord, ∃ nf k,
      LLLSteps (.app P (promoteWordLLL d_in w)) k nf ∧ NormalForm LLLStep nf ∧
      decodeWordLLL nf = F w

/-! ## Section 2: Multi-Step Reduction, `TagWrap`, and `EvalBangL` / `EvalParaL` -/

private theorem reduces_refl (t : LLLTerm) : ReducesTo t t := ⟨0, .refl t⟩

private theorem reduces_single {t t' : LLLTerm} (h : LLLStep t t') : ReducesTo t t' :=
  ⟨1, .step h (.refl t')⟩

private theorem reduces_trans {a b c : LLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) :
    ReducesTo a c := by
  rcases h₁ with ⟨m, hm⟩; rcases h₂ with ⟨n, hn⟩
  exact ⟨m + n, lllSteps_trans hm hn⟩

private theorem reduces_cong (C : LLLTerm → LLLTerm)
    (hstep : ∀ {a b}, LLLStep a b → LLLStep (C a) (C b))
    {t t' : LLLTerm} (h : ReducesTo t t') : ReducesTo (C t) (C t') := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl _ => exact reduces_refl _
  | step hs _ ih => exact reduces_trans (reduces_single (hstep hs)) ih

private theorem reduces_appL {u u' v : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.app u v) (.app u' v) :=
  reduces_cong (·.app v) (fun hs => .stepAppL hs) h

private theorem reduces_appR {u v v' : LLLTerm} (h : ReducesTo v v') :
    ReducesTo (.app u v) (.app u v') :=
  reduces_cong (LLLTerm.app u) (fun hs => .stepAppR hs) h

private theorem reduces_app {u u' v v' : LLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.app u v) (.app u' v') :=
  reduces_trans (reduces_appL hu) (reduces_appR hv)

private theorem reduces_lam {ty : LLLTy} {u u' : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.lam ty u) (.lam ty u') :=
  reduces_cong (.lam ty) (fun hs => .stepLam hs) h

private theorem reduces_tLam {u u' : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.tLam u) (.tLam u') :=
  reduces_cong .tLam (fun hs => .stepTLam hs) h

private theorem reduces_tApp {u u' : LLLTerm} {ty : LLLTy} (h : ReducesTo u u') :
    ReducesTo (.tApp u ty) (.tApp u' ty) :=
  reduces_cong (·.tApp ty) (fun hs => .stepTApp hs) h

private theorem reduces_pair {u u' v v' : LLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.pair u v) (.pair u' v') :=
  reduces_trans
    (reduces_cong (·.pair v) (fun hs => .stepPairL hs) hu)
    (reduces_cong (LLLTerm.pair u') (fun hs => .stepPairR hs) hv)

private theorem reduces_letPairL {s s' u : LLLTerm} (h : ReducesTo s s') :
    ReducesTo (.letPair s u) (.letPair s' u) :=
  reduces_cong (·.letPair u) (fun hs => .stepLetPairL hs) h

private theorem reduces_letUnitL {s s' u : LLLTerm} (h : ReducesTo s s') :
    ReducesTo (.letUnit s u) (.letUnit s' u) :=
  reduces_cong (·.letUnit u) (fun hs => .stepLetUnitL hs) h

private theorem reduces_caseScrut {env : List LLLTerm} {s s' u₁ u₂ : LLLTerm}
    (h : ReducesTo s s') : ReducesTo (.caseSum env s u₁ u₂) (.caseSum env s' u₁ u₂) :=
  reduces_cong (fun x => .caseSum env x u₁ u₂) (fun hs => .stepCaseScrut hs) h

private theorem reduces_lightPromArg {s s' b : LLLTerm} (h : ReducesTo s s') :
    ReducesTo (.lightProm (some s) b) (.lightProm (some s') b) :=
  reduces_cong (fun x => .lightProm (some x) b) (fun hs => .stepLightPromArg hs) h

private theorem reduces_lightPromBody {arg? : Option LLLTerm} {b b' : LLLTerm}
    (h : ReducesTo b b') : ReducesTo (.lightProm arg? b) (.lightProm arg? b') :=
  reduces_cong (.lightProm arg?) (fun hs => .stepLightPromBody hs) h

private theorem reduces_paraPromBody {args : List LLLTerm} {b b' : LLLTerm}
    (h : ReducesTo b b') : ReducesTo (.paraProm args b) (.paraProm args b') :=
  reduces_cong (.paraProm args) (fun hs => .stepParaPromBody hs) h

private theorem reduces_paraPromHead {a a' : LLLTerm} {vs₁ vs₂ : List LLLTerm} {b : LLLTerm}
    (h : ReducesTo a a') : ReducesTo (.paraProm (vs₁ ++ a :: vs₂) b) (.paraProm (vs₁ ++ a' :: vs₂) b) := by
  have hstep : ∀ {u v : LLLTerm}, LLLStep u v →
      ∀ xs : List LLLTerm, LLLStepList (xs ++ u :: vs₂) (xs ++ v :: vs₂) := by
    intro u v huv xs; induction xs with
    | nil => exact .head huv
    | cons _ _ ih => exact .tail ih
  exact reduces_cong (fun x => .paraProm (vs₁ ++ x :: vs₂) b)
    (fun hs => .stepParaPromArgs (hstep hs vs₁)) h

private theorem reduces_weakenScrut {s s' b : LLLTerm} (h : ReducesTo s s') :
    ReducesTo (.weakenBang s b) (.weakenBang s' b) :=
  reduces_cong (·.weakenBang b) (fun hs => .stepWeakenScrut hs) h

private theorem reduces_weakenBody {s b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.weakenBang s b) (.weakenBang s b') :=
  reduces_cong (.weakenBang s) (fun hs => .stepWeakenBody hs) h

private theorem reduces_contractScrut {s s' b : LLLTerm} (h : ReducesTo s s') :
    ReducesTo (.contractBang s b) (.contractBang s' b) :=
  reduces_cong (·.contractBang b) (fun hs => .stepContractScrut hs) h

private theorem reduces_contractBody {s b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.contractBang s b) (.contractBang s b') :=
  reduces_cong (.contractBang s) (fun hs => .stepContractBody hs) h

/-- Peeling a closed `lightProm none b₀` from index `0` of `paraProm (lightProm none b₀ :: vs) b`. -/
private theorem reduces_paraProm_peel_bang0 {b₀ b : LLLTerm} {vs : List LLLTerm}
    (hb0 : closedAt 0 b₀ = true) (hocc : occCount 0 b ≤ 1) :
    ReducesTo (.paraProm (.lightProm none b₀ :: vs) b) (.paraProm vs (substTop b₀ b)) := by
  have h : LLLStep (.paraProm ([] ++ [.lightProm none b₀] ++ vs) b)
      (.paraProm ([] ++ vs) (substSplice [].length 0 b₀ b)) :=
    .betaParaLight0 [] vs b₀ b hocc hb0
  have hsp : substSplice 0 0 b₀ b = substTop b₀ b := by
    dsimp only [substSplice, substTop]
    apply subst_congr_all.1
    intro x; cases x with | zero => simp [rename_closed0 hb0] | succ n => simp
  simpa [hsp] using reduces_single h

/-- Peeling a closed `paraProm [] b₀` from index `0` of `paraProm (paraProm [] b₀ :: vs) b`. -/
private theorem reduces_paraProm_peel_para0 {b₀ b : LLLTerm} {vs : List LLLTerm}
    (hb0 : closedAt 0 b₀ = true) (hocc : occCount 0 b ≤ 1) :
    ReducesTo (.paraProm (.paraProm [] b₀ :: vs) b) (.paraProm vs (substTop b₀ b)) := by
  have h : LLLStep (.paraProm ([] ++ [.paraProm [] b₀] ++ vs) b)
      (.paraProm ([] ++ [] ++ vs) (substSplice [].length [].length b₀ b)) :=
    .betaParaPara [] vs [] b₀ b hocc (fun _ hi => by cases hi) hb0
  have hsp : substSplice 0 0 b₀ b = substTop b₀ b := by
    dsimp only [substSplice, substTop]
    apply subst_congr_all.1
    intro x; cases x with | zero => simp [rename_closed0 hb0] | succ n => simp
  simpa [hsp] using reduces_single h

private theorem occCount_eq_zero_closed_local :
    (∀ (t : LLLTerm) {k x : Nat}, closedAt k t = true → k ≤ x → occCount x t = 0) ∧
    (∀ (o : Option LLLTerm) {k x : Nat}, closedAtOpt k o = true → k ≤ x → occCountOpt x o = 0) ∧
    (∀ (ts : List LLLTerm) {k x : Nat}, closedAtList k ts = true → k ≤ x → occCountList x ts = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y k x hk hx; simp only [closedAt, decide_eq_true_eq] at hk
    have hne : x ≠ y := by omega
    simp [occCount, hne]
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih k x hk hx; exact ih hk (by omega)
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 (show k + 2 ≤ x + 2 by omega)]
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ _ _ ih1 ih2 _ _ k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih _ k x hk hx; exact ih hk hx
  · intro _ _ ih _ k x hk hx; exact ih hk hx
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 (show k + 2 ≤ x + 2 by omega)]
  · intro _ _ _ _; rfl
  · intro _ ih k x hk hx; exact ih hk hx
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAtList, Bool.and_eq_true] at hk
    simp [occCountList, ih1 hk.1 hx, ih2 hk.2 hx]

private theorem occCount_substTop_closed {v body : LLLTerm} (hv : closedAt 0 v = true) :
    ∀ x : Nat, occCount x (substTop v body) ≤ occCount (x + 1) body := by
  intro x
  have h := occCount_substTop_le v body x
  have hv0 : occCount x v = 0 := occCount_eq_zero_closed_local.1 v hv (Nat.zero_le x)
  simpa [hv0] using h

private theorem closedAt_mono_local :
    (∀ (t : LLLTerm) {k m : Nat}, k ≤ m → closedAt k t = true → closedAt m t = true) ∧
    (∀ (o : Option LLLTerm) {k m : Nat}, k ≤ m → closedAtOpt k o = true → closedAtOpt m o = true) ∧
    (∀ (ts : List LLLTerm) {k m : Nat}, k ≤ m → closedAtList k ts = true → closedAtList m ts = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m hkm hk; simp only [closedAt, decide_eq_true_eq] at hk ⊢; omega
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih k m hkm hk; exact ih (Nat.succ_le_succ hkm) hk
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 (by omega) hk.2⟩
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ _ _ ih1 ih2 _ _ k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih _ k m hkm hk; exact ih hkm hk
  · intro _ _ ih _ k m hkm hk; exact ih hkm hk
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 (by omega) hk.2⟩
  · intro _ _ _ _; rfl
  · intro _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAtList, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩

private theorem closedAt_rename_local :
    (∀ (t : LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAt k t = true → (∀ x, x < k → ρ x < m) → closedAt m (rename ρ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtOpt k o = true → (∀ x, x < k → ρ x < m) → closedAtOpt m (renameOpt ρ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtList k ts = true → (∀ x, x < k → ρ x < m) → closedAtList m (renameList ρ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m ρ hk hρ; simp only [closedAt, decide_eq_true_eq] at hk; simp [rename, closedAt, hρ x hk]
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, ih2 k m ρ hk.2 hρ⟩
  · intro _ _ ih k m ρ hk hρ
    exact ih (k + 1) (m + 1) (liftRen 1 ρ) hk fun
      | 0, _ => by simp [liftRen]
      | x + 1, hx => by
          simp only [liftRen, show ¬ (x + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
          exact Nat.succ_lt_succ (hρ x (Nat.lt_of_succ_lt_succ hx))
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, ih2 k m ρ hk.2 hρ⟩
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, ih2 k m ρ hk.2 hρ⟩
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    have h2 := ih2 (k + 2) (m + 2) (liftRen 2 ρ) hk.2 fun x hx => by
      by_cases hlt : x < 2
      · simp [liftRen, hlt]; omega
      · simp only [liftRen, show ¬ x < 2 from hlt, ↓reduceIte]
        have := hρ (x - 2) (by omega); omega
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, h2⟩
  · intro _ _ ih k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ ih k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ _ _ ih1 ih2 _ _ k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, ih2 k m ρ hk.2 hρ⟩
  · intro _ ih k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ ih k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ ih _ k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ ih _ k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, ih2 k m ρ hk.2 hρ⟩
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAt, Bool.and_eq_true] at hk
    have h2 := ih2 (k + 2) (m + 2) (liftRen 2 ρ) hk.2 fun x hx => by
      by_cases hlt : x < 2
      · simp [liftRen, hlt]; omega
      · simp only [liftRen, show ¬ x < 2 from hlt, ↓reduceIte]
        have := hρ (x - 2) (by omega); omega
    simp only [rename, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, h2⟩
  · intro _ _ _ _ _; rfl
  · intro _ ih k m ρ hk hρ; exact ih k m ρ hk hρ
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m ρ hk hρ; simp only [closedAtList, Bool.and_eq_true] at hk
    simp only [renameList, closedAtList, Bool.and_eq_true]
    exact ⟨ih1 k m ρ hk.1 hρ, ih2 k m ρ hk.2 hρ⟩

private theorem closedAt_subst_local :
    (∀ (t : LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAt k t = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAt m (subst σ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtOpt k o = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAtOpt m (substOpt σ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtList k ts = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAtList m (substList σ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m σ hk hσ; simp only [closedAt, decide_eq_true_eq] at hk; exact hσ x hk
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih k m σ hk hσ
    refine ih (k + 1) (m + 1) (liftSubst 1 σ) hk fun
      | 0, _ => by simp [liftSubst, closedAt]
      | x + 1, hx => by
          simp only [liftSubst, show ¬ (x + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
          exact closedAt_rename_local.1 _ m (m + 1) (· + 1)
            (hσ x (Nat.lt_of_succ_lt_succ hx)) (fun _ hy => Nat.succ_lt_succ hy)
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    have h2 := ih2 (k + 2) (m + 2) (liftSubst 2 σ) hk.2 fun x hx => by
      by_cases hlt : x < 2
      · simp [liftSubst, hlt, closedAt]; omega
      · simp only [liftSubst, show ¬ x < 2 from hlt, ↓reduceIte]
        exact closedAt_rename_local.1 _ m (m + 2) (· + 2)
          (hσ (x - 2) (by omega)) (fun _ hy => by omega)
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, h2⟩
  · intro _ _ ih k m σ hk hσ; exact ih k m σ hk hσ
  · intro _ _ ih k m σ hk hσ; exact ih k m σ hk hσ
  · intro _ _ _ _ ih1 ih2 _ _ k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ ih k m σ hk hσ
    refine ih k m (fun x => tyShiftTerm (σ x)) hk fun x hx => ?_
    rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hσ x hx
  · intro _ _ ih k m σ hk hσ; exact ih k m σ hk hσ
  · intro _ _ ih _ k m σ hk hσ; exact ih k m σ hk hσ
  · intro _ _ ih _ k m σ hk hσ; exact ih k m σ hk hσ
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAt, Bool.and_eq_true] at hk
    have h2 := ih2 (k + 2) (m + 2) (liftSubst 2 σ) hk.2 fun x hx => by
      by_cases hlt : x < 2
      · simp [liftSubst, hlt, closedAt]; omega
      · simp only [liftSubst, show ¬ x < 2 from hlt, ↓reduceIte]
        exact closedAt_rename_local.1 _ m (m + 2) (· + 2)
          (hσ (x - 2) (by omega)) (fun _ hy => by omega)
    simp only [subst, closedAt, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, h2⟩
  · intro _ _ _ _ _; rfl
  · intro _ ih k m σ hk hσ; exact ih k m σ hk hσ
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ hk hσ; simp only [closedAtList, Bool.and_eq_true] at hk
    simp only [substList, closedAtList, Bool.and_eq_true]
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩

private theorem closedAt_substTop {v body : LLLTerm} {k : Nat}
    (hv : closedAt 0 v = true) (hb : closedAt (k + 1) body = true) :
    closedAt k (substTop v body) = true :=
  closedAt_subst_local.1 body (k + 1) k _ hb fun
    | 0, _ => closedAt_mono_local.1 v (Nat.zero_le k) hv
    | _ + 1, hx => by simp [closedAt]; omega

private theorem paraProm_peel_list :
    ∀ (args vals : List LLLTerm) (b : LLLTerm),
      List.Forall₂
        (fun a v => (ReducesTo a (.lightProm none v) ∨ ReducesTo a (.paraProm [] v)) ∧ closedAt 0 v = true)
        args vals →
      (∀ x, occCount x b ≤ 1) →
      closedAt vals.length b = true →
      ReducesTo (.paraProm args b) (.paraProm [] (vals.foldl (fun acc v => substTop v acc) b))
  | [], [], _, .nil, _, _ => reduces_refl _
  | a :: args', v :: vals', b, .cons hhead htail, hocc, hclosed => by
      have hhead_red : ReducesTo (.paraProm (a :: args') b) (.paraProm args' (substTop v b)) := by
        rcases hhead.1 with ha | ha
        · exact reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := args') ha)
            (reduces_paraProm_peel_bang0 hhead.2 (hocc 0))
        · exact reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := args') ha)
            (reduces_paraProm_peel_para0 hhead.2 (hocc 0))
      have hocc' : ∀ x, occCount x (substTop v b) ≤ 1 := fun x =>
        Nat.le_trans (occCount_substTop_closed hhead.2 x) (hocc (x + 1))
      have hclosed' : closedAt vals'.length (substTop v b) = true :=
        closedAt_substTop hhead.2 hclosed
      exact reduces_trans hhead_red
        (paraProm_peel_list args' vals' (substTop v b) htail hocc' hclosed')

private theorem reduces_rename (ρ : Nat → Nat) {t t' : LLLTerm} (h : ReducesTo t t') :
    ReducesTo (rename ρ t) (rename ρ t') := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, lllSteps_rename ρ hn⟩

/-- Tag-preserving de Bruijn variable renaming between tag contexts `tags` and `tags'`. -/
def TagRen (tags tags' : List (Option Bool)) (ρ : Nat → Nat) : Prop :=
  ∀ i, (tags'[ρ i]?).join = (tags[i]?).join

/-- Invariance of predicate `P` under tag-preserving de Bruijn variable renamings. -/
def TagRenInv (P : List (Option Bool) → LLLTerm → Prop) : Prop :=
  ∀ tags tags' ρ t, TagRen tags tags' ρ → P tags t → P tags' (rename ρ t)

/-- Closure of predicate `P` under multi-step reduction expansion (`ReducesTo t t'`). -/
def BackClosed (P : List (Option Bool) → LLLTerm → Prop) : Prop :=
  ∀ tags t t', ReducesTo t t' → P tags t' → P tags t

/-- Multi-step reduction wrapper around a semantic predicate `R`. -/
inductive TagWrap (tags : List (Option Bool)) :
    LLLTerm → (List (Option Bool) → LLLTerm → Prop) → Prop where
  | base {t : LLLTerm} {R : List (Option Bool) → LLLTerm → Prop} : R tags t → TagWrap tags t R
  | step {t t' : LLLTerm} {R : List (Option Bool) → LLLTerm → Prop} :
      ReducesTo t t' → TagWrap tags t' R → TagWrap tags t R

private theorem tagWrap_rename {tags tags' : List (Option Bool)} {ρ : Nat → Nat} {t : LLLTerm}
    {R : List (Option Bool) → LLLTerm → Prop} (hR : TagRenInv R) (hρ : TagRen tags tags' ρ)
    (hw : TagWrap tags t R) : TagWrap tags' (rename ρ t) R := by
  induction hw with
  | base h => exact .base (hR _ _ ρ _ hρ h)
  | step hr _ ih => exact .step (reduces_rename ρ hr) (ih hR)

private theorem tagWrap_elim {tags : List (Option Bool)} {t : LLLTerm}
    {R : List (Option Bool) → LLLTerm → Prop} (hw : TagWrap tags t R) :
    ∃ v, ReducesTo t v ∧ R tags v := by
  induction hw with
  | base h => exact ⟨_, reduces_refl _, h⟩
  | step hr _ ih =>
      obtain ⟨v, hv1, hv2⟩ := ih
      exact ⟨v, reduces_trans hr hv1, hv2⟩

/-- `TagWrap` is idempotent whenever `R` is `BackClosed`. -/
private theorem tagWrap_join {tags : List (Option Bool)} {t : LLLTerm}
    {R : List (Option Bool) → LLLTerm → Prop} (hb : BackClosed R)
    (hw : TagWrap tags t (fun tg u => TagWrap tg u R)) : TagWrap tags t R := by
  obtain ⟨v, hv1, hv2⟩ := tagWrap_elim hw
  obtain ⟨w, hw1, hw2⟩ := tagWrap_elim hv2
  exact .step (reduces_trans hv1 hw1) (.base (hb tags w w (reduces_refl _) hw2))

/-- Logical-relation realizability for `!^k A`: closed `lightProm none v` unpacking down to `k = 0`. -/
def EvalBangL : Nat → (List (Option Bool) → LLLTerm → Prop) → List (Option Bool) → LLLTerm → Prop
  | 0, P, tags, t => TagWrap tags t P
  | k + 1, P, tags, t =>
      ∀ tags' ρ, TagRen tags tags' ρ →
        ∃ v, closedAt 0 v = true ∧ ReducesTo (rename ρ t) (.lightProm none v) ∧ EvalBangL k P [] v

/-- `EvalBangL` is invariant under tag-preserving renamings. -/
theorem evalBangL_tagRenInv (k : Nat) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) : TagRenInv (EvalBangL k P) := by
  cases k with
  | zero => exact fun _ _ _ _ hρ hw => tagWrap_rename hP hρ hw
  | succ k =>
      intro tags tags' ρ t hρ ht tags'' ρ' hρ'
      rw [rename_comp_all.1]
      exact ht tags'' (ρ' ∘ ρ) (fun i => (hρ' (ρ i)).trans (hρ i))

/-- `EvalBangL` is backward-closed under `ReducesTo`. -/
theorem evalBangL_backClosed : ∀ (k : Nat) (P : List (Option Bool) → LLLTerm → Prop),
    BackClosed (EvalBangL k P)
  | 0, _, _, _, _, hr, h => .step hr h
  | _ + 1, _, _, _, _, hr, h => fun tags' ρ hρ =>
      let ⟨v, hcv, hv, hev⟩ := h tags' ρ hρ
      ⟨v, hcv, reduces_trans (reduces_rename ρ hr) hv, hev⟩

/-- Logical-relation realizability for `§^k A`: closed `paraProm [] v` unpacking down to `k = 0`. -/
def EvalParaL : Nat → (List (Option Bool) → LLLTerm → Prop) → List (Option Bool) → LLLTerm → Prop
  | 0, P, tags, t => TagWrap tags t P
  | k + 1, P, tags, t =>
      ∀ tags' ρ, TagRen tags tags' ρ →
        ∃ v, closedAt 0 v = true ∧ ReducesTo (rename ρ t) (.paraProm [] v) ∧ EvalParaL k P [] v

/-- `EvalParaL` is invariant under tag-preserving renamings. -/
theorem evalParaL_tagRenInv (k : Nat) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) : TagRenInv (EvalParaL k P) := by
  cases k with
  | zero => exact fun _ _ _ _ hρ hw => tagWrap_rename hP hρ hw
  | succ k =>
      intro tags tags' ρ t hρ ht tags'' ρ' hρ'
      rw [rename_comp_all.1]
      exact ht tags'' (ρ' ∘ ρ) (fun i => (hρ' (ρ i)).trans (hρ i))

/-- `EvalParaL` is backward-closed under `ReducesTo`. -/
theorem evalParaL_backClosed : ∀ (k : Nat) (P : List (Option Bool) → LLLTerm → Prop),
    BackClosed (EvalParaL k P)
  | 0, _, _, _, _, hr, h => .step hr h
  | _ + 1, _, _, _, _, hr, h => fun tags' ρ hρ =>
      let ⟨v, hcv, hv, hev⟩ := h tags' ρ hρ
      ⟨v, hcv, reduces_trans (reduces_rename ρ hr) hv, hev⟩

private theorem evalBangL_of_closed {k : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {t : LLLTerm} (hc : closedAt 0 t = true) (h0 : EvalBangL k P [] t) :
    ∀ tags, EvalBangL k P tags t := by
  intro tags
  have hr : rename (· + tags.length) t = t := rename_closed0 hc _
  rw [← hr]
  exact evalBangL_tagRenInv k hP [] tags (· + tags.length) t (fun i => by simp) h0

private theorem evalParaL_of_closed {k : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {t : LLLTerm} (hc : closedAt 0 t = true) (h0 : EvalParaL k P [] t) :
    ∀ tags, EvalParaL k P tags t := by
  intro tags
  have hr : rename (· + tags.length) t = t := rename_closed0 hc _
  rw [← hr]
  exact evalParaL_tagRenInv k hP [] tags (· + tags.length) t (fun i => by simp) h0

private theorem evalBangL_promoteClosed : ∀ (k : Nat) {P : List (Option Bool) → LLLTerm → Prop}
    {t : LLLTerm}, closedAt 0 t = true →
    P [] t → EvalBangL k P [] (promoteClosed k t)
  | 0, _, _, _, h => .base h
  | k + 1, _, t, hc, h => by
      intro tags' ρ _
      have hpc : closedAt 0 (promoteClosed k t) = true := by
        induction k with
        | zero => exact hc
        | succ m _ => rfl
      have hren : rename ρ (.lightProm none (promoteClosed k t)) = .lightProm none (promoteClosed k t) := rfl
      dsimp only [promoteClosed]
      rw [hren]
      exact ⟨promoteClosed k t, hpc, reduces_refl _, evalBangL_promoteClosed k hc h⟩

/-- Restrict linear context `Γ` to slots selected by Boolean mask `m`. -/
def maskCtx (Γ : LinCtx) (m : Nat → Bool) : LinCtx :=
  match Γ with
  | [] => []
  | o :: rest => (if m 0 then o else none) :: maskCtx rest (fun i => m (i + 1))

private theorem maskCtx_allTrue : ∀ Γ : LinCtx, maskCtx Γ (fun _ => true) = Γ
  | [] => rfl
  | o :: Γ => congrArg (o :: ·) (maskCtx_allTrue Γ)

private theorem ctxSplit_mask :
    ∀ (Γ : LinCtx) (m₁ m₂ m : Nat → Bool),
      (∀ i < Γ.length, m₁ i = true → m₂ i = false) →
      (∀ i < Γ.length, (m₁ i || m₂ i) = m i) →
      CtxSplit (maskCtx Γ m₁) (maskCtx Γ m₂) (maskCtx Γ m)
  | [], _, _, _, _, _ => .nil
  | o :: rest, m₁, m₂, m, hdisj, hunion => by
      have h0d := hdisj 0 (Nat.zero_lt_succ _)
      have h0u := hunion 0 (Nat.zero_lt_succ _)
      have htl := ctxSplit_mask rest (fun i => m₁ (i + 1)) (fun i => m₂ (i + 1)) (fun i => m (i + 1))
        (fun i hi => hdisj (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hunion (i + 1) (Nat.succ_lt_succ hi))
      refine .cons ?_ htl
      cases o with
      | none => simp only [ite_self]; exact .none
      | some A =>
          cases hm1 : m₁ 0 <;> cases hm2 : m₂ 0
          · simp only [hm1, hm2, Bool.false_or] at h0u; simp [← h0u]; exact .none
          · simp only [hm1, hm2, Bool.false_or] at h0u; simp [← h0u]; exact .right A
          · simp only [hm1, hm2, Bool.true_or] at h0u; simp [← h0u]; exact .left A
          · exact absurd (h0d hm1) (by simp [hm2])

private theorem hasLLLType_mask_var :
    ∀ (Γ : LinCtx) (m : Nat → Bool) (i : Nat) (A : LLLTy),
      Γ[i]? = some (some A) → (∀ j < Γ.length, m j = (j == i)) →
      HasLLLType (maskCtx Γ m) (.var i) A
  | [], _, _, _, hget, _ => by simp at hget
  | _ :: rest, m, 0, A, hget, hm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hm0 : m 0 = true := by simpa using hm 0 (Nat.zero_lt_succ _)
      simpa [maskCtx, hm0] using HasLLLType.var (i := 0) rfl
  | _ :: rest, m, i + 1, A, hget, hm => by
      have ih := hasLLLType_mask_var rest (fun j => m (j + 1)) i A hget fun j hj => by
        simpa using hm (j + 1) (Nat.succ_lt_succ hj)
      have hm0 : m 0 = false := by simpa using hm 0 (Nat.zero_lt_succ _)
      simpa [maskCtx, hm0, rename] using ih.padPrefix [none]

private theorem hasLLLType_closed_app {Γ : LinCtx} {f a : LLLTerm} {A B : LLLTy}
    (hf : HasLLLType [] f (.lolli A B)) (ha : HasLLLType Γ a A) :
    HasLLLType Γ (.app f a) B :=
  .lolliE (ctxSplit_none_left Γ) (hasLLLType_closed_weaken hf) ha

private theorem hasLLLType_closed_app2 {Γ₁ Γ₂ Γ : LinCtx} {f a b : LLLTerm} {A B C : LLLTy}
    (hf : HasLLLType [] f (.lolli A (.lolli B C)))
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (ha : HasLLLType Γ₁ a A) (hb : HasLLLType Γ₂ b B) :
    HasLLLType Γ (.app (.app f a) b) C :=
  .lolliE hsp (hasLLLType_closed_app hf ha) hb

/-- Lift a closed linear map `f : A ⊸ B` through `k` `!`-boxes: `liftLightPromTy k A f : !^k A ⊸ !^k B`. -/
def liftLightPromTy : Nat → LLLTy → LLLTerm → LLLTerm
  | 0, _, f => f
  | k + 1, A, f => .lam (bangIter (k + 1) A) (.lightProm (some (.var 0)) (.app (liftLightPromTy k A f) (.var 0)))

/-- `liftLightPromTy k A f` has closed type `!^k A ⊸ !^k B` whenever `[] ⊢ f : A ⊸ B`. -/
theorem liftLightPromTy_hasType :
    ∀ (k : Nat) {A B : LLLTy} {f : LLLTerm},
      HasLLLType [] f (.lolli A B) →
      HasLLLType [] (liftLightPromTy k A f) (.lolli (bangIter k A) (bangIter k B))
  | 0, _, _, _, hf => hf
  | k + 1, _, _, _, hf =>
      .lolliI (.lightProm1 (.var rfl) (hasLLLType_closed_app (liftLightPromTy_hasType k hf) (.var rfl)))

private theorem liftLightPromTy_eval :
    ∀ (k : Nat) {A B : LLLTy} {f : LLLTerm} {P Q : List (Option Bool) → LLLTerm → Prop},
      HasLLLType [] f (.lolli A B) →
      (∀ t, P [] t → TagWrap [] (.app f t) Q) →
      ∀ x, EvalBangL k P [] x → EvalBangL k Q [] (.app (liftLightPromTy k A f) x)
  | 0, _, _, _, _, _, _, hstep, x, hx => by
      obtain ⟨v, hrv, hv⟩ := tagWrap_elim hx
      exact .step (reduces_appR hrv) (hstep v hv)
  | k + 1, A, _, f, P, Q, hf, hstep, x, hx => by
      intro tags' ρ _
      have hf_ty := liftLightPromTy_hasType (k + 1) hf
      have hf_ren : rename ρ (liftLightPromTy (k + 1) A f) = liftLightPromTy (k + 1) A f :=
        hasLLLType_closed_rename hf_ty ρ
      obtain ⟨vx, hcvx, hrx, hvx⟩ := hx [] (fun i => i) (fun _ => rfl)
      have hrx1 : ReducesTo x (.lightProm none vx) := by
        simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrx
      have hrx' : ReducesTo (rename ρ x) (.lightProm none vx) :=
        reduces_rename ρ hrx1
      have hocc_lam : occCount 0 (.lightProm (some (.var 0)) (.app (liftLightPromTy k A f) (.var 0))) ≤ 1 := by
        simp [occCount, occCountOpt]
      have hcl_body : closedAt 1 (.app (liftLightPromTy k A f) (.var 0)) = true := by
        have hcl_f := hasLLLType_closed_zero (liftLightPromTy_hasType k hf)
        simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcl_f]
      have hocc_body : occCount 0 (.app (liftLightPromTy k A f) (.var 0)) ≤ 1 := by
        have ho := occCount_eq_zero_closed_local.1 _ (hasLLLType_closed_zero (liftLightPromTy_hasType k hf))
          (Nat.zero_le 0)
        simp [occCount, ho]
      have hsub_lam : substTop (.lightProm none vx)
          (.lightProm (some (.var 0)) (.app (liftLightPromTy k A f) (.var 0))) =
          .lightProm (some (.lightProm none vx)) (.app (liftLightPromTy k A f) (.var 0)) := rfl
      have hsub_body : substTop vx (.app (liftLightPromTy k A f) (.var 0)) =
          .app (liftLightPromTy k A f) vx := by
        simp [substTop, subst, hasLLLType_closed_subst (liftLightPromTy_hasType k hf)]
      have hred1 : ReducesTo (.app (rename ρ (liftLightPromTy (k + 1) A f)) (rename ρ x))
          (.lightProm (some (.lightProm none vx)) (.app (liftLightPromTy k A f) (.var 0))) := by
        rw [hf_ren]
        refine reduces_trans (reduces_appR hrx') ?_
        exact reduces_single (hsub_lam ▸ LLLStep.betaLolli _ _ _ hocc_lam)
      have hred2 : ReducesTo (.lightProm (some (.lightProm none vx)) (.app (liftLightPromTy k A f) (.var 0)))
          (.lightProm none (.app (liftLightPromTy k A f) vx)) :=
        reduces_single (hsub_body ▸ LLLStep.betaLightLight0 vx (.app (liftLightPromTy k A f) (.var 0))
          hocc_body hcl_body hcvx)
      have hc_res : closedAt 0 (.app (liftLightPromTy k A f) vx) = true := by
        simp [closedAt, hasLLLType_closed_zero (liftLightPromTy_hasType k hf), hcvx]
      exact ⟨.app (liftLightPromTy k A f) vx, hc_res, reduces_trans hred1 hred2,
        liftLightPromTy_eval k hf hstep vx hvx⟩

/-- Lift a closed linear map `f : A ⊸ B` through `k` `§`-boxes: `liftParaPromTy k A f : §^k A ⊸ §^k B`. -/
def liftParaPromTy : Nat → LLLTy → LLLTerm → LLLTerm
  | 0, _, f => f
  | k + 1, A, f => .lam (paraIter (k + 1) A) (.paraProm [.var 0] (.app (liftParaPromTy k A f) (.var 0)))

/-- `liftParaPromTy k A f` has closed type `§^k A ⊸ §^k B` whenever `[] ⊢ f : A ⊸ B`. -/
theorem liftParaPromTy_hasType :
    ∀ (k : Nat) {A B : LLLTy} {f : LLLTerm},
      HasLLLType [] f (.lolli A B) →
      HasLLLType [] (liftParaPromTy k A f) (.lolli (paraIter k A) (paraIter k B))
  | 0, _, _, _, hf => hf
  | k + 1, A, _, _, hf =>
      .lolliI (.paraProm (Bs := [(false, paraIter k A)])
        (.cons (.cons (.left (paraIter (k + 1) A)) .nil) (.var rfl) .nil)
        (hasLLLType_closed_app (liftParaPromTy_hasType k hf) (.var rfl)))

private theorem liftParaPromTy_eval :
    ∀ (k : Nat) {A B : LLLTy} {f : LLLTerm} {P Q : List (Option Bool) → LLLTerm → Prop},
      HasLLLType [] f (.lolli A B) →
      (∀ t, P [] t → TagWrap [] (.app f t) Q) →
      ∀ x, EvalParaL k P [] x → EvalParaL k Q [] (.app (liftParaPromTy k A f) x)
  | 0, _, _, _, _, _, _, hstep, x, hx => by
      obtain ⟨v, hrv, hv⟩ := tagWrap_elim hx
      exact .step (reduces_appR hrv) (hstep v hv)
  | k + 1, A, _, f, P, Q, hf, hstep, x, hx => by
      intro tags' ρ _
      have hf_ty := liftParaPromTy_hasType (k + 1) hf
      have hf_ren : rename ρ (liftParaPromTy (k + 1) A f) = liftParaPromTy (k + 1) A f :=
        hasLLLType_closed_rename hf_ty ρ
      obtain ⟨vx, hcvx, hrx, hvx⟩ := hx [] (fun i => i) (fun _ => rfl)
      have hrx1 : ReducesTo x (.paraProm [] vx) := by
        simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrx
      have hrx' : ReducesTo (rename ρ x) (.paraProm [] vx) :=
        reduces_rename ρ hrx1
      have hocc_lam : occCount 0 (.paraProm [.var 0] (.app (liftParaPromTy k A f) (.var 0))) ≤ 1 := by
        simp [occCount, occCountList]
      have hocc_body : occCount 0 (.app (liftParaPromTy k A f) (.var 0)) ≤ 1 := by
        have ho := occCount_eq_zero_closed_local.1 _ (hasLLLType_closed_zero (liftParaPromTy_hasType k hf))
          (Nat.zero_le 0)
        simp [occCount, ho]
      have hsub_lam : substTop (.paraProm [] vx) (.paraProm [.var 0] (.app (liftParaPromTy k A f) (.var 0))) =
          .paraProm [.paraProm [] vx] (.app (liftParaPromTy k A f) (.var 0)) := rfl
      have hred1 : ReducesTo (.app (rename ρ (liftParaPromTy (k + 1) A f)) (rename ρ x))
          (.paraProm [.paraProm [] vx] (.app (liftParaPromTy k A f) (.var 0))) := by
        rw [hf_ren]
        exact reduces_trans (reduces_appR hrx') (reduces_single (hsub_lam ▸ LLLStep.betaLolli _ _ _ hocc_lam))
      have hred2 : ReducesTo (.paraProm [.paraProm [] vx] (.app (liftParaPromTy k A f) (.var 0)))
          (.paraProm [] (.app (liftParaPromTy k A f) vx)) := by
        have hp := reduces_paraProm_peel_para0 hcvx hocc_body (vs := [])
        have hsub_body : substTop vx (.app (liftParaPromTy k A f) (.var 0)) =
            .app (liftParaPromTy k A f) vx := by
          simp [substTop, subst, hasLLLType_closed_subst (liftParaPromTy_hasType k hf)]
        rwa [hsub_body] at hp
      have hc_res : closedAt 0 (.app (liftParaPromTy k A f) vx) = true := by
        simp [closedAt, hasLLLType_closed_zero (liftParaPromTy_hasType k hf), hcvx]
      exact ⟨.app (liftParaPromTy k A f) vx, hc_res, reduces_trans hred1 hred2,
        liftParaPromTy_eval k hf hstep vx hvx⟩

/-- Monoidal `§`-application combinator `seqPara A B : §(A ⊸ B) ⊸ §A ⊸ §B`. -/
def seqPara (A B : LLLTy) : LLLTerm :=
  .lam (.para (.lolli A B)) (.lam (.para A) (.paraProm [.var 1, .var 0] (.app (.var 0) (.var 1))))

/-- `seqPara A B` has closed type `§(A ⊸ B) ⊸ §A ⊸ §B`. -/
theorem seqPara_hasType (A B : LLLTy) :
    HasLLLType [] (seqPara A B) (.lolli (.para (.lolli A B)) (.lolli (.para A) (.para B))) :=
  .lolliI (.lolliI (.paraProm (Bs := [(false, .lolli A B), (false, A)])
    (.cons (.cons (.right (.para A)) (.cons (.left (.para (.lolli A B))) .nil)) (.var rfl)
      (.cons (.cons (.left (.para A)) (.cons .none .nil)) (.var rfl) .nil))
    (.lolliE (.cons (.left (.lolli A B)) (.cons (.right A) .nil)) (.var rfl) (.var rfl))))

private theorem seqPara_eval {A B : LLLTy} {f x : LLLTerm} :
    ∀ f0 x0, ReducesTo f (.paraProm [] f0) → closedAt 0 f0 = true →
      ReducesTo x (.paraProm [] x0) → closedAt 0 x0 = true →
      ReducesTo (.app (.app (seqPara A B) f) x) (.paraProm [] (.app f0 x0)) := by
  intro f0 x0 hrf hcf hrx hcx
  have h1 : ReducesTo (.app (.app (seqPara A B) f) x)
      (.app (.app (seqPara A B) (.paraProm [] f0)) (.paraProm [] x0)) :=
    reduces_app (reduces_appR hrf) hrx
  have hlam1 : ReducesTo (.app (.app (seqPara A B) (.paraProm [] f0)) (.paraProm [] x0))
      (.app (.lam (.para A) (.paraProm [rename (· + 1) (.paraProm [] f0), .var 0] (.app (.var 0) (.var 1))))
        (.paraProm [] x0)) := by
    have hocc : occCount 0 (.lam (.para A) (.paraProm [.var 1, .var 0] (.app (.var 0) (.var 1)))) ≤ 1 := by
      simp [occCount, occCountList]
    have hs := LLLStep.betaLolli (.para (.lolli A B)) _ (.paraProm [] f0) hocc
    exact reduces_appL (reduces_single hs)
  have hf0_ren : rename (· + 1) (.paraProm [] f0) = .paraProm [] f0 := rfl
  have hlam2 : ReducesTo
      (.app (.lam (.para A) (.paraProm [.paraProm [] f0, .var 0] (.app (.var 0) (.var 1)))) (.paraProm [] x0))
      (.paraProm [.paraProm [] f0, .paraProm [] x0] (.app (.var 0) (.var 1))) := by
    have hocc : occCount 0 (.paraProm [.paraProm [] f0, .var 0] (.app (.var 0) (.var 1))) ≤ 1 := by
      simp [occCount, occCountList]
    exact reduces_single (LLLStep.betaLolli (.para A) _ (.paraProm [] x0) hocc)
  have hpeel := paraProm_peel_list [.paraProm [] f0, .paraProm [] x0] [f0, x0] (.app (.var 0) (.var 1))
    (.cons ⟨Or.inr (reduces_refl _), hcf⟩ (.cons ⟨Or.inr (reduces_refl _), hcx⟩ .nil))
    (fun y => by cases y with | zero => simp [occCount] | succ y' => cases y' <;> simp [occCount])
    (by simp [closedAt])
  have hfold : [f0, x0].foldl (fun acc v => substTop v acc) (.app (.var 0) (.var 1)) = .app f0 x0 := by
    simp only [List.foldl_cons, List.foldl_nil, substTop, subst, subst_closed0 hcf]
  rw [hfold] at hpeel
  rw [hf0_ren] at hlam1
  exact reduces_trans h1 (reduces_trans hlam1 (reduces_trans hlam2 hpeel))

/-- Semantic representation of natural number `n : Nat` at paragraph depth `d` (`NatLLL d`),
polymorphic across arbitrary type instantiations `A : LLLTy` and type substitutions `σ`. -/
def RepresentsNatLLL (d n : Nat) (t : LLLTerm) : Prop :=
  ∀ (σ : Nat → LLLTy) (A : LLLTy)
    (P : List (Option Bool) → LLLTerm → Prop) (I : Nat → List (Option Bool) → LLLTerm → Prop),
    TagRenInv P → (∀ i, TagRenInv (I i)) →
    (∀ i tg f₀ y, P tg f₀ → TagWrap tg y (I i) → TagWrap tg (.app f₀ y) (I (i + 1))) →
    ∀ (tags : List (Option Bool)) (f : LLLTerm),
      EvalBangL 1 P tags f →
      EvalParaL d (fun tg fn => ∀ tg' ρ' y, TagRen tg tg' ρ' →
        TagWrap tg' y (I 0) → TagWrap tg' (.app (rename ρ' fn) y) (I n))
        tags (.app (.tApp (tySubstTerm σ t) A) f)

/-- Semantic representation of binary word `w : LLLWord` at depth `1` (`WordLLL`),
polymorphic across arbitrary type instantiations `A : LLLTy` and type substitutions `σ`. -/
def RepresentsWordLLL (w : LLLWord) (tags : List (Option Bool)) (t : LLLTerm) : Prop :=
  ∀ (σ : Nat → LLLTy) (A : LLLTy) (P₀ P₁ : List (Option Bool) → LLLTerm → Prop)
    (I : LLLWord → List (Option Bool) → LLLTerm → Prop),
    TagRenInv P₀ → TagRenInv P₁ → (∀ u, TagRenInv (I u)) →
    (∀ u tg g y, P₀ tg g → TagWrap tg y (I u) → TagWrap tg (.app g y) (I (false :: u))) →
    (∀ u tg g y, P₁ tg g → TagWrap tg y (I u) → TagWrap tg (.app g y) (I (true :: u))) →
    ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (f₀ f₁ : LLLTerm),
      TagRen tags tags' ρ →
      EvalBangL 1 P₀ tags' f₀ → EvalBangL 1 P₁ tags' f₁ →
      EvalParaL 1 (fun tg fn => ∀ tg' ρ' y, TagRen tg tg' ρ' →
        TagWrap tg' y (I []) → TagWrap tg' (.app (rename ρ' fn) y) (I w))
        tags' (.app (.app (.tApp (tySubstTerm σ (rename ρ t)) A) f₀) f₁)

private theorem tyRename_wordLLL (ρ : Nat → Nat) : tyRename ρ WordLLL = WordLLL := by
  simp [WordLLL, WordLLLAt, tyRename, tyRename_bangIter, tyRename_paraIter, liftTyRen]

/-- Coerce `§^m WordLLL` to `WordLLLAt (m + 1)` via nested `paraProm` boxes. -/
def coerceParaWordToAt : Nat → LLLTerm
  | 0 => .lam WordLLL (.var 0)
  | m + 1 =>
      let F := LLLTy.lolli (.tvar 0) (.tvar 0)
      .lam (paraIter (m + 1) WordLLL) (.tLam (.lam (bangIter (m + 2) F) (.lam (bangIter (m + 2) F)
        (.paraProm [.var 2, .var 1, .var 0]
          (.app (.app (.tApp (.app (coerceParaWordToAt m) (.var 0)) (.tvar 0)) (.var 1)) (.var 2))))))

/-- `coerceParaWordToAt m` has closed type `§^m WordLLL ⊸ WordLLLAt (m + 1)`. -/
theorem coerceParaWordToAt_hasType :
    ∀ m : Nat, HasLLLType [] (coerceParaWordToAt m) (.lolli (paraIter m WordLLL) (WordLLLAt (m + 1)))
  | 0 => .lolliI (.var rfl)
  | m + 1 => by
      let F := LLLTy.lolli (.tvar 0) (.tvar 0)
      let Γ := [some (bangIter (m + 2) F), some (bangIter (m + 2) F), some (paraIter (m + 1) WordLLL)]
      have hargs : HasLLLTypeList Γ [.var 2, .var 1, .var 0]
          ([(false, paraIter m WordLLL), (true, bangIter (m + 1) F), (true, bangIter (m + 1) F)].map paraOuterTy) :=
        .cons (.cons (.right _) (.cons (.right _) (.cons (.left _) .nil))) (.var rfl)
          (.cons (.cons (.right _) (.cons (.left _) (.cons .none .nil))) (.var rfl)
            (.cons (.cons (.left _) (.cons .none (.cons .none .nil))) (.var rfl) .nil))
      have ih := coerceParaWordToAt_hasType m
      have hinner : HasLLLType
          [some (paraIter m WordLLL), some (bangIter (m + 1) F), some (bangIter (m + 1) F)]
          (.app (.app (.tApp (.app (coerceParaWordToAt m) (.var 0)) (.tvar 0)) (.var 1)) (.var 2))
          (paraIter (m + 1) F) := by
        have hm0 := hasLLLType_closed_app ih (.var (Γ := [some (paraIter m WordLLL), none, none]) (i := 0) rfl)
        have hta : HasLLLType [some (paraIter m WordLLL), none, none]
            (.tApp (.app (coerceParaWordToAt m) (.var 0)) (.tvar 0))
            (.lolli (bangIter (m + 1) F) (.lolli (bangIter (m + 1) F) (paraIter (m + 1) F))) := by
          have h := HasLLLType.forallE hm0 (B := .tvar 0)
          have hty : tySubstTop
              (.lolli (bangIter (m + 1) F) (.lolli (bangIter (m + 1) F) (paraIter (m + 1) F)))
              (.tvar 0) =
              .lolli (bangIter (m + 1) F) (.lolli (bangIter (m + 1) F) (paraIter (m + 1) F)) := by
            simp [tySubstTop, tySubst, tySubst_bangIter, tySubst_paraIter, F]
          change HasLLLType [some (paraIter m WordLLL), none, none]
            (.tApp (.app (coerceParaWordToAt m) (.var 0)) (.tvar 0))
            (tySubstTop (.lolli (bangIter (m + 1) F) (.lolli (bangIter (m + 1) F) (paraIter (m + 1) F))) (.tvar 0)) at h
          rwa [hty] at h
        have ha1 : HasLLLType [some (paraIter m WordLLL), some (bangIter (m + 1) F), none]
            (.app (.tApp (.app (coerceParaWordToAt m) (.var 0)) (.tvar 0)) (.var 1))
            (.lolli (bangIter (m + 1) F) (paraIter (m + 1) F)) :=
          .lolliE (.cons (.left _) (.cons (.right _) (.cons .none .nil))) hta (.var rfl)
        exact .lolliE (.cons (.left _) (.cons (.left _) (.cons (.right _) .nil))) ha1 (.var rfl)
      have hbody : HasLLLType Γ (.paraProm [.var 2, .var 1, .var 0]
          (.app (.app (.tApp (.app (coerceParaWordToAt m) (.var 0)) (.tvar 0)) (.var 1)) (.var 2)))
          (paraIter (m + 2) F) :=
        .paraProm hargs hinner
      refine .lolliI (.forallI (.lolliI (.lolliI ?_)))
      simpa [Γ, ctxTyRename, tyRename_paraIter, tyRename_wordLLL] using hbody

private theorem subst_congr_occ_all :
    (∀ (t : LLLTerm) (σ₁ σ₂ : Nat → LLLTerm),
      (∀ x, occCount x t ≠ 0 → σ₁ x = σ₂ x) → subst σ₁ t = subst σ₂ t) ∧
    (∀ (o : Option LLLTerm) (σ₁ σ₂ : Nat → LLLTerm),
      (∀ x, occCountOpt x o ≠ 0 → σ₁ x = σ₂ x) → substOpt σ₁ o = substOpt σ₂ o) ∧
    (∀ (ts : List LLLTerm) (σ₁ σ₂ : Nat → LLLTerm),
      (∀ x, occCountList x ts ≠ 0 → σ₁ x = σ₂ x) → substList σ₁ ts = substList σ₂ ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ₁ σ₂ h; exact h x (by simp [occCount])
  · intro _ _ _; rfl
  · intro s b ih1 ih2 σ₁ σ₂ h
    exact congrArg₂ LLLTerm.letUnit
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
      (ih2 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
  · intro ty b ih σ₁ σ₂ h
    refine congrArg (LLLTerm.lam ty) (ih _ _ fun x hx => ?_)
    cases x with
    | zero => rfl
    | succ x' =>
        simp only [liftSubst, show ¬ x' + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact congrArg (rename (· + 1)) (h x' (by simpa [occCount] using hx))
  · intro f a ih1 ih2 σ₁ σ₂ h
    exact congrArg₂ LLLTerm.app
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
      (ih2 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
  · intro a b ih1 ih2 σ₁ σ₂ h
    exact congrArg₂ LLLTerm.pair
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
      (ih2 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
  · intro s b ih1 ih2 σ₁ σ₂ h
    refine congrArg₂ LLLTerm.letPair
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
      (ih2 _ _ fun x hx => ?_)
    by_cases hlt : x < 2
    · simp [liftSubst, hlt]
    · simp only [liftSubst, show ¬ x < 2 from hlt, ↓reduceIte]
      have hx' : occCount (x - 2 + 2) b ≠ 0 := by simpa [show x - 2 + 2 = x by omega] using hx
      exact congrArg (rename (· + 2)) (h (x - 2) (by simp [occCount]; omega))
  · intro ty v ih σ₁ σ₂ h; exact congrArg (LLLTerm.inl ty) (ih σ₁ σ₂ h)
  · intro ty v ih σ₁ σ₂ h; exact congrArg (LLLTerm.inr ty) (ih σ₁ σ₂ h)
  · intro env s u₁ u₂ ih1 ih2 _ _ σ₁ σ₂ h
    dsimp only [subst]
    rw [ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)),
      ih2 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega))]
  · intro b ih σ₁ σ₂ h
    exact congrArg LLLTerm.tLam (ih _ _ fun x hx => congrArg tyShiftTerm (h x hx))
  · intro f ty ih σ₁ σ₂ h; exact congrArg (LLLTerm.tApp · ty) (ih σ₁ σ₂ h)
  · intro o b ih _ σ₁ σ₂ h; exact congrArg (LLLTerm.lightProm · b) (ih σ₁ σ₂ h)
  · intro args b ih _ σ₁ σ₂ h; exact congrArg (LLLTerm.paraProm · b) (ih σ₁ σ₂ h)
  · intro s b ih1 ih2 σ₁ σ₂ h
    exact congrArg₂ LLLTerm.weakenBang
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
      (ih2 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
  · intro s b ih1 ih2 σ₁ σ₂ h
    refine congrArg₂ LLLTerm.contractBang
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCount]; omega)))
      (ih2 _ _ fun x hx => ?_)
    by_cases hlt : x < 2
    · simp [liftSubst, hlt]
    · simp only [liftSubst, show ¬ x < 2 from hlt, ↓reduceIte]
      have hx' : occCount (x - 2 + 2) b ≠ 0 := by simpa [show x - 2 + 2 = x by omega] using hx
      exact congrArg (rename (· + 2)) (h (x - 2) (by simp [occCount]; omega))
  · intro _ _ _; rfl
  · intro t ih σ₁ σ₂ h; exact congrArg some (ih σ₁ σ₂ h)
  · intro _ _ _; rfl
  · intro t ts ih1 ih2 σ₁ σ₂ h
    exact congrArg₂ List.cons
      (ih1 σ₁ σ₂ (fun x hx => h x (by simp [occCountList]; omega)))
      (ih2 σ₁ σ₂ (fun x hx => h x (by simp [occCountList]; omega)))

private theorem substPair_subst_lift2 {P b : LLLTerm} {σ : Nat → LLLTerm} (_ : closedAt 0 P = true) :
    substPair P P (subst (liftSubst 2 σ) b) =
      subst (fun | 0 => P | 1 => P | j + 2 => σ j) b := by
  dsimp only [substPair]
  rw [subst_comp_all.1]
  refine subst_congr_all.1 b fun x => ?_
  cases x with
  | zero => dsimp only [liftSubst]; rfl
  | succ x' =>
      cases x' with
      | zero => dsimp only [liftSubst]; rfl
      | succ j =>
          simp only [liftSubst, show ¬ (j + 2 < 2) by omega, ↓reduceIte, subst_rename_all.1]
          exact (subst_congr_all.1 (σ j) fun _ => rfl).trans (subst_id_all.1 (σ j))

private theorem expandBangTop_red :
    ∀ (k : Nat) {A C : LLLTy} {Γ : LinCtx} {u : LLLTerm} (vf : LLLTerm) (outer : Nat → LLLTerm),
      closedAt 0 vf = true →
      HasLLLType (expandCtx k A Γ) u C →
      ReducesTo
        (subst (fun | 0 => .lightProm none vf | i + 1 => outer i) (expandBangTop k u))
        (subst (fun i =>
          if i ∈ expandVars k then .lightProm none vf
          else if i < expandShift k then .var i else outer (i - expandShift k)) u)
  | 0, A, _, Γ, u, vf, outer, _, hu => by
      have hu0 : occCount 0 u = 0 := by
        have h := (hasLLLType_occ_closed.1 hu).1 0
        simp [expandCtx, lllSlotWt] at h; omega
      simp only [expandBangTop, subst]
      refine reduces_trans (reduces_single (.betaWeaken0 vf _)) ?_
      have heq : subst (fun | 0 => .lightProm none vf | i + 1 => outer i) u =
          subst (fun i =>
            if i ∈ expandVars 0 then .lightProm none vf
            else if i < expandShift 0 then .var i else outer (i - expandShift 0)) u := by
        refine subst_congr_occ_all.1 u _ _ fun x hx => ?_
        cases x with
        | zero => exact absurd hu0 hx
        | succ j => simp [expandVars, expandShift]
      rw [heq]
      exact reduces_refl _
  | 1, _, _, _, u, vf, outer, _, _ => by
      simp only [expandBangTop]
      have heq : subst (fun | 0 => .lightProm none vf | i + 1 => outer i) u =
          subst (fun i =>
            if i ∈ expandVars 1 then .lightProm none vf
            else if i < expandShift 1 then .var i else outer (i - expandShift 1)) u := by
        refine subst_congr_all.1 u fun
          | 0 => by simp [expandVars]
          | j + 1 => by simp [expandVars, expandShift]
      rw [heq]
      exact reduces_refl _
  | m + 2, A, C, Γ, u, vf, outer, hcvf, hu => by
      let P := LLLTerm.lightProm none vf
      let σ : Nat → LLLTerm := fun | 0 => P | i + 1 => outer i
      have hty := expandBangTop_hasType (m + 1) (A := A) (C := C) (Γ := some (.bang A) :: none :: Γ) hu
      have h0 : occCount 0 (subst (liftSubst 2 σ) (expandBangTop (m + 1) u)) ≤ 1 := by
        rw [occCount_subst_lift 2 σ _ (by decide)]
        exact hasLLLType_occCount_le_one hty 0
      have h1 : occCount 1 (subst (liftSubst 2 σ) (expandBangTop (m + 1) u)) ≤ 1 := by
        rw [occCount_subst_lift 2 σ _ (by decide)]
        exact hasLLLType_occCount_le_one hty 1
      have hstep : ReducesTo (subst σ (expandBangTop (m + 2) u))
          (substPair (.lightProm none vf) (.lightProm none vf) (subst (liftSubst 2 σ) (expandBangTop (m + 1) u))) := by
        dsimp only [expandBangTop, subst]
        exact reduces_single (.betaContract0 vf _ h0 h1 hcvf)
      rw [substPair_subst_lift2 (rfl : closedAt 0 (.lightProm none vf) = true)] at hstep
      let outer' : Nat → LLLTerm := fun | 0 => P | i + 1 => σ i
      have heq_in : (fun | 0 => P | 1 => P | j + 2 => σ j) =
          (fun | 0 => P | i + 1 => outer' i) := by
        funext i; cases i with
        | zero => rfl
        | succ i' => cases i' with | zero => rfl | succ j => rfl
      rw [heq_in] at hstep
      have ih := expandBangTop_red (m + 1) (A := A) (C := C) (Γ := some (.bang A) :: none :: Γ)
        vf outer' hcvf hu
      have hnone : occCount (expandShift (m + 1) + 1) u = 0 := by
        let ecx := expandCtx (m + 1) A (some (.bang A) :: none :: Γ)
        have h := (hasLLLType_occ_closed.1 hu).1 (expandShift (m + 1) + 1)
        have hget : ecx[expandShift (m + 1) + 1]? = some none :=
          expandCtx_outer_getElem (m + 1) A (some (.bang A) :: none :: Γ) 1
        change occCount (expandShift (m + 1) + 1) u ≤ lllSlotWt (ecx[expandShift (m + 1) + 1]?) at h
        rw [hget] at h
        simp only [lllSlotWt] at h
        omega
      have hcongr : subst (fun i =>
            if i ∈ expandVars (m + 1) then P
            else if i < expandShift (m + 1) then .var i else outer' (i - expandShift (m + 1))) u =
          subst (fun i =>
            if i ∈ expandVars (m + 2) then P
            else if i < expandShift (m + 2) then .var i else outer (i - expandShift (m + 2))) u := by
        refine subst_congr_occ_all.1 u _ _ fun x hx => ?_
        by_cases hm1 : x ∈ expandVars (m + 1)
        · have hm2 : x ∈ expandVars (m + 2) := by simp [expandVars, hm1]
          simp [hm1, hm2]
        · by_cases hs1 : x < expandShift (m + 1)
          · have hnm2 : x ∉ expandVars (m + 2) := by
              simp only [expandVars, List.mem_append, List.mem_singleton]
              intro h; rcases h with h | rfl
              · exact hm1 h
              · omega
            have hs2 : x < expandShift (m + 2) := by simp only [expandShift]; omega
            simp [hm1, hs1, hnm2, hs2]
          · by_cases heq0 : x = expandShift (m + 1)
            · subst heq0
              have hm2 : expandShift (m + 1) ∈ expandVars (m + 2) := by simp [expandVars]
              simp [hm1, hm2, outer']
            · by_cases heq1 : x = expandShift (m + 1) + 1
              · subst heq1; exact absurd hnone hx
              · have hxgt : expandShift (m + 1) + 2 ≤ x := by omega
                have hnm2 : x ∉ expandVars (m + 2) := by
                  simp only [expandVars, List.mem_append, List.mem_singleton]
                  intro h; rcases h with h | h
                  · have := expandVars_lt_shift (m + 1) h; omega
                  · omega
                have hs2 : ¬ x < expandShift (m + 2) := by simp only [expandShift]; omega
                simp only [hm1, hs1, hnm2, ↓reduceIte]
                obtain ⟨j, hj⟩ : ∃ j, x - expandShift (m + 1) = j + 2 :=
                  ⟨x - (expandShift (m + 1) + 2), by omega⟩
                have hj2 : x - (expandShift (m + 1) + 2) = j := by omega
                have hns : ¬ x < expandShift (m + 1) + 2 := by omega
                simp only [expandShift, hns, ↓reduceIte]
                rw [hj, hj2]
      rw [hcongr] at ih
      exact reduces_trans hstep ih

/-- Build unary Church application chain `var k (... (var 1 (var 0)))` inside `natConstLLL`. -/
def buildNatChain : Nat → LLLTerm
  | 0 => .var 0
  | k + 1 => .app (.var (k + 1)) (buildNatChain k)

private theorem buildNatChain_hasType :
    ∀ (k : Nat) (Γ : LinCtx) (X : LLLTy),
      (∀ v < k, Γ[v]? = some (some (.lolli X X))) →
      HasLLLType (some X :: Γ) (buildNatChain k) X
  | 0, _, _, _ => .var rfl
  | k + 1, Γ, X, hg => by
      obtain ⟨Γv, Γr, hsp_v, hv1, _, _, hrest⟩ :=
        ctxSplit_clear_slot Γ k (.lolli X X) (hg k (Nat.lt_succ_self k))
      have ih := buildNatChain_hasType k Γr X fun v hv => by
        rw [hrest v (by omega)]
        exact hg v (Nat.lt_trans hv (Nat.lt_succ_self k))
      exact .lolliE (.cons (.right X) hsp_v) (.var hv1) ih

/-- Closed `NatLLL 1` numeral constant `natConstLLL n`. -/
def natConstLLL (n : Nat) : LLLTerm :=
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  .tLam (.lam (.bang F) (expandBangTop n
    (.paraProm ((expandVars n).map LLLTerm.var) (.lam (.tvar 0) (buildNatChain n)))))

/-- `natConstLLL n` has closed type `NatLLL 1`. -/
theorem natConstLLL_hasType (n : Nat) : HasLLLType [] (natConstLLL n) (NatLLL 1) := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let Γn := expandCtx n F []
  let Bs := List.replicate n (true, F)
  have hlen : (expandVars n).length = (Bs.map paraOuterTy).length := by
    simp [Bs, expandVars_length]
  obtain ⟨Γ₁, Γ₂, hsp, hargs, _⟩ :=
    ctxSplit_extract_vars (expandVars n) Γn (Bs.map paraOuterTy) hlen (expandVars_nodup n)
      fun k hk => by
        have h := expandVars_getElem n F [] hk
        simpa [Bs, paraOuterTy, Γn] using h
  have hargs_full : HasLLLTypeList Γn ((expandVars n).map LLLTerm.var) (Bs.map paraOuterTy) :=
    HasLLLType.weakenSplit_all.2 hargs hsp
  have hchain : HasLLLType (some (.tvar 0) :: Bs.map (fun p => some p.2)) (buildNatChain n) (.tvar 0) :=
    buildNatChain_hasType n (Bs.map (fun p => some p.2)) (.tvar 0) fun v hv => by
      simp [Bs, F, hv]
  exact .forallI (.lolliI (expandBangTop_hasType n (.paraProm (Bs := Bs) hargs_full (.lolliI hchain))))

/-- Iterate term application `f^k y` (`iterApp f y 0 = y`, `iterApp f y (k+1) = .app f (iterApp f y k)`). -/
def iterApp (f y : LLLTerm) : Nat → LLLTerm
  | 0 => y
  | k + 1 => .app f (iterApp f y k)

private theorem iterApp_occCount_var0 {vf : LLLTerm} (hcvf : closedAt 0 vf = true) :
    ∀ k, occCount 0 (iterApp vf (.var 0) k) ≤ 1
  | 0 => by simp [iterApp, occCount]
  | k + 1 => by
      have hv0 : occCount 0 vf = 0 := occCount_eq_zero_closed_local.1 vf hcvf (Nat.zero_le 0)
      have ih := iterApp_occCount_var0 hcvf k
      simp only [iterApp, occCount, hv0, Nat.zero_add]; exact ih

private theorem substTop_iterApp_var0 {vf y : LLLTerm} (hcvf : closedAt 0 vf = true) :
    ∀ k, substTop y (iterApp vf (.var 0) k) = iterApp vf y k
  | 0 => rfl
  | k + 1 => by
      simp only [iterApp, substTop, subst, subst_closed0 hcvf]
      exact congrArg (LLLTerm.app vf) (substTop_iterApp_var0 hcvf k)

private theorem iterApp_closedAt1_var0 {vf : LLLTerm} (hcvf : closedAt 0 vf = true) :
    ∀ k, closedAt 1 (iterApp vf (.var 0) k) = true
  | 0 => rfl
  | k + 1 => by
      simp only [iterApp, closedAt, Bool.and_eq_true]
      exact ⟨closedAt_mono_local.1 vf (Nat.zero_le 1) hcvf, iterApp_closedAt1_var0 hcvf k⟩

private theorem substList_map_var_const {σ : Nat → LLLTerm} {P : LLLTerm} :
    ∀ xs : List Nat, (∀ v ∈ xs, σ v = P) →
      substList σ (xs.map LLLTerm.var) = List.replicate xs.length P
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.map_cons, substList, subst, List.length_cons, List.replicate_succ]
      exact congrArg₂ List.cons (h x List.mem_cons_self)
        (substList_map_var_const xs fun v hv => h v (List.mem_cons_of_mem x hv))

private theorem tySubstTerm_expandBangTop (σ : Nat → LLLTy) :
    ∀ (k : Nat) (u : LLLTerm), tySubstTerm σ (expandBangTop k u) = expandBangTop k (tySubstTerm σ u)
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, u => congrArg (LLLTerm.contractBang (.var 0)) (tySubstTerm_expandBangTop σ (m + 1) u)

private theorem tySubstTerm_buildNatChain (σ : Nat → LLLTy) :
    ∀ k : Nat, tySubstTerm σ (buildNatChain k) = buildNatChain k
  | 0 => rfl
  | k + 1 => congrArg (LLLTerm.app (.var (k + 1))) (tySubstTerm_buildNatChain σ k)

private theorem foldl_substTop_replicate_lam {vf : LLLTerm} (hcvf : closedAt 0 vf = true) (ty : LLLTy) :
    ∀ (m : Nat) (u : LLLTerm),
      (List.replicate m vf).foldl (fun acc v => substTop v acc) (.lam ty u) =
        .lam ty (subst (fun | 0 => .var 0 | i + 1 => if i < m then vf else .var (i + 1 - m)) u)
  | 0, u => by
      simp only [List.replicate_zero, List.foldl_nil]
      refine congrArg (LLLTerm.lam ty) ?_
      exact (subst_id_all.1 u).symm.trans (subst_congr_all.1 u fun | 0 => rfl | i + 1 => by simp)
  | m + 1, u => by
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [foldl_substTop_replicate_lam hcvf ty m u]
      dsimp only [substTop, subst]
      refine congrArg (LLLTerm.lam ty) ?_
      rw [subst_comp_all.1]
      refine subst_congr_all.1 u fun x => ?_
      cases x with
      | zero => rfl
      | succ i =>
          by_cases him : i < m
          · have him1 : i < m + 1 := Nat.lt_succ_of_lt him
            simp only [him, him1, ↓reduceIte, subst_closed0 hcvf]
          · by_cases hieq : i = m
            · subst i
              simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, subst]
              rw [show m + 1 - m = 1 by omega]
              simp only [liftSubst, show ¬ (1 : Nat) < 1 by omega, ↓reduceIte,
                show (1 : Nat) - 1 = 0 from rfl]
              exact rename_closed0 hcvf _
            · have hm_lt : m < i := by omega
              have hgt : ¬ i < m + 1 := by omega
              have hk : ∃ k, i + 1 - m = k + 2 := ⟨i - m - 1, by omega⟩
              rcases hk with ⟨k, hk⟩
              have hk2 : i + 1 - (m + 1) = k + 1 := by omega
              simp only [him, hgt, ↓reduceIte, subst, hk, hk2]
              dsimp only [liftSubst]
              simp only [show ¬ k + 2 < 1 by omega, ↓reduceIte]
              rfl

private theorem subst_buildNatChain_iterApp (vf : LLLTerm) (n : Nat) :
    ∀ k ≤ n,
      subst (fun | 0 => .var 0 | i + 1 => if i < n then vf else .var (i + 1 - n)) (buildNatChain k) =
        iterApp vf (.var 0) k
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [buildNatChain, subst, show k < n by omega, ↓reduceIte, iterApp]
      exact congrArg (LLLTerm.app vf) (subst_buildNatChain_iterApp vf n k (Nat.le_of_succ_le hk))

private theorem tySubstTermList_map_var (σ : Nat → LLLTy) :
    ∀ xs : List Nat, tySubstTermList σ (xs.map LLLTerm.var) = xs.map LLLTerm.var
  | [] => rfl
  | _ :: xs => by
      simpa [tySubstTermList, tySubstTerm] using tySubstTermList_map_var σ xs

private theorem tySubstTerm_natConstLLL (n : Nat) (σ : Nat → LLLTy) :
    tySubstTerm σ (natConstLLL n) = natConstLLL n := by
  simp only [natConstLLL, tySubstTerm, tySubstTerm_expandBangTop, tySubstTerm_buildNatChain,
    tySubstTermList_map_var]
  simp [tySubst, liftTySubst]

/-- `natConstLLL n` semantically represents `n` at depth `1` (`RepresentsNatLLL 1 n (natConstLLL n)`). -/
theorem natConstLLL_spec (n : Nat) : RepresentsNatLLL 1 n (natConstLLL n) := by
  intro σ A P I hP _ hstep tags f hf tags' ρ hρ
  rw [tySubstTerm_natConstLLL]
  have hcl : closedAt 0 (natConstLLL n) = true := hasLLLType_closed_zero (natConstLLL_hasType n)
  have hf' : EvalBangL 1 P tags' (rename ρ f) := evalBangL_tagRenInv 1 hP tags tags' ρ f hρ hf
  obtain ⟨vf, hcvf, hrf, hvf⟩ := hf' tags' (fun i => i) (fun _ => rfl)
  have hrf' : ReducesTo (rename ρ f) (.lightProm none vf) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf
  have hnat_ren : rename ρ (natConstLLL n) = natConstLLL n := rename_closed0 hcl ρ
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let FA := LLLTy.lolli A A
  let Γn := expandCtx n F []
  let Bs := List.replicate n (true, F)
  have hpara_ty : HasLLLType Γn (.paraProm ((expandVars n).map LLLTerm.var) (.lam (.tvar 0) (buildNatChain n)))
      (.para F) := by
    have hlen : (expandVars n).length = (Bs.map paraOuterTy).length := by simp [Bs, expandVars_length]
    obtain ⟨_, _, hsp, hargs, _⟩ := ctxSplit_extract_vars (expandVars n) Γn (Bs.map paraOuterTy) hlen
      (expandVars_nodup n) fun k hk => by simpa [Bs, paraOuterTy, Γn] using expandVars_getElem n F [] hk
    exact .paraProm (Bs := Bs) (HasLLLType.weakenSplit_all.2 hargs hsp)
      (.lolliI (buildNatChain_hasType n (Bs.map (fun p => some p.2)) (.tvar 0) fun v hv => by
        simp [Bs, F, hv]))
  let promBody := LLLTerm.paraProm ((expandVars n).map LLLTerm.var) (.lam A (buildNatChain n))
  have hpara_tyA : HasLLLType (expandCtx n FA []) promBody (.para FA) := by
    let BsA := List.replicate n (true, FA)
    have hlen : (expandVars n).length = (BsA.map paraOuterTy).length := by simp [BsA, expandVars_length]
    obtain ⟨_, _, hsp, hargs, _⟩ := ctxSplit_extract_vars (expandVars n) (expandCtx n FA [])
      (BsA.map paraOuterTy) hlen (expandVars_nodup n)
      fun k hk => by simpa [BsA, paraOuterTy] using expandVars_getElem n FA [] hk
    exact .paraProm (Bs := BsA) (HasLLLType.weakenSplit_all.2 hargs hsp)
      (.lolliI (buildNatChain_hasType n (BsA.map (fun p => some p.2)) A fun v hv => by
        simp [BsA, FA, hv]))
  have hty_sub : tySubstTermTop (.lam (.bang F) (expandBangTop n
      (.paraProm ((expandVars n).map LLLTerm.var) (.lam (.tvar 0) (buildNatChain n))))) A =
      .lam (.bang FA) (expandBangTop n promBody) := by
    simp only [tySubstTermTop, tySubstTerm, tySubst, tySubstTerm_expandBangTop,
      tySubstTerm_buildNatChain, F, FA]
    have hvars : ∀ (σ : Nat → LLLTy) (xs : List Nat),
        tySubstTermList σ (xs.map LLLTerm.var) = xs.map LLLTerm.var := fun σ xs => by
      clear hrf' hrf hvf hnat_ren hpara_ty hpara_tyA
      induction xs with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons (.var x)) ih
    simp only [hvars, promBody]
  have hred1 : ReducesTo (.app (.tApp (rename ρ (natConstLLL n)) A) (rename ρ f))
      (substTop (.lightProm none vf) (expandBangTop n promBody)) := by
    rw [hnat_ren]
    refine reduces_trans (reduces_appR hrf') ?_
    have hb1 : ReducesTo (.app (.tApp (natConstLLL n) A) (.lightProm none vf))
        (.app (.lam (.bang FA) (expandBangTop n promBody)) (.lightProm none vf)) := by
      refine reduces_appL (reduces_single ?_)
      have hts := LLLStep.betaForall (.lam (.bang F) (expandBangTop n
        (.paraProm ((expandVars n).map LLLTerm.var) (.lam (.tvar 0) (buildNatChain n))))) A
      exact hty_sub ▸ hts
    have hocc0 : occCount 0 (expandBangTop n promBody) ≤ 1 :=
      hasLLLType_occCount_le_one (expandBangTop_hasType n hpara_tyA) 0
    exact reduces_trans hb1 (reduces_single (.betaLolli (.bang FA) _ (.lightProm none vf) hocc0))
  have hred2 : ReducesTo
      (substTop (.lightProm none vf) (expandBangTop n promBody))
      (.paraProm (List.replicate n (.lightProm none vf)) (.lam A (buildNatChain n))) := by
    have hexp := expandBangTop_red n (u := promBody) vf (fun i => LLLTerm.var i) hcvf hpara_tyA
    have hsubTop : substTop (.lightProm none vf) (expandBangTop n promBody) =
        subst (fun | 0 => .lightProm none vf | i + 1 => .var i) (expandBangTop n promBody) := rfl
    rw [hsubTop]
    refine reduces_trans hexp ?_
    simp only [promBody, subst]
    rw [substList_map_var_const (expandVars n) (P := .lightProm none vf) (fun v hv => by simp [hv]),
      expandVars_length]
    exact reduces_refl _
  have hfa : List.Forall₂
      (fun a v => (ReducesTo a (.lightProm none v) ∨ ReducesTo a (.paraProm [] v)) ∧ closedAt 0 v = true)
      (List.replicate n (.lightProm none vf)) (List.replicate n vf) := by
    have aux : ∀ m, List.Forall₂
        (fun a v => (ReducesTo a (.lightProm none v) ∨ ReducesTo a (.paraProm [] v)) ∧ closedAt 0 v = true)
        (List.replicate m (.lightProm none vf)) (List.replicate m vf) := fun m => by
      induction m with
      | zero => exact .nil
      | succ m' ihm => exact List.Forall₂.cons ⟨Or.inl (reduces_refl _), hcvf⟩ ihm
    exact aux n
  have hpeel := paraProm_peel_list (List.replicate n (.lightProm none vf)) (List.replicate n vf)
    (.lam A (buildNatChain n)) hfa
    (fun y => by
      simp only [occCount]
      exact hasLLLType_occCount_le_one
        (buildNatChain_hasType n (List.replicate n (some (.lolli A A))) A fun v hv => by simp [hv])
        (y + 1))
    (by
      simp only [List.length_replicate, closedAt]
      clear hred1 hred2 hrf' hrf hpara_ty hpara_tyA hty_sub
      have hcb : ∀ m k, k ≤ m → closedAt (m + 1) (buildNatChain k) = true := by
        intro m k hk; induction k with
        | zero => simp [buildNatChain, closedAt]
        | succ k' ihk =>
            simp only [buildNatChain, closedAt, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, ihk (Nat.le_of_succ_le hk)⟩
      exact hcb n n (Nat.le_refl n))
  rw [foldl_substTop_replicate_lam hcvf A n (buildNatChain n),
    subst_buildNatChain_iterApp vf n n (Nat.le_refl n)] at hpeel
  refine ⟨.lam A (iterApp vf (.var 0) n), by
    simp only [closedAt]; exact iterApp_closedAt1_var0 hcvf n,
    reduces_trans (by simpa [rename, hnat_ren] using reduces_trans hred1 hred2) hpeel, ?_⟩
  refine .base ?_
  intro tg' ρ' y hρ' hy
  have hvf_tg : EvalBangL 0 P tg' vf := by
    have hren : rename (· + tg'.length) vf = vf := rename_closed0 hcvf _
    rw [← hren]
    exact evalBangL_tagRenInv 0 hP [] tg' (· + tg'.length) vf (fun _ => by simp) hvf
  obtain ⟨vfp, hrvfp, hvfp⟩ := tagWrap_elim hvf_tg
  have hbeta : ReducesTo (.app (rename ρ' (.lam A (iterApp vf (.var 0) n))) y) (iterApp vf y n) := by
    have hcl_lam : closedAt 0 (.lam A (iterApp vf (.var 0) n)) = true := by
      simp only [closedAt]; exact iterApp_closedAt1_var0 hcvf n
    rw [rename_closed0 hcl_lam ρ', ← substTop_iterApp_var0 (y := y) hcvf n]
    exact reduces_single (.betaLolli A _ y (iterApp_occCount_var0 hcvf n))
  have hiter : ∀ k, TagWrap tg' y (I 0) → TagWrap tg' (iterApp vf y k) (I k) := by
    intro k hk0; induction k with
    | zero => exact hk0
    | succ m ihm =>
        exact .step (reduces_appL hrvfp) (hstep m tg' vfp (iterApp vf y m) hvfp ihm)
  exact .step hbeta (hiter n hy)

/-- Closed successor `succNatLLL : NatLLL 1 ⊸ NatLLL 1`. -/
def succNatLLL : LLLTerm :=
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  .lam (NatLLL 1) (.tLam (.lam (.bang F) (.contractBang (.var 0)
    (.paraProm [.var 1, .app (.tApp (.var 3) (.tvar 0)) (.var 0)]
      (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))

/-- `succNatLLL` has closed type `NatLLL 1 ⊸ NatLLL 1`. -/
theorem succNatLLL_hasType : HasLLLType [] succNatLLL (.lolli (NatLLL 1) (NatLLL 1)) := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  have htyNat : tyRename Nat.succ (NatLLL 1) = NatLLL 1 := by
    simp [NatLLL, tyRename, tyRename_paraIter, liftTyRen]
  refine .lolliI (.forallI ?_)
  have hsub : HasLLLType [some (NatLLL 1)]
      (.lam (.bang F) (.contractBang (.var 0)
        (.paraProm [.var 1, .app (.tApp (.var 3) (.tvar 0)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))
      (.lolli (.bang F) (.para F)) := by
    refine .lolliI (.contract (.cons (.left (.bang F)) (.cons (.right (NatLLL 1)) .nil)) (.var rfl) ?_)
    have hnat : HasLLLType [some (.bang F), none, none, some (NatLLL 1)]
        (.app (.tApp (.var 3) (.tvar 0)) (.var 0)) (paraOuterTy (false, F)) := by
      have h3 : HasLLLType [none, none, none, some (NatLLL 1)] (.var 3) (NatLLL 1) := .var rfl
      have hta : HasLLLType [none, none, none, some (NatLLL 1)]
          (.tApp (.var 3) (.tvar 0)) (.lolli (.bang F) (.para F)) := by
        have h := HasLLLType.forallE h3 (B := .tvar 0)
        have hty : tySubstTop (.lolli (.bang F) (paraIter 1 F)) (.tvar 0) = .lolli (.bang F) (.para F) := by
          simp [tySubstTop, tySubst, paraIter, F]
        change HasLLLType _ (.tApp (.var 3) (.tvar 0))
          (tySubstTop (.lolli (.bang F) (paraIter 1 F)) (.tvar 0)) at h
        rwa [hty] at h
      exact .lolliE (.cons (.right (.bang F)) (.cons .none (.cons .none (.cons (.left (NatLLL 1)) .nil))))
        hta (.var rfl)
    have hargs : HasLLLTypeList [some (.bang F), some (.bang F), none, some (NatLLL 1)]
        [.var 1, .app (.tApp (.var 3) (.tvar 0)) (.var 0)]
        ([(true, F), (false, F)].map paraOuterTy) :=
      .cons (.cons (.right (.bang F)) (.cons (.left (.bang F)) (.cons .none (.cons (.right (NatLLL 1)) .nil))))
        (.var rfl) (.cons (.cons (.left (.bang F)) (.cons .none (.cons .none (.cons (.left (NatLLL 1)) .nil))))
          hnat .nil)
    have hbody : HasLLLType [some (.tvar 0), some F, some F]
        (.app (.var 1) (.app (.var 2) (.var 0))) (.tvar 0) :=
      .lolliE (.cons (.right (.tvar 0)) (.cons (.left F) (.cons (.right F) .nil)))
        (.var rfl)
        (.lolliE (.cons (.right (.tvar 0)) (.cons .none (.cons (.left F) .nil))) (.var rfl) (.var rfl))
    exact .paraProm hargs (.lolliI hbody)
  simpa [ctxTyRename, htyNat, paraIter] using hsub

/-- Closed Church unary addition `addNatLLL : NatLLL 1 ⊸ NatLLL 1 ⊸ NatLLL 1`. -/
def addNatLLL : LLLTerm :=
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  .lam (NatLLL 1) (.lam (NatLLL 1) (.tLam (.lam (.bang F) (.contractBang (.var 0)
    (.paraProm
      [.app (.tApp (.var 4) (.tvar 0)) (.var 0),
       .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
      (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))))

/-- Closed Church unary multiplication `mulNatLLL : NatLLL 1 ⊸ !NatLLL 1 ⊸ §(NatLLL 1)`. -/
def mulNatLLL : LLLTerm :=
  .lam (NatLLL 1) (.lam (.bang (NatLLL 1))
    (.paraProm
      [.app (.tApp (.var 1) (NatLLL 1))
        (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
      (.app (.var 0) (natConstLLL 0))))

/-- Iterated depth-`k` multiplication `mulIterNatLLL k : §^k (NatLLL 1) ⊸ !^{k+1} (NatLLL 1) ⊸ §^{k+1} (NatLLL 1)`. -/
def mulIterNatLLL : Nat → LLLTerm
  | 0 => mulNatLLL
  | k + 1 =>
      .lam (paraIter (k + 1) (NatLLL 1)) (.lam (bangIter (k + 2) (NatLLL 1))
        (.paraProm [.var 1, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1))))

/-- Prepend a fixed Boolean bit `b` onto a linear Church word `WordLLL ⊸ WordLLL`. -/
def consBitLLL (b : Bool) : LLLTerm :=
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let stepTerm : LLLTerm := if b then
    .contractBang (.var 0)
      (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 3)) (.var 0)]
        (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))
  else
    .contractBang (.var 1)
      (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (.var 2)]
        (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))
  .lam WordLLL (.tLam (.lam (.bang F) (.lam (.bang F) stepTerm)))

private theorem paraProm_seq_app_lam {x0 x1 u0 u1 : LLLTerm} {A : LLLTy}
    (hcu0 : closedAt 0 u0 = true) (hcu1 : closedAt 0 u1 = true)
    (hx0 : ReducesTo x0 (.lightProm none u0) ∨ ReducesTo x0 (.paraProm [] u0))
    (hx1 : ReducesTo x1 (.paraProm [] u1)) :
    ReducesTo (.paraProm [x0, x1] (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))
      (.paraProm [] (.lam A (.app u0 (.app u1 (.var 0))))) := by
  have hpeel := paraProm_peel_list [x0, x1] [u0, u1]
    (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))
    (.cons ⟨hx0, hcu0⟩ (.cons ⟨Or.inr hx1, hcu1⟩ .nil))
    (fun y => by cases y with | zero => simp [occCount] | succ y' => cases y' <;> simp [occCount])
    (by simp [closedAt])
  have hfold : [u0, u1].foldl (fun acc v => substTop v acc)
      (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))) =
      .lam A (.app u0 (.app u1 (.var 0))) := by
    have h1 : substTop u0 (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))) =
        .lam A (.app u0 (.app (.var 1) (.var 0))) := by
      simp only [substTop, subst, liftSubst]
      simp only [show ¬ (1 : Nat) < 1 by omega, show ¬ (2 : Nat) < 1 by omega, ↓reduceIte,
        Nat.sub_self, show (2 : Nat) - 1 = 1 from rfl, rename_closed0 hcu0]
      rfl
    have h2 : substTop u1 (.lam A (.app u0 (.app (.var 1) (.var 0)))) =
        .lam A (.app u0 (.app u1 (.var 0))) := by
      simp only [substTop, subst, liftSubst]
      simp only [show ¬ (1 : Nat) < 1 by omega, ↓reduceIte, Nat.sub_self,
        subst_closed0 hcu0, rename_closed0 hcu1]
      rfl
    simp only [List.foldl_cons, List.foldl_nil, h1, h2]
  rwa [hfold] at hpeel

private theorem eval_lam_comp_eval {u0 u1 : LLLTerm} {A : LLLTy}
    (hcu0 : closedAt 0 u0 = true) (hcu1 : closedAt 0 u1 = true)
    {I₀ I₁ I₂ : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)}
    (hu0 : ∀ tg' ρ' z, TagRen tags tg' ρ' → TagWrap tg' z I₁ → TagWrap tg' (.app (rename ρ' u0) z) I₂)
    (hu1 : ∀ tg' ρ' y, TagRen tags tg' ρ' → TagWrap tg' y I₀ → TagWrap tg' (.app (rename ρ' u1) y) I₁) :
    ∀ tg' ρ' y, TagRen tags tg' ρ' → TagWrap tg' y I₀ →
      TagWrap tg' (.app (rename ρ' (.lam A (.app u0 (.app u1 (.var 0))))) y) I₂ := by
  intro tg' ρ' y hρ' hy
  have hcl_lam : closedAt 0 (.lam A (.app u0 (.app u1 (.var 0)))) = true := by
    simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcu0,
      closedAt_mono_local.1 _ (Nat.zero_le 1) hcu1]
  have hsub : substTop y (.app u0 (.app u1 (.var 0))) = .app u0 (.app u1 y) := by
    simp [substTop, subst, subst_closed0 hcu0, subst_closed0 hcu1]
  have hocc : occCount 0 (.app u0 (.app u1 (.var 0))) ≤ 1 := by
    simp [occCount, occCount_eq_zero_closed_local.1 _ hcu0 (Nat.zero_le 0),
      occCount_eq_zero_closed_local.1 _ hcu1 (Nat.zero_le 0)]
  have hbeta : ReducesTo (.app (rename ρ' (.lam A (.app u0 (.app u1 (.var 0))))) y)
      (.app (rename ρ' u0) (.app (rename ρ' u1) y)) := by
    rw [rename_closed0 hcl_lam ρ', rename_closed0 hcu0 ρ', rename_closed0 hcu1 ρ']
    exact reduces_single (hsub ▸ LLLStep.betaLolli A _ y hocc)
  refine .step hbeta (hu0 tg' ρ' (.app (rename ρ' u1) y) hρ' (hu1 tg' ρ' y hρ' hy))

/-- `RepresentsNatLLL` is preserved under type substitution. -/
theorem representsNatLLL_tySubst {d n : Nat} {t : LLLTerm}
    (ht : RepresentsNatLLL d n t) (τ : Nat → LLLTy) :
    RepresentsNatLLL d n (tySubstTerm τ t) := by
  intro σ A P I hP hI hstep tags f hf
  rw [tySubstTerm_comp_all.1]
  exact ht (fun x => tySubst σ (τ x)) A P I hP hI hstep tags f hf

/-- `RepresentsWordLLL` is preserved under type substitution. -/
theorem representsWordLLL_tySubst {w : LLLWord} {tags : List (Option Bool)} {t : LLLTerm}
    (ht : RepresentsWordLLL w tags t) (τ : Nat → LLLTy) :
    RepresentsWordLLL w tags (tySubstTerm τ t) := by
  intro σ A P₀ P₁ I hP₀ hP₁ hI h0 h1 tags' ρ f₀ f₁ hρ hf₀ hf₁
  rw [← tySubstTerm_rename_all.1 t τ ρ, tySubstTerm_comp_all.1 (rename ρ t) σ τ]
  exact ht (fun x => tySubst σ (τ x)) A P₀ P₁ I hP₀ hP₁ hI h0 h1 tags' ρ f₀ f₁ hρ hf₀ hf₁

private theorem tySubst_natLLL (d : Nat) (σ : Nat → LLLTy) :
    tySubst σ (NatLLL d) = NatLLL d := by
  simp [NatLLL, tySubst, tySubst_paraIter, liftTySubst]

private theorem tySubst_wordLLL (d : Nat) (σ : Nat → LLLTy) :
    tySubst σ (WordLLLAt d) = WordLLLAt d := by
  simp [WordLLLAt, tySubst, tySubst_bangIter, tySubst_paraIter, liftTySubst]

private theorem tySubstTerm_succNatLLL (σ : Nat → LLLTy) :
    tySubstTerm σ succNatLLL = succNatLLL := by
  simp [succNatLLL, tySubstTerm, tySubstTermList, tySubst, liftTySubst, tySubst_natLLL]

private theorem tySubstTerm_addNatLLL (σ : Nat → LLLTy) :
    tySubstTerm σ addNatLLL = addNatLLL := by
  simp [addNatLLL, tySubstTerm, tySubstTermList, tySubst, liftTySubst, tySubst_natLLL]

private theorem tySubstTerm_mulNatLLL (σ : Nat → LLLTy) :
    tySubstTerm σ mulNatLLL = mulNatLLL := by
  simp [mulNatLLL, tySubstTerm, tySubstTermOpt, tySubstTermList, tySubst,
    tySubstTerm_natConstLLL, tySubstTerm_addNatLLL, tySubst_natLLL]

private theorem tySubstTerm_consBitLLL (b : Bool) (σ : Nat → LLLTy) :
    tySubstTerm σ (consBitLLL b) = consBitLLL b := by
  cases b <;> simp [consBitLLL, tySubstTerm, tySubstTermList, tySubst, liftTySubst,
    WordLLL, tySubst_wordLLL]

private theorem tySubstTermTop_tyShiftTerm (t : LLLTerm) (A : LLLTy) :
    tySubstTermTop (tyShiftTerm t) A = t := by
  simp only [tySubstTermTop, tyShiftTerm, tySubstTerm_comp_all.1]
  exact (tySubstTerm_congr_all.1 t fun _ => rfl).trans (tySubstTerm_id_all.1 t)

/-- `succNatLLL` semantically advances any Church numeral `n` to `n + 1`. -/
theorem succNatLLL_spec {n : Nat} {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsNatLLL 1 n t) :
    RepresentsNatLLL 1 (n + 1) (.app succNatLLL t) := by
  intro σ A P I hP hI hstep tags f hf tags' ρ hρ
  have hf' := evalBangL_tagRenInv 1 hP tags tags' ρ f hρ hf
  obtain ⟨vf, hcvf, hrf', hvf⟩ := hf' tags' (fun i => i) (fun _ => rfl)
  have hrf : ReducesTo (rename ρ f) (.lightProm none vf) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf'
  have hcl_succ : closedAt 0 succNatLLL = true := hasLLLType_closed_zero succNatLLL_hasType
  have hts_succ : tySubstTerm σ (.app succNatLLL t) = .app succNatLLL (tySubstTerm σ t) := by
    simp [tySubstTerm, tySubstTerm_succNatLLL]
  let tσ := tySubstTerm σ t
  have hctσ : closedAt 0 tσ = true := by rw [closedAt_tySubstTerm_all.1]; exact hct
  have hcts : closedAt 0 (tyShiftTerm tσ) = true := by
    rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hctσ
  have hren_app : rename ρ (.app (.tApp (.app succNatLLL tσ) A) f) =
      .app (.tApp (.app succNatLLL tσ) A) (rename ρ f) := by
    simp [rename, rename_closed0 hcl_succ ρ, rename_closed0 hctσ ρ]
  rw [hts_succ, hren_app]
  have hocc_lam : occCount 0
      (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (.var 3) (.tvar 0)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) ≤ 1 := by
    simp [occCount, occCountList]
  have hb1 : ReducesTo (.app succNatLLL tσ)
      (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (tyShiftTerm tσ) (.tvar 0)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
    have hs := LLLStep.betaLolli (NatLLL 1) _ tσ hocc_lam
    have hsub : substTop tσ (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (.var 3) (.tvar 0)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) =
        .tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
          (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (tyShiftTerm tσ) (.tvar 0)) (.var 0)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
      simp [substTop, subst, substList, liftSubst, rename_closed0 hcts]
    exact reduces_single (hsub ▸ hs)
  let FA := LLLTy.lolli A A
  have hb2 : ReducesTo (.tApp (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
      (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (tyShiftTerm tσ) (.tvar 0)) (.var 0)]
        (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) A)
      (.lam (.bang FA) (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
    have hs := LLLStep.betaForall (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
      (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (tyShiftTerm tσ) (.tvar 0)) (.var 0)]
        (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))) A
    have hts_eq : tySubstTermTop (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp (tyShiftTerm tσ) (.tvar 0)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))) A =
        .lam (.bang FA) (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
      simp only [tySubstTermTop, tySubstTerm, tySubstTermList, tySubst, FA]
      exact congrArg (fun x : LLLTerm => LLLTerm.lam (.bang FA) (.contractBang (.var 0) (.paraProm
        [.var 1, .app (.tApp x A) (.var 0)] (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))))
        (tySubstTermTop_tyShiftTerm tσ A)
    exact reduces_single (hts_eq ▸ hs)
  have hb3 : ReducesTo
      (.app (.lam (.bang FA) (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) (.lightProm none vf))
      (.contractBang (.lightProm none vf) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
    have ho : occCount 0 (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hctσ (Nat.zero_le 2)]
    have hsub : substTop (.lightProm none vf)
        (.contractBang (.var 0) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) =
        .contractBang (.lightProm none vf) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
      simp only [substTop, subst, substList, subst_closed0 hctσ]
      rfl
    exact reduces_single (hsub ▸ LLLStep.betaLolli (.bang FA) _ (.lightProm none vf) ho)
  have hb4 : ReducesTo
      (.contractBang (.lightProm none vf) (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))
      (.paraProm [.lightProm none vf, .app (.tApp tσ A) (.lightProm none vf)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
    have h0 : occCount 0 (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hctσ (Nat.zero_le 0)]
    have h1 : occCount 1 (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hctσ (Nat.zero_le 1)]
    have hs := LLLStep.betaContract0 vf (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
      (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) h0 h1 hcvf
    have hsub : substPair (.lightProm none vf) (.lightProm none vf)
        (.paraProm [.var 1, .app (.tApp tσ A) (.var 0)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) =
        .paraProm [.lightProm none vf, .app (.tApp tσ A) (.lightProm none vf)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))) := by
      simp only [substPair, subst, substList, subst_closed0 hctσ]
    exact reduces_single (hsub ▸ hs)
  have hvf_tg : EvalBangL 0 P tags' vf := by
    simpa [rename_closed0 hcvf _] using
      evalBangL_tagRenInv 0 hP [] tags' (· + tags'.length) vf (fun _ => by simp) hvf
  have hf_eval : EvalBangL 1 P tags' (.lightProm none vf) := fun tg0 ρ0 hρ0 =>
    ⟨vf, hcvf, reduces_refl _, (by
      have h := evalBangL_tagRenInv 0 hP tags' tg0 ρ0 vf hρ0 hvf_tg
      rwa [rename_closed0 hcvf ρ0] at h)⟩
  have ht_eval' := ht σ A P I hP hI hstep tags' (.lightProm none vf) hf_eval
  obtain ⟨u1, hcu1, hru1, hu1⟩ := ht_eval' tags' (fun i => i) (fun _ => rfl)
  have hru1' : ReducesTo (.app (.tApp tσ A) (.lightProm none vf)) (.paraProm [] u1) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hru1
  have hpeel := paraProm_seq_app_lam (A := A) hcvf hcu1 (Or.inl (reduces_refl _)) hru1'
  have hred_all : ReducesTo (.app (.tApp (.app succNatLLL tσ) A) (rename ρ f))
      (.paraProm [] (.lam A (.app vf (.app u1 (.var 0))))) :=
    reduces_trans (reduces_appR hrf)
      (reduces_trans (reduces_appL (reduces_trans (reduces_tApp hb1) hb2))
        (reduces_trans hb3 (reduces_trans hb4 hpeel)))
  have hclam : closedAt 0 (.lam A (.app vf (.app u1 (.var 0)))) = true := by
    simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcvf,
      closedAt_mono_local.1 _ (Nat.zero_le 1) hcu1]
  refine ⟨.lam A (.app vf (.app u1 (.var 0))), hclam, hred_all, .base ?_⟩
  refine eval_lam_comp_eval (A := A) (tags := []) hcvf hcu1 (I₀ := I 0) (I₁ := I n) (I₂ := I (n + 1)) ?_ ?_
  · intro tg' ρ' z hρ' hz
    have hvf' : TagWrap tg' (rename ρ' vf) P := tagWrap_rename hP hρ' hvf
    rw [rename_closed0 hcvf ρ'] at hvf'
    obtain ⟨vfp, hrvfp, hvfp⟩ := tagWrap_elim hvf'
    exact .step (reduces_appL (by simpa [rename_closed0 hcvf ρ'] using hrvfp))
      (hstep n tg' vfp z hvfp hz)
  · intro tg' ρ' y hρ' hy
    obtain ⟨fn1, hrfn1, hfn1⟩ := tagWrap_elim hu1
    exact .step (reduces_appL (by simpa [rename_closed0 hcu1 ρ'] using reduces_rename ρ' hrfn1))
      (hfn1 tg' ρ' y hρ' hy)

/-- `addNatLLL` has closed type `NatLLL 1 ⊸ NatLLL 1 ⊸ NatLLL 1`. -/
theorem addNatLLL_hasType : HasLLLType [] addNatLLL (.lolli (NatLLL 1) (.lolli (NatLLL 1) (NatLLL 1))) := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  have htyNat : tyRename Nat.succ (NatLLL 1) = NatLLL 1 := by
    simp [NatLLL, tyRename, tyRename_paraIter, liftTyRen]
  refine .lolliI (.lolliI (.forallI ?_))
  have hsub : HasLLLType [some (NatLLL 1), some (NatLLL 1)]
      (.lam (.bang F) (.contractBang (.var 0)
        (.paraProm
          [.app (.tApp (.var 4) (.tvar 0)) (.var 0),
           .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))
      (.lolli (.bang F) (.para F)) := by
    refine .lolliI (.contract (.cons (.left (.bang F)) (.cons (.right (NatLLL 1))
      (.cons (.right (NatLLL 1)) .nil))) (.var rfl) ?_)
    have hta4 : HasLLLType [none, none, none, none, some (NatLLL 1)]
        (.tApp (.var 4) (.tvar 0)) (.lolli (.bang F) (.para F)) := by
      have hv4 : HasLLLType [none, none, none, none, some (NatLLL 1)] (.var 4) (NatLLL 1) := .var rfl
      have h := HasLLLType.forallE hv4 (B := .tvar 0)
      have hty : tySubstTop (.lolli (.bang F) (paraIter 1 F)) (.tvar 0) = .lolli (.bang F) (.para F) := by
        simp [tySubstTop, tySubst, paraIter, F]
      change HasLLLType _ (.tApp (.var 4) (.tvar 0))
        (tySubstTop (.lolli (.bang F) (paraIter 1 F)) (.tvar 0)) at h
      rwa [hty] at h
    have hn4 : HasLLLType [some (.bang F), none, none, none, some (NatLLL 1)]
        (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (paraOuterTy (false, F)) :=
      .lolliE (.cons (.right (.bang F)) (.cons .none (.cons .none (.cons .none (.cons (.left (NatLLL 1)) .nil)))))
        hta4 (.var rfl)
    have hta3 : HasLLLType [none, none, none, some (NatLLL 1), none]
        (.tApp (.var 3) (.tvar 0)) (.lolli (.bang F) (.para F)) := by
      have hv3 : HasLLLType [none, none, none, some (NatLLL 1), none] (.var 3) (NatLLL 1) := .var rfl
      have h := HasLLLType.forallE hv3 (B := .tvar 0)
      have hty : tySubstTop (.lolli (.bang F) (paraIter 1 F)) (.tvar 0) = .lolli (.bang F) (.para F) := by
        simp [tySubstTop, tySubst, paraIter, F]
      change HasLLLType _ (.tApp (.var 3) (.tvar 0))
        (tySubstTop (.lolli (.bang F) (paraIter 1 F)) (.tvar 0)) at h
      rwa [hty] at h
    have hn3 : HasLLLType [none, some (.bang F), none, some (NatLLL 1), none]
        (.app (.tApp (.var 3) (.tvar 0)) (.var 1)) (paraOuterTy (false, F)) :=
      .lolliE (.cons .none (.cons (.right (.bang F)) (.cons .none (.cons (.left (NatLLL 1)) (.cons .none .nil)))))
        hta3 (.var rfl)
    have hargs : HasLLLTypeList
        [some (.bang F), some (.bang F), none, some (NatLLL 1), some (NatLLL 1)]
        [.app (.tApp (.var 4) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
        ([(false, F), (false, F)].map paraOuterTy) :=
      .cons (.cons (.left (.bang F)) (.cons (.right (.bang F)) (.cons .none (.cons (.right (NatLLL 1))
        (.cons (.left (NatLLL 1)) .nil))))) hn4
        (.cons (.cons .none (.cons (.left (.bang F)) (.cons .none (.cons (.left (NatLLL 1))
          (.cons .none .nil))))) hn3 .nil)
    have hbody : HasLLLType [some (.tvar 0), some F, some F]
        (.app (.var 1) (.app (.var 2) (.var 0))) (.tvar 0) :=
      .lolliE (.cons (.right (.tvar 0)) (.cons (.left F) (.cons (.right F) .nil)))
        (.var rfl) (.lolliE (.cons (.right (.tvar 0)) (.cons .none (.cons (.left F) .nil))) (.var rfl) (.var rfl))
    exact .paraProm hargs (.lolliI hbody)
  simpa [ctxTyRename, htyNat, paraIter] using hsub

/-- `addNatLLL` adds two Church numerals (`RepresentsNatLLL 1 (m + n)`). -/
theorem addNatLLL_spec {m n : Nat} {tm tn : LLLTerm}
    (hcm : closedAt 0 tm = true) (hcn : closedAt 0 tn = true)
    (hm : RepresentsNatLLL 1 m tm) (hn : RepresentsNatLLL 1 n tn) :
    RepresentsNatLLL 1 (m + n) (.app (.app addNatLLL tm) tn) := by
  intro σ A P I hP hI hstep tags f hf tags' ρ hρ
  have hf' := evalBangL_tagRenInv 1 hP tags tags' ρ f hρ hf
  obtain ⟨vf, hcvf, hrf', hvf⟩ := hf' tags' (fun i => i) (fun _ => rfl)
  have hrf : ReducesTo (rename ρ f) (.lightProm none vf) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf'
  have hcl_add : closedAt 0 addNatLLL = true := hasLLLType_closed_zero addNatLLL_hasType
  have hts_add : tySubstTerm σ (.app (.app addNatLLL tm) tn) =
      .app (.app addNatLLL (tySubstTerm σ tm)) (tySubstTerm σ tn) := by
    simp [tySubstTerm, tySubstTerm_addNatLLL]
  let tmσ := tySubstTerm σ tm
  let tnσ := tySubstTerm σ tn
  have hcmσ : closedAt 0 tmσ = true := by rw [closedAt_tySubstTerm_all.1]; exact hcm
  have hcnσ : closedAt 0 tnσ = true := by rw [closedAt_tySubstTerm_all.1]; exact hcn
  have hcms : closedAt 0 (tyShiftTerm tmσ) = true := by rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hcmσ
  have hcns : closedAt 0 (tyShiftTerm tnσ) = true := by rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hcnσ
  have hren_app : rename ρ (.app (.tApp (.app (.app addNatLLL tmσ) tnσ) A) f) =
      .app (.tApp (.app (.app addNatLLL tmσ) tnσ) A) (rename ρ f) := by
    simp [rename, rename_closed0 hcl_add ρ, rename_closed0 hcmσ ρ, rename_closed0 hcnσ ρ]
  rw [hts_add, hren_app]
  have hb1 : ReducesTo (.app addNatLLL tmσ)
      (.lam (NatLLL 1) (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) := by
    have ho : occCount 0 (.lam (NatLLL 1) (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (.var 4) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) ≤ 1 := by
      simp [occCount, occCountList]
    have hsub : substTop tmσ (.lam (NatLLL 1) (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (.var 4) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) =
        .lam (NatLLL 1) (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
          (.contractBang (.var 0) (.paraProm
            [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
      simp [substTop, subst, substList, liftSubst, show tyShiftTerm (.var 0) = .var 0 from rfl,
        rename_closed0 hcmσ, rename_closed0 hcms]
      rfl
    exact reduces_single (hsub ▸ LLLStep.betaLolli (NatLLL 1) _ tmσ ho)
  have hb2 : ReducesTo (.app (.app addNatLLL tmσ) tnσ)
      (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0),
           .app (.tApp (tyShiftTerm tnσ) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
    have ho : occCount 0 (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hcms (Nat.zero_le 3)]
    have hsub : substTop tnσ (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0), .app (.tApp (.var 3) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) =
        .tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
          (.contractBang (.var 0) (.paraProm
            [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0),
             .app (.tApp (tyShiftTerm tnσ) (.tvar 0)) (.var 1)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
      simp [substTop, subst, substList, liftSubst, subst_closed0 hcms, rename_closed0 hcns]
    exact reduces_trans (reduces_appL hb1) (reduces_single (hsub ▸ LLLStep.betaLolli (NatLLL 1) _ tnσ ho))
  let FA := LLLTy.lolli A A
  have hb3 : ReducesTo
      (.tApp (.tLam (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0),
           .app (.tApp (tyShiftTerm tnσ) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) A)
      (.lam (.bang FA) (.contractBang (.var 0) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
    have hs := LLLStep.betaForall (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
      (.contractBang (.var 0) (.paraProm
        [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0),
         .app (.tApp (tyShiftTerm tnσ) (.tvar 0)) (.var 1)]
        (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))) A
    have hts_eq : tySubstTermTop (.lam (.bang (LLLTy.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.paraProm
          [.app (.tApp (tyShiftTerm tmσ) (.tvar 0)) (.var 0),
           .app (.tApp (tyShiftTerm tnσ) (.tvar 0)) (.var 1)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))) A =
        .lam (.bang FA) (.contractBang (.var 0) (.paraProm
          [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
      simp only [tySubstTermTop, tySubstTerm, tySubstTermList, tySubst, FA]
      exact congrArg₂ (fun x y : LLLTerm => LLLTerm.lam (.bang FA) (.contractBang (.var 0) (.paraProm
        [.app (.tApp x A) (.var 0), .app (.tApp y A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))))
        (tySubstTermTop_tyShiftTerm tmσ A) (tySubstTermTop_tyShiftTerm tnσ A)
    exact reduces_single (hts_eq ▸ hs)
  have hb4 : ReducesTo
      (.app (.lam (.bang FA) (.contractBang (.var 0) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) (.lightProm none vf))
      (.contractBang (.lightProm none vf) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
    have ho : occCount 0 (.contractBang (.var 0) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hcmσ (Nat.zero_le 2),
        occCount_eq_zero_closed_local.1 _ hcnσ (Nat.zero_le 2)]
    have hsub : substTop (.lightProm none vf) (.contractBang (.var 0) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) =
        .contractBang (.lightProm none vf) (.paraProm
          [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
      simp only [substTop, subst, substList, subst_closed0 hcmσ, subst_closed0 hcnσ]
      rfl
    exact reduces_single (hsub ▸ LLLStep.betaLolli (.bang FA) _ (.lightProm none vf) ho)
  have hb5 : ReducesTo
      (.contractBang (.lightProm none vf) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))
      (.paraProm [.app (.tApp tmσ A) (.lightProm none vf), .app (.tApp tnσ A) (.lightProm none vf)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
    have h0 : occCount 0 (.paraProm [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hcmσ (Nat.zero_le 0),
        occCount_eq_zero_closed_local.1 _ hcnσ (Nat.zero_le 0)]
    have h1 : occCount 1 (.paraProm [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
      simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hcmσ (Nat.zero_le 1),
        occCount_eq_zero_closed_local.1 _ hcnσ (Nat.zero_le 1)]
    have hs := LLLStep.betaContract0 vf (.paraProm
      [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
      (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) h0 h1 hcvf
    have hsub : substPair (.lightProm none vf) (.lightProm none vf) (.paraProm
        [.app (.tApp tmσ A) (.var 0), .app (.tApp tnσ A) (.var 1)]
        (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) =
        .paraProm [.app (.tApp tmσ A) (.lightProm none vf), .app (.tApp tnσ A) (.lightProm none vf)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))) := by
      simp only [substPair, subst, substList, subst_closed0 hcmσ, subst_closed0 hcnσ]
    exact reduces_single (hsub ▸ hs)
  have hvf_tg : EvalBangL 0 P tags' vf := by
    simpa [rename_closed0 hcvf _] using
      evalBangL_tagRenInv 0 hP [] tags' (· + tags'.length) vf (fun _ => by simp) hvf
  have hf_eval : EvalBangL 1 P tags' (.lightProm none vf) := fun tg0 ρ0 hρ0 =>
    ⟨vf, hcvf, reduces_refl _, (by
      have h := evalBangL_tagRenInv 0 hP tags' tg0 ρ0 vf hρ0 hvf_tg
      rwa [rename_closed0 hcvf ρ0] at h)⟩
  have hn_eval := hn σ A P I hP hI hstep tags' (.lightProm none vf) hf_eval
  have hstep_shift : ∀ i tg f₀ y, P tg f₀ → TagWrap tg y (I (n + i)) →
      TagWrap tg (.app f₀ y) (I (n + i + 1)) := fun i tg f₀ y hf0 hy => by
    simpa [Nat.add_assoc] using hstep (n + i) tg f₀ y hf0 hy
  have hm_eval : EvalParaL 1 (fun tg fn => ∀ tg' ρ' y, TagRen tg tg' ρ' →
      TagWrap tg' y (I n) → TagWrap tg' (.app (rename ρ' fn) y) (I (m + n)))
      tags' (.app (.tApp tmσ A) (.lightProm none vf)) := by
    have h := hm σ A P (fun i => I (n + i)) hP (fun i => hI (n + i))
      hstep_shift tags' (.lightProm none vf) hf_eval
    simpa [Nat.add_comm n m] using h
  obtain ⟨u0, hcu0, hru0, hu0⟩ := hm_eval tags' (fun i => i) (fun _ => rfl)
  obtain ⟨u1, hcu1, hru1, hu1⟩ := hn_eval tags' (fun i => i) (fun _ => rfl)
  have hru0' : ReducesTo (.app (.tApp tmσ A) (.lightProm none vf)) (.paraProm [] u0) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hru0
  have hru1' : ReducesTo (.app (.tApp tnσ A) (.lightProm none vf)) (.paraProm [] u1) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hru1
  have hpeel := paraProm_seq_app_lam (A := A) hcu0 hcu1 (Or.inr hru0') hru1'
  have hred_all : ReducesTo (.app (.tApp (.app (.app addNatLLL tmσ) tnσ) A) (rename ρ f))
      (.paraProm [] (.lam A (.app u0 (.app u1 (.var 0))))) :=
    reduces_trans (reduces_appR hrf)
      (reduces_trans (reduces_appL (reduces_trans (reduces_tApp hb2) hb3))
        (reduces_trans hb4 (reduces_trans hb5 hpeel)))
  have hclam : closedAt 0 (.lam A (.app u0 (.app u1 (.var 0)))) = true := by
    simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcu0,
      closedAt_mono_local.1 _ (Nat.zero_le 1) hcu1]
  refine ⟨.lam A (.app u0 (.app u1 (.var 0))), hclam, hred_all, .base ?_⟩
  refine eval_lam_comp_eval (A := A) (tags := []) hcu0 hcu1 (I₀ := I 0) (I₁ := I n) (I₂ := I (m + n)) ?_ ?_
  · intro tg' ρ' z hρ' hz
    obtain ⟨fn0, hrfn0, hfn0⟩ := tagWrap_elim hu0
    exact .step (reduces_appL (by simpa [rename_closed0 hcu0 ρ'] using reduces_rename ρ' hrfn0))
      (hfn0 tg' ρ' z hρ' hz)
  · intro tg' ρ' y hρ' hy
    obtain ⟨fn1, hrfn1, hfn1⟩ := tagWrap_elim hu1
    exact .step (reduces_appL (by simpa [rename_closed0 hcu1 ρ'] using reduces_rename ρ' hrfn1))
      (hfn1 tg' ρ' y hρ' hy)

private theorem evalParaL_back {k : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {t₁ t₂ : LLLTerm}
    (hr : ReducesTo t₁ t₂) (he : EvalParaL k P tags t₂) : EvalParaL k P tags t₁ := by
  cases k with
  | zero => exact .step hr he
  | succ k =>
      intro tags' ρ hρ
      obtain ⟨v, hcv, hrv, hv⟩ := he tags' ρ hρ
      exact ⟨v, hcv, reduces_trans (reduces_rename ρ hr) hrv, hv⟩

/-- Backward closure of `RepresentsNatLLL` along multi-step reduction. -/
theorem representsNatLLL_back {d n : Nat} {t₁ t₂ : LLLTerm}
    (hr : ReducesTo t₁ t₂) (ht : RepresentsNatLLL d n t₂) : RepresentsNatLLL d n t₁ := by
  intro σ A P I hP hI hstep tags f hf
  obtain ⟨ksteps, hsteps⟩ := hr
  refine evalParaL_back (reduces_appL (reduces_tApp ⟨ksteps, lllSteps_tySubstTerm σ hsteps⟩)) ?_
  exact ht σ A P I hP hI hstep tags f hf

/-- Constant addition combinator `addConstNatLLL c : NatLLL 1 ⊸ NatLLL 1`. -/
def addConstNatLLL (c : Nat) : LLLTerm := .app addNatLLL (natConstLLL c)

/-- `addConstNatLLL c` has closed type `NatLLL 1 ⊸ NatLLL 1`. -/
theorem addConstNatLLL_hasType (c : Nat) :
    HasLLLType [] (addConstNatLLL c) (.lolli (NatLLL 1) (NatLLL 1)) :=
  hasLLLType_closed_app addNatLLL_hasType (natConstLLL_hasType c)

/-- `addConstNatLLL c` adds constant `c` onto any Church numeral `n`. -/
theorem addConstNatLLL_spec (c : Nat) {n : Nat} {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsNatLLL 1 n t) :
    RepresentsNatLLL 1 (n + c) (.app (addConstNatLLL c) t) := by
  rw [Nat.add_comm]
  exact addNatLLL_spec (hasLLLType_closed_zero (natConstLLL_hasType c)) hct (natConstLLL_spec c) ht

/-- `mulNatLLL` has closed type `NatLLL 1 ⊸ !NatLLL 1 ⊸ §(NatLLL 1)`. -/
theorem mulNatLLL_hasType :
    HasLLLType [] mulNatLLL (.lolli (NatLLL 1) (.lolli (.bang (NatLLL 1)) (.para (NatLLL 1)))) := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let C := LLLTy.lolli (NatLLL 1) (NatLLL 1)
  refine .lolliI (.lolliI ?_)
  have hva : HasLLLType [none, some (NatLLL 1)] (.var 1) (NatLLL 1) := .var rfl
  have hta : HasLLLType [none, some (NatLLL 1)] (.tApp (.var 1) (NatLLL 1)) (.lolli (.bang C) (.para C)) := by
    have h := HasLLLType.forallE hva (B := NatLLL 1)
    have hty : tySubstTop (.lolli (.bang F) (paraIter 1 F)) (NatLLL 1) =
        .lolli (.bang C) (.para C) := by
      simp [tySubstTop, tySubst, paraIter, F, C]
    change HasLLLType _ (.tApp (.var 1) (NatLLL 1))
      (tySubstTop (.lolli (.bang F) (paraIter 1 F)) (NatLLL 1)) at h
    rwa [hty] at h
  have harg_b : HasLLLType [some (.bang (NatLLL 1)), none]
      (.lightProm (some (.var 0)) (.app addNatLLL (.var 0))) (.bang C) :=
    .lightProm1 (.var rfl) (hasLLLType_closed_app addNatLLL_hasType (.var rfl))
  have harg0 : HasLLLType [some (.bang (NatLLL 1)), some (NatLLL 1)]
      (.app (.tApp (.var 1) (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0))))
      (paraOuterTy (false, C)) :=
    .lolliE (.cons (.right (.bang (NatLLL 1))) (.cons (.left (NatLLL 1)) .nil)) hta harg_b
  have hbody : HasLLLType [some C] (.app (.var 0) (natConstLLL 0)) (NatLLL 1) :=
    .lolliE (.cons (.left C) .nil) (.var rfl) (hasLLLType_closed_weaken (natConstLLL_hasType 0))
  exact .paraProm (Bs := [(false, C)])
    (.cons (.cons (.left (.bang (NatLLL 1))) (.cons (.left (NatLLL 1)) .nil)) harg0 .nil) hbody

/-- `mulNatLLL` multiplies a linear `NatLLL 1` numeral by a boxed `!NatLLL 1` numeral into `§(NatLLL 1)`. -/
theorem mulNatLLL_spec {a b : Nat} {ta tb : LLLTerm}
    (hca : closedAt 0 ta = true) (hcb : closedAt 0 tb = true)
    (ha : RepresentsNatLLL 1 a ta)
    (hb : EvalBangL 1 (fun _ u => RepresentsNatLLL 1 b u) [] tb) :
    EvalParaL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 (a * b) u) []
      (.app (.app mulNatLLL ta) tb) := by
  obtain ⟨vb, hcvb, hrtb, hvb⟩ := hb [] (fun i => i) (fun _ => rfl)
  have hrtb' : ReducesTo tb (.lightProm none vb) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrtb
  obtain ⟨vbp, hrvbp, hvbp⟩ := tagWrap_elim hvb
  have hrep_vb : RepresentsNatLLL 1 b vb := representsNatLLL_back hrvbp hvbp
  have hcl_mul : closedAt 0 mulNatLLL = true := hasLLLType_closed_zero mulNatLLL_hasType
  have hb1 : ReducesTo (.app mulNatLLL ta)
      (.lam (.bang (NatLLL 1)) (.paraProm
        [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0)))) := by
    have ho : occCount 0 (.lam (.bang (NatLLL 1)) (.paraProm
        [.app (.tApp (.var 1) (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0)))) ≤ 1 := by
      simp [occCount, occCountOpt, occCountList]
    have hsub : substTop ta (.lam (.bang (NatLLL 1)) (.paraProm
        [.app (.tApp (.var 1) (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0)))) =
        .lam (.bang (NatLLL 1)) (.paraProm
          [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
          (.app (.var 0) (natConstLLL 0))) := by
      simp [substTop, subst, substOpt, substList, liftSubst, rename_closed0 hca]
    exact reduces_single (hsub ▸ LLLStep.betaLolli (NatLLL 1) _ ta ho)
  have hb2 : ReducesTo (.app (.app mulNatLLL ta) tb)
      (.paraProm [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.lightProm none vb)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0))) := by
    have ho : occCount 0 (.paraProm
        [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0))) ≤ 1 := by
      simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hca (Nat.zero_le 0)]
    have hsub : substTop (.lightProm none vb) (.paraProm
        [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.var 0)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0))) =
        .paraProm [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.lightProm none vb)) (.app addNatLLL (.var 0)))]
          (.app (.var 0) (natConstLLL 0)) := by
      simp [substTop, subst, substOpt, substList, subst_closed0 hca]
    exact reduces_trans (reduces_appR hrtb') (reduces_trans (reduces_appL hb1)
      (reduces_single (hsub ▸ LLLStep.betaLolli (.bang (NatLLL 1)) _ (.lightProm none vb) ho)))
  have hb3 : ReducesTo (.lightProm (some (.lightProm none vb)) (.app addNatLLL (.var 0)))
      (.lightProm none (.app addNatLLL vb)) := by
    have hcl_add : closedAt 0 addNatLLL = true := hasLLLType_closed_zero addNatLLL_hasType
    have ho : occCount 0 (.app addNatLLL (.var 0)) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_add (Nat.zero_le 0)]
    have hc1 : closedAt 1 (.app addNatLLL (.var 0)) = true := by
      simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcl_add]
    have hsub : substTop vb (.app addNatLLL (.var 0)) = .app addNatLLL vb := by
      simp [substTop, subst, subst_closed0 hcl_add]
    exact reduces_single (hsub ▸ LLLStep.betaLightLight0 vb (.app addNatLLL (.var 0)) ho hc1 hcvb)
  let P_add : List (Option Bool) → LLLTerm → Prop := fun _ g => g = .app addNatLLL vb
  let I_add : Nat → List (Option Bool) → LLLTerm → Prop :=
    fun i _ y => closedAt 0 y = true ∧ RepresentsNatLLL 1 (i * b) y
  have hP_ren : TagRenInv P_add := fun _ _ ρ g _ hg => by
    have hcl_add : closedAt 0 addNatLLL = true := hasLLLType_closed_zero addNatLLL_hasType
    dsimp only [P_add] at hg ⊢; rw [hg]; simp [rename, rename_closed0 hcl_add ρ, rename_closed0 hcvb ρ]
  have hI_ren : ∀ i, TagRenInv (I_add i) := fun i _ _ ρ y _ ⟨hcy, hy⟩ =>
    ⟨by simpa [rename_closed0 hcy ρ] using hcy, by simpa [rename_closed0 hcy ρ] using hy⟩
  have hstep_add : ∀ i tg f₀ y, P_add tg f₀ → TagWrap tg y (I_add i) →
      TagWrap tg (.app f₀ y) (I_add (i + 1)) := by
    intro i tg f₀ y hf0 hy
    dsimp only [P_add] at hf0; subst hf0
    obtain ⟨y0, hry0, hcy0, hy0⟩ := tagWrap_elim hy
    refine .step (reduces_appR hry0) (.base ⟨?_, ?_⟩)
    · simp [closedAt, hasLLLType_closed_zero addNatLLL_hasType, hcvb, hcy0]
    · have h := addNatLLL_spec hcvb hcy0 hrep_vb hy0
      rwa [Nat.add_comm b (i * b), ← Nat.succ_mul i b] at h
  have ha_eval := ha (fun x => .tvar x) (NatLLL 1) P_add I_add hP_ren hI_ren hstep_add []
    (.lightProm none (.app addNatLLL vb)) fun tg0 ρ0 _ =>
      ⟨.app addNatLLL vb, by simp [closedAt, hasLLLType_closed_zero addNatLLL_hasType, hcvb],
        reduces_refl _, .base (by dsimp only [P_add])⟩
  have hts_ta : tySubstTerm (fun x => .tvar x) ta = ta := tySubstTerm_id_all.1 ta
  rw [hts_ta] at ha_eval
  obtain ⟨fn, hcfn, hrfn, hfn⟩ := ha_eval [] (fun i => i) (fun _ => rfl)
  have hrfn' : ReducesTo (.app (.tApp ta (NatLLL 1)) (.lightProm none (.app addNatLLL vb)))
      (.paraProm [] fn) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrfn
  have harg_red : ReducesTo
      (.app (.tApp ta (NatLLL 1)) (.lightProm (some (.lightProm none vb)) (.app addNatLLL (.var 0))))
      (.paraProm [] fn) :=
    reduces_trans (reduces_appR hb3) hrfn'
  have hpeel : ReducesTo
      (.paraProm [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.lightProm none vb)) (.app addNatLLL (.var 0)))]
        (.app (.var 0) (natConstLLL 0)))
      (.paraProm [] (.app fn (natConstLLL 0))) := by
    have hcl_z : closedAt 0 (natConstLLL 0) = true := hasLLLType_closed_zero (natConstLLL_hasType 0)
    have ho : occCount 0 (.app (.var 0) (natConstLLL 0)) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_z (Nat.zero_le 0)]
    have hc1 : closedAt 1 (.app (.var 0) (natConstLLL 0)) = true := by
      simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcl_z]
    have hp := paraProm_peel_list
      [.app (.tApp ta (NatLLL 1)) (.lightProm (some (.lightProm none vb)) (.app addNatLLL (.var 0)))]
      [fn] (.app (.var 0) (natConstLLL 0))
      (.cons ⟨Or.inr harg_red, hcfn⟩ .nil) (fun y => by
        cases y with
        | zero => exact ho
        | succ y' => simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_z (Nat.zero_le (y' + 1))]) hc1
    have hfold : [fn].foldl (fun acc v => substTop v acc) (.app (.var 0) (natConstLLL 0)) =
        .app fn (natConstLLL 0) := by
      simp [List.foldl, substTop, subst, subst_closed0 hcl_z]
    rwa [hfold] at hp
  have hfn_eval : TagWrap [] (.app fn (natConstLLL 0)) (I_add a) := by
    obtain ⟨fn', hrfn', hfn'⟩ := tagWrap_elim hfn
    have hbase : TagWrap [] (natConstLLL 0) (I_add 0) :=
      .base ⟨hasLLLType_closed_zero (natConstLLL_hasType 0), by simpa using natConstLLL_spec 0⟩
    have hf_step := hfn' [] (fun i => i) (natConstLLL 0) (fun _ => rfl) hbase
    rw [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hf_step
    exact .step (reduces_appL hrfn') hf_step
  obtain ⟨res, hr_res, hc_res, h_res⟩ := tagWrap_elim hfn_eval
  have hpara_res : ReducesTo (.paraProm [] (.app fn (natConstLLL 0))) (.paraProm [] res) :=
    reduces_cong (.paraProm []) (fun hs => .stepParaPromBody hs) hr_res
  intro tags' ρ' _
  refine ⟨res, hc_res, ?_, .base ⟨hc_res, h_res⟩⟩
  have hfull := reduces_trans hb2 (reduces_trans hpeel hpara_res)
  have hcl_app : closedAt 0 (.app (.app mulNatLLL ta) tb) = true := by
    simp [closedAt, hcl_mul, hca, hcb]
  rw [rename_closed0 hcl_app ρ']
  exact hfull

/-- `mulIterNatLLL k` has closed type `§^k (NatLLL 1) ⊸ !^{k+1} (NatLLL 1) ⊸ §^{k+1} (NatLLL 1)`. -/
theorem mulIterNatLLL_hasType :
    ∀ k : Nat, HasLLLType [] (mulIterNatLLL k)
      (.lolli (paraIter k (NatLLL 1)) (.lolli (bangIter (k + 1) (NatLLL 1)) (paraIter (k + 1) (NatLLL 1))))
  | 0 => mulNatLLL_hasType
  | k + 1 => by
      refine .lolliI (.lolliI (.paraProm
        (Bs := [(false, paraIter k (NatLLL 1)), (true, bangIter (k + 1) (NatLLL 1))]) ?_ ?_))
      · exact .cons (.cons (.right _) (.cons (.left _) .nil)) (.var rfl)
          (.cons (.cons (.left _) (.cons .none .nil)) (.var rfl) .nil)
      · exact .lolliE (.cons (.left _) (.cons (.right _) .nil))
          (hasLLLType_closed_app (mulIterNatLLL_hasType k) (.var rfl)) (.var rfl)

/-- `mulIterNatLLL k` multiplies `§^k (NatLLL 1)` and `!^{k+1} (NatLLL 1)` to `§^{k+1} (NatLLL 1)`. -/
theorem mulIterNatLLL_spec :
    ∀ (k a b : Nat) {ta tb : LLLTerm},
      closedAt 0 ta = true → closedAt 0 tb = true →
      EvalParaL k (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 a u) [] ta →
      EvalBangL (k + 1) (fun _ u => RepresentsNatLLL 1 b u) [] tb →
      EvalParaL (k + 1) (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 (a * b) u) []
        (.app (.app (mulIterNatLLL k) ta) tb)
  | 0, a, b, ta, tb, hca, hcb, ha, hb => by
      obtain ⟨va, hrva, hcva, hva⟩ := tagWrap_elim ha
      exact evalParaL_back (reduces_appL (reduces_appR hrva)) (mulNatLLL_spec hcva hcb hva hb)
  | k + 1, a, b, ta, tb, hca, hcb, ha, hb => by
      obtain ⟨va, hcva, hrva, hva⟩ := ha [] (fun i => i) (fun _ => rfl)
      have hrva' : ReducesTo ta (.paraProm [] va) := by
        simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrva
      obtain ⟨vb, hcvb, hrvb, hvb⟩ := hb [] (fun i => i) (fun _ => rfl)
      have hrvb' : ReducesTo tb (.lightProm none vb) := by
        simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrvb
      have hcl_m := hasLLLType_closed_zero (mulIterNatLLL_hasType k)
      have hcl_m1 := hasLLLType_closed_zero (mulIterNatLLL_hasType (k + 1))
      have hb1 : ReducesTo (.app (mulIterNatLLL (k + 1)) ta)
          (.lam (bangIter (k + 2) (NatLLL 1))
            (.paraProm [ta, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1)))) := by
        have ho : occCount 0 (.lam (bangIter (k + 2) (NatLLL 1))
            (.paraProm [.var 1, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1)))) ≤ 1 := by
          simp [occCount, occCountList]
        have hsub : substTop ta (.lam (bangIter (k + 2) (NatLLL 1))
            (.paraProm [.var 1, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1)))) =
            .lam (bangIter (k + 2) (NatLLL 1))
              (.paraProm [ta, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1))) := by
          simp [substTop, subst, substList, liftSubst, rename_closed0 hca]
        exact reduces_single (hsub ▸ LLLStep.betaLolli (paraIter (k + 1) (NatLLL 1)) _ ta ho)
      have hb2 : ReducesTo (.app (.app (mulIterNatLLL (k + 1)) ta) tb)
          (.paraProm [ta, tb] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1))) := by
        have ho : occCount 0
            (.paraProm [ta, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1))) ≤ 1 := by
          simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hca (Nat.zero_le 0)]
        have hsub : substTop tb
            (.paraProm [ta, .var 0] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1))) =
            .paraProm [ta, tb] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1)) := by
          simp [substTop, subst, substList, subst_closed0 hca]
        exact reduces_trans (reduces_appL hb1)
          (reduces_single (hsub ▸ LLLStep.betaLolli (bangIter (k + 2) (NatLLL 1)) _ tb ho))
      have hpeel : ReducesTo (.paraProm [ta, tb] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1)))
          (.paraProm [] (.app (.app (mulIterNatLLL k) va) vb)) := by
        have hp := paraProm_peel_list [ta, tb] [va, vb] (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1))
          (.cons ⟨Or.inr hrva', hcva⟩ (.cons ⟨Or.inl hrvb', hcvb⟩ .nil))
          (fun y => by
            cases y with
            | zero => simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_m (Nat.zero_le 0)]
            | succ y' => cases y' with
              | zero => simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_m (Nat.zero_le 1)]
              | succ y'' =>
                  simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_m (Nat.zero_le (y'' + 2))])
          (by simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 2) hcl_m])
        have hfold : [va, vb].foldl (fun acc v => substTop v acc)
            (.app (.app (mulIterNatLLL k) (.var 0)) (.var 1)) =
            .app (.app (mulIterNatLLL k) va) vb := by
          simp [List.foldl, substTop, subst, subst_closed0 hcl_m, subst_closed0 hcva]
        rwa [hfold] at hp
      intro tags' ρ' _
      refine ⟨.app (.app (mulIterNatLLL k) va) vb,
        by simp [closedAt, hcl_m, hcva, hcvb], ?_,
        mulIterNatLLL_spec k a b hcva hcvb hva hvb⟩
      have hcl_top : closedAt 0 (.app (.app (mulIterNatLLL (k + 1)) ta) tb) = true := by
        simp [closedAt, hcl_m1, hca, hcb]
      rw [rename_closed0 hcl_top ρ']
      exact reduces_trans hb2 hpeel

/-- `consBitLLL b` has closed type `WordLLL ⊸ WordLLL`. -/
theorem consBitLLL_hasType (b : Bool) : HasLLLType [] (consBitLLL b) (.lolli WordLLL WordLLL) := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  have htyW : tyRename Nat.succ WordLLL = WordLLL := by
    simp [WordLLL, WordLLLAt, tyRename, tyRename_bangIter, tyRename_paraIter, liftTyRen]
  have hbody : HasLLLType [some (.tvar 0), some F, some F]
      (.app (.var 1) (.app (.var 2) (.var 0))) (.tvar 0) :=
    .lolliE (.cons (.right (.tvar 0)) (.cons (.left F) (.cons (.right F) .nil))) (.var rfl)
      (.lolliE (.cons (.right (.tvar 0)) (.cons .none (.cons (.left F) .nil))) (.var rfl) (.var rfl))
  have hta4 : HasLLLType [none, none, none, none, some WordLLL] (.tApp (.var 4) (.tvar 0))
      (.lolli (.bang F) (.lolli (.bang F) (.para F))) := by
    have hv4 : HasLLLType [none, none, none, none, some WordLLL] (.var 4) WordLLL := .var rfl
    have h := HasLLLType.forallE hv4 (B := .tvar 0)
    have hty : tySubstTop (.lolli (.bang (bangIter 0 F))
        (.lolli (.bang (bangIter 0 F)) (paraIter 1 F))) (.tvar 0) =
        .lolli (.bang F) (.lolli (.bang F) (.para F)) := by
      simp [tySubstTop, tySubst, bangIter, paraIter, F]
    change HasLLLType _ (.tApp (.var 4) (.tvar 0))
      (tySubstTop (.lolli (.bang (bangIter 0 F)) (.lolli (.bang (bangIter 0 F)) (paraIter 1 F)))
        (.tvar 0)) at h
    rwa [hty] at h
  cases b
  · dsimp only [consBitLLL]
    refine .lolliI (.forallI ?_)
    have hsub : HasLLLType [some WordLLL] (.lam (.bang F) (.lam (.bang F)
        (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (.var 2)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))
        (.lolli (.bang F) (.lolli (.bang F) (.para F))) := by
      refine .lolliI (.lolliI (.contract (.cons (.right (.bang F)) (.cons (.left (.bang F))
        (.cons (.right WordLLL) .nil))) (.var rfl) ?_))
      have harg1 : HasLLLType [some (.bang F), none, some (.bang F), none, some WordLLL]
          (.app (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (.var 2)) (paraOuterTy (false, F)) :=
        .lolliE (.cons (.left (.bang F)) (.cons .none (.cons (.right (.bang F))
          (.cons .none (.cons (.left WordLLL) .nil)))))
          (.lolliE (.cons (.right (.bang F)) (.cons .none (.cons .none
            (.cons .none (.cons (.left WordLLL) .nil))))) hta4 (.var rfl)) (.var rfl)
      have hargs : HasLLLTypeList [some (.bang F), some (.bang F), some (.bang F), none, some WordLLL]
          [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (.var 2)]
          ([(true, F), (false, F)].map paraOuterTy) :=
        .cons (.cons (.right (.bang F)) (.cons (.left (.bang F)) (.cons (.right (.bang F))
          (.cons .none (.cons (.right WordLLL) .nil))))) (.var rfl)
          (.cons (.cons (.left (.bang F)) (.cons .none (.cons (.left (.bang F))
            (.cons .none (.cons (.left WordLLL) .nil))))) harg1 .nil)
      exact .paraProm hargs (.lolliI hbody)
    simpa [ctxTyRename, htyW, bangIter, paraIter] using hsub
  · dsimp only [consBitLLL]
    refine .lolliI (.forallI ?_)
    have hsub : HasLLLType [some WordLLL] (.lam (.bang F) (.lam (.bang F)
        (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 3)) (.var 0)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))
        (.lolli (.bang F) (.lolli (.bang F) (.para F))) := by
      refine .lolliI (.lolliI (.contract (.cons (.left (.bang F)) (.cons (.right (.bang F))
        (.cons (.right WordLLL) .nil))) (.var rfl) ?_))
      have harg1 : HasLLLType [some (.bang F), none, none, some (.bang F), some WordLLL]
          (.app (.app (.tApp (.var 4) (.tvar 0)) (.var 3)) (.var 0)) (paraOuterTy (false, F)) :=
        .lolliE (.cons (.right (.bang F)) (.cons .none (.cons .none
          (.cons (.left (.bang F)) (.cons (.left WordLLL) .nil)))))
          (.lolliE (.cons .none (.cons .none (.cons .none
            (.cons (.right (.bang F)) (.cons (.left WordLLL) .nil))))) hta4 (.var rfl)) (.var rfl)
      have hargs : HasLLLTypeList [some (.bang F), some (.bang F), none, some (.bang F), some WordLLL]
          [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 3)) (.var 0)]
          ([(true, F), (false, F)].map paraOuterTy) :=
        .cons (.cons (.right (.bang F)) (.cons (.left (.bang F)) (.cons .none
          (.cons (.right (.bang F)) (.cons (.right WordLLL) .nil))))) (.var rfl)
          (.cons (.cons (.left (.bang F)) (.cons .none (.cons .none
            (.cons (.left (.bang F)) (.cons (.left WordLLL) .nil))))) harg1 .nil)
      exact .paraProm hargs (.lolliI hbody)
    simpa [ctxTyRename, htyW, bangIter, paraIter] using hsub

/-- `consBitLLL b` prepends bit `b` onto a closed `WordLLL` representation. -/
theorem consBitLLL_spec (b : Bool) {w : LLLWord} {tw : LLLTerm}
    (hcw : closedAt 0 tw = true) (hw : RepresentsWordLLL w [] tw) :
    RepresentsWordLLL (b :: w) [] (.app (consBitLLL b) tw) := by
  intro σ A P₀ P₁ I hP₀ hP₁ hI h0 h1 tags' ρ f₀ f₁ hρ hf₀ hf₁ tags'' ρ'' hρ''
  have hf₀_r := evalBangL_tagRenInv 1 hP₀ tags' tags'' ρ'' f₀ hρ'' hf₀
  have hf₁_r := evalBangL_tagRenInv 1 hP₁ tags' tags'' ρ'' f₁ hρ'' hf₁
  obtain ⟨vf₀, hcvf₀, hrf₀, hvf₀⟩ := hf₀_r tags'' (fun i => i) (fun _ => rfl)
  obtain ⟨vf₁, hcvf₁, hrf₁, hvf₁⟩ := hf₁_r tags'' (fun i => i) (fun _ => rfl)
  have hrf₀' : ReducesTo (rename ρ'' f₀) (.lightProm none vf₀) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf₀
  have hrf₁' : ReducesTo (rename ρ'' f₁) (.lightProm none vf₁) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf₁
  have hcl_cb : closedAt 0 (consBitLLL b) = true := hasLLLType_closed_zero (consBitLLL_hasType b)
  let twσ := tySubstTerm σ tw
  have hctwσ : closedAt 0 twσ = true := by rw [closedAt_tySubstTerm_all.1]; exact hcw
  have hctws : closedAt 0 (tyShiftTerm twσ) = true := by
    rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hctwσ
  have hts_cb : rename ρ'' (.app (.app (.tApp (tySubstTerm σ (rename ρ (.app (consBitLLL b) tw))) A) f₀) f₁) =
      .app (.app (.tApp (.app (consBitLLL b) twσ) A) (rename ρ'' f₀)) (rename ρ'' f₁) := by
    have htw_ren2 : rename ρ'' twσ = twσ := rename_closed0 hctwσ ρ''
    simp only [rename, rename_closed0 hcl_cb ρ, rename_closed0 hcw ρ, tySubstTerm,
      tySubstTerm_consBitLLL, rename_closed0 hcl_cb ρ'']
    exact congrArg (fun x => LLLTerm.app (.app (.tApp (.app (consBitLLL b) x) A) (rename ρ'' f₀))
      (rename ρ'' f₁)) htw_ren2
  rw [hts_cb]
  let FA := LLLTy.lolli A A
  let F0 := LLLTy.lolli (.tvar 0) (.tvar 0)
  have hvf₀_tg : EvalBangL 0 P₀ tags'' vf₀ := by
    simpa [rename_closed0 hcvf₀ _] using
      evalBangL_tagRenInv 0 hP₀ [] tags'' (· + tags''.length) vf₀ (fun _ => by simp) hvf₀
  have hvf₁_tg : EvalBangL 0 P₁ tags'' vf₁ := by
    simpa [rename_closed0 hcvf₁ _] using
      evalBangL_tagRenInv 0 hP₁ [] tags'' (· + tags''.length) vf₁ (fun _ => by simp) hvf₁
  have hf₀_ev : EvalBangL 1 P₀ tags'' (.lightProm none vf₀) := fun tg0 ρ0 hρ0 =>
    ⟨vf₀, hcvf₀, reduces_refl _, (by
      have h := evalBangL_tagRenInv 0 hP₀ tags'' tg0 ρ0 vf₀ hρ0 hvf₀_tg
      rwa [rename_closed0 hcvf₀ ρ0] at h)⟩
  have hf₁_ev : EvalBangL 1 P₁ tags'' (.lightProm none vf₁) := fun tg0 ρ0 hρ0 =>
    ⟨vf₁, hcvf₁, reduces_refl _, (by
      have h := evalBangL_tagRenInv 0 hP₁ tags'' tg0 ρ0 vf₁ hρ0 hvf₁_tg
      rwa [rename_closed0 hcvf₁ ρ0] at h)⟩
  have hw_ev := hw σ A P₀ P₁ I hP₀ hP₁ hI h0 h1 tags'' (· + tags''.length)
    (.lightProm none vf₀) (.lightProm none vf₁) (fun _ => by simp) hf₀_ev hf₁_ev
  rw [rename_closed0 hcw _] at hw_ev
  obtain ⟨uw, hcuw, hruw, huw⟩ := hw_ev tags'' (fun i => i) (fun _ => rfl)
  have hruw' : ReducesTo (.app (.app (.tApp twσ A) (.lightProm none vf₀)) (.lightProm none vf₁))
      (.paraProm [] uw) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hruw
  cases b
  · have hb1 : ReducesTo (.app (consBitLLL false) twσ)
        (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 0)) (.var 2)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) := by
      have ho : occCount 0 (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (.var 2)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) ≤ 1 := by
        simp [occCount, occCountList]
      have hsub : substTop twσ (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 0)) (.var 2)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) =
          .tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
            (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 0)) (.var 2)]
              (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
        simp [substTop, subst, substList, liftSubst, rename, rename_closed0 hctws]
      exact reduces_single (hsub ▸ LLLStep.betaLolli WordLLL _ twσ ho)
    have hb2 : ReducesTo (.tApp (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
        (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 0)) (.var 2)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) A)
        (.lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
      have hs := LLLStep.betaForall (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
        (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 0)) (.var 2)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) A
      have hts : tySubstTermTop (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 0)) (.var 2)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) A =
          .lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 1)
            (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
              (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
        simp only [tySubstTermTop, tySubstTerm, tySubstTermList, tySubst, F0, FA]
        exact congrArg (fun x : LLLTerm => LLLTerm.lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp x A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))))
          (tySubstTermTop_tyShiftTerm twσ A)
      exact reduces_single (hts ▸ hs)
    have hb3 : ReducesTo
        (.app (.app (.lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))))) (rename ρ'' f₀)) (rename ρ'' f₁))
        (.contractBang (.lightProm none vf₀)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.lightProm none vf₁)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
      have ho1 : occCount 0 (.lam (.bang FA) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) ≤ 1 := by
        simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 3)]
      have hs1 : substTop (.lightProm none vf₀) (.lam (.bang FA) (.contractBang (.var 1)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) =
          .lam (.bang FA) (.contractBang (.lightProm none vf₀)
            (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
              (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
        simp [substTop, subst, substList, liftSubst, rename, renameOpt, subst_closed0 hctwσ]
      have ho2 : occCount 0 (.contractBang (.lightProm none vf₀)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) ≤ 1 := by
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 2)]
      have hs2 : substTop (.lightProm none vf₁) (.contractBang (.lightProm none vf₀)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.var 2)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) =
          .contractBang (.lightProm none vf₀)
            (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.lightProm none vf₁)]
              (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
        simp [substTop, subst, substOpt, substList, liftSubst, rename, renameOpt, subst_closed0 hctwσ]
      exact reduces_trans (reduces_app (reduces_appR hrf₀') hrf₁')
        (reduces_trans (reduces_appL (reduces_single (hs1 ▸ LLLStep.betaLolli (.bang FA) _ _ ho1)))
          (reduces_single (hs2 ▸ LLLStep.betaLolli (.bang FA) _ _ ho2)))
    have hb4 : ReducesTo
        (.contractBang (.lightProm none vf₀)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.lightProm none vf₁)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))
        (.paraProm [.lightProm none vf₀,
          .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.lightProm none vf₁)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
      have h0o : occCount 0 (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.lightProm none vf₁)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 0)]
      have h1o : occCount 1 (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.lightProm none vf₁)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 1)]
      have hs := LLLStep.betaContract0 vf₀ _ h0o h1o hcvf₀
      have hsub : substPair (.lightProm none vf₀) (.lightProm none vf₀)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 0)) (.lightProm none vf₁)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) =
          .paraProm [.lightProm none vf₀,
            .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.lightProm none vf₁)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))) := by
        simp [substPair, subst, substOpt, substList, subst_closed0 hctwσ]
      exact reduces_single (hsub ▸ hs)
    have hpeel := paraProm_seq_app_lam (A := A) hcvf₀ hcuw (Or.inl (reduces_refl _)) hruw'
    have hred_all : ReducesTo
        (.app (.app (.tApp (.app (consBitLLL false) twσ) A) (rename ρ'' f₀)) (rename ρ'' f₁))
        (.paraProm [] (.lam A (.app vf₀ (.app uw (.var 0))))) :=
      reduces_trans (reduces_appL (reduces_appL (reduces_trans (reduces_tApp hb1) hb2)))
        (reduces_trans hb3 (reduces_trans hb4 hpeel))
    have hclam : closedAt 0 (.lam A (.app vf₀ (.app uw (.var 0)))) = true := by
      simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcvf₀,
        closedAt_mono_local.1 _ (Nat.zero_le 1) hcuw]
    refine ⟨.lam A (.app vf₀ (.app uw (.var 0))), hclam, hred_all, .base ?_⟩
    refine eval_lam_comp_eval (A := A) (tags := []) hcvf₀ hcuw
      (I₀ := I []) (I₁ := I w) (I₂ := I (false :: w)) ?_ ?_
    · intro tg' ρ' z hρ' hz
      have hvf' : TagWrap tg' (rename ρ' vf₀) P₀ := tagWrap_rename hP₀ hρ' hvf₀
      rw [rename_closed0 hcvf₀ ρ'] at hvf'
      obtain ⟨vfp, hrvfp, hvfp⟩ := tagWrap_elim hvf'
      exact .step (reduces_appL (by simpa [rename_closed0 hcvf₀ ρ'] using hrvfp))
        (h0 w tg' vfp z hvfp hz)
    · intro tg' ρ' y hρ' hy
      obtain ⟨fnw, hrfnw, hfnw⟩ := tagWrap_elim huw
      exact .step (reduces_appL (by simpa [rename_closed0 hcuw ρ'] using reduces_rename ρ' hrfnw))
        (hfnw tg' ρ' y hρ' hy)

  · have hb1 : ReducesTo (.app (consBitLLL true) twσ)
        (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 3)) (.var 0)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) := by
      have ho : occCount 0 (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 3)) (.var 0)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) ≤ 1 := by
        simp [occCount, occCountList]
      have hsub : substTop twσ (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp (.var 4) (.tvar 0)) (.var 3)) (.var 0)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) =
          .tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
            (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 3)) (.var 0)]
              (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
        simp [substTop, subst, substList, liftSubst, rename, rename_closed0 hctws]
      exact reduces_single (hsub ▸ LLLStep.betaLolli WordLLL _ twσ ho)
    have hb2 : ReducesTo (.tApp (.tLam (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
        (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 3)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0))))))))) A)
        (.lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 3)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
      have hs := LLLStep.betaForall (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
        (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 3)) (.var 0)]
          (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) A
      have hts : tySubstTermTop (.lam (.bang F0) (.lam (.bang F0) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp (tyShiftTerm twσ) (.tvar 0)) (.var 3)) (.var 0)]
            (.lam (.tvar 0) (.app (.var 1) (.app (.var 2) (.var 0)))))))) A =
          .lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 0)
            (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 3)) (.var 0)]
              (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
        simp only [tySubstTermTop, tySubstTerm, tySubstTermList, tySubst, F0, FA]
        exact congrArg (fun x : LLLTerm => LLLTerm.lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp x A) (.var 3)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))))
          (tySubstTermTop_tyShiftTerm twσ A)
      exact reduces_single (hts ▸ hs)
    have hb3 : ReducesTo
        (.app (.app (.lam (.bang FA) (.lam (.bang FA) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 3)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))))) (rename ρ'' f₀)) (rename ρ'' f₁))
        (.contractBang (.lightProm none vf₁)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
      have ho1 : occCount 0 (.lam (.bang FA) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 3)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) ≤ 1 := by
        simp [occCount, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 3)]
      have hs1 : substTop (.lightProm none vf₀) (.lam (.bang FA) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.var 3)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))) =
          .lam (.bang FA) (.contractBang (.var 0)
            (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
              (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) := by
        simp [substTop, subst, substList, liftSubst, rename, renameOpt, subst_closed0 hctwσ]
      have ho2 : occCount 0 (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) ≤ 1 := by
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 2)]
      have hs2 : substTop (.lightProm none vf₁) (.contractBang (.var 0)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))))) =
          .contractBang (.lightProm none vf₁)
            (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
              (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
        simp [substTop, subst, substOpt, substList, liftSubst, subst_closed0 hctwσ]
      exact reduces_trans (reduces_app (reduces_appR hrf₀') hrf₁')
        (reduces_trans (reduces_appL (reduces_single (hs1 ▸ LLLStep.betaLolli (.bang FA) _ _ ho1)))
          (reduces_single (hs2 ▸ LLLStep.betaLolli (.bang FA) _ _ ho2)))
    have hb4 : ReducesTo
        (.contractBang (.lightProm none vf₁)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))))
        (.paraProm [.lightProm none vf₁,
          .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.lightProm none vf₁)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) := by
      have h0o : occCount 0 (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 0)]
      have h1o : occCount 1 (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
          (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) ≤ 1 := by
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed_local.1 _ hctwσ (Nat.zero_le 1)]
      have hs := LLLStep.betaContract0 vf₁ _ h0o h1o hcvf₁
      have hsub : substPair (.lightProm none vf₁) (.lightProm none vf₁)
          (.paraProm [.var 1, .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.var 0)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0))))) =
          .paraProm [.lightProm none vf₁,
            .app (.app (.tApp twσ A) (.lightProm none vf₀)) (.lightProm none vf₁)]
            (.lam A (.app (.var 1) (.app (.var 2) (.var 0)))) := by
        simp [substPair, subst, substOpt, substList, subst_closed0 hctwσ]
      exact reduces_single (hsub ▸ hs)
    have hpeel := paraProm_seq_app_lam (A := A) hcvf₁ hcuw (Or.inl (reduces_refl _)) hruw'
    have hred_all : ReducesTo
        (.app (.app (.tApp (.app (consBitLLL true) twσ) A) (rename ρ'' f₀)) (rename ρ'' f₁))
        (.paraProm [] (.lam A (.app vf₁ (.app uw (.var 0))))) :=
      reduces_trans (reduces_appL (reduces_appL (reduces_trans (reduces_tApp hb1) hb2)))
        (reduces_trans hb3 (reduces_trans hb4 hpeel))
    have hclam : closedAt 0 (.lam A (.app vf₁ (.app uw (.var 0)))) = true := by
      simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcvf₁,
        closedAt_mono_local.1 _ (Nat.zero_le 1) hcuw]
    refine ⟨.lam A (.app vf₁ (.app uw (.var 0))), hclam, hred_all, .base ?_⟩
    refine eval_lam_comp_eval (A := A) (tags := []) hcvf₁ hcuw
      (I₀ := I []) (I₁ := I w) (I₂ := I (true :: w)) ?_ ?_
    · intro tg' ρ' z hρ' hz
      have hvf' : TagWrap tg' (rename ρ' vf₁) P₁ := tagWrap_rename hP₁ hρ' hvf₁
      rw [rename_closed0 hcvf₁ ρ'] at hvf'
      obtain ⟨vfp, hrvfp, hvfp⟩ := tagWrap_elim hvf'
      exact .step (reduces_appL (by simpa [rename_closed0 hcvf₁ ρ'] using hrvfp))
        (h1 w tg' vfp z hvfp hz)
    · intro tg' ρ' y hρ' hy
      obtain ⟨fnw, hrfnw, hfnw⟩ := tagWrap_elim huw
      exact .step (reduces_appL (by simpa [rename_closed0 hcuw ρ'] using reduces_rename ρ' hrfnw))
        (hfnw tg' ρ' y hρ' hy)

/-- Iterated binary word application `f₀`/`f₁` along `w`, matching `foldr`. -/
def iterWordApp (f₀ f₁ : LLLTerm) : LLLWord → LLLTerm → LLLTerm
  | [], y => y
  | false :: w, y => .app f₀ (iterWordApp f₀ f₁ w y)
  | true :: w, y => .app f₁ (iterWordApp f₀ f₁ w y)

private theorem tySubstTerm_buildWordChain (σ : Nat → LLLTy) :
    ∀ (w : LLLWord) (vs0 vs1 : List Nat),
      tySubstTerm σ (buildWordChain w vs0 vs1) = buildWordChain w vs0 vs1
  | [], _, _ => rfl
  | false :: w, _ :: vs0, vs1 =>
      congrArg (LLLTerm.app _) (tySubstTerm_buildWordChain σ w vs0 vs1)
  | false :: w, [], vs1 => tySubstTerm_buildWordChain σ w [] vs1
  | true :: w, vs0, _ :: vs1 =>
      congrArg (LLLTerm.app _) (tySubstTerm_buildWordChain σ w vs0 vs1)
  | true :: w, vs0, [] => tySubstTerm_buildWordChain σ w vs0 []

private theorem tySubstTerm_encodeWordLLL (w : LLLWord) (σ : Nat → LLLTy) :
    tySubstTerm σ (encodeWordLLL w) = encodeWordLLL w := by
  simp only [encodeWordLLL, tySubstTerm, tySubstTerm_expandBangTop,
    tySubstTerm_buildWordChain, tySubstTermList_map_var]
  simp [tySubst, liftTySubst]

private theorem iterWordApp_occCount_var0 {vf₀ vf₁ : LLLTerm}
    (hcvf₀ : closedAt 0 vf₀ = true) (hcvf₁ : closedAt 0 vf₁ = true) :
    ∀ w, occCount 0 (iterWordApp vf₀ vf₁ w (.var 0)) ≤ 1
  | [] => by simp [iterWordApp, occCount]
  | false :: w => by
      have ho := occCount_eq_zero_closed_local.1 vf₀ hcvf₀ (Nat.zero_le 0)
      simpa [iterWordApp, occCount, ho] using iterWordApp_occCount_var0 hcvf₀ hcvf₁ w
  | true :: w => by
      have ho := occCount_eq_zero_closed_local.1 vf₁ hcvf₁ (Nat.zero_le 0)
      simpa [iterWordApp, occCount, ho] using iterWordApp_occCount_var0 hcvf₀ hcvf₁ w

private theorem substTop_iterWordApp_var0 {vf₀ vf₁ y : LLLTerm}
    (hcvf₀ : closedAt 0 vf₀ = true) (hcvf₁ : closedAt 0 vf₁ = true) :
    ∀ w, substTop y (iterWordApp vf₀ vf₁ w (.var 0)) = iterWordApp vf₀ vf₁ w y
  | [] => rfl
  | false :: w => by
      simp only [iterWordApp, substTop, subst, subst_closed0 hcvf₀]
      exact congrArg (LLLTerm.app vf₀) (substTop_iterWordApp_var0 hcvf₀ hcvf₁ w)
  | true :: w => by
      simp only [iterWordApp, substTop, subst, subst_closed0 hcvf₁]
      exact congrArg (LLLTerm.app vf₁) (substTop_iterWordApp_var0 hcvf₀ hcvf₁ w)

private theorem iterWordApp_closedAt1_var0 {vf₀ vf₁ : LLLTerm}
    (hcvf₀ : closedAt 0 vf₀ = true) (hcvf₁ : closedAt 0 vf₁ = true) :
    ∀ w, closedAt 1 (iterWordApp vf₀ vf₁ w (.var 0)) = true
  | [] => rfl
  | false :: w => by
      simp only [iterWordApp, closedAt, Bool.and_eq_true]
      exact ⟨closedAt_mono_local.1 vf₀ (Nat.zero_le 1) hcvf₀, iterWordApp_closedAt1_var0 hcvf₀ hcvf₁ w⟩
  | true :: w => by
      simp only [iterWordApp, closedAt, Bool.and_eq_true]
      exact ⟨closedAt_mono_local.1 vf₁ (Nat.zero_le 1) hcvf₁, iterWordApp_closedAt1_var0 hcvf₀ hcvf₁ w⟩

private theorem closedAt_buildWordChain :
    ∀ (w : LLLWord) (vs0 vs1 : List Nat) (M : Nat),
      (∀ v ∈ vs0, v < M) → (∀ v ∈ vs1, v < M) →
      closedAt (M + 1) (buildWordChain w vs0 vs1) = true
  | [], _, _, _, _, _ => rfl
  | false :: w, v :: vs0, vs1, M, h0, h1 => by
      simp only [buildWordChain, closedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by have := h0 v List.mem_cons_self; omega,
        closedAt_buildWordChain w vs0 vs1 M (fun u hu => h0 u (List.mem_cons_of_mem v hu)) h1⟩
  | false :: w, [], vs1, M, _, h1 => closedAt_buildWordChain w [] vs1 M (fun _ h => by simp at h) h1
  | true :: w, vs0, v :: vs1, M, h0, h1 => by
      simp only [buildWordChain, closedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by have := h1 v List.mem_cons_self; omega,
        closedAt_buildWordChain w vs0 vs1 M h0 (fun u hu => h1 u (List.mem_cons_of_mem v hu))⟩
  | true :: w, vs0, [], M, h0, _ => closedAt_buildWordChain w vs0 [] M h0 (fun _ h => by simp at h)

private theorem subst_buildWordChain {vf₀ vf₁ : LLLTerm} {τ : Nat → LLLTerm} (h0 : τ 0 = .var 0) :
    ∀ (w : LLLWord) (vs0 vs1 : List Nat),
      (∀ v ∈ vs0, τ (v + 1) = vf₀) → (∀ v ∈ vs1, τ (v + 1) = vf₁) →
      vs0.length = (w.filter (!·)).length → vs1.length = (w.filter (·)).length →
      subst τ (buildWordChain w vs0 vs1) = iterWordApp vf₀ vf₁ w (.var 0)
  | [], _, _, _, _, _, _ => by simp [buildWordChain, iterWordApp, subst, h0]
  | false :: w, v :: vs0, vs1, h0v, h1v, l0, l1 => by
      simp only [buildWordChain, subst, h0v v List.mem_cons_self, iterWordApp]
      exact congrArg (LLLTerm.app vf₀) (subst_buildWordChain h0 w vs0 vs1
        (fun u hu => h0v u (List.mem_cons_of_mem v hu)) h1v
        (by simpa [List.filter] using l0) (by simpa [List.filter] using l1))
  | true :: w, vs0, v :: vs1, h0v, h1v, l0, l1 => by
      simp only [buildWordChain, subst, h1v v List.mem_cons_self, iterWordApp]
      exact congrArg (LLLTerm.app vf₁) (subst_buildWordChain h0 w vs0 vs1
        h0v (fun u hu => h1v u (List.mem_cons_of_mem v hu))
        (by simpa [List.filter] using l0) (by simpa [List.filter] using l1))
  | false :: _, [], _, _, _, l0, _ => by simp [List.filter] at l0
  | true :: _, _, [], _, _, _, l1 => by simp [List.filter] at l1

/-- `encodeWordLLL w` semantically represents binary word `w` (`RepresentsWordLLL w [] (encodeWordLLL w)`). -/
theorem encodeWordLLL_spec (w : LLLWord) : RepresentsWordLLL w [] (encodeWordLLL w) := by
  intro σ A P₀ P₁ I hP₀ hP₁ hI h0 h1 tags' ρ f₀ f₁ hρ hf₀ hf₁ tags'' ρ'' hρ''
  have hf₀_r := evalBangL_tagRenInv 1 hP₀ tags' tags'' ρ'' f₀ hρ'' hf₀
  have hf₁_r := evalBangL_tagRenInv 1 hP₁ tags' tags'' ρ'' f₁ hρ'' hf₁
  obtain ⟨vf₀, hcvf₀, hrf₀, hvf₀⟩ := hf₀_r tags'' (fun i => i) (fun _ => rfl)
  obtain ⟨vf₁, hcvf₁, hrf₁, hvf₁⟩ := hf₁_r tags'' (fun i => i) (fun _ => rfl)
  have hrf₀' : ReducesTo (rename ρ'' f₀) (.lightProm none vf₀) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf₀
  have hrf₁' : ReducesTo (rename ρ'' f₁) (.lightProm none vf₁) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf₁
  have hcl_w : closedAt 0 (encodeWordLLL w) = true := hasLLLType_closed_zero (encodeWordLLL_hasType w)
  have hts_w : rename ρ'' (.app (.app (.tApp (tySubstTerm σ (rename ρ (encodeWordLLL w))) A) f₀) f₁) =
      .app (.app (.tApp (encodeWordLLL w) A) (rename ρ'' f₀)) (rename ρ'' f₁) := by
    simp only [rename, rename_closed0 hcl_w ρ, tySubstTerm_encodeWordLLL, rename_closed0 hcl_w ρ'']
  rw [hts_w]
  let c0 := (w.filter (!·)).length
  let c1 := (w.filter (·)).length
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  let FA := LLLTy.lolli A A
  let vs0 := (expandVars c0).map (· + expandShift c1)
  let vs1 := expandVars c1
  let chain := buildWordChain w (List.range c0) (List.range' c0 c1)
  let Γw := expandCtx c1 FA (expandCtx c0 FA [])
  let Bs := List.replicate (c0 + c1) (true, FA)
  have hlen0 : vs0.length = c0 := by simp [vs0, expandVars_length]
  have hlen1 : vs1.length = c1 := by simp [vs1, expandVars_length]
  have hget : ∀ (k : Nat) (hk : k < (vs0 ++ vs1).length),
      let xs := vs0 ++ vs1
      Γw[xs[k]]? = some (some (.bang FA)) := by
    intro k hk
    dsimp only
    by_cases hkl : k < vs0.length
    · rw [List.getElem_append_left hkl]
      simp only [vs0, List.getElem_map]
      dsimp only [Γw]
      rw [Nat.add_comm _ (expandShift c1), expandCtx_outer_getElem c1 FA]
      exact expandVars_getElem c0 FA [] (by simpa [vs0] using hkl)
    · rw [List.getElem_append_right (Nat.le_of_not_lt hkl)]
      exact expandVars_getElem c1 FA _ (by
        simp only [List.length_append, hlen0, hlen1] at hk
        simp only [hlen0, expandVars_length]
        omega)
  have hch : HasLLLType (some A :: Bs.map (fun p => some p.2)) chain A := by
    have hnd_r : (List.range c0 ++ List.range' c0 c1).Nodup := by
      refine List.nodup_append.mpr ⟨List.nodup_range, List.nodup_range', fun a ha b hb he => ?_⟩
      simp only [List.mem_range] at ha; simp only [List.mem_range'] at hb; omega
    refine buildWordChain_hasType w (List.range c0) (List.range' c0 c1) (Bs.map (fun p => some p.2))
      A List.length_range List.length_range' hnd_r ?_ ?_
    · intro v hv; simp only [List.mem_range] at hv; simp [Bs, FA, show v < c0 + c1 by omega]
    · intro v hv; simp only [List.mem_range'] at hv; simp [Bs, FA, show v < c0 + c1 by omega]
  have hpara_ty : HasLLLType Γw (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)) (.para FA) := by
    have hlen : (vs0 ++ vs1).length = (Bs.map paraOuterTy).length := by simp [Bs, hlen0, hlen1]
    have hnd : (vs0 ++ vs1).Nodup := by
      rw [List.nodup_append]
      refine ⟨(expandVars_nodup c0).map (fun _ _ h => by omega), expandVars_nodup c1, ?_⟩
      intro a ha b hb he
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      have := expandVars_lt_shift c1 hb
      omega
    obtain ⟨_, _, hsp, hargs, _⟩ := ctxSplit_extract_vars (vs0 ++ vs1) Γw (Bs.map paraOuterTy) hlen hnd
      fun k hk => by simpa [Bs, paraOuterTy] using hget k hk
    exact .paraProm (Bs := Bs) (HasLLLType.weakenSplit_all.2 hargs hsp) (.lolliI hch)
  have hlam_ty : HasLLLType (expandCtx c0 FA [])
      (.lam (.bang FA) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))))
      (.lolli (.bang FA) (.para FA)) :=
    .lolliI (expandBangTop_hasType c1 hpara_ty)
  have hts_eq : tySubstTermTop (.lam (.bang F) (expandBangTop c0
      (.lam (.bang F) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam (.tvar 0) chain)))))) A =
      .lam (.bang FA) (expandBangTop c0
        (.lam (.bang FA) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))))) := by
    simp only [tySubstTermTop, tySubstTerm, tySubstTerm_expandBangTop,
      tySubstTermList_map_var, tySubst, F, FA]
    dsimp only [chain]
    rw [tySubstTerm_buildWordChain]
  have hb1 : ReducesTo (.tApp (encodeWordLLL w) A)
      (.lam (.bang FA) (expandBangTop c0
        (.lam (.bang FA) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)))))) :=
    reduces_single (hts_eq ▸ LLLStep.betaForall _ A)
  have hb2 : ReducesTo
      (.app (.lam (.bang FA) (expandBangTop c0
        (.lam (.bang FA) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))))))
        (.lightProm none vf₀))
      (substTop (.lightProm none vf₀) (expandBangTop c0
        (.lam (.bang FA) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)))))) :=
    reduces_single (.betaLolli (.bang FA) _ (.lightProm none vf₀)
      (hasLLLType_occCount_le_one (expandBangTop_hasType c0 hlam_ty) 0))
  let σ₀ : Nat → LLLTerm := fun i =>
    if i ∈ expandVars c0 then .lightProm none vf₀
    else if i < expandShift c0 then .var i else .var (i - expandShift c0)
  have hb3 : ReducesTo
      (substTop (.lightProm none vf₀) (expandBangTop c0
        (.lam (.bang FA) (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))))))
      (.lam (.bang FA) (subst (liftSubst 1 σ₀)
        (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))))) :=
    expandBangTop_red c0 vf₀ LLLTerm.var hcvf₀ hlam_ty
  have hb4 : ReducesTo
      (.app (.lam (.bang FA) (subst (liftSubst 1 σ₀)
        (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)))))
        (.lightProm none vf₁))
      (subst (fun | 0 => .lightProm none vf₁ | i + 1 => σ₀ i)
        (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)))) := by
    have ho : occCount 0 (subst (liftSubst 1 σ₀)
        (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)))) ≤ 1 := by
      have ho0 := hasLLLType_occCount_le_one (expandBangTop_hasType c1 hpara_ty) 0
      rw [occCount_subst_lift 1 σ₀ _ (by omega)]
      exact ho0
    have hcomp : substTop (.lightProm none vf₁) (subst (liftSubst 1 σ₀)
        (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain)))) =
        subst (fun | 0 => .lightProm none vf₁ | i + 1 => σ₀ i)
          (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))) := by
      simp only [substTop]
      rw [subst_comp_all.1]
      refine subst_congr_all.1 _ fun x => ?_
      cases x with
      | zero => rfl
      | succ k => simp [liftSubst, subst_rename_all.1, subst_id_all.1]
    exact reduces_single (hcomp ▸ LLLStep.betaLolli (.bang FA) _ (.lightProm none vf₁) ho)
  let σ₁ : Nat → LLLTerm := fun i =>
    if i ∈ expandVars c1 then .lightProm none vf₁
    else if i < expandShift c1 then .var i else σ₀ (i - expandShift c1)
  have hb5 : ReducesTo
      (subst (fun | 0 => .lightProm none vf₁ | i + 1 => σ₀ i)
        (expandBangTop c1 (.paraProm ((vs0 ++ vs1).map LLLTerm.var) (.lam A chain))))
      (.paraProm (List.replicate c0 (.lightProm none vf₀) ++ List.replicate c1 (.lightProm none vf₁))
        (.lam A chain)) := by
    have hexp := expandBangTop_red c1 vf₁ σ₀ hcvf₁ hpara_ty
    refine reduces_trans hexp ?_
    simp only [subst, List.map_append, substList_append]
    have h0_sub : substList σ₁ (vs0.map LLLTerm.var) = List.replicate c0 (.lightProm none vf₀) := by
      rw [← hlen0]
      refine substList_map_var_const vs0 fun v hv => ?_
      dsimp only [vs0] at hv
      rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
      have hnv1 : u + expandShift c1 ∉ expandVars c1 := fun h => by
        have := expandVars_lt_shift c1 h; omega
      have hnl1 : ¬ u + expandShift c1 < expandShift c1 := by omega
      simp [σ₁, hnv1, hnl1, σ₀, hu]
    have h1_sub : substList σ₁ (vs1.map LLLTerm.var) = List.replicate c1 (.lightProm none vf₁) := by
      rw [← hlen1]
      exact substList_map_var_const vs1 fun v hv => by
        dsimp only [vs1] at hv
        simp [σ₁, hv]
    rw [h0_sub, h1_sub]
    exact reduces_refl _
  have hpeel : ReducesTo
      (.paraProm (List.replicate c0 (.lightProm none vf₀) ++ List.replicate c1 (.lightProm none vf₁))
        (.lam A chain))
      (.paraProm [] (.lam A (iterWordApp vf₀ vf₁ w (.var 0)))) := by
    have hfa : List.Forall₂
        (fun a v => (ReducesTo a (.lightProm none v) ∨ ReducesTo a (.paraProm [] v)) ∧ closedAt 0 v = true)
        (List.replicate c0 (.lightProm none vf₀) ++ List.replicate c1 (.lightProm none vf₁))
        (List.replicate c0 vf₀ ++ List.replicate c1 vf₁) := by
      let R := fun a v => (ReducesTo a (.lightProm none v) ∨ ReducesTo a (.paraProm [] v)) ∧ closedAt 0 v = true
      have aux : ∀ (m : Nat) (v : LLLTerm), closedAt 0 v = true →
          List.Forall₂ R (List.replicate m (.lightProm none v)) (List.replicate m v) := fun m v hc => by
        induction m with
        | zero => exact .nil
        | succ m' ih => exact .cons ⟨Or.inl (reduces_refl _), hc⟩ ih
      have hfa_app : ∀ {xs₁ xs₂ ys₁ ys₂ : List LLLTerm},
          List.Forall₂ R xs₁ ys₁ → List.Forall₂ R xs₂ ys₂ →
          List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := fun h1 h2 => by
        induction h1 with
        | nil => exact h2
        | cons hr _ ih => exact .cons hr ih
      exact hfa_app (aux c0 vf₀ hcvf₀) (aux c1 vf₁ hcvf₁)
    have hocc_all : ∀ y, occCount y (.lam A chain) ≤ 1 := fun y => by
      simp only [occCount]
      exact hasLLLType_occCount_le_one hch (y + 1)
    have hcl_lam : closedAt ((List.replicate c0 vf₀ ++ List.replicate c1 vf₁).length) (.lam A chain) = true := by
      simp only [List.length_append, List.length_replicate, closedAt]
      exact closedAt_buildWordChain w (List.range c0) (List.range' c0 c1) (c0 + c1)
        (fun v hv => by rw [List.mem_range] at hv; omega)
        (fun v hv => by rw [List.mem_range'] at hv; omega)
    have hp := paraProm_peel_list
      (List.replicate c0 (.lightProm none vf₀) ++ List.replicate c1 (.lightProm none vf₁))
      (List.replicate c0 vf₀ ++ List.replicate c1 vf₁) (.lam A chain) hfa hocc_all hcl_lam
    have hfold : (List.replicate c0 vf₀ ++ List.replicate c1 vf₁).foldl (fun acc v => substTop v acc) (.lam A chain) =
        .lam A (iterWordApp vf₀ vf₁ w (.var 0)) := by
      rw [List.foldl_append, foldl_substTop_replicate_lam hcvf₀ A c0 chain,
        foldl_substTop_replicate_lam hcvf₁ A c1]
      refine congrArg (LLLTerm.lam A) ?_
      rw [subst_comp_all.1]
      dsimp only [chain]
      let τ := fun x => subst
        (fun | 0 => .var 0 | i + 1 => if i < c1 then vf₁ else .var (i + 1 - c1))
        (match x with | 0 => .var 0 | i + 1 => if i < c0 then vf₀ else .var (i + 1 - c0))
      refine subst_buildWordChain (vf₀ := vf₀) (vf₁ := vf₁) (τ := τ) rfl w
        (List.range c0) (List.range' c0 c1)
        (fun v hv => by
          rw [List.mem_range] at hv
          simp [τ, hv, subst_closed0 hcvf₀])
        (fun v hv => by
          rw [List.mem_range'] at hv
          have hn : ¬ v < c0 := by omega
          have hlt : v - c0 < c1 := by omega
          dsimp only [τ]
          split
          · contradiction
          · rw [show v + 1 - c0 = (v - c0) + 1 by omega]
            simp [subst, hlt])
        List.length_range List.length_range'
    rwa [hfold] at hp
  have hred_all : ReducesTo
      (.app (.app (.tApp (encodeWordLLL w) A) (rename ρ'' f₀)) (rename ρ'' f₁))
      (.paraProm [] (.lam A (iterWordApp vf₀ vf₁ w (.var 0)))) :=
    reduces_trans (reduces_app (reduces_app hb1 hrf₀') hrf₁')
      (reduces_trans (reduces_appL hb2) (reduces_trans (reduces_appL hb3)
        (reduces_trans hb4 (reduces_trans hb5 hpeel))))
  have hclam : closedAt 0 (.lam A (iterWordApp vf₀ vf₁ w (.var 0))) = true := by
    simp only [closedAt]; exact iterWordApp_closedAt1_var0 hcvf₀ hcvf₁ w
  refine ⟨.lam A (iterWordApp vf₀ vf₁ w (.var 0)), hclam, hred_all, .base ?_⟩
  intro tg' ρ' y hρ' hy
  have hvf₀_tg : EvalBangL 0 P₀ tg' vf₀ := by
    simpa [rename_closed0 hcvf₀ _] using
      evalBangL_tagRenInv 0 hP₀ [] tg' (· + tg'.length) vf₀ (fun _ => by simp) hvf₀
  have hvf₁_tg : EvalBangL 0 P₁ tg' vf₁ := by
    simpa [rename_closed0 hcvf₁ _] using
      evalBangL_tagRenInv 0 hP₁ [] tg' (· + tg'.length) vf₁ (fun _ => by simp) hvf₁
  obtain ⟨vp₀, hrvp₀, hvp₀⟩ := tagWrap_elim hvf₀_tg
  obtain ⟨vp₁, hrvp₁, hvp₁⟩ := tagWrap_elim hvf₁_tg
  have hbeta : ReducesTo (.app (rename ρ' (.lam A (iterWordApp vf₀ vf₁ w (.var 0)))) y)
      (iterWordApp vf₀ vf₁ w y) := by
    rw [rename_closed0 hclam ρ', ← substTop_iterWordApp_var0 (y := y) hcvf₀ hcvf₁ w]
    exact reduces_single (.betaLolli A _ y (iterWordApp_occCount_var0 hcvf₀ hcvf₁ w))
  have hiter : ∀ u, TagWrap tg' y (I []) → TagWrap tg' (iterWordApp vf₀ vf₁ u y) (I u) := by
    intro u hu; induction u with
    | nil => exact hu
    | cons b u' ih =>
        cases b
        · exact .step (reduces_appL hrvp₀) (h0 u' tg' vp₀ (iterWordApp vf₀ vf₁ u' y) hvp₀ ih)
        · exact .step (reduces_appL hrvp₁) (h1 u' tg' vp₁ (iterWordApp vf₀ vf₁ u' y) hvp₁ ih)
  exact .step hbeta (hiter w hy)

/-- Coercion `coerceBangToPara A : !A ⊸ §A` turning a `!`-premise into a `§`-premise via `paraProm`. -/
def coerceBangToPara (A : LLLTy) : LLLTerm :=
  .lam (.bang A) (.paraProm [.var 0] (.var 0))

/-- `coerceBangToPara A` has closed type `!A ⊸ §A`. -/
theorem coerceBangToPara_hasType (A : LLLTy) :
    HasLLLType [] (coerceBangToPara A) (.lolli (.bang A) (.para A)) :=
  .lolliI (.paraProm (Bs := [(true, A)]) (.cons (.cons (.left (.bang A)) .nil) (.var rfl) .nil) (.var rfl))

/-- `coerceBangToPara A` preserves semantic tag predicates from `EvalBangL 1` to `EvalParaL 1`. -/
theorem coerceBangToPara_eval {A : LLLTy} {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {tags : List (Option Bool)} {x : LLLTerm}
    (hx : EvalBangL 1 P tags x) :
    EvalParaL 1 P tags (.app (coerceBangToPara A) x) := by
  intro tags' ρ' hρ'
  have hx' := evalBangL_tagRenInv 1 hP tags tags' ρ' x hρ' hx
  obtain ⟨vx, hcvx, hrx, hvx⟩ := hx' tags' (fun i => i) (fun _ => rfl)
  have hrx' : ReducesTo (rename ρ' x) (.lightProm none vx) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrx
  have hcl : closedAt 0 (coerceBangToPara A) = true := hasLLLType_closed_zero (coerceBangToPara_hasType A)
  have hren : rename ρ' (.app (coerceBangToPara A) x) = .app (coerceBangToPara A) (rename ρ' x) := by
    simp only [rename, rename_closed0 hcl ρ']
  have hb : ReducesTo (.app (coerceBangToPara A) (.lightProm none vx))
      (.paraProm [.lightProm none vx] (.var 0)) :=
    reduces_single (.betaLolli (.bang A) _ _ (by simp [occCount, occCountList]))
  have hp : ReducesTo (.paraProm [.lightProm none vx] (.var 0)) (.paraProm [] vx) := by
    have h1 := reduces_paraProm_peel_bang0 (b := .var 0) (vs := []) hcvx (by simp [occCount])
    simpa [substTop, substSplice, subst] using h1
  refine ⟨vx, hcvx, ?_, hvx⟩
  rw [hren]
  exact reduces_trans (reduces_appR hrx') (reduces_trans hb hp)

/-- Single-`!` functorial lift `mapBang1 A B f : !A ⊸ !B` for a closed linear map `f : A ⊸ B`. -/
def mapBang1 (A _B : LLLTy) (f : LLLTerm) : LLLTerm :=
  .lam (.bang A) (.lightProm (some (.var 0)) (.app f (.var 0)))

/-- `mapBang1 A B f` has closed type `!A ⊸ !B` whenever `f` has closed type `A ⊸ B`. -/
theorem mapBang1_hasType {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B)) :
    HasLLLType [] (mapBang1 A B f) (.lolli (.bang A) (.bang B)) :=
  .lolliI (.lightProm1 (.var rfl) (hasLLLType_closed_app hf (.var rfl)))

/-- Semantic preservation of `mapBang1 A B f` from `EvalBangL (k + 1)` to `EvalBangL (k + 1)`. -/
theorem mapBang1_eval {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B))
    {k : Nat} {P Q : List (Option Bool) → LLLTerm → Prop} (hP : TagRenInv P)
    (hf_spec : ∀ tg t, closedAt 0 t = true → EvalBangL k P tg t → EvalBangL k Q tg (.app f t)) :
    ∀ tg s, EvalBangL (k + 1) P tg s → EvalBangL (k + 1) Q tg (.app (mapBang1 A B f) s) := by
  intro tg s hs tg' ρ' hρ'
  have hs' := evalBangL_tagRenInv (k + 1) hP tg tg' ρ' s hρ' hs
  obtain ⟨vs, hcvs, hrs, hvs⟩ := hs' tg' (fun i => i) (fun _ => rfl)
  have hrs' : ReducesTo (rename ρ' s) (.lightProm none vs) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrs
  have hcf : closedAt 0 f = true := hasLLLType_closed_zero hf
  have hcm : closedAt 0 (mapBang1 A B f) = true := hasLLLType_closed_zero (mapBang1_hasType hf)
  have hren : rename ρ' (.app (mapBang1 A B f) s) = .app (mapBang1 A B f) (rename ρ' s) := by
    simp only [rename, rename_closed0 hcm ρ']
  have hb1 : ReducesTo (.app (mapBang1 A B f) (.lightProm none vs))
      (.lightProm (some (.lightProm none vs)) (.app f (.var 0))) := by
    have hs1 : substTop (.lightProm none vs) (.lightProm (some (.var 0)) (.app f (.var 0))) =
        .lightProm (some (.lightProm none vs)) (.app f (.var 0)) := rfl
    rw [← hs1]
    exact reduces_single (.betaLolli (.bang A) (.lightProm (some (.var 0)) (.app f (.var 0)))
      (.lightProm none vs) (by simp [occCount, occCountOpt]))
  have hb2 : ReducesTo (.lightProm (some (.lightProm none vs)) (.app f (.var 0)))
      (.lightProm none (.app f vs)) := by
    have hocc_f : occCount 0 f = 0 := occCount_eq_zero_closed_local.1 f hcf (Nat.zero_le 0)
    have hcl1_f : closedAt 1 f = true := closedAt_mono_local.1 f (Nat.zero_le 1) hcf
    have hs2 : substTop vs (.app f (.var 0)) = .app f vs := by
      simp [substTop, subst, subst_closed0 hcf]
    rw [← hs2]
    exact reduces_single (.betaLightLight0 vs (.app f (.var 0))
      (by simp [occCount, hocc_f]) (by simp [closedAt, hcl1_f]) hcvs)
  have hca : closedAt 0 (.app f vs) = true := by simp [closedAt, hcf, hcvs]
  refine ⟨.app f vs, hca, ?_, hf_spec [] vs hcvs hvs⟩
  rw [hren]
  exact reduces_trans (reduces_appR hrs') (reduces_trans hb1 hb2)

/-- Iterated `!^k`-functorial lift `mapBangLLL A B f k : !^k A ⊸ !^k B`. -/
def mapBangLLL (A B : LLLTy) (f : LLLTerm) : Nat → LLLTerm
  | 0 => f
  | k + 1 => mapBang1 (bangIter k A) (bangIter k B) (mapBangLLL A B f k)

/-- `mapBangLLL A B f k` has closed type `!^k A ⊸ !^k B`. -/
theorem mapBangLLL_hasType {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B)) :
    ∀ k : Nat, HasLLLType [] (mapBangLLL A B f k) (.lolli (bangIter k A) (bangIter k B))
  | 0 => hf
  | k + 1 => mapBang1_hasType (mapBangLLL_hasType hf k)

/-- Semantic preservation of `mapBangLLL A B f k` from `EvalBangL k P` to `EvalBangL k Q`. -/
theorem mapBangLLL_eval {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B))
    {P Q : List (Option Bool) → LLLTerm → Prop} (hP : TagRenInv P)
    (hf_spec : ∀ tg t, closedAt 0 t = true → TagWrap tg t P → TagWrap tg (.app f t) Q) :
    ∀ (k : Nat) (tg : List (Option Bool)) (t : LLLTerm),
      closedAt 0 t = true → EvalBangL k P tg t → EvalBangL k Q tg (.app (mapBangLLL A B f k) t)
  | 0, tg, t, hct, ht => hf_spec tg t hct ht
  | k + 1, tg, t, _, ht =>
      mapBang1_eval (mapBangLLL_hasType hf k) hP
        (fun tg' u hcu hu => mapBangLLL_eval hf hP hf_spec k tg' u hcu hu) tg t ht
