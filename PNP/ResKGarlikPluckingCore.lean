/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RRefReflectionCore
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingCore
import PNP.ResKGarlikFormulaAndUB

/-!
# Garlík Pair-Sunflower Plucking Engine & Active-Copy Selection (`ResKGarlikPluckingCore`)

Formalizes the combinatorial pair-sunflower plucking engine (`pluckDNF`) and active-copy
selection (`exists_good_active_copies`) for Michal Garlík's (*CCC 2024* / `arXiv:2003.10230`)
multi-copy `(k + 1)`-XOR relativized reflection formula `garlikRRefKCNF F w k`:

- **Section 1 (Canonical `k`-DNFs, Erdős–Rado Sunflower Lemma, & Pair-Sunflower Plucking):**
  Enumerates all variables owned by a `(u, c) : Fin r × Fin B` copy pair (`pairVarsList` of exact
  length `garlikPairVars n m r k`), bounds canonical core sub-terms by `garlikCorePatterns`,
  proves the computable Erdős–Rado sunflower lemma (`erdos_rado_sunflower`), and iteratively
  plucks `(r + p₀)`-petal pair-sunflowers (`pluckDNF`) until the surviving `k`-DNF kernel touches
  at most `garlikKernelPairs n m w k` owner pairs.
- **Section 2 (Active-Copy Selection `c* : Fin r → Fin B`):**
  Proves `exists_good_active_copies`: for any family of at most `2 ^ w` kernel pair-sets of size
  at most `garlikKernelPairs n m w k`, some active-copy choice `c* : Fin r → Fin B` hits at most
  `w` active line indices `u : Fin r` in every kernel simultaneously.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ResKGarlikPluckingCore

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
open PNP.RRefReflectionCore
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations (xorBlockClauses xorBlockClauses_spec)
open PNP.ResKGarlikFormulaAndUB

private theorem ite_pos_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => absurd hp h

/-! ## Section 1: Canonical `k`-DNFs, Erdős–Rado Sunflower Lemma, & Pair-Sunflower Plucking -/

private theorem nodup_sublist_len_le {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
      obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd
      have hx_ys : x ∈ ys := hsub x List.mem_cons_self
      have hsub' : ∀ y ∈ xs, y ∈ ys.erase x := by
        intro y hy
        have hy_ys : y ∈ ys := hsub y (List.mem_cons_of_mem x hy)
        have hne : y ≠ x := fun heq => hx_nin (heq ▸ hy)
        exact (List.mem_erase_of_ne hne).mpr hy_ys
      have ih := nodup_sublist_len_le hnd_xs hsub'
      have herase : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx_ys
      have hpos : 1 ≤ ys.length := List.length_pos_of_mem hx_ys
      rw [List.length_cons]
      omega

private theorem sum_map_le_mul {α : Type} (M : Nat) :
    ∀ {xs : List α} {f : α → Nat}, (∀ x ∈ xs, f x ≤ M) → (xs.map f).sum ≤ xs.length * M
  | [], _, _ => by simp
  | x :: xs, f, hf => by
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := hf x List.mem_cons_self
      have hxs := sum_map_le_mul M (fun y hy => hf y (List.mem_cons_of_mem x hy))
      omega

private theorem flatMap_length_le_mul {α β : Type} (M : Nat) :
    ∀ {xs : List α} {f : α → List β},
      (∀ x ∈ xs, (f x).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M
  | [], _, _ => by simp
  | x :: xs, f, hf => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := hf x List.mem_cons_self
      have hxs := flatMap_length_le_mul M (fun y hy => hf y (List.mem_cons_of_mem x hy))
      omega

private theorem count_mem_sum_eq {α β : Type} [DecidableEq β] (U : List β) :
    ∀ (xs : List α) (rel : α → β → Bool),
      (∀ x ∈ xs, ∃ u ∈ U, rel x u = true) →
      xs.length ≤ (U.map (fun u => (xs.filter (fun x => rel x u)).length)).sum := by
  intro xs rel hex
  induction xs with
  | nil => simp
  | cons x xs' ih =>
      obtain ⟨u₀, hu₀_mem, hrel₀⟩ := hex x List.mem_cons_self
      have ih' := ih (fun y hy => hex y (List.mem_cons_of_mem x hy))
      have hinc : ∀ V : List β, u₀ ∈ V →
          (V.map (fun u => (xs'.filter (fun y => rel y u)).length)).sum + 1 ≤
          (V.map (fun u => ((x :: xs').filter (fun y => rel y u)).length)).sum := by
        intro V hV
        induction V with
        | nil => cases hV
        | cons v vs ihV =>
            rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hV with rfl | htl
            · rw [List.filter_cons, ite_pos_eq hrel₀, List.length_cons]
              have hmono : (vs.map (fun u => (xs'.filter (fun y => rel y u)).length)).sum ≤
                  (vs.map (fun u => ((x :: xs').filter (fun y => rel y u)).length)).sum := by
                clear ihV hV hu₀_mem hrel₀ ih'
                induction vs with
                | nil => simp
                | cons w ws ihw =>
                    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons]
                    cases rel x w <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
              omega
            · have hv_le : (xs'.filter (fun y => rel y v)).length ≤
                  ((x :: xs').filter (fun y => rel y v)).length := by
                rw [List.filter_cons]
                cases rel x v <;> simp
              have hvs := ihV htl
              omega
      rw [List.length_cons]
      exact Nat.le_trans (Nat.add_le_add_right ih' 1) (hinc U hu₀_mem)

/-- Canonical ordered duplicate-free representation of a subset of `Fin r × Fin B`. -/
def canonPairs {r B : Nat} (ps : List (Fin r × Fin B)) : List (Fin r × Fin B) :=
  ((mkPairs r B).dedup).filter (fun p => decide (p ∈ ps))

/-- Predicate asserting that `A` is in canonical `canonPairs` normal form. -/
def IsCanonPairs {r B : Nat} (A : List (Fin r × Fin B)) : Prop :=
  canonPairs A = A

private theorem mem_canonPairs {r B : Nat} {ps : List (Fin r × Fin B)} {p : Fin r × Fin B} :
    p ∈ canonPairs ps ↔ p ∈ ps := by
  dsimp only [canonPairs]
  rw [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨mem_mkPairs p, h⟩⟩

private theorem canonPairs_nodup {r B : Nat} (ps : List (Fin r × Fin B)) :
    (canonPairs ps).Nodup :=
  (List.nodup_dedup _).filter _

private theorem canonPairs_isCanon {r B : Nat} (ps : List (Fin r × Fin B)) :
    IsCanonPairs (canonPairs ps) := by
  dsimp only [IsCanonPairs, canonPairs]
  congr 1
  funext p
  simp only [List.mem_filter, List.mem_dedup, mem_mkPairs, true_and, decide_eq_true_eq]

private theorem canonPairs_length_le {r B : Nat} (ps : List (Fin r × Fin B)) :
    (canonPairs ps).length ≤ ps.length :=
  nodup_sublist_len_le (canonPairs_nodup ps) (fun _ h => mem_canonPairs.mp h)

private theorem canonPairs_eq_of_mem_iff {r B : Nat} {A B' : List (Fin r × Fin B)}
    (hA : IsCanonPairs A) (hB : IsCanonPairs B')
    (hiff : ∀ p : Fin r × Fin B, p ∈ A ↔ p ∈ B') : A = B' := by
  rw [← hA, ← hB]
  dsimp only [canonPairs]
  congr 1
  funext p
  exact decide_eq_decide.mpr (hiff p)

/-- Surjectivity of `encodeRRefSym` onto `Fin (rrefVarCount n m s)`. -/
private theorem encodeRRefSym_decodeRRefSym {n m s : Nat} (x : Fin (rrefVarCount n m s)) :
    encodeRRefSym (decodeRRefSym x) = x := by
  dsimp only [decodeRRefSym]
  split_ifs with h0 h1 h2 h3 h4 h5
  · dsimp only [encodeRRefSym, rrefVarD, liftRefVar, refVarD]
    apply Fin.ext; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at h0
      · exact hp
    have hdm := Nat.div_add_mod x.val n
    rw [Nat.mul_comm] at hdm; exact hdm
  · dsimp only [encodeRRefSym, rrefVarD, liftRefVar, refVarD]
    apply Fin.ext; simp only [↓reduceIte]
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp at h1
      · exact hp
    have hge : s * n ≤ x.val := Nat.le_of_not_lt h0
    have hdm := Nat.div_add_mod (x.val - s * n) n
    rw [Nat.mul_comm] at hdm; omega
  · dsimp only [encodeRRefSym, rrefVarV, liftRefVar, refVarV]
    apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod (x.val - 2 * (s * n)) (n + 1)
    rw [Nat.mul_comm] at hdm; omega
  · dsimp only [encodeRRefSym, rrefVarI, liftRefVar, refVarI]
    apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod (x.val - (2 * (s * n) + s * (n + 1))) (m + 1)
    rw [Nat.mul_comm] at hdm; omega
  · dsimp only [encodeRRefSym, rrefVarL, liftRefVar, refVarL]
    apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod (x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1))) (s + 1)
    rw [Nat.mul_comm] at hdm; omega
  · dsimp only [encodeRRefSym, rrefVarR, liftRefVar, refVarR]
    apply Fin.ext; dsimp only
    have hdm := Nat.div_add_mod
      (x.val - (2 * (s * n) + s * (n + 1) + s * (m + 1) + s * (s + 1))) (s + 1)
    rw [Nat.mul_comm] at hdm; omega
  · dsimp only [encodeRRefSym, rrefVarP]
    apply Fin.ext; dsimp only; omega

/-- Complete enumeration of all `garlikPairVars n m r k` variables owned by `(u, c)`. -/
def pairVarsList (n m r B k : Nat) (p : Fin r × Fin B) :
    List (Fin (multiCopyVarCount n m r B k)) :=
  ((List.finRange n).map (fun i => mcPayloadVar p.2 (refVarD p.1 i false))) ++
  ((List.finRange n).map (fun i => mcPayloadVar p.2 (refVarD p.1 i true))) ++
  ((List.finRange (n + 1)).map (fun i => mcPayloadVar p.2 (refVarV p.1 i))) ++
  ((List.finRange (m + 1)).map (fun j => mcPayloadVar p.2 (refVarI p.1 j))) ++
  ((List.finRange (r + 1)).map (fun v => mcPayloadVar p.2 (refVarL p.1 v))) ++
  ((List.finRange (r + 1)).map (fun v => mcPayloadVar p.2 (refVarR p.1 v))) ++
  mcPList n m r B k p.1 p.2 ++
  mcCPList n m r B k p.1 p.2

/-- `pairVarsList` has exact length `garlikPairVars n m r k`. -/
theorem pairVarsList_length (n m r B k : Nat) (p : Fin r × Fin B) :
    (pairVarsList n m r B k p).length = garlikPairVars n m r k := by
  simp only [pairVarsList, mcPList, mcCPList, garlikPairVars, garlikSlotVars,
    List.length_append, List.length_map, List.length_finRange]
  ring

/-- Every variable `v` with `mcVarOwner v = p` appears in `pairVarsList n m r B k p`. -/
theorem mem_pairVarsList_of_owner {n m r B k : Nat} {v : Fin (multiCopyVarCount n m r B k)}
    {p : Fin r × Fin B} (ho : mcVarOwner v = p) :
    v ∈ pairVarsList n m r B k p := by
  have hv_enc := encodeMCSym_decodeMCSym v
  dsimp only [mcVarOwner] at ho
  cases hsym : decodeMCSym v with
  | pShare u c q =>
      rw [hsym] at ho hv_enc
      subst ho
      dsimp only [encodeMCSym] at hv_enc
      rw [← hv_enc]
      dsimp only [pairVarsList, mcPList]
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩))
  | cpShare u c q =>
      rw [hsym] at ho hv_enc
      subst ho
      dsimp only [encodeMCSym] at hv_enc
      rw [← hv_enc]
      dsimp only [pairVarsList, mcCPList]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)
  | payload c x =>
      rw [hsym] at ho hv_enc
      subst ho
      dsimp only [encodeMCSym] at hv_enc
      rw [← hv_enc]
      have hrr := encodeRRefSym_decodeRRefSym (liftRefVar x)
      dsimp only [refMentionIndex, rrefMentionIndex]
      cases hrs : decodeRRefSym (liftRefVar x) with
      | d u i b =>
          rw [hrs] at hrr
          have hx_eq : x = refVarD u i b := Fin.ext (congrArg Fin.val hrr).symm
          subst hx_eq
          dsimp only [RRefSym.idx, pairVarsList]
          cases b
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))))))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
                (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))))))
      | v u i =>
          rw [hrs] at hrr
          have hx_eq : x = refVarV u i := Fin.ext (congrArg Fin.val hrr).symm
          subst hx_eq
          dsimp only [RRefSym.idx, pairVarsList]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))))))
      | ax u j =>
          rw [hrs] at hrr
          have hx_eq : x = refVarI u j := Fin.ext (congrArg Fin.val hrr).symm
          subst hx_eq
          dsimp only [RRefSym.idx, pairVarsList]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _
              (List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)))))
      | l u v' =>
          rw [hrs] at hrr
          have hx_eq : x = refVarL u v' := Fin.ext (congrArg Fin.val hrr).symm
          subst hx_eq
          dsimp only [RRefSym.idx, pairVarsList]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨v', List.mem_finRange v', rfl⟩))))
      | r u v' =>
          rw [hrs] at hrr
          have hx_eq : x = refVarR u v' := Fin.ext (congrArg Fin.val hrr).symm
          subst hx_eq
          dsimp only [RRefSym.idx, pairVarsList]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_right _ (List.mem_map.mpr ⟨v', List.mem_finRange v', rfl⟩)))
      | p u =>
          exfalso
          rw [hrs] at hrr
          have hval : refVarCount n m r + u.val = x.val := congrArg Fin.val hrr
          have hx_lt := x.isLt
          omega

/-- Decidable check that conjunctive term `t` contains no complementary literal pair. -/
def isNonContraTerm {N : Nat} (t : ResKTerm N) : Bool :=
  t.all (fun l => !(memBool (negLit l) t))

private theorem memBool_iff_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, heq⟩ => (of_decide_eq_true heq) ▸ hy, fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

private theorem isNonContraTerm_iff {N : Nat} (t : ResKTerm N) :
    isNonContraTerm t = true ↔ ∀ l ∈ t, negLit l ∉ t := by
  dsimp only [isNonContraTerm]
  rw [List.all_eq_true]
  constructor
  · intro h l hl hneg
    have h1 := h l hl
    rw [memBool_iff_local.mpr hneg] at h1; cases h1
  · intro h l hl
    cases hm : memBool (negLit l) t with
    | false => rfl
    | true => exact False.elim (h l hl (memBool_iff_local.mp hm))

private theorem contraTerm_eval_false {N : Nat} {t : ResKTerm N}
    (hc : isNonContraTerm t = false) (a : Assignment N) : t.eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  have hn : ¬ (∀ l ∈ t, negLit l ∉ t) := fun hall => by
    rw [(isNonContraTerm_iff t).mpr hall] at hc; cases hc
  obtain ⟨l, hl_in, hm_f⟩ := List.all_eq_false.mp hc
  have hm_t : memBool (negLit l) t = true := by
    cases h : memBool (negLit l) t with
    | true => rfl
    | false => rw [h] at hm_f; simp at hm_f
  have hneg_in : negLit l ∈ t := memBool_iff_local.mp hm_t
  have h1 := (ResKTerm.eval_eq_true_iff t a).mp ht l hl_in
  have h2 := (ResKTerm.eval_eq_true_iff t a).mp ht (negLit l) hneg_in
  rw [Lit.eval_negLit, h1] at h2; cases h2

/-- Unique polarity of variable `v` in a term `t` (preferring `true` if present, else `false`). -/
def termLitAt {N : Nat} (t : ResKTerm N) (v : Fin N) : Option Bool :=
  if memBool ⟨v, true⟩ t then some true
  else if memBool ⟨v, false⟩ t then some false
  else none

/-- Canonical variable-sorted duplicate-free normalization of a conjunctive term `t`. -/
def canonTerm {N : Nat} (t : ResKTerm N) : ResKTerm N :=
  (List.finRange N).filterMap (fun v => (termLitAt t v).map (fun s => ⟨v, s⟩))

private theorem mem_canonTerm_iff {N : Nat} {t : ResKTerm N} (hnc : isNonContraTerm t = true)
    (l : Lit N) : l ∈ canonTerm t ↔ l ∈ t := by
  dsimp only [canonTerm, termLitAt]
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨v, _, hv⟩
    rcases hp : memBool ⟨v, true⟩ t with _ | _
    · rw [hp] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
      rcases hn : memBool ⟨v, false⟩ t with _ | _
      · rw [hn] at hv; cases hv
      · rw [hn] at hv; simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hv
        subst hv; exact memBool_iff_local.mp hn
    · rw [hp] at hv; simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hv
      subst hv; exact memBool_iff_local.mp hp
  · intro hl
    refine ⟨l.var, List.mem_finRange l.var, ?_⟩
    rcases l with ⟨v, (_ | _)⟩
    · have hfn : memBool ⟨v, false⟩ t = true := memBool_iff_local.mpr hl
      have hfp : memBool ⟨v, true⟩ t = false := Bool.eq_false_iff.mpr fun ht =>
        (isNonContraTerm_iff t).mp hnc ⟨v, false⟩ hl (memBool_iff_local.mp ht)
      rw [hfp, hfn]; rfl
    · have htp : memBool ⟨v, true⟩ t = true := memBool_iff_local.mpr hl
      rw [htp]; rfl

private theorem canonTerm_nodup_vars {N : Nat} (t : ResKTerm N) :
    ((canonTerm t).map Lit.var).Nodup := by
  dsimp only [canonTerm]
  have hsub : ∀ xs : List (Fin N), xs.Nodup →
      ((xs.filterMap (fun v => (termLitAt t v).map (fun s => (⟨v, s⟩ : Lit N)))).map
        Lit.var).Nodup := by
    intro xs hnd
    induction xs with
    | nil => simp
    | cons v vs ih =>
        obtain ⟨hvnin, hnd_vs⟩ := List.nodup_cons.mp hnd
        rw [List.filterMap_cons]
        cases htl : termLitAt t v with
        | none => exact ih hnd_vs
        | some s =>
            dsimp only [Option.map_some, List.map_cons]
            refine List.nodup_cons.mpr ⟨?_, ih hnd_vs⟩
            intro hmem
            obtain ⟨l', hl', hvar⟩ := List.mem_map.mp hmem
            obtain ⟨v', hv', hmap⟩ := List.mem_filterMap.mp hl'
            cases htl' : termLitAt t v' with
            | none => rw [htl'] at hmap; cases hmap
            | some s' =>
                rw [htl'] at hmap
                simp only [Option.map_some, Option.some.injEq] at hmap
                subst hmap
                dsimp only at hvar
                subst hvar
                exact hvnin hv'
  exact hsub (List.finRange N) (List.nodup_finRange N)

private theorem canonTerm_nodup {N : Nat} (t : ResKTerm N) : (canonTerm t).Nodup :=
  List.Nodup.of_map Lit.var (canonTerm_nodup_vars t)

private theorem canonTerm_length_le {N : Nat} {t : ResKTerm N} (hnc : isNonContraTerm t = true) :
    (canonTerm t).length ≤ t.length :=
  nodup_sublist_len_le (canonTerm_nodup t) (fun l hl => (mem_canonTerm_iff hnc l).mp hl)

private theorem canonTerm_eval {N : Nat} {t : ResKTerm N} (hnc : isNonContraTerm t = true)
    (a : Assignment N) : (canonTerm t).eval a = t.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [ResKTerm.eval_eq_true_iff, ResKTerm.eval_eq_true_iff]
  exact ⟨fun h l hl => h l ((mem_canonTerm_iff hnc l).mpr hl),
    fun h l hl => h l ((mem_canonTerm_iff hnc l).mp hl)⟩

private theorem canonTerm_isNonContra {N : Nat} (t : ResKTerm N) :
    isNonContraTerm (canonTerm t) = true := by
  refine (isNonContraTerm_iff _).mpr fun l hl hneg => ?_
  have hnd := canonTerm_nodup_vars t
  have hvar : (negLit l).var = l.var := by rcases l with ⟨_, (_ | _)⟩ <;> rfl
  have hne_lit : negLit l ≠ l := by rcases l with ⟨_, (_ | _)⟩ <;> simp [negLit]
  clear hnd
  have hinj : ∀ a ∈ canonTerm t, ∀ b ∈ canonTerm t, a.var = b.var → a = b := by
    have hnd_v := canonTerm_nodup_vars t
    generalize canonTerm t = xs at hnd_v
    induction xs with
    | nil => intro a ha; cases ha
    | cons x xs' ih =>
        obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd_v
        intro a ha b hb heq
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact False.elim (hx_nin (heq ▸ List.mem_map_of_mem hb'))
        · exact False.elim (hx_nin (heq.symm ▸ List.mem_map_of_mem ha'))
        · exact ih hnd_xs a ha' b hb' heq
  exact hne_lit (hinj (negLit l) hneg l hl hvar)

private theorem canonTerm_idem {N : Nat} (t : ResKTerm N) :
    canonTerm (canonTerm t) = canonTerm t := by
  have htl_same : ∀ v : Fin N, termLitAt (canonTerm t) v = termLitAt t v := by
    intro v
    have hmem : ∀ s : Bool,
        memBool (⟨v, s⟩ : Lit N) (canonTerm t) = (termLitAt t v == some s) := by
      intro s
      dsimp only [canonTerm]
      cases htl : termLitAt t v with
      | none =>
          simp only [Option.none_beq_some]
          apply Bool.eq_false_iff.mpr
          intro hm
          obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp (memBool_iff_local.mp hm)
          cases htu : termLitAt t u with
          | none => rw [htu] at hu; cases hu
          | some b =>
              rw [htu] at hu; simp only [Option.map_some, Lit.mk.injEq] at hu
              rcases hu with ⟨rfl, rfl⟩
              rw [htl] at htu; cases htu
      | some b =>
          cases hs : (b == s) with
          | true =>
              have hbs : b = s := beq_iff_eq.mp hs
              subst hbs
              simp only [beq_self_eq_true]
              exact memBool_iff_local.mpr (List.mem_filterMap.mpr
                ⟨v, List.mem_finRange v, by rw [htl]; rfl⟩)
          | false =>
              have hbeq_f : (some b == some s) = false := by
                cases b <;> cases s <;> simp_all
              rw [hbeq_f]
              apply Bool.eq_false_iff.mpr
              intro hm
              obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp (memBool_iff_local.mp hm)
              cases htu : termLitAt t u with
              | none => rw [htu] at hu; cases hu
              | some b' =>
                  rw [htu] at hu; simp only [Option.map_some, Lit.mk.injEq] at hu
                  rcases hu with ⟨rfl, rfl⟩
                  rw [htl] at htu; injection htu with hbb; subst hbb; simp at hs
    conv_lhs => dsimp only [termLitAt]
    rw [hmem true, hmem false]
    cases termLitAt t v with
    | none => rfl
    | some b => cases b <;> rfl
  change (List.finRange N).filterMap
      (fun v => (termLitAt (canonTerm t) v).map (fun s => (⟨v, s⟩ : Lit N))) =
    (List.finRange N).filterMap
      (fun v => (termLitAt t v).map (fun s => (⟨v, s⟩ : Lit N)))
  congr 1
  funext v
  rw [htl_same v]

private theorem filter_canonTerm_eq_canonTerm {N : Nat} (t : ResKTerm N) (p : Lit N → Bool)
    (hp_var : ∀ l₁ l₂ : Lit N, l₁.var = l₂.var → p l₁ = p l₂) :
    canonTerm ((canonTerm t).filter p) = (canonTerm t).filter p := by
  have htl_eq : ∀ v : Fin N,
      termLitAt ((canonTerm t).filter p) v =
        match termLitAt t v with
        | none => none
        | some s => if p ⟨v, s⟩ then some s else none := by
    intro v
    cases htv : termLitAt t v with
    | none =>
        have hnin : ∀ s : Bool, (⟨v, s⟩ : Lit N) ∉ (canonTerm t).filter p := by
          intro s hm
          obtain ⟨u, _, hu⟩ := List.mem_filterMap.mp (List.mem_filter.mp hm).1
          cases htu : termLitAt t u with
          | none => rw [htu] at hu; cases hu
          | some b =>
              rw [htu] at hu; simp only [Option.map_some, Lit.mk.injEq] at hu
              rcases hu with ⟨rfl, rfl⟩; rw [htv] at htu; cases htu
        have hf1 : memBool ⟨v, true⟩ ((canonTerm t).filter p) = false :=
          Bool.eq_false_iff.mpr (hnin true ∘ memBool_iff_local.mp)
        have hf2 : memBool ⟨v, false⟩ ((canonTerm t).filter p) = false :=
          Bool.eq_false_iff.mpr (hnin false ∘ memBool_iff_local.mp)
        conv_lhs => dsimp only [termLitAt]
        rw [hf1, hf2]; rfl
    | some s =>
        have hin_ct : (⟨v, s⟩ : Lit N) ∈ canonTerm t :=
          List.mem_filterMap.mpr ⟨v, List.mem_finRange v, by rw [htv]; rfl⟩
        have hnin_neg : (⟨v, !s⟩ : Lit N) ∉ canonTerm t := by
          have hneg_eq : negLit ⟨v, s⟩ = ⟨v, !s⟩ := by cases s <;> rfl
          rw [← hneg_eq]
          exact (isNonContraTerm_iff _).mp (canonTerm_isNonContra t) ⟨v, s⟩ hin_ct
        cases hps : p ⟨v, s⟩ with
        | false =>
            have hnin_b : ∀ b : Bool, (⟨v, b⟩ : Lit N) ∉ (canonTerm t).filter p := by
              intro b hm
              have hp_eq := hp_var ⟨v, b⟩ ⟨v, s⟩ rfl
              rw [hps] at hp_eq
              rw [(List.mem_filter.mp hm).2] at hp_eq; cases hp_eq
            have hf1 : memBool ⟨v, true⟩ ((canonTerm t).filter p) = false :=
              Bool.eq_false_iff.mpr (hnin_b true ∘ memBool_iff_local.mp)
            have hf2 : memBool ⟨v, false⟩ ((canonTerm t).filter p) = false :=
              Bool.eq_false_iff.mpr (hnin_b false ∘ memBool_iff_local.mp)
            conv_lhs => dsimp only [termLitAt]
            dsimp only
            rw [hf1, hf2, hps]; simp
        | true =>
            have hin_f : (⟨v, s⟩ : Lit N) ∈ (canonTerm t).filter p :=
              List.mem_filter.mpr ⟨hin_ct, hps⟩
            have hnin_f : (⟨v, !s⟩ : Lit N) ∉ (canonTerm t).filter p :=
              fun hm => hnin_neg (List.mem_filter.mp hm).1
            cases s
            · have ht1 : memBool ⟨v, true⟩ ((canonTerm t).filter p) = false :=
                Bool.eq_false_iff.mpr (hnin_f ∘ memBool_iff_local.mp)
              have ht2 : memBool ⟨v, false⟩ ((canonTerm t).filter p) = true :=
                memBool_iff_local.mpr hin_f
              conv_lhs => dsimp only [termLitAt]
              dsimp only
              rw [ht1, ht2, hps]; simp
            · have ht1 : memBool ⟨v, true⟩ ((canonTerm t).filter p) = true :=
                memBool_iff_local.mpr hin_f
              conv_lhs => dsimp only [termLitAt]
              dsimp only
              rw [ht1, hps]; simp
  conv_lhs => unfold canonTerm
  conv_rhs => unfold canonTerm
  have haux : ∀ xs : List (Fin N),
      xs.filterMap (fun v => (termLitAt ((canonTerm t).filter p) v).map (fun s => ⟨v, s⟩)) =
      (xs.filterMap (fun v => (termLitAt t v).map (fun s => ⟨v, s⟩))).filter p := by
    intro xs
    induction xs with
    | nil => rfl
    | cons v vs ih =>
        rw [List.filterMap_cons, List.filterMap_cons, htl_eq v]
        cases htv : termLitAt t v with
        | none => exact ih
        | some s =>
            cases hps : p ⟨v, s⟩ with
            | false => simp [hps, ih]
            | true => simp [hps, ih]
  exact haux (List.finRange N)

/-- Canonical `k`-DNF normalization: filter out contradictory terms, canonicalize each term,
and deduplicate the resulting term list. -/
def canonDNF {N : Nat} (G : ResKDNF N) : ResKDNF N :=
  ((G.filter isNonContraTerm).map canonTerm).dedup

/-- Predicate asserting that every term of `G` is in `canonTerm` normal form, width `≤ k`,
and `G` itself is duplicate-free. -/
def IsCanonKDNF {N : Nat} (k : Nat) (G : ResKDNF N) : Prop :=
  G.Nodup ∧ ∀ t ∈ G, canonTerm t = t ∧ t.length ≤ k

private theorem canonDNF_eval {N : Nat} (G : ResKDNF N) (a : Assignment N) :
    (canonDNF G).eval a = G.eval a := by
  dsimp only [canonDNF, ResKDNF.eval]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨t', ht', hev⟩
    obtain ⟨t, htf, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ht')
    obtain ⟨htG, hnc⟩ := List.mem_filter.mp htf
    exact ⟨t, htG, (canonTerm_eval hnc a).symm.trans hev⟩
  · rintro ⟨t, htG, hev⟩
    cases hnc : isNonContraTerm t with
    | false => rw [contraTerm_eval_false hnc a] at hev; cases hev
    | true =>
        refine ⟨canonTerm t, List.mem_dedup.mpr (List.mem_map.mpr
          ⟨t, List.mem_filter.mpr ⟨htG, hnc⟩, rfl⟩), ?_⟩
        rwa [canonTerm_eval hnc a]

private theorem canonDNF_isCanon {N k : Nat} {G : ResKDNF N} (hk : isKDNF k G = true) :
    IsCanonKDNF k (canonDNF G) := by
  refine ⟨List.nodup_dedup _, fun t' ht' => ?_⟩
  obtain ⟨t, htf, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp ht')
  obtain ⟨htG, hnc⟩ := List.mem_filter.mp htf
  exact ⟨canonTerm_idem t,
    Nat.le_trans (canonTerm_length_le hnc) (isKDNF_eq_true_iff.mp hk t htG)⟩

private theorem canonDNF_length_le {N : Nat} (G : ResKDNF N) :
    (canonDNF G).length ≤ G.length :=
  Nat.le_trans (List.Sublist.length_le (List.dedup_sublist _))
    (by rw [List.length_map]; exact List.length_filter_le _ _)

/-- Canonical owner-pair list of a conjunctive term `t`. -/
def termPairList {n m r B k : Nat} (t : ResKTerm (multiCopyVarCount n m r B k)) :
    List (Fin r × Fin B) :=
  canonPairs (t.map (fun l => mcVarOwner l.var))

/-- Canonicality, duplicate-freeness, length bound, and membership for `termPairList`. -/
theorem termPairList_spec {n m r B k : Nat}
    (t : ResKTerm (multiCopyVarCount n m r B k)) :
    IsCanonPairs (termPairList t) ∧
    (termPairList t).Nodup ∧
    (termPairList t).length ≤ t.length ∧
    ∀ p, p ∈ termPairList t ↔ ∃ l ∈ t, mcVarOwner l.var = p := by
  refine ⟨canonPairs_isCanon _, canonPairs_nodup _,
    Nat.le_trans (canonPairs_length_le _) (by rw [List.length_map]),
    fun p => ?_⟩
  rw [termPairList, mem_canonPairs, List.mem_map]

/-- Restrict a term `t` to literals whose variable owners lie in `K`. -/
def restrictTermPairs {n m r B k : Nat} (K : List (Fin r × Fin B))
    (t : ResKTerm (multiCopyVarCount n m r B k)) : ResKTerm (multiCopyVarCount n m r B k) :=
  t.filter (fun l => decide (mcVarOwner l.var ∈ K))

/-- Enumerate all length-`d` lists over `Fin M_alph` (`M_alph ^ d` tuples total). -/
private def allFinTuples (M_alph : Nat) : Nat → List (List (Fin M_alph))
  | 0 => [[]]
  | d + 1 => (List.finRange M_alph).flatMap (fun a => (allFinTuples M_alph d).map (a :: ·))

private theorem allFinTuples_length (M_alph : Nat) :
    ∀ d : Nat, (allFinTuples M_alph d).length = M_alph ^ d
  | 0 => rfl
  | d + 1 => by
      dsimp only [allFinTuples]
      have h : ∀ xs : List (Fin M_alph),
          (xs.flatMap (fun a => (allFinTuples M_alph d).map (a :: ·))).length =
          xs.length * M_alph ^ d := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs' ih =>
            rw [List.flatMap_cons, List.length_append, List.length_map,
              allFinTuples_length M_alph d, ih, List.length_cons, Nat.add_mul, Nat.one_mul,
              Nat.add_comm]
      rw [h (List.finRange M_alph), List.length_finRange, Nat.pow_succ, Nat.mul_comm]

private theorem mem_allFinTuples (M_alph : Nat) :
    ∀ {d : Nat} (xs : List (Fin M_alph)), xs.length = d → xs ∈ allFinTuples M_alph d
  | 0, [], _ => List.mem_singleton.mpr rfl
  | d + 1, a :: xs, hlen => by
      dsimp only [allFinTuples]
      exact List.mem_flatMap.mpr
        ⟨a, List.mem_finRange a, List.mem_map_of_mem (mem_allFinTuples M_alph xs (by simpa using hlen))⟩

/-- **Core Sub-Term Pigeonhole Lemma (`core_patterns_pigeonhole`):**
At most `garlikCorePatterns n m r k` distinct core restrictions `restrictTermPairs K t` exist
across terms of length `≤ k` when `K.length ≤ k`; hence if `(m_req - 1) * garlikCorePatterns < ts.length`,
at least `m_req` terms in `ts` share an identical `restrictTermPairs K t = t_core`. -/
def core_patterns_pigeonhole {n m r B k : Nat} (K : List (Fin r × Fin B)) (hK : K.length ≤ k)
    (ts : List (ResKTerm (multiCopyVarCount n m r B k)))
    (hts : ∀ t ∈ ts, t.length ≤ k) (m_req : Nat) (hm : 1 ≤ m_req)
    (hlen : (m_req - 1) * garlikCorePatterns n m r k < ts.length) :
    { t_core : ResKTerm (multiCopyVarCount n m r B k) //
      m_req ≤ (ts.filter (fun t => decide (restrictTermPairs K t = t_core))).length } := by
  let M := multiCopyVarCount n m r B k
  let V := 2 * k * garlikPairVars n m r k
  let coreVars : List (Fin M) := K.flatMap (pairVarsList n m r B k)
  let coreLits : List (Lit M) := coreVars.flatMap (fun v => [⟨v, false⟩, ⟨v, true⟩])
  have hcv_len : coreVars.length ≤ k * garlikPairVars n m r k := by
    have h1 := flatMap_length_le_mul (garlikPairVars n m r k) (xs := K)
      (f := pairVarsList n m r B k) (fun p _ => le_of_eq (pairVarsList_length n m r B k p))
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hK)
  have hcl_len : coreLits.length ≤ V := by
    have h1 := flatMap_length_le_mul 2 (xs := coreVars)
      (f := fun v : Fin M => ([⟨v, false⟩, ⟨v, true⟩] : List (Lit M))) (fun _ _ => le_rfl)
    calc coreLits.length ≤ coreVars.length * 2 := h1
      _ ≤ (k * garlikPairVars n m r k) * 2 := Nat.mul_le_mul_right 2 hcv_len
      _ = V := by dsimp only [V]; ring
  have hmem_coreLits : ∀ t ∈ ts, ∀ l ∈ restrictTermPairs K t, l ∈ coreLits := by
    intro t _ l hl
    have ho : mcVarOwner l.var ∈ K := of_decide_eq_true (List.mem_filter.mp hl).2
    have hv_in : l.var ∈ coreVars :=
      List.mem_flatMap.mpr ⟨mcVarOwner l.var, ho, mem_pairVarsList_of_owner rfl⟩
    refine List.mem_flatMap.mpr ⟨l.var, hv_in, ?_⟩
    rcases l with ⟨v, (_ | _)⟩ <;> simp
  let cores := (ts.map (restrictTermPairs K)).dedup
  let encodeCore (s : ResKTerm M) : List (Fin (V + 1)) :=
    (List.finRange k).map fun i =>
      if hi : i.val < s.length then
        let idx := coreLits.idxOf (s[i.val]'hi)
        if hidx : idx < V then ⟨idx + 1, Nat.succ_lt_succ hidx⟩ else 0
      else 0
  have henc_inj : ∀ s₁ ∈ cores, ∀ s₂ ∈ cores, encodeCore s₁ = encodeCore s₂ → s₁ = s₂ := by
    intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨t₁, ht₁, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs₁)
    obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs₂)
    let r₁ := restrictTermPairs K t₁
    let r₂ := restrictTermPairs K t₂
    have hr₁_len : r₁.length ≤ k := Nat.le_trans (List.length_filter_le _ _) (hts t₁ ht₁)
    have hr₂_len : r₂.length ≤ k := Nat.le_trans (List.length_filter_le _ _) (hts t₂ ht₂)
    have hpt : ∀ i : Nat,
        GetElem?.getElem? (encodeCore r₁) i = GetElem?.getElem? (encodeCore r₂) i :=
      fun i => by rw [heq]
    have hfr : ∀ (i : Nat) (hi : i < k),
        GetElem?.getElem? (List.finRange k) i = some ⟨i, hi⟩ := fun i hi => by
      rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hi), List.getElem_finRange]
      rfl
    have hlen_eq : r₁.length = r₂.length := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hi_k : r₁.length < k := Nat.lt_of_lt_of_le hlt hr₂_len
        have hp := hpt r₁.length
        simp only [encodeCore, List.getElem?_map, hfr r₁.length hi_k,
          Option.map_some, Option.some.injEq] at hp
        have hn₁ : ¬ (r₁.length < r₁.length) := Nat.lt_irrefl _
        rw [dite_eq_right_of_eq_false (eq_false hn₁), dite_eq_left_of_eq_true (eq_true hlt)] at hp
        have hm₂ : r₂[r₁.length] ∈ coreLits := hmem_coreLits t₂ ht₂ _ (List.getElem_mem hlt)
        have hidx₂ : coreLits.idxOf (r₂[r₁.length]) < V :=
          Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm₂) hcl_len
        rw [dite_eq_left_of_eq_true (eq_true hidx₂)] at hp
        have hv0 := congrArg Fin.val hp
        dsimp only [Fin.val_zero] at hv0
        omega
      · have hi_k : r₂.length < k := Nat.lt_of_lt_of_le hgt hr₁_len
        have hp := hpt r₂.length
        simp only [encodeCore, List.getElem?_map, hfr r₂.length hi_k,
          Option.map_some, Option.some.injEq] at hp
        have hn₂ : ¬ (r₂.length < r₂.length) := Nat.lt_irrefl _
        rw [dite_eq_left_of_eq_true (eq_true hgt), dite_eq_right_of_eq_false (eq_false hn₂)] at hp
        have hm₁ : r₁[r₂.length] ∈ coreLits := hmem_coreLits t₁ ht₁ _ (List.getElem_mem hgt)
        have hidx₁ : coreLits.idxOf (r₁[r₂.length]) < V :=
          Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm₁) hcl_len
        rw [dite_eq_left_of_eq_true (eq_true hidx₁)] at hp
        have hv0 := congrArg Fin.val hp
        dsimp only [Fin.val_zero] at hv0
        omega
    refine List.ext_getElem hlen_eq fun i hi₁ hi₂ => ?_
    have hi_k : i < k := Nat.lt_of_lt_of_le hi₁ hr₁_len
    have hp := hpt i
    simp only [encodeCore, List.getElem?_map, hfr i hi_k,
      Option.map_some, Option.some.injEq] at hp
    rw [dite_eq_left_of_eq_true (eq_true hi₁), dite_eq_left_of_eq_true (eq_true hi₂)] at hp
    have hm₁ : r₁[i] ∈ coreLits := hmem_coreLits t₁ ht₁ _ (List.getElem_mem hi₁)
    have hm₂ : r₂[i] ∈ coreLits := hmem_coreLits t₂ ht₂ _ (List.getElem_mem hi₂)
    have hidx₁ : coreLits.idxOf (r₁[i]) < V :=
      Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm₁) hcl_len
    have hidx₂ : coreLits.idxOf (r₂[i]) < V :=
      Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hm₂) hcl_len
    rw [dite_eq_left_of_eq_true (eq_true hidx₁), dite_eq_left_of_eq_true (eq_true hidx₂)] at hp
    have heq_idx : coreLits.idxOf (r₁[i]) = coreLits.idxOf (r₂[i]) := by
      have hv := congrArg Fin.val hp; dsimp only at hv; omega
    have hg₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm₁)
    have hg₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm₂)
    rw [← hg₁, ← hg₂]; congr 1
  have hnd_enc : (cores.map encodeCore).Nodup := by
    have hnd_c : cores.Nodup := List.nodup_dedup _
    have haux : ∀ cs : List (ResKTerm M), cs.Nodup →
        (∀ a ∈ cs, ∀ b ∈ cs, encodeCore a = encodeCore b → a = b) →
        (cs.map encodeCore).Nodup := by
      intro cs hnd hi
      induction cs with
      | nil => simp
      | cons c cs' ih =>
          obtain ⟨hcnin, hnd'⟩ := List.nodup_cons.mp hnd
          rw [List.map_cons]
          refine List.nodup_cons.mpr ⟨?_, ih hnd' (fun a ha b hb =>
            hi a (List.mem_cons_of_mem c ha) b (List.mem_cons_of_mem c hb))⟩
          intro hm
          obtain ⟨c', hc', heq'⟩ := List.mem_map.mp hm
          have hcc : c' = c := hi c' (List.mem_cons_of_mem c hc') c List.mem_cons_self heq'
          exact hcnin (hcc ▸ hc')
    exact haux cores hnd_c henc_inj
  have hcores_le : cores.length ≤ garlikCorePatterns n m r k := by
    have hsub : ∀ tup ∈ cores.map encodeCore, tup ∈ allFinTuples (V + 1) k := by
      intro tup htup
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp htup
      exact mem_allFinTuples (V + 1) _ (by simp [encodeCore])
    have hl := nodup_sublist_len_le hnd_enc hsub
    rw [List.length_map, allFinTuples_length] at hl
    exact hl
  have hcov : ts.length ≤
      (cores.map (fun s => (ts.filter (fun t => decide (restrictTermPairs K t = s))).length)).sum :=
    count_mem_sum_eq cores ts (fun t s => decide (restrictTermPairs K t = s)) fun t ht =>
      ⟨restrictTermPairs K t,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩),
        decide_eq_true rfl⟩
  cases hex : cores.find? (fun s₀ =>
      decide (m_req ≤ (ts.filter (fun t => decide (restrictTermPairs K t = s₀))).length)) with
  | some s =>
      have hps := List.find?_some hex
      exact ⟨s, of_decide_eq_true hps⟩
  | none =>
      exfalso
      have hall_lt : ∀ s ∈ cores,
          (ts.filter (fun t => decide (restrictTermPairs K t = s))).length ≤ m_req - 1 := by
        intro s hs
        have hfn := List.find?_eq_none.mp hex s hs
        simp only [decide_eq_true_eq, not_le] at hfn
        omega
      have hsum_le := sum_map_le_mul (m_req - 1) hall_lt
      have hprod_le : cores.length * (m_req - 1) ≤ (m_req - 1) * garlikCorePatterns n m r k := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul_left (m_req - 1) hcores_le
      omega

/-! ### Computable Erdős–Rado Sunflower Lemma over Canonical Pair-Lists -/

/-- Erdős–Rado recurrence bound `erBound p d` (`erBound p d ≤ (p * d + 1) ^ d` for `p ≥ 1`). -/
def erBound (p : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => (p - 1) * (d + 1) * erBound p d + 1

private theorem erBound_le_pow (p : Nat) (hp : 1 ≤ p) :
    ∀ d : Nat, erBound p d ≤ (p * d + 1) ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by
      dsimp only [erBound]
      have ih := erBound_le_pow p hp d
      let Base := p * (d + 1) + 1
      have hmon : (p * d + 1) ^ d ≤ Base ^ d :=
        Nat.pow_le_pow_left (by dsimp only [Base]; rw [Nat.mul_add]; omega) d
      have h1_le : 1 ≤ Base ^ d := Nat.one_le_pow d Base (by dsimp only [Base]; omega)
      have hp_sub : (p - 1) * (d + 1) ≤ p * (d + 1) :=
        Nat.mul_le_mul_right (d + 1) (Nat.sub_le p 1)
      calc (p - 1) * (d + 1) * erBound p d + 1
          ≤ (p * (d + 1)) * Base ^ d + Base ^ d :=
            Nat.add_le_add (Nat.mul_le_mul hp_sub (Nat.le_trans ih hmon)) h1_le
        _ = Base * Base ^ d := by dsimp only [Base]; ring
        _ = Base ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Disjointness check between two pair lists. -/
def disjointPairs {r B : Nat} (A B' : List (Fin r × Fin B)) : Bool :=
  A.all (fun x => !(decide (x ∈ B')))

private theorem disjointPairs_iff {r B : Nat} (A B' : List (Fin r × Fin B)) :
    disjointPairs A B' = true ↔ ∀ x ∈ A, x ∉ B' := by
  dsimp only [disjointPairs]
  rw [List.all_eq_true]
  exact ⟨fun h x hx hB => by simpa [hB] using h x hx,
    fun h x hx => by simp [h x hx]⟩

/-- Greedy maximal pairwise-disjoint subfamily extraction. -/
private def greedyDisjoint {r B : Nat} :
    List (List (Fin r × Fin B)) → List (List (Fin r × Fin B)) → List (List (Fin r × Fin B))
  | acc, [] => acc
  | acc, S :: rest =>
      if acc.all (fun A => disjointPairs S A) then
        greedyDisjoint (acc ++ [S]) rest
      else
        greedyDisjoint acc rest

private theorem greedyDisjoint_spec {r B : Nat} :
    ∀ (rest acc : List (List (Fin r × Fin B))),
      acc.Nodup →
      (∀ A ∈ acc, A ≠ []) →
      (∀ A ∈ acc, ∀ B' ∈ acc, A ≠ B' → disjointPairs A B' = true) →
      (∀ S ∈ rest, S ≠ []) →
      let D := greedyDisjoint acc rest
      (∃ ext, D = acc ++ ext) ∧
      D.Nodup ∧
      (∀ A ∈ D, A ∈ acc ∨ A ∈ rest) ∧
      (∀ A ∈ D, ∀ B' ∈ D, A ≠ B' → disjointPairs A B' = true) ∧
      (∀ S ∈ rest, ∃ A ∈ D, disjointPairs S A = false)
  | [], acc, hnd, hne_acc, hdisj, _ =>
      ⟨⟨[], (List.append_nil _).symm⟩, hnd, fun _ h => Or.inl h, hdisj, fun _ h => by cases h⟩
  | S :: rest, acc, hnd, hne_acc, hdisj, hne_rest => by
      dsimp only [greedyDisjoint]
      have hS_ne : S ≠ [] := hne_rest S List.mem_cons_self
      have hrest_ne : ∀ T ∈ rest, T ≠ [] := fun T hT => hne_rest T (List.mem_cons_of_mem S hT)
      cases hall : acc.all (fun A => disjointPairs S A) with
      | true =>
          rw [ite_pos_eq rfl]
          have hS_nin : S ∉ acc := by
            intro hm
            have hd := List.all_eq_true.mp hall S hm
            rcases hS_eq : S with _ | ⟨x, xs⟩
            · exact hS_ne hS_eq
            · rw [hS_eq] at hd
              exact (disjointPairs_iff _ _).mp hd x List.mem_cons_self List.mem_cons_self
          have hnd' : (acc ++ [S]).Nodup := by
            rw [List.nodup_append]
            exact ⟨hnd, List.nodup_singleton S, fun a ha b hb heq => by
              obtain rfl := List.mem_singleton.mp hb
              exact hS_nin (heq ▸ ha)⟩
          have hne_acc' : ∀ A ∈ acc ++ [S], A ≠ [] := by
            intro A hA
            rcases List.mem_append.mp hA with h1 | h2
            · exact hne_acc A h1
            · obtain rfl := List.mem_singleton.mp h2; exact hS_ne
          have hdisj' : ∀ A ∈ acc ++ [S], ∀ B' ∈ acc ++ [S], A ≠ B' → disjointPairs A B' = true := by
            intro A hA B' hB hne
            rcases List.mem_append.mp hA with hA1 | hA2 <;>
              rcases List.mem_append.mp hB with hB1 | hB2
            · exact hdisj A hA1 B' hB1 hne
            · have hBS : B' = S := List.mem_singleton.mp hB2
              rw [hBS]
              have hd := (disjointPairs_iff S A).mp (List.all_eq_true.mp hall A hA1)
              exact (disjointPairs_iff A S).mpr fun x hxA hxS => hd x hxS hxA
            · have hAS : A = S := List.mem_singleton.mp hA2
              rw [hAS]
              exact List.all_eq_true.mp hall B' hB1
            · have hAS : A = S := List.mem_singleton.mp hA2
              have hBS : B' = S := List.mem_singleton.mp hB2
              exact False.elim (hne (hAS.trans hBS.symm))
          obtain ⟨⟨ext, hext⟩, hD_nd, hD_mem, hD_disj, hD_hit⟩ :=
            greedyDisjoint_spec rest (acc ++ [S]) hnd' hne_acc' hdisj' hrest_ne
          refine ⟨⟨S :: ext, by rw [hext, List.append_assoc, List.singleton_append]⟩,
            hD_nd,
            fun A hA => ?_,
            hD_disj,
            fun T hT => ?_⟩
          · rcases hD_mem A hA with h1 | h2
            · rcases List.mem_append.mp h1 with h1a | h1b
              · exact Or.inl h1a
              · have hAS : A = S := List.mem_singleton.mp h1b
                exact Or.inr (hAS ▸ List.mem_cons_self)
            · exact Or.inr (List.mem_cons_of_mem S h2)
          · rcases List.mem_cons.mp hT with hTS | hT_rest
            · rw [hTS]
              refine ⟨S, ?_, ?_⟩
              · rw [hext]
                exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
              · rcases hS_eq : S with _ | ⟨x, xs⟩
                · exact False.elim (hS_ne hS_eq)
                · apply Bool.eq_false_iff.mpr
                  intro ht
                  exact (disjointPairs_iff (x :: xs) (x :: xs)).mp ht x
                    List.mem_cons_self List.mem_cons_self
            · exact hD_hit T hT_rest
      | false =>
          rw [ite_neg_eq Bool.false_ne_true]
          obtain ⟨A₀, hA₀_acc, hA₀_f⟩ := List.all_eq_false.mp hall
          have hA₀_disj : disjointPairs S A₀ = false := Bool.eq_false_iff.mpr hA₀_f
          obtain ⟨⟨ext, hext⟩, hD_nd, hD_mem, hD_disj, hD_hit⟩ :=
            greedyDisjoint_spec rest acc hnd hne_acc hdisj hrest_ne
          refine ⟨⟨ext, hext⟩, hD_nd,
            fun A hA => (hD_mem A hA).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem S h)),
            hD_disj,
            fun T hT => ?_⟩
          rcases List.mem_cons.mp hT with rfl | hT_rest
          · exact ⟨A₀, hext ▸ List.mem_append_left _ hA₀_acc, hA₀_disj⟩
          · exact hD_hit T hT_rest

/-- Sunflower predicate on canonical pair-lists `SF` with canonical core `K`. -/
def IsPairSunflower {r B : Nat} (SF : List (List (Fin r × Fin B)))
    (K : List (Fin r × Fin B)) : Prop :=
  IsCanonPairs K ∧
  SF.Nodup ∧
  (∀ S ∈ SF, ∀ x ∈ K, x ∈ S) ∧
  (∀ A ∈ SF, ∀ B' ∈ SF, A ≠ B' → ∀ x, (x ∈ A ∧ x ∈ B') ↔ x ∈ K)

/-- **Computable Erdős–Rado Sunflower Lemma (`erdos_rado_sunflower`):**
Any duplicate-free family `F_sets` of canonical pair-lists of length `≤ d` with
`erBound p d < F_sets.length` (`1 ≤ p`) contains a `p`-sunflower `(SF, K)` with `K.length ≤ d`. -/
def erdos_rado_sunflower {r B : Nat} (p : Nat) (hp : 1 ≤ p) :
    ∀ (d : Nat) (F_sets : List (List (Fin r × Fin B))),
      F_sets.Nodup →
      (∀ S ∈ F_sets, IsCanonPairs S ∧ S.length ≤ d) →
      erBound p d < F_sets.length →
      { sk : List (List (Fin r × Fin B)) × List (Fin r × Fin B) //
        sk.1.length = p ∧
        sk.2.length ≤ d ∧
        (∀ S ∈ sk.1, S ∈ F_sets) ∧
        IsPairSunflower sk.1 sk.2 }
  | 0, F_sets, hnd, hspec, hgt => by
      exfalso
      dsimp only [erBound] at hgt
      have hsub : ∀ S ∈ F_sets, S ∈ ([[]] : List (List (Fin r × Fin B))) := by
        intro S hS
        have hl := (hspec S hS).2
        cases S with
        | nil => exact List.mem_singleton.mpr rfl
        | cons _ _ => simp at hl
      have hle := nodup_sublist_len_le hnd hsub
      simp at hle
      omega
  | d + 1, F_sets, hnd, hspec, hgt => by
      dsimp only [erBound] at hgt
      if hp1 : p = 1 then
        subst hp1
        rcases F_sets with _ | ⟨S₀, rest⟩
        · simp at hgt
        · exact ⟨([S₀], S₀), ⟨rfl, (hspec S₀ List.mem_cons_self).2,
            fun S hS => (List.mem_singleton.mp hS) ▸ List.mem_cons_self,
            ⟨(hspec S₀ List.mem_cons_self).1, List.nodup_singleton S₀,
              fun S hS x hx => (List.mem_singleton.mp hS) ▸ hx,
              fun A hA B' hB hne => False.elim (hne ((List.mem_singleton.mp hA).trans
                (List.mem_singleton.mp hB).symm))⟩⟩⟩
      else
        have hp2 : 2 ≤ p := by omega
        let F_pos := F_sets.filter (fun S => !S.isEmpty)
        let F_emp := F_sets.filter (fun S => S.isEmpty)
        have hemp_le : F_emp.length ≤ 1 := by
          have hnd_e : F_emp.Nodup := hnd.filter _
          have hsub_e : ∀ S ∈ F_emp, S ∈ ([[]] : List (List (Fin r × Fin B))) := by
            intro S hS
            have he := (List.mem_filter.mp hS).2
            cases S with
            | nil => exact List.mem_singleton.mpr rfl
            | cons _ _ => simp at he
          simpa using nodup_sublist_len_le hnd_e hsub_e
        have hsum_f : F_sets.length = F_pos.length + F_emp.length := by
          clear * -
          induction F_sets with
          | nil => rfl
          | cons S ss ih =>
              dsimp only [F_pos, F_emp] at ih ⊢
              rw [List.filter_cons, List.filter_cons, List.length_cons]
              cases S.isEmpty <;> simp only [Bool.not_false, Bool.not_true,
                Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        have hgt_pos : (p - 1) * (d + 1) * erBound p d < F_pos.length := by omega
        have hpos_ne : ∀ S ∈ F_pos, S ≠ [] := by
          intro S hS hemp
          have he := (List.mem_filter.mp hS).2
          rw [hemp] at he; simp at he
        have hpos_mem : ∀ S ∈ F_pos, S ∈ F_sets := fun _ h => (List.mem_filter.mp h).1
        obtain ⟨_, hD_nd, hD_src, hD_disj, hD_hit⟩ :=
          greedyDisjoint_spec F_pos [] List.nodup_nil (fun _ h => by cases h)
            (fun _ h => by cases h) hpos_ne
        let D := greedyDisjoint [] F_pos
        have hD_in_pos : ∀ A ∈ D, A ∈ F_pos := fun A hA =>
          (hD_src A hA).elim (fun h => by cases h) id
        if hD_ge : p ≤ D.length then
          let SF := D.take p
          have hSF_sub : ∀ S ∈ SF, S ∈ D := fun _ h => List.mem_of_mem_take h
          refine ⟨(SF, []), ⟨List.length_take_of_le hD_ge, Nat.zero_le _,
            fun S hS => hpos_mem S (hD_in_pos S (hSF_sub S hS)),
            ⟨?_, (List.take_sublist p D).nodup hD_nd,
              (fun _ _ _ hx => by cases hx),
              fun A hA B' hB hne x => ?_⟩⟩⟩
          · dsimp only [IsCanonPairs, canonPairs]
            exact List.filter_eq_nil_iff.mpr fun _ _ h => by simp at h
          · have hd := (disjointPairs_iff A B').mp (hD_disj A (hSF_sub A hA) B' (hSF_sub B' hB) hne)
            exact ⟨fun ⟨hxA, hxB⟩ => False.elim (hd x hxA hxB), fun hx => by cases hx⟩
        else
          have hD_le : D.length ≤ p - 1 := by omega
          let U : List (Fin r × Fin B) := (D.flatMap id).dedup
          have hU_len : U.length ≤ (p - 1) * (d + 1) := by
            have hfl := flatMap_length_le_mul (d + 1) (xs := D) (f := id)
              fun A hA => (hspec A (hpos_mem A (hD_in_pos A hA))).2
            exact Nat.le_trans (List.Sublist.length_le (List.dedup_sublist _))
              (Nat.le_trans hfl (Nat.mul_le_mul_right (d + 1) hD_le))
          have hcov_U : ∀ S ∈ F_pos, ∃ u ∈ U, decide (u ∈ S) = true := by
            intro S hS
            obtain ⟨A, hAD, hdf⟩ := hD_hit S hS
            obtain ⟨x, hxS, hxf⟩ := List.all_eq_false.mp hdf
            have hxA : x ∈ A := by
              cases hdec : decide (x ∈ A) with
              | true => exact of_decide_eq_true hdec
              | false => rw [hdec] at hxf; simp at hxf
            exact ⟨x, List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨A, hAD, hxA⟩),
              decide_eq_true hxS⟩
          have hsum_U := count_mem_sum_eq U F_pos (fun S u => decide (u ∈ S)) hcov_U
          cases hfind_u : U.find? (fun u =>
              decide (erBound p d < (F_pos.filter (fun S => decide (u ∈ S))).length)) with
          | none =>
              exfalso
              have hall_le : ∀ u ∈ U,
                  (F_pos.filter (fun S => decide (u ∈ S))).length ≤ erBound p d := by
                intro u hu
                have hfn := List.find?_eq_none.mp hfind_u u hu
                simp only [decide_eq_true_eq, not_lt] at hfn
                exact hfn
              have h1 := sum_map_le_mul (erBound p d) hall_le
              have h2 := Nat.mul_le_mul_right (erBound p d) hU_len
              omega
          | some x₀ =>
              have hgt_x₀ : erBound p d < (F_pos.filter (fun S => decide (x₀ ∈ S))).length := by
                have hp := List.find?_some hfind_u
                exact of_decide_eq_true hp
              let F_x := F_pos.filter (fun S => decide (x₀ ∈ S))
              let eraseX (S : List (Fin r × Fin B)) : List (Fin r × Fin B) :=
                S.filter (fun y => !(decide (y = x₀)))
              have herase_canon : ∀ S ∈ F_x, IsCanonPairs (eraseX S) := by
                intro S hS
                have hcS : IsCanonPairs S := (hspec S (hpos_mem S (List.mem_filter.mp hS).1)).1
                dsimp only [IsCanonPairs, canonPairs, eraseX] at hcS ⊢
                rw [← hcS, List.filter_filter]
                congr 1
                funext y
                simp only [List.mem_filter, List.mem_dedup, mem_mkPairs, true_and,
                  Bool.and_eq_true, decide_eq_true_eq]
                by_cases hyx : y = x₀ <;> by_cases hyS : y ∈ S <;> simp [hyx, hyS]
              have herase_inj : ∀ S₁ ∈ F_x, ∀ S₂ ∈ F_x, eraseX S₁ = eraseX S₂ → S₁ = S₂ := by
                intro S₁ hS₁ S₂ hS₂ heq
                have hc₁ := (hspec S₁ (hpos_mem S₁ (List.mem_filter.mp hS₁).1)).1
                have hc₂ := (hspec S₂ (hpos_mem S₂ (List.mem_filter.mp hS₂).1)).1
                have hx₁ : x₀ ∈ S₁ := of_decide_eq_true (List.mem_filter.mp hS₁).2
                have hx₂ : x₀ ∈ S₂ := of_decide_eq_true (List.mem_filter.mp hS₂).2
                refine canonPairs_eq_of_mem_iff hc₁ hc₂ fun y => ?_
                by_cases hy : y = x₀
                · subst hy; exact ⟨fun _ => hx₂, fun _ => hx₁⟩
                · have hm₁ : y ∈ S₁ ↔ y ∈ eraseX S₁ := by
                    simp [eraseX, List.mem_filter, hy]
                  have hm₂ : y ∈ S₂ ↔ y ∈ eraseX S₂ := by
                    simp [eraseX, List.mem_filter, hy]
                  rw [hm₁, hm₂, heq]
              have hnd_Fx : F_x.Nodup := (hnd.filter _).filter _
              have hnd_map : (F_x.map eraseX).Nodup := by
                have haux : ∀ xs : List (List (Fin r × Fin B)), xs.Nodup →
                    (∀ a ∈ xs, ∀ b ∈ xs, eraseX a = eraseX b → a = b) →
                    (xs.map eraseX).Nodup := by
                  intro xs hnd_xs hi
                  induction xs with
                  | nil => simp
                  | cons s ss ih =>
                      obtain ⟨hsnin, hnd_ss⟩ := List.nodup_cons.mp hnd_xs
                      rw [List.map_cons]
                      refine List.nodup_cons.mpr ⟨?_, ih hnd_ss (fun a ha b hb =>
                        hi a (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb))⟩
                      intro hm
                      obtain ⟨s', hs', heq'⟩ := List.mem_map.mp hm
                      have hss := hi s' (List.mem_cons_of_mem s hs') s List.mem_cons_self heq'
                      exact hsnin (hss ▸ hs')
                exact haux F_x hnd_Fx herase_inj
              have hspec_map : ∀ S' ∈ F_x.map eraseX, IsCanonPairs S' ∧ S'.length ≤ d := by
                intro S' hS'
                obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hS'
                have hxS : x₀ ∈ S := of_decide_eq_true (List.mem_filter.mp hS).2
                have hnd_S : S.Nodup := by
                  rw [← (hspec S (hpos_mem S (List.mem_filter.mp hS).1)).1]
                  exact canonPairs_nodup _
                have hSd : S.length ≤ d + 1 :=
                  (hspec S (hpos_mem S (List.mem_filter.mp hS).1)).2
                have hsub_er : ∀ y ∈ eraseX S, y ∈ S.erase x₀ := by
                  intro y hy
                  obtain ⟨hyS, hyne⟩ := List.mem_filter.mp hy
                  have hne : y ≠ x₀ := by simpa using hyne
                  exact (List.mem_erase_of_ne hne).mpr hyS
                have hlen_er := nodup_sublist_len_le (hnd_S.filter _) hsub_er
                rw [List.length_erase_of_mem hxS] at hlen_er
                have hpos_S : 1 ≤ S.length := List.length_pos_of_mem hxS
                have her_eq : (eraseX S).length =
                    (S.filter (fun y => !(decide (y = x₀)))).length := rfl
                exact ⟨herase_canon S hS, by omega⟩
              obtain ⟨⟨SF', K'⟩, hSF'_len, hK'_len, hSF'_mem,
                hK'_can, hSF'_nd, hK'_sub, hSF'_inter⟩ :=
                erdos_rado_sunflower p hp d (F_x.map eraseX) hnd_map hspec_map
                  (by rwa [List.length_map])
              dsimp only at hSF'_len hK'_len hSF'_mem
              let insX (T : List (Fin r × Fin B)) : List (Fin r × Fin B) :=
                canonPairs (x₀ :: T)
              have hins_inv : ∀ S ∈ F_x, insX (eraseX S) = S := by
                intro S hS
                have hcS := (hspec S (hpos_mem S (List.mem_filter.mp hS).1)).1
                have hxS : x₀ ∈ S := of_decide_eq_true (List.mem_filter.mp hS).2
                refine canonPairs_eq_of_mem_iff (canonPairs_isCanon _) hcS fun y => ?_
                rw [mem_canonPairs, List.mem_cons]
                by_cases hy : y = x₀
                · subst hy; exact ⟨fun _ => hxS, fun _ => Or.inl rfl⟩
                · simp [eraseX, List.mem_filter, hy]
              have hx_nin_SF' : ∀ S' ∈ SF', x₀ ∉ S' := by
                intro S' hS' hx_in
                obtain ⟨S, _, rfl⟩ := List.mem_map.mp (hSF'_mem S' hS')
                have hm := (List.mem_filter.mp hx_in).2
                simp at hm
              let SF := SF'.map insX
              let K := insX K'
              have hK_len : K.length ≤ d + 1 :=
                Nat.le_trans (canonPairs_length_le _) (by rw [List.length_cons]; omega)
              have hSF_in_F : ∀ S ∈ SF, S ∈ F_sets := by
                intro S hS
                obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
                obtain ⟨S₀, hS₀, heq₀⟩ := List.mem_map.mp (hSF'_mem S' hS')
                rw [← heq₀, hins_inv S₀ hS₀]
                exact hpos_mem S₀ (List.mem_filter.mp hS₀).1
              have hins_inj_SF' : ∀ A' ∈ SF', ∀ B' ∈ SF', insX A' = insX B' → A' = B' := by
                intro A' hA' B' hB' heq
                have hcA := (hspec_map A' (hSF'_mem A' hA')).1
                have hcB := (hspec_map B' (hSF'_mem B' hB')).1
                refine canonPairs_eq_of_mem_iff hcA hcB fun y => ?_
                by_cases hy : y = x₀
                · subst hy
                  exact ⟨fun h => False.elim (hx_nin_SF' A' hA' h),
                    fun h => False.elim (hx_nin_SF' B' hB' h)⟩
                · have hm : y ∈ insX A' ↔ y ∈ insX B' := by rw [heq]
                  simpa [insX, mem_canonPairs, hy] using hm
              have hSF_nd : SF.Nodup := by
                have haux : ∀ xs : List (List (Fin r × Fin B)), xs.Nodup →
                    (∀ a ∈ xs, ∀ b ∈ xs, insX a = insX b → a = b) →
                    (xs.map insX).Nodup := by
                  intro xs hnd_xs hi
                  induction xs with
                  | nil => simp
                  | cons s ss ih =>
                      obtain ⟨hsnin, hnd_ss⟩ := List.nodup_cons.mp hnd_xs
                      rw [List.map_cons]
                      refine List.nodup_cons.mpr ⟨?_, ih hnd_ss (fun a ha b hb =>
                        hi a (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb))⟩
                      intro hm
                      obtain ⟨s', hs', heq'⟩ := List.mem_map.mp hm
                      have hss := hi s' (List.mem_cons_of_mem s hs') s List.mem_cons_self heq'
                      exact hsnin (hss ▸ hs')
                exact haux SF' hSF'_nd hins_inj_SF'
              refine ⟨(SF, K), ⟨by rw [List.length_map, hSF'_len], hK_len, hSF_in_F,
                ⟨canonPairs_isCanon _, hSF_nd,
                  fun S hS y hy => ?_,
                  fun A hA B' hB hne y => ?_⟩⟩⟩
              · obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
                rw [mem_canonPairs, List.mem_cons] at hy ⊢
                exact hy.elim Or.inl (fun hK' => Or.inr (hK'_sub S' hS' y hK'))
              · obtain ⟨A', hA', rfl⟩ := List.mem_map.mp hA
                obtain ⟨B'', hB'', rfl⟩ := List.mem_map.mp hB
                have hne' : A' ≠ B'' := fun heq => hne (congrArg insX heq)
                simp only [insX, K, mem_canonPairs, List.mem_cons]
                by_cases hy : y = x₀
                · subst hy; simp
                · simp only [hy, false_or]
                  exact hSF'_inter A' hA' B'' hB'' hne' y

/-! ### Iterative Pair-Sunflower Plucking (`pluckDNF`) -/

/-- Witness record emitted by a single pair-sunflower plucking step on `multiCopyRefCNF`. -/
structure PluckRecord (n m r B k : Nat) where
  coreSet : List (Fin r × Fin B)
  coreTerm : ResKTerm (multiCopyVarCount n m r B k)
  petalTerms : List (ResKTerm (multiCopyVarCount n m r B k))

/-- Extract the non-core petal literals of term `t` outside `K`. -/
def petalLits {n m r B k : Nat} (K : List (Fin r × Fin B))
    (t : ResKTerm (multiCopyVarCount n m r B k)) :
    ResKTerm (multiCopyVarCount n m r B k) :=
  t.filter (fun l => !(decide (mcVarOwner l.var ∈ K)))

/-- Structural invariants satisfied by every `PluckRecord` emitted during `pluckDNF`. -/
def ValidPluckRecord (n m w k B : Nat)
    (rec : PluckRecord n m (garlikR n w k) B k) : Prop :=
  rec.coreSet.length ≤ k ∧
  rec.petalTerms.length = garlikR n w k + garlikP0 w k ∧
  rec.petalTerms.Nodup ∧
  (∀ t ∈ rec.petalTerms,
    ((t.map Lit.var).Nodup ∧ t.length ≤ k) ∧
    restrictTermPairs rec.coreSet t = rec.coreTerm ∧
    1 ≤ (petalLits rec.coreSet t).length ∧
    ∀ l ∈ petalLits rec.coreSet t, mcVarOwner l.var ∉ rec.coreSet) ∧
  (∀ t₁ ∈ rec.petalTerms, ∀ t₂ ∈ rec.petalTerms, t₁ ≠ t₂ →
    ∀ l₁ ∈ petalLits rec.coreSet t₁, ∀ l₂ ∈ petalLits rec.coreSet t₂,
      mcVarOwner l₁.var ≠ mcVarOwner l₂.var)

private theorem select_term_for_pairSet {N : Nat} {α : Type} [DecidableEq α]
    (G : List (ResKTerm N)) (f : ResKTerm N → α) {y : α}
    (hy : y ∈ (G.map f).dedup) :
    ∃ t : ResKTerm N, G.find? (fun s => decide (f s = y)) = some t ∧ t ∈ G ∧ f t = y := by
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hy)
  cases hf : G.find? (fun s => decide (f s = f t₀)) with
  | none =>
      exfalso
      have h := List.find?_eq_none.mp hf t₀ ht₀
      simp at h
  | some t =>
      have hp := List.find?_some hf
      exact ⟨t, rfl, List.mem_of_find?_eq_some hf, of_decide_eq_true hp⟩

/-- Perform one plucking step on a canonical `k`-DNF `G` (`1 ≤ k`) if `(G.map termPairList).dedup`
exceeds `(garlikPSun n w k * garlikCorePatterns n m r k * k + 1) ^ k`. -/
def pluckStep {n m w k B : Nat} (hk : 1 ≤ k)
    (G : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k))
    (hcanon : IsCanonKDNF k G) :
    Sum { G_ker : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k) //
          G_ker = G ∧ ((G_ker.flatMap termPairList).dedup).length ≤ garlikKernelPairs n m w k }
        { p : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k) ×
              PluckRecord n m (garlikR n w k) B k //
          IsCanonKDNF k p.1 ∧
          p.1.length < G.length ∧
          ValidPluckRecord n m w k B p.2 ∧
          (∀ α, G.eval α = true → p.1.eval α = true) ∧
          (∀ α, (∃ t ∈ p.2.petalTerms, (petalLits p.2.coreSet t).eval α = true) →
            p.1.eval α = G.eval α) } := by
  let r := garlikR n w k
  let C_pat := garlikCorePatterns n m r k
  let p_sun := garlikPSun n w k
  let p_tot := p_sun * C_pat
  let thresh := (p_tot * k + 1) ^ k
  let PS := (G.map termPairList).dedup
  by_cases hle : PS.length ≤ thresh
  · refine Sum.inl ⟨G, rfl, ?_⟩
    have hsub : ∀ pr ∈ (G.flatMap termPairList).dedup, pr ∈ PS.flatMap id := by
      intro pr hpr
      obtain ⟨t, htG, hprt⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hpr)
      exact List.mem_flatMap.mpr ⟨termPairList t,
        List.mem_dedup.mpr (List.mem_map.mpr ⟨t, htG, rfl⟩), hprt⟩
    have hl1 := nodup_sublist_len_le (List.nodup_dedup _) hsub
    have hl2 := flatMap_length_le_mul k (xs := PS) (f := id) fun P hP => by
      obtain ⟨t, htG, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hP)
      exact Nat.le_trans (termPairList_spec t).2.2.1 (hcanon.2 t htG).2
    calc ((G.flatMap termPairList).dedup).length
        ≤ PS.length * k := Nat.le_trans hl1 hl2
      _ ≤ thresh * k := Nat.mul_le_mul_right k hle
      _ = garlikKernelPairs n m w k := by
          dsimp only [garlikKernelPairs, thresh, p_tot, p_sun, C_pat, r]; ring
  · refine Sum.inr ?_
    have hgt_PS : thresh < PS.length := Nat.lt_of_not_le hle
    have hC_ge3 : 3 ≤ C_pat := by
      dsimp only [C_pat, garlikCorePatterns]
      have h1 : 3 ≤ 2 * k * garlikPairVars n m r k + 1 := by
        have hpv : 2 ≤ garlikPairVars n m r k := by
          dsimp only [garlikPairVars, garlikSlotVars]; omega
        have h2k : 2 ≤ 2 * k := by omega
        have hm := Nat.mul_le_mul h2k hpv
        omega
      calc 3 = 3 ^ 1 := rfl
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
        _ ≤ (2 * k * garlikPairVars n m r k + 1) ^ k := Nat.pow_le_pow_left h1 k
    have hp_sun_ge3 : 3 ≤ p_sun := by
      dsimp only [p_sun, garlikPSun, garlikP0]
      have hp2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have hm2 : 2 ≤ 2 ^ (k + 1) * (2 * w + k + 4) :=
        Nat.le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hp2 (by omega))
      omega
    have hp_tot1 : 1 ≤ p_tot := by
      dsimp only [p_tot]; exact Nat.mul_pos (by omega) (by omega)
    have her_lt : erBound p_tot k < PS.length :=
      Nat.lt_of_le_of_lt (erBound_le_pow p_tot hp_tot1 k) hgt_PS
    have hPS_spec : ∀ S ∈ PS, IsCanonPairs S ∧ S.length ≤ k := by
      intro S hS
      obtain ⟨t, htG, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hS)
      exact ⟨(termPairList_spec t).1,
        Nat.le_trans (termPairList_spec t).2.2.1 (hcanon.2 t htG).2⟩
    obtain ⟨⟨SF, K⟩, hSF_len, hK_len, hSF_in_PS, hK_can, hSF_nd, hK_sub, hSF_inter⟩ :=
      erdos_rado_sunflower p_tot hp_tot1 k PS (List.nodup_dedup _) hPS_spec her_lt
    let SF_pet := SF.filter (fun S => !(decide (S = K)))
    let SF_eqK := SF.filter (fun S => decide (S = K))
    have heqK_le1 : SF_eqK.length ≤ 1 := by
      have hsub : ∀ S ∈ SF_eqK, S ∈ ([K] : List (List (Fin r × Fin B))) :=
        fun S hS => List.mem_singleton.mpr (of_decide_eq_true (List.mem_filter.mp hS).2)
      simpa using nodup_sublist_len_le (hSF_nd.filter _) hsub
    have hSF_split : SF.length = SF_pet.length + SF_eqK.length := by
      clear * -
      induction SF with
      | nil => rfl
      | cons S ss ih =>
          dsimp only [SF_pet, SF_eqK] at ih ⊢
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          cases decide (S = K) <;> simp only [Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    dsimp only at hSF_len hK_len hSF_in_PS
    have hSF_pet_ge : p_tot - 1 ≤ SF_pet.length := by omega
    let pickTerm (S : List (Fin r × Fin B)) :
        ResKTerm (multiCopyVarCount n m r B k) :=
      (G.find? (fun s => decide (termPairList s = S))).getD []
    have hpick_spec : ∀ S ∈ SF_pet, pickTerm S ∈ G ∧ termPairList (pickTerm S) = S := by
      intro S hS
      have hS_PS : S ∈ PS := hSF_in_PS S (List.mem_filter.mp hS).1
      obtain ⟨t, hfind, htG, htp⟩ := select_term_for_pairSet G termPairList hS_PS
      dsimp only [pickTerm]
      rw [hfind, Option.getD_some]
      exact ⟨htG, htp⟩
    let candTerms := SF_pet.map pickTerm
    have hcand_len : p_tot - 1 ≤ candTerms.length := by
      rw [List.length_map]; exact hSF_pet_ge
    have hcand_nd : candTerms.Nodup := by
      have hnd_p : SF_pet.Nodup := hSF_nd.filter _
      have haux : ∀ xs : List (List (Fin r × Fin B)), xs.Nodup →
          (∀ a ∈ xs, ∀ b ∈ xs, pickTerm a = pickTerm b → a = b) →
          (xs.map pickTerm).Nodup := by
        intro xs hnd_x hi
        induction xs with
        | nil => simp
        | cons s ss ih =>
            obtain ⟨hsnin, hnd_ss⟩ := List.nodup_cons.mp hnd_x
            rw [List.map_cons]
            refine List.nodup_cons.mpr ⟨?_, ih hnd_ss (fun a ha b hb =>
              hi a (List.mem_cons_of_mem s ha) b (List.mem_cons_of_mem s hb))⟩
            intro hm
            obtain ⟨s', hs', heq'⟩ := List.mem_map.mp hm
            have hss := hi s' (List.mem_cons_of_mem s hs') s List.mem_cons_self heq'
            exact hsnin (hss ▸ hs')
      refine haux SF_pet hnd_p fun a ha b hb heq => ?_
      rw [← (hpick_spec a ha).2, ← (hpick_spec b hb).2, heq]
    have hcand_in_G : ∀ t ∈ candTerms, t ∈ G := by
      intro t ht
      obtain ⟨S, hS, rfl⟩ := List.mem_map.mp ht
      exact (hpick_spec S hS).1
    let m_req := r + garlikP0 w k
    have hm_req_ge2 : 2 ≤ m_req := by
      dsimp only [m_req, garlikP0]
      have hp2 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      have hm2 : 2 ≤ 2 ^ (k + 1) * (2 * w + k + 4) :=
        Nat.le_trans (by decide : 2 ≤ 1 * 2) (Nat.mul_le_mul hp2 (by omega))
      omega
    have hpig_lt : (m_req - 1) * C_pat < candTerms.length := by
      have hm_eq : m_req + 1 = p_sun := rfl
      have hmul_eq : p_tot = (m_req - 1) * C_pat + 2 * C_pat := by
        dsimp only [p_tot]
        calc p_sun * C_pat = ((m_req - 1) + 2) * C_pat := by congr 1; omega
          _ = (m_req - 1) * C_pat + 2 * C_pat := Nat.add_mul _ _ _
      omega
    obtain ⟨t_core, ht_core_cnt⟩ :=
      core_patterns_pigeonhole K hK_len candTerms
        (fun t ht => (hcanon.2 t (hcand_in_G t ht)).2) m_req (by omega) hpig_lt
    let bucket := candTerms.filter (fun t => decide (restrictTermPairs K t = t_core))
    let petalTerms := bucket.take m_req
    have hpet_len : petalTerms.length = m_req := List.length_take_of_le ht_core_cnt
    have hpet_nd : petalTerms.Nodup := (List.take_sublist m_req bucket).nodup (hcand_nd.filter _)
    have hpet_in_bucket : ∀ t ∈ petalTerms, t ∈ bucket := fun _ h => List.mem_of_mem_take h
    have hpet_in_cand : ∀ t ∈ petalTerms, t ∈ candTerms :=
      fun t ht => (List.mem_filter.mp (hpet_in_bucket t ht)).1
    have hpet_in_G : ∀ t ∈ petalTerms, t ∈ G :=
      fun t ht => hcand_in_G t (hpet_in_cand t ht)
    have hpet_core : ∀ t ∈ petalTerms, restrictTermPairs K t = t_core :=
      fun t ht => of_decide_eq_true (List.mem_filter.mp (hpet_in_bucket t ht)).2
    have ht_core_spec : canonTerm t_core = t_core ∧ t_core.length ≤ k := by
      rcases hpt : petalTerms with _ | ⟨t₁, _⟩
      · rw [hpt] at hpet_len; simp at hpet_len; omega
      · have ht₁_G : t₁ ∈ G := hpet_in_G t₁ (hpt ▸ List.mem_cons_self)
        have hct₁ := (hcanon.2 t₁ ht₁_G).1
        have hlen₁ := (hcanon.2 t₁ ht₁_G).2
        have hrc := hpet_core t₁ (hpt ▸ List.mem_cons_self)
        rw [← hrc]
        refine ⟨?_, Nat.le_trans (List.length_filter_le _ _) hlen₁⟩
        dsimp only [restrictTermPairs]
        have hflt := filter_canonTerm_eq_canonTerm t₁ (fun l => decide (mcVarOwner l.var ∈ K))
          (fun l₁ l₂ hv => by rw [hv])
        rwa [hct₁] at hflt
    let G_rem := G.filter (fun t => !(termSubBool t_core t))
    let G_drop := G.filter (fun t => termSubBool t_core t)
    let G_next := canonDNF (t_core :: G_rem)
    have hG_split : G.length = G_rem.length + G_drop.length := by
      clear * -
      induction G with
      | nil => rfl
      | cons t ts ih =>
          dsimp only [G_rem, G_drop] at ih ⊢
          rw [List.filter_cons, List.filter_cons, List.length_cons]
          cases termSubBool t_core t <;> simp only [Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
    have hpet_in_drop : ∀ t ∈ petalTerms, t ∈ G_drop := by
      intro t ht
      refine List.mem_filter.mpr ⟨hpet_in_G t ht, ?_⟩
      refine termSubBool_eq_true_iff.mpr fun l hl => ?_
      rw [← hpet_core t ht] at hl
      exact (List.mem_filter.mp hl).1
    have hdrop_ge2 : 2 ≤ G_drop.length := by
      have hl := nodup_sublist_len_le hpet_nd hpet_in_drop
      rw [hpet_len] at hl
      omega
    have hnext_lt : G_next.length < G.length := by
      dsimp only [G_next]
      have hl := canonDNF_length_le (t_core :: G_rem)
      rw [List.length_cons] at hl
      omega
    have hnext_kdnf : isKDNF k (t_core :: G_rem) = true := by
      refine isKDNF_eq_true_iff.mpr fun t ht => ?_
      rcases List.mem_cons.mp ht with rfl | hrem
      · exact ht_core_spec.2
      · exact (hcanon.2 t (List.mem_filter.mp hrem).1).2
    have hnext_canon : IsCanonKDNF k G_next := canonDNF_isCanon hnext_kdnf
    have hrec_valid : ValidPluckRecord n m w k B ⟨K, t_core, petalTerms⟩ := by
      refine ⟨hK_len, hpet_len, hpet_nd, fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ hne l₁ hl₁ l₂ hl₂ heq_o => ?_⟩
      · have htG := hpet_in_G t ht
        obtain ⟨hct, htk⟩ := hcanon.2 t htG
        have hnd_v : (t.map Lit.var).Nodup := by rw [← hct]; exact canonTerm_nodup_vars t
        obtain ⟨S, hS_pet, hpick_eq⟩ := List.mem_map.mp (hpet_in_cand t ht)
        have htp_eq : termPairList t = S := by rw [← hpick_eq]; exact (hpick_spec S hS_pet).2
        have hS_SF : S ∈ SF := (List.mem_filter.mp hS_pet).1
        have hS_ne_K : S ≠ K := by
          have hdec := (List.mem_filter.mp hS_pet).2
          intro heq; simp [heq] at hdec
        have hex_out : ∃ p ∈ S, p ∉ K := by
          by_contra hall_in
          rw [not_exists] at hall_in
          have hS_can : IsCanonPairs S := (hPS_spec S (hSF_in_PS S hS_SF)).1
          refine hS_ne_K (canonPairs_eq_of_mem_iff hS_can hK_can fun x => ⟨fun hxS => ?_, hK_sub S hS_SF x⟩)
          by_contra hxK
          exact hall_in x ⟨hxS, hxK⟩
        obtain ⟨p_out, hp_S, hp_nin_K⟩ := hex_out
        rw [← htp_eq] at hp_S
        obtain ⟨l_out, hl_t, hl_own⟩ := (termPairList_spec t).2.2.2 p_out |>.mp hp_S
        have hl_in_pet : l_out ∈ petalLits K t :=
          List.mem_filter.mpr ⟨hl_t, by simp [hl_own, hp_nin_K]⟩
        exact ⟨⟨hnd_v, htk⟩, hpet_core t ht, List.length_pos_of_mem hl_in_pet,
          fun l hl => by
            have hd := (List.mem_filter.mp hl).2
            intro hin; simp [hin] at hd⟩
      · obtain ⟨S₁, hS₁_pet, hp₁⟩ := List.mem_map.mp (hpet_in_cand t₁ ht₁)
        obtain ⟨S₂, hS₂_pet, hp₂⟩ := List.mem_map.mp (hpet_in_cand t₂ ht₂)
        have htp₁ : termPairList t₁ = S₁ := by rw [← hp₁]; exact (hpick_spec S₁ hS₁_pet).2
        have htp₂ : termPairList t₂ = S₂ := by rw [← hp₂]; exact (hpick_spec S₂ hS₂_pet).2
        have hS_ne : S₁ ≠ S₂ := fun heq => by
          subst heq
          rw [← hp₁, ← hp₂] at hne
          exact hne rfl
        have ho₁_S₁ : mcVarOwner l₁.var ∈ S₁ := by
          rw [← htp₁]
          exact (termPairList_spec t₁).2.2.2 _ |>.mpr ⟨l₁, (List.mem_filter.mp hl₁).1, rfl⟩
        have ho₂_S₂ : mcVarOwner l₁.var ∈ S₂ := by
          rw [heq_o, ← htp₂]
          exact (termPairList_spec t₂).2.2.2 _ |>.mpr ⟨l₂, (List.mem_filter.mp hl₂).1, rfl⟩
        have hinK := (hSF_inter S₁ (List.mem_filter.mp hS₁_pet).1
          S₂ (List.mem_filter.mp hS₂_pet).1 hS_ne (mcVarOwner l₁.var)).mp ⟨ho₁_S₁, ho₂_S₂⟩
        have hnotK := (List.mem_filter.mp hl₁).2
        simp [hinK] at hnotK
    refine ⟨(G_next, ⟨K, t_core, petalTerms⟩), ⟨hnext_canon, hnext_lt, hrec_valid,
      fun α hG => ?_, fun α ⟨t_w, htw_mem, htw_ev⟩ => ?_⟩⟩
    · rw [canonDNF_eval]
      obtain ⟨t, htG, htev⟩ := (ResKDNF.eval_eq_true_iff G α).mp hG
      cases hsub : termSubBool t_core t with
      | true =>
          exact (ResKDNF.eval_eq_true_iff _ α).mpr
            ⟨t_core, List.mem_cons_self, ResKTerm.eval_of_sub (termSubBool_eq_true_iff.mp hsub) htev⟩
      | false =>
          exact (ResKDNF.eval_eq_true_iff _ α).mpr
            ⟨t, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨htG, by simp [hsub]⟩), htev⟩
    · apply Bool.eq_iff_iff.mpr
      constructor
      · intro hnext
        rw [canonDNF_eval] at hnext
        obtain ⟨s, hs_mem, hs_ev⟩ := (ResKDNF.eval_eq_true_iff _ α).mp hnext
        rcases List.mem_cons.mp hs_mem with rfl | hrem
        · refine (ResKDNF.eval_eq_true_iff G α).mpr ⟨t_w, hpet_in_G t_w htw_mem, ?_⟩
          refine (ResKTerm.eval_eq_true_iff t_w α).mpr fun l hl => ?_
          by_cases ho : mcVarOwner l.var ∈ K
          · have hl_c : l ∈ s := by
              rw [← hpet_core t_w htw_mem]
              exact List.mem_filter.mpr ⟨hl, decide_eq_true ho⟩
            exact (ResKTerm.eval_eq_true_iff s α).mp hs_ev l hl_c
          · have hl_p : l ∈ petalLits K t_w :=
              List.mem_filter.mpr ⟨hl, by simp [ho]⟩
            exact (ResKTerm.eval_eq_true_iff _ α).mp htw_ev l hl_p
        · exact (ResKDNF.eval_eq_true_iff G α).mpr ⟨s, (List.mem_filter.mp hrem).1, hs_ev⟩
      · intro hG
        rw [canonDNF_eval]
        obtain ⟨t, htG, htev⟩ := (ResKDNF.eval_eq_true_iff G α).mp hG
        cases hsub : termSubBool t_core t with
        | true =>
            exact (ResKDNF.eval_eq_true_iff _ α).mpr
              ⟨t_core, List.mem_cons_self, ResKTerm.eval_of_sub (termSubBool_eq_true_iff.mp hsub) htev⟩
        | false =>
            exact (ResKDNF.eval_eq_true_iff _ α).mpr
              ⟨t, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨htG, by simp [hsub]⟩), htev⟩

/-- Fuel-bounded plucking loop guaranteed to reach a kernel when `G.length ≤ fuel`. -/
def pluckLoop {n m w k B : Nat} (hk : 1 ≤ k) :
    ∀ (fuel : Nat) (G : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k)),
      IsCanonKDNF k G →
      G.length ≤ fuel →
      { res : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k) ×
              List (PluckRecord n m (garlikR n w k) B k) //
        IsCanonKDNF k res.1 ∧
        ((res.1.flatMap termPairList).dedup).length ≤ garlikKernelPairs n m w k ∧
        res.2.length ≤ G.length ∧
        (∀ rec ∈ res.2, ValidPluckRecord n m w k B rec) ∧
        (∀ α, (∀ rec ∈ res.2, ∃ t ∈ rec.petalTerms, (petalLits rec.coreSet t).eval α = true) →
          res.1.eval α = G.eval α) }
  | 0, G, hcanon, hfuel => by
      have hnil : G = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hfuel)
      subst hnil
      exact ⟨([], []), ⟨hcanon, Nat.zero_le _, Nat.le_refl 0,
        (fun _ h => by cases h), fun _ _ => rfl⟩⟩
  | fuel + 1, G, hcanon, hfuel => by
      match pluckStep hk G hcanon with
      | .inl ⟨G_ker, h_eq, h_bd⟩ =>
          subst h_eq
          exact ⟨(G_ker, []), ⟨hcanon, h_bd, Nat.zero_le _,
            (fun _ h => by cases h), fun _ _ => rfl⟩⟩
      | .inr ⟨⟨G_next, rec⟩, hnext_can, hnext_lt, hrec_v, _, heq_sem⟩ =>
          dsimp only at hnext_can hnext_lt hrec_v heq_sem
          have hnext_fuel : G_next.length ≤ fuel := by omega
          obtain ⟨⟨G_ker, recs⟩, hker_can, hker_bd, hrecs_len, hrecs_v, hker_sem⟩ :=
            pluckLoop hk fuel G_next hnext_can hnext_fuel
          dsimp only at hker_can hker_bd hrecs_len hrecs_v hker_sem
          refine ⟨(G_ker, rec :: recs), ⟨hker_can, hker_bd,
            by rw [List.length_cons]; omega,
            fun r' hr' => (List.mem_cons.mp hr').elim (fun he => he ▸ hrec_v) (hrecs_v r'),
            fun α hall => ?_⟩⟩
          have h1 := hker_sem α (fun r' hr' => hall r' (List.mem_cons_of_mem rec hr'))
          have h2 := heq_sem α (hall rec List.mem_cons_self)
          exact h1.trans h2

/-- **Canonical `k`-DNF Plucking Engine (`pluckDNF`):**
Transforms any `k`-DNF line `G` (`1 ≤ k`) into a plucked kernel `G_ker` touching at most
`garlikKernelPairs n m w k` owner pairs together with at most `G.length` `PluckRecord`s. -/
def pluckDNF {n m w k B : Nat} (hk : 1 ≤ k)
    (G : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k))
    (hkdnf : isKDNF k G = true) :
    { res : ResKDNF (multiCopyVarCount n m (garlikR n w k) B k) ×
            List (PluckRecord n m (garlikR n w k) B k) //
      IsCanonKDNF k res.1 ∧
      ((res.1.flatMap termPairList).dedup).length ≤ garlikKernelPairs n m w k ∧
      res.2.length ≤ G.length ∧
      (∀ rec ∈ res.2, ValidPluckRecord n m w k B rec) ∧
      (∀ α, (∀ rec ∈ res.2, ∃ t ∈ rec.petalTerms, (petalLits rec.coreSet t).eval α = true) →
        res.1.eval α = G.eval α) } := by
  let G₀ := canonDNF G
  have hcan₀ : IsCanonKDNF k G₀ := canonDNF_isCanon hkdnf
  obtain ⟨⟨G_ker, recs⟩, h1, h2, h3, h4, h5⟩ := pluckLoop hk G₀.length G₀ hcan₀ le_rfl
  dsimp only at h1 h2 h3 h4 h5
  exact ⟨(G_ker, recs), ⟨h1, h2, Nat.le_trans h3 (canonDNF_length_le G), h4,
    fun α hall => (h5 α hall).trans (canonDNF_eval G α)⟩⟩

/-! ## Section 2: Active-Copy Selection `c* : Fin r → Fin B` -/

private theorem choose_le_pow_pos :
    ∀ (r m : Nat), 1 ≤ m → Nat.choose r m ≤ r ^ m
  | 0, m, hm => by
      rcases m with _ | d
      · omega
      · simp
  | r + 1, 1, _ => by simp
  | r + 1, d + 2, _ => by
      rw [Nat.choose_succ_succ]
      have ih1 := choose_le_pow_pos r (d + 1) (Nat.succ_pos d)
      have ih2 := choose_le_pow_pos r (d + 2) (Nat.succ_pos (d + 1))
      calc Nat.choose r (d + 1) + Nat.choose r (d + 2)
          ≤ r ^ (d + 1) + r ^ (d + 2) := Nat.add_le_add ih1 ih2
        _ = r ^ (d + 1) * (1 + r) := by ring
        _ ≤ (r + 1) ^ (d + 1) * (r + 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_succ r) (d + 1)) (by omega)
        _ = (r + 1) ^ (d + 2) := by ring

/-- **Active-Copy Selection Lemma (`exists_good_active_copies`):**
For `B = garlikCopyCount n m w k` and any list `Ks` of at most `2 ^ w` pair-lists each of length
at most `garlikKernelPairs n m w k`, there exists `cStar : Fin r → Fin B` such that every `S ∈ Ks`
contains `(u, cStar u)` for at most `w` line indices `u : Fin r`. -/
theorem exists_good_active_copies (n m w k : Nat)
    (Ks : List (List (Fin (garlikR n w k) × Fin (garlikCopyCount n m w k))))
    (hKs_len : Ks.length ≤ 2 ^ w)
    (hKs_card : ∀ S ∈ Ks, S.length ≤ garlikKernelPairs n m w k) :
    ∃ cStar : Fin (garlikR n w k) → Fin (garlikCopyCount n m w k),
      ∀ S ∈ Ks,
        ((List.finRange (garlikR n w k)).filter (fun u => decide ((u, cStar u) ∈ S))).length ≤ w := by
  let r := garlikR n w k
  let K_p := garlikKernelPairs n m w k
  let B := garlikCopyCount n m w k
  have hB_pos : 0 < B := garlikCopyCount_pos n m w k
  let Univ : Finset (Fin r → Fin B) := Finset.univ
  have hUniv_card : Univ.card = B ^ r := by
    simp [Univ, Fintype.card_fun, Fintype.card_fin]
  let badFor (S : List (Fin r × Fin B)) : Finset (Fin r → Fin B) :=
    Univ.filter (fun cStar =>
      decide (w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).length))
  have hbad_single : ∀ S ∈ Ks, 8 ^ (w + 1) * (badFor S).card ≤ B ^ r := by
    intro S hS
    have hS_le : S.length ≤ K_p := hKs_card S hS
    by_cases hrw : w + 1 ≤ r
    · let subs : Finset (Finset (Fin r)) := (Finset.univ : Finset (Fin r)).powersetCard (w + 1)
      let boxFor (U : Finset (Fin r)) : Finset (Fin r → Fin B) :=
        Fintype.piFinset fun u : Fin r =>
          if u ∈ U then (Finset.univ : Finset (Fin B)).filter (fun c => decide ((u, c) ∈ S))
          else Finset.univ
      have hbad_sub : badFor S ⊆ subs.biUnion boxFor := by
        intro cStar hc
        have hge : w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).length :=
          of_decide_eq_true (Finset.mem_filter.mp hc).2
        let hitL := ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).take (w + 1)
        have hhit_len : hitL.length = w + 1 := List.length_take_of_le hge
        have hhit_nd : hitL.Nodup :=
          (List.take_sublist _ _).nodup ((List.nodup_finRange r).filter _)
        let U := hitL.toFinset
        have hU_card : U.card = w + 1 := by
          rw [List.toFinset_card_of_nodup hhit_nd, hhit_len]
        have hU_mem : U ∈ subs := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU_card⟩
        refine Finset.mem_biUnion.mpr ⟨U, hU_mem, Fintype.mem_piFinset.mpr fun u => ?_⟩
        by_cases hu : u ∈ U
        · rw [ite_pos_eq hu]
          have hu_hit : u ∈ hitL := List.mem_toFinset.mp hu
          have hu_f := List.mem_of_mem_take hu_hit
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (List.mem_filter.mp hu_f).2⟩
        · rw [ite_neg_eq hu]; exact Finset.mem_univ _
      have hbox_card : ∀ U ∈ subs, (boxFor U).card ≤ K_p ^ (w + 1) * B ^ (r - (w + 1)) := by
        intro U hU
        have hU_card : U.card = w + 1 := (Finset.mem_powersetCard.mp hU).2
        dsimp only [boxFor]
        rw [Fintype.card_piFinset]
        have hpt : ∀ u : Fin r,
            (if u ∈ U then (Finset.univ : Finset (Fin B)).filter (fun c => decide ((u, c) ∈ S))
              else Finset.univ).card ≤
            (if u ∈ U then K_p else B) := by
          intro u
          by_cases hu : u ∈ U
          · rw [ite_pos_eq hu, ite_pos_eq hu]
            let fib := ((List.finRange B).filter (fun c => decide ((u, c) ∈ S)))
            have hfib_eq : ((Finset.univ : Finset (Fin B)).filter
                (fun c => decide ((u, c) ∈ S))).card = fib.length := by
              rw [← List.toFinset_card_of_nodup ((List.nodup_finRange B).filter _)]
              congr 1; ext c; simp [fib]
            rw [hfib_eq]
            have hmap_nd : (fib.map (fun c => (u, c))).Nodup :=
              ((List.nodup_finRange B).filter _).map fun c₁ c₂ h => (Prod.mk.inj h).2
            have hmap_sub : ∀ pr ∈ fib.map (fun c => (u, c)), pr ∈ S.dedup := by
              intro pr hpr
              obtain ⟨c, hc_f, rfl⟩ := List.mem_map.mp hpr
              exact List.mem_dedup.mpr (of_decide_eq_true (List.mem_filter.mp hc_f).2)
            have hl := nodup_sublist_len_le hmap_nd hmap_sub
            rw [List.length_map] at hl
            exact Nat.le_trans hl
              (Nat.le_trans (List.Sublist.length_le (List.dedup_sublist S)) hS_le)
          · rw [ite_neg_eq hu, ite_neg_eq hu]; simp [B]
        calc (∏ u : Fin r,
              (if u ∈ U then (Finset.univ : Finset (Fin B)).filter (fun c => decide ((u, c) ∈ S))
                else Finset.univ).card)
            ≤ ∏ u : Fin r, (if u ∈ U then K_p else B) :=
              Finset.prod_le_prod (fun u _ => hpt u)
          _ = (∏ _ ∈ U, K_p) * (∏ _ ∈ (Finset.univ : Finset (Fin r)) \ U, B) := by
              rw [← Finset.prod_sdiff (Finset.subset_univ U), Nat.mul_comm]
              congr 1
              · refine Finset.prod_congr rfl fun u hu => ite_pos_eq hu K_p B
              · refine Finset.prod_congr rfl fun u hu => ite_neg_eq (Finset.mem_sdiff.mp hu).2 K_p B
          _ = K_p ^ (w + 1) * B ^ (r - (w + 1)) := by
              rw [Finset.prod_const, Finset.prod_const, hU_card,
                Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
                hU_card]
      have hbi_le : (badFor S).card ≤ subs.card * (K_p ^ (w + 1) * B ^ (r - (w + 1))) := by
        calc (badFor S).card ≤ (subs.biUnion boxFor).card := Finset.card_le_card hbad_sub
          _ ≤ ∑ U ∈ subs, (boxFor U).card := Finset.card_biUnion_le
          _ ≤ ∑ _ ∈ subs, (K_p ^ (w + 1) * B ^ (r - (w + 1))) := Finset.sum_le_sum hbox_card
          _ = subs.card * (K_p ^ (w + 1) * B ^ (r - (w + 1))) := by
              rw [Finset.sum_const, Nat.nsmul_eq_mul]
      have hsubs_card : subs.card ≤ (r + 1) ^ (w + 1) := by
        dsimp only [subs]
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact Nat.le_trans (choose_le_pow_pos r (w + 1) (Nat.succ_pos w))
          (Nat.pow_le_pow_left (Nat.le_succ r) (w + 1))
      have hK_le : K_p ^ (w + 1) ≤ (K_p + 1) ^ (w + 1) :=
        Nat.pow_le_pow_left (Nat.le_succ K_p) (w + 1)
      have hB_def : 8 * (r + 1) * (K_p + 1) = B := rfl
      have h8_pow : 8 ^ (w + 1) * ((r + 1) ^ (w + 1) * (K_p + 1) ^ (w + 1)) = B ^ (w + 1) := by
        rw [← Nat.mul_pow, ← Nat.mul_pow, ← Nat.mul_assoc, hB_def]
      calc 8 ^ (w + 1) * (badFor S).card
          ≤ 8 ^ (w + 1) * (((r + 1) ^ (w + 1)) * ((K_p + 1) ^ (w + 1) * B ^ (r - (w + 1)))) :=
            Nat.mul_le_mul_left _
              (Nat.le_trans hbi_le
                (Nat.mul_le_mul hsubs_card (Nat.mul_le_mul_right _ hK_le)))
        _ = (8 ^ (w + 1) * ((r + 1) ^ (w + 1) * (K_p + 1) ^ (w + 1))) * B ^ (r - (w + 1)) := by
            ring
        _ = B ^ (w + 1) * B ^ (r - (w + 1)) := by rw [h8_pow]
        _ = B ^ r := by rw [← Nat.pow_add, Nat.add_sub_of_le hrw]
    · have hemp : badFor S = ∅ := by
        ext cStar
        simp only [badFor, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
          decide_eq_true_eq, not_le]
        intro _
        exact Nat.lt_of_le_of_lt
          (Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange]))
          (Nat.lt_of_not_le hrw)
      rw [hemp, Finset.card_empty, Nat.mul_zero]
      exact Nat.zero_le _
  let anyBad : Finset (Fin r → Fin B) :=
    Univ.filter (fun cStar => Ks.any (fun S =>
      decide (w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).length)))
  have hany_le : 8 ^ (w + 1) * anyBad.card ≤ Ks.length * B ^ r := by
    have haux : ∀ L : List (List (Fin r × Fin B)),
        (∀ S ∈ L, 8 ^ (w + 1) * (badFor S).card ≤ B ^ r) →
        8 ^ (w + 1) * (Univ.filter (fun cStar => L.any (fun S =>
          decide (w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).length)))).card ≤
        L.length * B ^ r := by
      intro L hL
      induction L with
      | nil => simp
      | cons S rest ih =>
          let restSet := Univ.filter (fun cStar => rest.any (fun T =>
            decide (w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ T))).length)))
          have hsub_u : Univ.filter (fun cStar => (S :: rest).any (fun T =>
              decide (w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ T))).length))) ⊆
              badFor S ∪ restSet := by
            intro cStar hc
            obtain ⟨hu, hany⟩ := Finset.mem_filter.mp hc
            rw [List.any_cons, Bool.or_eq_true] at hany
            exact hany.elim
              (fun h1 => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩))
              (fun h2 => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h2⟩))
          have hcard_u : (Univ.filter (fun cStar => (S :: rest).any (fun T =>
              decide (w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ T))).length)))).card ≤
              (badFor S).card + restSet.card :=
            Nat.le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
          have h1 := hL S List.mem_cons_self
          have h2 := ih (fun T hT => hL T (List.mem_cons_of_mem S hT))
          calc 8 ^ (w + 1) * (Univ.filter _).card
              ≤ 8 ^ (w + 1) * ((badFor S).card + restSet.card) := Nat.mul_le_mul_left _ hcard_u
            _ = 8 ^ (w + 1) * (badFor S).card + 8 ^ (w + 1) * restSet.card := Nat.mul_add _ _ _
            _ ≤ B ^ r + rest.length * B ^ r := Nat.add_le_add h1 h2
            _ = (S :: rest).length * B ^ r := by rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact haux Ks hbad_single
  have h2w_lt_8w : 2 ^ w < 8 ^ (w + 1) := by
    calc 2 ^ w ≤ 8 ^ w := Nat.pow_le_pow_left (by decide : 2 ≤ 8) w
      _ < 8 ^ w * 8 := Nat.lt_mul_of_div_lt (by have := Nat.one_le_pow w 8 (by decide); omega) (by decide)
      _ = 8 ^ (w + 1) := (Nat.pow_succ 8 w).symm
  have hBr_pos : 0 < B ^ r := Nat.pow_pos hB_pos
  have hany_lt_univ : anyBad.card < Univ.card := by
    rw [hUniv_card]
    by_contra hge
    have hle_Br : B ^ r ≤ anyBad.card := Nat.le_of_not_lt hge
    have h1 : 8 ^ (w + 1) * B ^ r ≤ 8 ^ (w + 1) * anyBad.card := Nat.mul_le_mul_left _ hle_Br
    have h2 : Ks.length * B ^ r ≤ 2 ^ w * B ^ r := Nat.mul_le_mul_right _ hKs_len
    have h3 : 2 ^ w * B ^ r < 8 ^ (w + 1) * B ^ r := Nat.mul_lt_mul_of_pos_right h2w_lt_8w hBr_pos
    omega
  obtain ⟨cStar, _, hnot_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hany_lt_univ
  refine ⟨cStar, fun S hS => ?_⟩
  by_contra hgt
  change ¬ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).length ≤ w at hgt
  have hge : w + 1 ≤ ((List.finRange r).filter (fun u => decide ((u, cStar u) ∈ S))).length := by omega
  apply hnot_bad
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ cStar, List.any_eq_true.mpr ⟨S, hS, decide_eq_true hge⟩⟩

end PNP.ResKGarlikPluckingCore
