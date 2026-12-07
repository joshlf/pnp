/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RRefReflectionCore
import PNP.RRefWidthLowerBound
import PNP.ResKCoreAndHierarchy
import PNP.ResKSwitchingCore
import PNP.ResKGarlikFormulaAndUB
import PNP.ResKGarlikPluckingCore

/-!
# Garlík Parity-Constrained Restriction & Exponential `Res(k)` Lower Bound (`ResKGarlikRRefLB`)

Proves Michal Garlík's (*CCC 2024* / `arXiv:2003.10230`) unconditional exponential `Res(k)` size
lower bound `garlikRRefK_unsat_exp_lb` on the multi-copy `(k + 1)`-XOR relativized reflection
formula `garlikRRefKCNF F w k` whenever `F : CNF n` is unsatisfiable:

- **Section 1 (Parity-Constrained Restriction `mcRho` & `(k + 1)`-XOR Petal Survival):**
  Constructs the parity-constrained random restriction `mcRho c* b` over `b ∈ Finset.range (2 ^ M)`,
  proves exact projection of `multiCopyRefCNF F r B k` onto `refCNF F r`
  (`restrictRenameMCClause_mem_refCNF`), proves `k`-wise petal survival via explicit two-pass pivot
  repair (`fixPetalBits` & `fiber_fail_step`), and extracts a simultaneous bitmask `b₀`
  (`exists_good_coin_mask`) preserving semantic equivalence across all plucked kernels.
- **Section 2 (Index-Width `DAGRes` Simulation & Exponential `Res(k)` Lower Bound):**
  Simulates the restricted `Res(k)` refutation by an index-width-bounded `DAGResProof (refCNF F r)`
  of index-width at most `3 * w + 2 < garlikRefW w k`, contradicting
  `RRefWidthLowerBound.ref_unsat_index_width_lower_bound` to establish `garlikRRefK_unsat_exp_lb`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.ResKGarlikRRefLB

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.DAGResolutionWidthSize
open PNP.RRefReflectionCore
open PNP.RRefWidthLowerBound
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations (xorBlockClauses xorBlockClauses_spec)
open PNP.ResKGarlikFormulaAndUB
open PNP.ResKGarlikPluckingCore

private theorem ite_pos_eq {α : Type} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun hn => absurd h hn

private theorem ite_neg_eq {α : Type} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp => absurd hp h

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

private theorem memBool_iff_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, heq⟩ => (of_decide_eq_true heq) ▸ hy, fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

/-! ## Section 1: Parity-Constrained Restriction `mcRho` & `(k + 1)`-XOR Petal Survival -/

private def ofBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | M + 1, f => (if f 0 then 1 else 0) + 2 * ofBits M (fun i => f (i + 1))

private theorem ofBits_lt : ∀ (M : Nat) (f : Nat → Bool), ofBits M f < 2 ^ M
  | 0, _ => Nat.zero_lt_one
  | M + 1, f => by
      dsimp only [ofBits]
      have ih := ofBits_lt M (fun i => f (i + 1))
      rw [Nat.pow_succ]
      cases f 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem testBit_ofBits :
    ∀ (M : Nat) (f : Nat → Bool) {i : Nat}, i < M → (ofBits M f).testBit i = f i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | M + 1, f, 0, _ => by
      dsimp only [ofBits]
      cases f 0 <;> simp [Nat.testBit, Nat.add_mod]
  | M + 1, f, i + 1, hi => by
      dsimp only [ofBits]
      have ih := testBit_ofBits M (fun j => f (j + 1)) (Nat.lt_of_succ_lt_succ hi)
      let q := ofBits M (fun j => f (j + 1))
      have hdiv : ((if f 0 then 1 else 0) + 2 * q) / 2 ^ (i + 1) = q / 2 ^ i := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
        have hd2 : ((if f 0 then 1 else 0) + 2 * q) / 2 = q := by
          cases f 0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        rw [hd2]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow] at ih ⊢
      rwa [hdiv]

private theorem eq_of_testBit_lt :
    ∀ {M a b : Nat}, a < 2 ^ M → b < 2 ^ M →
      (∀ i < M, a.testBit i = b.testBit i) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | M + 1, a, b, ha, hb, hbits => by
      rw [Nat.pow_succ] at ha hb
      have ha2 : a / 2 < 2 ^ M := by omega
      have hb2 : b / 2 < 2 ^ M := by omega
      have h0 := hbits 0 (Nat.succ_pos M)
      have hmod : a % 2 = b % 2 := by
        simp only [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two] at h0
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
          rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1 <;>
          simp_all
      have hdiv_eq : a / 2 = b / 2 :=
        eq_of_testBit_lt ha2 hb2 fun i hi => by
          have hs := hbits (i + 1) (Nat.succ_lt_succ hi)
          have hta : a.testBit (i + 1) = (a / 2).testBit i := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ,
              Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          have htb : b.testBit (i + 1) = (b / 2).testBit i := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ,
              Nat.mul_comm (2 ^ i) 2, ← Nat.div_div_eq_div_mul]
          rwa [← hta, ← htb]
      have hdma := Nat.div_add_mod a 2
      have hdmb := Nat.div_add_mod b 2
      omega

/-- Parity-constrained partial restriction `mcRho cStar b` leaving active payload variables free
and assigning `(k + 1)`-XOR share blocks to exact parities `c = cStar u` and `cStar u ≤ c`. -/
def mcRho {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (v : Fin (multiCopyVarCount n m r B k)) : Option Bool :=
  match decodeMCSym v with
  | .payload c x =>
      if c = cStar (refMentionIndex x) then none else some (b.testBit v.val)
  | .pShare u c q =>
      if q.val < k then some (b.testBit (mcPVar (n := n) (m := m) u c q).val)
      else some ((List.finRange k).foldl
        (fun acc (j : Fin k) =>
          xor acc (b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
        (decide (c = cStar u)))
  | .cpShare u c q =>
      if q.val < k then some (b.testBit (mcCPVar (n := n) (m := m) u c q).val)
      else some ((List.finRange k).foldl
        (fun acc (j : Fin k) =>
          xor acc (b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
        (decide ((cStar u).val ≤ c.val)))

/-- Active-copy variable projection mapping `mcPayloadVar (cStar (refMentionIndex x)) x` to `x`. -/
def mcRen {n m r B k : Nat} (cStar : Fin r → Fin B)
    (v : Fin (multiCopyVarCount n m r B k)) : Option (Fin (refVarCount n m r)) :=
  match decodeMCSym v with
  | .payload c x => if c = cStar (refMentionIndex x) then some x else none
  | _ => none

/-- Full assignment on `multiCopyVarCount n m r B k` patching `mcRho cStar b` with `β`. -/
def mcPatchAssign {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (β : Assignment (refVarCount n m r)) : Assignment (multiCopyVarCount n m r B k) :=
  fun v =>
    match mcRho cStar b v with
    | some bit => bit
    | none =>
        match mcRen cStar v with
        | some x => β x
        | none => false

private theorem mcRho_owner_invariant {n m r B k : Nat} (cStar : Fin r → Fin B)
    {b₁ b₂ : Nat} {v : Fin (multiCopyVarCount n m r B k)}
    (hbits : ∀ w : Fin (multiCopyVarCount n m r B k),
      mcVarOwner w = mcVarOwner v → b₁.testBit w.val = b₂.testBit w.val) :
    mcRho cStar b₁ v = mcRho cStar b₂ v := by
  dsimp only [mcRho, mcVarOwner] at hbits ⊢
  cases hsym : decodeMCSym v with
  | payload c x =>
      dsimp only at hbits ⊢
      by_cases hc : c = cStar (refMentionIndex x)
      · rw [ite_pos_eq hc, ite_pos_eq hc]
      · rw [ite_neg_eq hc, ite_neg_eq hc]
        congr 1
        exact hbits v (by rw [hsym])
  | pShare u c q =>
      dsimp only at hbits ⊢
      have ho : ∀ q' : Fin (k + 1),
          b₁.testBit (mcPVar (n := n) (m := m) (B := B) u c q').val =
          b₂.testBit (mcPVar (n := n) (m := m) (B := B) u c q').val := fun q' =>
        hbits (mcPVar u c q') (by
          rw [hsym, show mcPVar (n := n) (m := m) (B := B) u c q' =
            encodeMCSym (.pShare u c q') from rfl, decodeMCSym_encodeMCSym])
      by_cases hq : q.val < k
      · rw [ite_pos_eq hq, ite_pos_eq hq, ho q]
      · rw [ite_neg_eq hq, ite_neg_eq hq]
        congr 1
        have hfold : ∀ (js : List (Fin k)) (init : Bool),
            js.foldl (fun acc j =>
              xor acc (b₁.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val)) init =
            js.foldl (fun acc j =>
              xor acc (b₂.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val)) init := by
          intro js
          induction js with
          | nil => intro init; rfl
          | cons j js' ih =>
              intro init
              simp only [List.foldl_cons, ho j.castSucc]
              exact ih _
        exact hfold (List.finRange k) _
  | cpShare u c q =>
      dsimp only at hbits ⊢
      have ho : ∀ q' : Fin (k + 1),
          b₁.testBit (mcCPVar (n := n) (m := m) (B := B) u c q').val =
          b₂.testBit (mcCPVar (n := n) (m := m) (B := B) u c q').val := fun q' =>
        hbits (mcCPVar u c q') (by
          rw [hsym, show mcCPVar (n := n) (m := m) (B := B) u c q' =
            encodeMCSym (.cpShare u c q') from rfl, decodeMCSym_encodeMCSym])
      by_cases hq : q.val < k
      · rw [ite_pos_eq hq, ite_pos_eq hq, ho q]
      · rw [ite_neg_eq hq, ite_neg_eq hq]
        congr 1
        have hfold : ∀ (js : List (Fin k)) (init : Bool),
            js.foldl (fun acc j =>
              xor acc (b₁.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val)) init =
            js.foldl (fun acc j =>
              xor acc (b₂.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val)) init := by
          intro js
          induction js with
          | nil => intro init; rfl
          | cons j js' ih =>
              intro init
              simp only [List.foldl_cons, ho j.castSucc]
              exact ih _
        exact hfold (List.finRange k) _

private theorem foldl_xor_init {α : Type} (f : α → Bool) :
    ∀ (xs : List α) (init : Bool),
      xs.foldl (fun acc x => xor acc (f x)) init =
      xor init (xs.foldl (fun acc x => xor acc (f x)) false)
  | [], init => by simp
  | x :: xs, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init f xs (xor init (f x)), foldl_xor_init f xs (f x)]
      cases init <;> cases f x <;> cases xs.foldl (fun acc y => xor acc (f y)) false <;> rfl

private theorem mcPatchAssign_pParity {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (β : Assignment (refVarCount n m r)) (u : Fin r) (c : Fin B) :
    (mcPList n m r B k u c).foldl (fun acc z => xor acc (mcPatchAssign cStar b β z)) false =
      decide (c = cStar u) := by
  have hcast : ∀ j : Fin k,
      mcPatchAssign cStar b β (mcPVar u c j.castSucc) =
      b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val := by
    intro j
    dsimp only [mcPatchAssign, mcRho]
    have hd : decodeMCSym (mcPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc) =
        MCSym.pShare u c j.castSucc := decodeMCSym_encodeMCSym (.pShare u c j.castSucc)
    have hj_lt : j.castSucc.val < k := j.isLt
    rw [hd]; dsimp only; rw [ite_pos_eq hj_lt]
  have hlast : mcPatchAssign cStar b β (mcPVar u c (Fin.last k)) =
      (List.finRange k).foldl
        (fun acc (j : Fin k) =>
          xor acc (b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
        (decide (c = cStar u)) := by
    dsimp only [mcPatchAssign, mcRho]
    have hd : decodeMCSym (mcPVar (n := n) (m := m) (B := B) (k := k) u c (Fin.last k)) =
        MCSym.pShare u c (Fin.last k) := decodeMCSym_encodeMCSym (.pShare u c (Fin.last k))
    have hn : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
    rw [hd]; dsimp only; rw [ite_neg_eq hn]
  dsimp only [mcPList]
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpre : ((List.finRange k).map (mcPVar u c ∘ Fin.castSucc)).foldl
      (fun acc z => xor acc (mcPatchAssign cStar b β z)) false =
      (List.finRange k).foldl
        (fun acc (j : Fin k) =>
          xor acc (b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
        false := by
    rw [List.foldl_map]
    have haux : ∀ (js : List (Fin k)) (init : Bool),
        js.foldl (fun acc j =>
          xor acc (mcPatchAssign cStar b β (mcPVar u c j.castSucc))) init =
        js.foldl (fun acc j =>
          xor acc (b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val)) init := by
      intro js
      induction js with
      | nil => intro _; rfl
      | cons j js' ih => intro init; simp only [List.foldl_cons, hcast j]; exact ih _
    exact haux (List.finRange k) false
  rw [hpre, hlast, foldl_xor_init
    (fun j : Fin k => b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val)
    (List.finRange k) (decide (c = cStar u))]
  generalize (List.finRange k).foldl
    (fun acc (j : Fin k) => xor acc (b.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
    false = p_acc
  cases p_acc <;> cases decide (c = cStar u) <;> rfl

private theorem mcPatchAssign_cpParity {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (β : Assignment (refVarCount n m r)) (u : Fin r) (c : Fin B) :
    (mcCPList n m r B k u c).foldl (fun acc z => xor acc (mcPatchAssign cStar b β z)) false =
      decide ((cStar u).val ≤ c.val) := by
  have hcast : ∀ j : Fin k,
      mcPatchAssign cStar b β (mcCPVar u c j.castSucc) =
      b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val := by
    intro j
    dsimp only [mcPatchAssign, mcRho]
    have hd : decodeMCSym (mcCPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc) =
        MCSym.cpShare u c j.castSucc := decodeMCSym_encodeMCSym (.cpShare u c j.castSucc)
    have hj_lt : j.castSucc.val < k := j.isLt
    rw [hd]; dsimp only; rw [ite_pos_eq hj_lt]
  have hlast : mcPatchAssign cStar b β (mcCPVar u c (Fin.last k)) =
      (List.finRange k).foldl
        (fun acc (j : Fin k) =>
          xor acc (b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
        (decide ((cStar u).val ≤ c.val)) := by
    dsimp only [mcPatchAssign, mcRho]
    have hd : decodeMCSym (mcCPVar (n := n) (m := m) (B := B) (k := k) u c (Fin.last k)) =
        MCSym.cpShare u c (Fin.last k) := decodeMCSym_encodeMCSym (.cpShare u c (Fin.last k))
    have hn : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
    rw [hd]; dsimp only; rw [ite_neg_eq hn]
  dsimp only [mcCPList]
  rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hpre : ((List.finRange k).map (mcCPVar u c ∘ Fin.castSucc)).foldl
      (fun acc z => xor acc (mcPatchAssign cStar b β z)) false =
      (List.finRange k).foldl
        (fun acc (j : Fin k) =>
          xor acc (b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
        false := by
    rw [List.foldl_map]
    have haux : ∀ (js : List (Fin k)) (init : Bool),
        js.foldl (fun acc j =>
          xor acc (mcPatchAssign cStar b β (mcCPVar u c j.castSucc))) init =
        js.foldl (fun acc j =>
          xor acc (b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val)) init := by
      intro js
      induction js with
      | nil => intro _; rfl
      | cons j js' ih => intro init; simp only [List.foldl_cons, hcast j]; exact ih _
    exact haux (List.finRange k) false
  rw [hpre, hlast, foldl_xor_init
    (fun j : Fin k => b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val)
    (List.finRange k) (decide ((cStar u).val ≤ c.val))]
  generalize (List.finRange k).foldl
    (fun acc (j : Fin k) => xor acc (b.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
    false = cp_acc
  cases cp_acc <;> cases decide ((cStar u).val ≤ c.val) <;> rfl

/-- Restrict and project a clause of `multiCopyRefCNF F r B k` onto `refVarCount n m r`. -/
def restrictRenameMCClause {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (C : Clause (multiCopyVarCount n m r B k)) : Option (Clause (refVarCount n m r)) :=
  if C.any (fun l => mcRho cStar b l.var == some l.sign) then none
  else some (C.filterMap (fun l => (mcRen cStar l.var).map (fun x => ⟨x, l.sign⟩)))

private theorem mcRho_none_iff_mcRen {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (v : Fin (multiCopyVarCount n m r B k)) :
    (mcRho cStar b v = none ↔ (mcRen cStar v).isSome = true) ∧
    ∀ x, mcRen cStar v = some x → mcRho cStar b v = none := by
  dsimp only [mcRho, mcRen]
  cases decodeMCSym v with
  | payload c x =>
      by_cases hc : c = cStar (refMentionIndex x) <;> simp [hc]
  | pShare u c q =>
      by_cases hq : q.val < k <;> simp [hq]
  | cpShare u c q =>
      by_cases hq : q.val < k <;> simp [hq]

private theorem any_mcRho_of_noPayload_eval {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (β : Assignment (refVarCount n m r)) {G_cl : Clause (multiCopyVarCount n m r B k)}
    (hnop : ∀ l ∈ G_cl, mcRen cStar l.var = none)
    (hev : G_cl.eval (mcPatchAssign cStar b β) = true) :
    G_cl.any (fun l => mcRho cStar b l.var == some l.sign) = true := by
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff G_cl _).mp hev
  cases hρ : mcRho cStar b l.var with
  | none =>
      have his := (mcRho_none_iff_mcRen cStar b l.var).1.mp hρ
      rw [hnop l hl] at his; cases his
  | some bit =>
      dsimp only [Lit.eval, mcPatchAssign] at hle
      rw [hρ] at hle; dsimp only at hle
      have hbs : bit = l.sign := beq_iff_eq.mp hle
      exact List.any_eq_true.mpr ⟨l, hl, by rw [hρ, hbs, beq_self_eq_true]⟩

private theorem restrictRenameMCClause_eval {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (C : Clause (multiCopyVarCount n m r B k)) (β : Assignment (refVarCount n m r)) :
    match restrictRenameMCClause cStar b C with
    | none => C.eval (mcPatchAssign cStar b β) = true
    | some cl' => cl'.eval β = C.eval (mcPatchAssign cStar b β) := by
  dsimp only [restrictRenameMCClause]
  by_cases hs : C.any (fun l => mcRho cStar b l.var == some l.sign) = true
  · rw [ite_pos_eq hs]
    obtain ⟨l, hlC, hls⟩ := List.any_eq_true.mp hs
    have hρ : mcRho cStar b l.var = some l.sign := beq_iff_eq.mp hls
    refine (Clause.eval_eq_true_iff C _).mpr ⟨l, hlC, ?_⟩
    dsimp only [Lit.eval, mcPatchAssign]
    rw [hρ]; cases l.sign <;> rfl
  · have hsf : C.any (fun l => mcRho cStar b l.var == some l.sign) = false :=
      Bool.eq_false_iff.mpr hs
    rw [hsf]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨lt', hlt', hev'⟩
      obtain ⟨l, hlC, hmap⟩ := List.mem_filterMap.mp hlt'
      obtain ⟨x, hren, rfl⟩ := Option.map_eq_some_iff.mp hmap
      have hnone := (mcRho_none_iff_mcRen cStar b l.var).2 x hren
      refine ⟨l, hlC, ?_⟩
      dsimp only [Lit.eval, mcPatchAssign] at hev' ⊢
      rw [hnone, hren]; exact hev'
    · rintro ⟨l, hlC, hev⟩
      cases hρ : mcRho cStar b l.var with
      | some bit =>
          exfalso
          dsimp only [Lit.eval, mcPatchAssign] at hev
          rw [hρ] at hev; dsimp only at hev
          have hbs : bit = l.sign := beq_iff_eq.mp hev
          exact hs (List.any_eq_true.mpr ⟨l, hlC, by rw [hρ, hbs, beq_self_eq_true]⟩)
      | none =>
          obtain ⟨x, hren⟩ := Option.isSome_iff_exists.mp
            ((mcRho_none_iff_mcRen cStar b l.var).1.mp hρ)
          refine ⟨⟨x, l.sign⟩, List.mem_filterMap.mpr ⟨l, hlC, by rw [hren]; rfl⟩, ?_⟩
          dsimp only [Lit.eval, mcPatchAssign] at hev ⊢
          rw [hρ, hren] at hev; exact hev

private theorem xorClause_no_payload {n m r B k : Nat} (cStar : Fin r → Fin B)
    {zs : List (Fin (multiCopyVarCount n m r B k))}
    (hzs : ∀ z ∈ zs, mcRen cStar z = none) {sgn : Bool}
    {g : Clause (multiCopyVarCount n m r B k)} (hg : g ∈ xorBlockClauses zs sgn) :
    ∀ l ∈ g, mcRen cStar l.var = none := by
  induction zs generalizing sgn g with
  | nil =>
      cases sgn
      · simp [xorBlockClauses] at hg
      · simp [xorBlockClauses] at hg; subst hg; intro l hl; cases hl
  | cons z zs' ih =>
      cases zs' with
      | nil =>
          cases sgn <;> simp [xorBlockClauses] at hg <;> subst hg <;>
            intro l hl <;> obtain rfl := List.mem_singleton.mp hl <;> exact hzs z List.mem_cons_self
      | cons z₂ rest =>
          dsimp only [xorBlockClauses] at hg
          rcases List.mem_append.mp hg with hL | hR
          · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hL
            intro l hl
            rcases List.mem_cons.mp hl with rfl | htl
            · exact hzs z List.mem_cons_self
            · exact ih (fun y hy => hzs y (List.mem_cons_of_mem z hy)) hg' l htl
          · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hR
            intro l hl
            rcases List.mem_cons.mp hl with rfl | htl
            · exact hzs z List.mem_cons_self
            · exact ih (fun y hy => hzs y (List.mem_cons_of_mem z hy)) hg' l htl

private theorem mcPList_ren_none {n m r B k : Nat} (cStar : Fin r → Fin B)
    (u : Fin r) (c : Fin B) : ∀ z ∈ mcPList n m r B k u c, mcRen cStar z = none := by
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  dsimp only [mcRen]
  have hd : decodeMCSym (mcPVar (n := n) (m := m) (B := B) (k := k) u c q) = .pShare u c q :=
    decodeMCSym_encodeMCSym (.pShare u c q)
  rw [hd]

private theorem mcCPList_ren_none {n m r B k : Nat} (cStar : Fin r → Fin B)
    (u : Fin r) (c : Fin B) : ∀ z ∈ mcCPList n m r B k u c, mcRen cStar z = none := by
  intro z hz
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hz
  dsimp only [mcRen]
  have hd : decodeMCSym (mcCPVar (n := n) (m := m) (B := B) (k := k) u c q) = .cpShare u c q :=
    decodeMCSym_encodeMCSym (.cpShare u c q)
  rw [hd]

/-- Every clause `C ∈ multiCopyRefCNF F r B k` (`0 < r`, `0 < B`) is either satisfied by
`mcRho cStar b` or projects under `restrictRenameMCClause` to an exact clause of `refCNF F r`. -/
theorem restrictRenameMCClause_mem_refCNF {n : Nat} {F : CNF n} {r B k : Nat}
    (hr : 0 < r) (hB : 0 < B) (cStar : Fin r → Fin B) (b : Nat)
    {C : Clause (multiCopyVarCount n F.length r B k)}
    (hC : C ∈ multiCopyRefCNF F r B k)
    {cl' : Clause (refVarCount n F.length r)}
    (hproj : restrictRenameMCClause cStar b C = some cl') :
    cl' ∈ refCNF F r := by
  let β0 : Assignment (refVarCount n F.length r) := fun _ => false
  dsimp only [restrictRenameMCClause] at hproj
  by_cases hs : C.any (fun l => mcRho cStar b l.var == some l.sign) = true
  · rw [ite_pos_eq hs] at hproj; cases hproj
  · rw [ite_neg_eq hs] at hproj
    injection hproj with hcl'_eq
    dsimp only [multiCopyRefCNF] at hC
    simp only [hr, hB, ↓reduceDIte] at hC
    rcases List.mem_append.mp hC with hrel | hch
    · obtain ⟨cl, hcl_ref, hC_rel⟩ := List.mem_flatMap.mp hrel
      rcases refClauseIndices_mem_refCNF_cases hr hcl_ref with ⟨u, hidx⟩ | ⟨a, u₂, hab, hidx⟩
      · dsimp only [mcRelativizeRefClause] at hC_rel
        rw [hidx] at hC_rel
        obtain ⟨c, _, hc_m⟩ := List.mem_flatMap.mp hC_rel
        obtain ⟨g, hg_m, rfl⟩ := List.mem_map.mp hc_m
        by_cases hca : c = cStar u
        · subst hca
          have hg_drop : g.filterMap
              (fun l => (mcRen cStar l.var).map (fun x => (⟨x, l.sign⟩ : Lit _))) = [] :=
            List.filterMap_eq_nil_iff.mpr fun l hl => by
              rw [xorClause_no_payload cStar (mcPList_ren_none cStar u _) hg_m l hl]; rfl
          have hcl_keep : (cl.map (mcLiftLitSingle (k := k) (cStar u))).filterMap
              (fun l => (mcRen cStar l.var).map (fun x => (⟨x, l.sign⟩ : Lit _))) = cl := by
            have hidx_all : ∀ lt ∈ cl, refMentionIndex lt.var = u := fun lt hlt => by
              have hin : refMentionIndex lt.var ∈ refClauseIndices cl := by
                dsimp only [refClauseIndices]
                exact List.mem_dedup.mpr (List.mem_map.mpr ⟨lt, hlt, rfl⟩)
              rw [hidx] at hin; exact List.mem_singleton.mp hin
            clear * - hidx_all
            induction cl with
            | nil => rfl
            | cons lt lts ih =>
                have hu := hidx_all lt List.mem_cons_self
                rw [List.map_cons, List.filterMap_cons]
                dsimp only [mcLiftLitSingle, mcRen]
                have hd : decodeMCSym (mcPayloadVar (k := k) (cStar u) lt.var) =
                    .payload (cStar u) lt.var :=
                  decodeMCSym_encodeMCSym (.payload (cStar u) lt.var)
                rw [hd]; dsimp only; rw [hu, ite_pos_eq rfl]
                dsimp only [Option.map_some]
                congr 1
                exact ih (fun y hy => hidx_all y (List.mem_cons_of_mem lt hy))
          rw [← hcl'_eq, List.filterMap_append, hg_drop, hcl_keep, List.nil_append]
          exact hcl_ref
        · exfalso
          have hg_ev : g.eval (mcPatchAssign cStar b β0) = true := by
            have hall_ev : (xorBlockClauses (mcPList n F.length r B k u c) false).eval
                (mcPatchAssign cStar b β0) = true := by
              rw [xorBlockClauses_eval, mcPatchAssign_pParity, decide_eq_false hca]; rfl
            exact List.all_eq_true.mp hall_ev g hg_m
          have hgs := any_mcRho_of_noPayload_eval cStar b β0
            (xorClause_no_payload cStar (mcPList_ren_none cStar u c) hg_m) hg_ev
          exact hs (by rw [List.any_append, hgs, Bool.true_or])
      · dsimp only [mcRelativizeRefClause] at hC_rel
        rw [hidx] at hC_rel
        obtain ⟨cc, _, hcc_m⟩ := List.mem_flatMap.mp hC_rel
        obtain ⟨g, hg_m, rfl⟩ := List.mem_map.mp hcc_m
        obtain ⟨ga, hga_m, hgb_map⟩ := List.mem_flatMap.mp hg_m
        obtain ⟨gb, hgb_m, rfl⟩ := List.mem_map.mp hgb_map
        by_cases hcc : cc.1 = cStar a ∧ cc.2 = cStar u₂
        · obtain ⟨hca, hcb⟩ := hcc
          have hga_drop : ga.filterMap
              (fun l => (mcRen cStar l.var).map (fun x => (⟨x, l.sign⟩ : Lit _))) = [] :=
            List.filterMap_eq_nil_iff.mpr fun l hl => by
              rw [xorClause_no_payload cStar (mcPList_ren_none cStar a cc.1) hga_m l hl]; rfl
          have hgb_drop : gb.filterMap
              (fun l => (mcRen cStar l.var).map (fun x => (⟨x, l.sign⟩ : Lit _))) = [] :=
            List.filterMap_eq_nil_iff.mpr fun l hl => by
              rw [xorClause_no_payload cStar (mcPList_ren_none cStar u₂ cc.2) hgb_m l hl]; rfl
          have hcl_keep : (cl.map (mcLiftLitPair (k := k) a cc.1 cc.2)).filterMap
              (fun l => (mcRen cStar l.var).map (fun x => (⟨x, l.sign⟩ : Lit _))) = cl := by
            have hidx_all : ∀ lt ∈ cl, refMentionIndex lt.var = a ∨ refMentionIndex lt.var = u₂ :=
              fun lt hlt => by
                have hin : refMentionIndex lt.var ∈ refClauseIndices cl := by
                  dsimp only [refClauseIndices]
                  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨lt, hlt, rfl⟩)
                rw [hidx] at hin
                rcases List.mem_cons.mp hin with rfl | h2
                · exact Or.inl rfl
                · exact Or.inr (List.mem_singleton.mp h2)
            rw [hca, hcb]
            clear * - hidx_all hab
            induction cl with
            | nil => rfl
            | cons lt lts ih =>
                rw [List.map_cons, List.filterMap_cons]
                dsimp only [mcLiftLitPair, mcRen]
                rcases hidx_all lt List.mem_cons_self with hma | hmb
                · rw [ite_pos_eq hma]
                  have hd : decodeMCSym (mcPayloadVar (k := k) (cStar a) lt.var) =
                      .payload (cStar a) lt.var :=
                    decodeMCSym_encodeMCSym (.payload (cStar a) lt.var)
                  rw [hd]; dsimp only; rw [hma, ite_pos_eq rfl]
                  dsimp only [Option.map_some]
                  congr 1
                  exact ih (fun y hy => hidx_all y (List.mem_cons_of_mem lt hy))
                · rw [ite_neg_eq (by rw [hmb]; exact Ne.symm hab)]
                  have hd : decodeMCSym (mcPayloadVar (k := k) (cStar u₂) lt.var) =
                      .payload (cStar u₂) lt.var :=
                    decodeMCSym_encodeMCSym (.payload (cStar u₂) lt.var)
                  rw [hd]; dsimp only; rw [hmb, ite_pos_eq rfl]
                  dsimp only [Option.map_some]
                  congr 1
                  exact ih (fun y hy => hidx_all y (List.mem_cons_of_mem lt hy))
          rw [← hcl'_eq, List.filterMap_append, List.filterMap_append,
            hga_drop, hgb_drop, hcl_keep, List.nil_append, List.nil_append]
          exact hcl_ref
        · exfalso
          by_cases hca : cc.1 = cStar a
          · have hcb : cc.2 ≠ cStar u₂ := fun h => hcc ⟨hca, h⟩
            have hgb_ev : gb.eval (mcPatchAssign cStar b β0) = true := by
              have hall_ev : (xorBlockClauses (mcPList n F.length r B k u₂ cc.2) false).eval
                  (mcPatchAssign cStar b β0) = true := by
                rw [xorBlockClauses_eval, mcPatchAssign_pParity, decide_eq_false hcb]; rfl
              exact List.all_eq_true.mp hall_ev gb hgb_m
            have hgbs := any_mcRho_of_noPayload_eval cStar b β0
              (xorClause_no_payload cStar (mcPList_ren_none cStar u₂ cc.2) hgb_m) hgb_ev
            exact hs (by rw [List.any_append, List.any_append, hgbs, Bool.or_true, Bool.true_or])
          · have hga_ev : ga.eval (mcPatchAssign cStar b β0) = true := by
              have hall_ev : (xorBlockClauses (mcPList n F.length r B k a cc.1) false).eval
                  (mcPatchAssign cStar b β0) = true := by
                rw [xorBlockClauses_eval, mcPatchAssign_pParity, decide_eq_false hca]; rfl
              exact List.all_eq_true.mp hall_ev ga hga_m
            have hgas := any_mcRho_of_noPayload_eval cStar b β0
              (xorClause_no_payload cStar (mcPList_ren_none cStar a cc.1) hga_m) hga_ev
            exact hs (by rw [List.any_append, List.any_append, hgas, Bool.true_or, Bool.true_or])
    · exfalso
      obtain ⟨u, _, hu_ch⟩ := List.mem_flatMap.mp hch
      dsimp only [mcChainClauses] at hu_ch
      rcases List.mem_append.mp hu_ch with hBS | hT
      · rcases List.mem_append.mp hBS with hB0 | hSt
        · have hev0 : (cnfCartAppend
              (xorBlockClauses (mcCPList n F.length r B k u ⟨0, hB⟩) false)
              (xorBlockClauses (mcPList n F.length r B k u ⟨0, hB⟩) true)).eval
              (mcPatchAssign cStar b β0) = true := by
            rw [cnfCartAppend_eval, xorBlockClauses_eval, xorBlockClauses_eval,
              mcPatchAssign_cpParity, mcPatchAssign_pParity]
            by_cases hc0 : (cStar u).val = 0
            · have hfeq : (⟨0, hB⟩ : Fin B) = cStar u := Fin.ext hc0.symm
              simp [hc0, hfeq]
            · have hgt0 : ¬ ((cStar u).val ≤ 0) := by omega
              simp [hgt0]
          obtain ⟨g1, hg1, hg2_map⟩ := List.mem_flatMap.mp hB0
          obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp hg2_map
          have hC_ev := List.all_eq_true.mp hev0 (g1 ++ g2)
            (List.mem_flatMap.mpr ⟨g1, hg1, List.mem_map_of_mem hg2⟩)
          have hnop : ∀ l ∈ g1 ++ g2, mcRen cStar l.var = none := fun l hl =>
            (List.mem_append.mp hl).elim
              (xorClause_no_payload cStar (mcCPList_ren_none cStar u _) hg1 l)
              (xorClause_no_payload cStar (mcPList_ren_none cStar u _) hg2 l)
          exact hs (any_mcRho_of_noPayload_eval cStar b β0 hnop hC_ev)
        · obtain ⟨c, _, hc_st⟩ := List.mem_flatMap.mp hSt
          by_cases hc1 : c.val + 1 < B
          · rw [dite_eq_left_of_eq_true (eq_true hc1)] at hc_st
            have hev_s : (cnfCartAppend
                (cnfCartAppend
                  (xorBlockClauses (mcCPList n F.length r B k u ⟨c.val + 1, hc1⟩) false)
                  (xorBlockClauses (mcCPList n F.length r B k u c) true))
                (xorBlockClauses (mcPList n F.length r B k u ⟨c.val + 1, hc1⟩) true)).eval
                (mcPatchAssign cStar b β0) = true := by
              rw [cnfCartAppend_eval, cnfCartAppend_eval, xorBlockClauses_eval,
                xorBlockClauses_eval, xorBlockClauses_eval,
                mcPatchAssign_cpParity, mcPatchAssign_cpParity, mcPatchAssign_pParity]
              by_cases hle1 : (cStar u).val ≤ c.val
              · simp [hle1]
              · by_cases heq1 : c.val + 1 = (cStar u).val
                · have hfeq : (⟨c.val + 1, hc1⟩ : Fin B) = cStar u := Fin.ext heq1
                  simp [hfeq]
                · have hnle : ¬ ((cStar u).val ≤ c.val + 1) := by omega
                  simp [hnle]
            obtain ⟨p12, hp12, hg3_map⟩ := List.mem_flatMap.mp hc_st
            obtain ⟨g3, hg3, rfl⟩ := List.mem_map.mp hg3_map
            obtain ⟨g1, hg1, hg2_map⟩ := List.mem_flatMap.mp hp12
            obtain ⟨g2, hg2, rfl⟩ := List.mem_map.mp hg2_map
            have hC_ev := List.all_eq_true.mp hev_s ((g1 ++ g2) ++ g3)
              (List.mem_flatMap.mpr ⟨g1 ++ g2,
                List.mem_flatMap.mpr ⟨g1, hg1, List.mem_map_of_mem hg2⟩,
                List.mem_map_of_mem hg3⟩)
            have hnop : ∀ l ∈ (g1 ++ g2) ++ g3, mcRen cStar l.var = none := fun l hl =>
              (List.mem_append.mp hl).elim
                (fun h12 => (List.mem_append.mp h12).elim
                  (xorClause_no_payload cStar (mcCPList_ren_none cStar u _) hg1 l)
                  (xorClause_no_payload cStar (mcCPList_ren_none cStar u c) hg2 l))
                (xorClause_no_payload cStar (mcPList_ren_none cStar u _) hg3 l)
            exact hs (any_mcRho_of_noPayload_eval cStar b β0 hnop hC_ev)
          · rw [dite_eq_right_of_eq_false (eq_false hc1)] at hc_st; cases hc_st
      · have hev_t : (xorBlockClauses
            (mcCPList n F.length r B k u ⟨B - 1, Nat.sub_lt hB Nat.zero_lt_one⟩) true).eval
            (mcPatchAssign cStar b β0) = true := by
          rw [xorBlockClauses_eval, mcPatchAssign_cpParity]
          have hle_t : (cStar u).val ≤ B - 1 := by have := (cStar u).isLt; omega
          simp [hle_t]
        have hC_ev := List.all_eq_true.mp hev_t C hT
        exact hs (any_mcRho_of_noPayload_eval cStar b β0
          (xorClause_no_payload cStar (mcCPList_ren_none cStar u _) hT) hC_ev)

/-! ### Two-Pass Pivot Witness & Fiber Double-Counting for Inactive Petals -/

private def termSatRho {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (P : ResKTerm (multiCopyVarCount n m r B k)) : Bool :=
  P.all (fun l => mcRho cStar b l.var == some l.sign)

private def isDirectMCVar {n m r B k : Nat} (v : Fin (multiCopyVarCount n m r B k)) : Bool :=
  match decodeMCSym v with
  | .payload _ _ => true
  | .pShare _ _ q => decide (q.val < k)
  | .cpShare _ _ q => decide (q.val < k)

private def pivotMCVar {n m r B k : Nat} (P : ResKTerm (multiCopyVarCount n m r B k))
    (v : Fin (multiCopyVarCount n m r B k)) : Fin (multiCopyVarCount n m r B k) :=
  match decodeMCSym v with
  | .payload _ _ => v
  | .pShare u c q =>
      if q.val < k then v
      else
        match (List.finRange k).find?
            (fun j => !(decide (mcPVar u c j.castSucc ∈ P.map Lit.var))) with
        | some j => mcPVar u c j.castSucc
        | none => v
  | .cpShare u c q =>
      if q.val < k then v
      else
        match (List.finRange k).find?
            (fun j => !(decide (mcCPVar u c j.castSucc ∈ P.map Lit.var))) with
        | some j => mcCPVar u c j.castSucc
        | none => v

private theorem find_unused_share {M k : Nat} (vars : List (Fin M)) (hlen : vars.length ≤ k)
    (emb : Fin k → Fin M) (hemb_inj : ∀ j₁ j₂, emb j₁ = emb j₂ → j₁ = j₂)
    (v_last : Fin M) (hv_in : v_last ∈ vars) (hv_ne : ∀ j : Fin k, emb j ≠ v_last) :
    ∃ j_free : Fin k,
      (List.finRange k).find? (fun j => !(decide (emb j ∈ vars))) = some j_free ∧
      emb j_free ∉ vars := by
  cases hf : (List.finRange k).find? (fun j => !(decide (emb j ∈ vars))) with
  | some j_free =>
      have hp := List.find?_some hf
      exact ⟨j_free, rfl, by intro hm; simp [hm] at hp⟩
  | none =>
      exfalso
      have hall : ∀ j : Fin k, emb j ∈ vars := by
        intro j
        have hfn := List.find?_eq_none.mp hf j (List.mem_finRange j)
        by_contra hnin
        simp [hnin] at hfn
      have hnd_e : ((List.finRange k).map emb).Nodup :=
        (List.nodup_finRange k).map fun j₁ j₂ h => hemb_inj j₁ j₂ h
      have hnd_all : (v_last :: (List.finRange k).map emb).Nodup :=
        List.nodup_cons.mpr ⟨fun hm => by
          obtain ⟨j, _, heq⟩ := List.mem_map.mp hm
          exact hv_ne j heq, hnd_e⟩
      have hsub : ∀ x ∈ v_last :: (List.finRange k).map emb, x ∈ vars := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | htl
        · exact hv_in
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp htl
          exact hall j
      have hle := nodup_sublist_len_le hnd_all hsub
      rw [List.length_cons, List.length_map, List.length_finRange] at hle
      omega

private theorem pivotMCVar_spec {n m r B k : Nat} {cStar : Fin r → Fin B}
    {P : ResKTerm (multiCopyVarCount n m r B k)}
    (hnd : (P.map Lit.var).Nodup) (hlen : P.length ≤ k)
    {l : Lit (multiCopyVarCount n m r B k)} (hl : l ∈ P)
    (hinact : (mcVarOwner l.var).2 ≠ cStar (mcVarOwner l.var).1) :
    mcVarOwner (pivotMCVar P l.var) = mcVarOwner l.var ∧
    (isDirectMCVar l.var = true → pivotMCVar P l.var = l.var) ∧
    (isDirectMCVar l.var = false →
      pivotMCVar P l.var ∉ P.map Lit.var ∧
      ((∃ u c, l.var = mcPVar u c (Fin.last k) ∧
          ∃ j : Fin k, pivotMCVar P l.var = mcPVar u c j.castSucc) ∨
       (∃ u c, l.var = mcCPVar u c (Fin.last k) ∧
          ∃ j : Fin k, pivotMCVar P l.var = mcCPVar u c j.castSucc))) := by
  have hv_in : l.var ∈ P.map Lit.var := List.mem_map_of_mem hl
  have hvars_len : (P.map Lit.var).length ≤ k := by rw [List.length_map]; exact hlen
  dsimp only [pivotMCVar, isDirectMCVar]
  cases hsym : decodeMCSym l.var with
  | payload c x =>
      dsimp only
      exact ⟨rfl, fun _ => rfl, fun hf => by cases hf⟩
  | pShare u c q =>
      dsimp only
      by_cases hq : q.val < k
      · rw [ite_pos_eq hq, decide_eq_true hq]
        exact ⟨rfl, fun _ => rfl, fun hf => by cases hf⟩
      · rw [ite_neg_eq hq, decide_eq_false hq]
        have hq_eq : q = Fin.last k := Fin.ext (by have := q.isLt; dsimp [Fin.last]; omega)
        subst hq_eq
        have hlv_eq : l.var = mcPVar u c (Fin.last k) := by
          have hv_enc := encodeMCSym_decodeMCSym l.var
          rw [hsym] at hv_enc
          exact hv_enc.symm
        obtain ⟨j_free, hfind, hnin⟩ := find_unused_share (P.map Lit.var) hvars_len
          (fun j : Fin k => mcPVar u c j.castSucc)
          (fun j₁ j₂ h => by
            have hi := encodeMCSym_inj (a := .pShare u c j₁.castSucc)
              (b := .pShare u c j₂.castSucc) h
            injection hi with _ _ hqq
            exact Fin.castSucc_inj.mp hqq)
          l.var hv_in
          (fun j h => by
            rw [hlv_eq] at h
            have hi := encodeMCSym_inj (a := .pShare u c j.castSucc)
              (b := .pShare u c (Fin.last k)) h
            injection hi with _ _ hqq
            have hvj : j.val = k := congrArg Fin.val hqq
            exact Nat.ne_of_lt j.isLt hvj)
        rw [hfind]
        dsimp only
        refine ⟨?_, Bool.noConfusion, fun _ => ⟨hnin, Or.inl ⟨u, c, hlv_eq, j_free, rfl⟩⟩⟩
        dsimp only [mcVarOwner]
        rw [hsym, show mcPVar (n := n) (m := m) (B := B) u c j_free.castSucc =
          encodeMCSym (.pShare u c j_free.castSucc) from rfl, decodeMCSym_encodeMCSym]
  | cpShare u c q =>
      dsimp only
      by_cases hq : q.val < k
      · rw [ite_pos_eq hq, decide_eq_true hq]
        exact ⟨rfl, fun _ => rfl, fun hf => by cases hf⟩
      · rw [ite_neg_eq hq, decide_eq_false hq]
        have hq_eq : q = Fin.last k := Fin.ext (by have := q.isLt; dsimp [Fin.last]; omega)
        subst hq_eq
        have hlv_eq : l.var = mcCPVar u c (Fin.last k) := by
          have hv_enc := encodeMCSym_decodeMCSym l.var
          rw [hsym] at hv_enc
          exact hv_enc.symm
        obtain ⟨j_free, hfind, hnin⟩ := find_unused_share (P.map Lit.var) hvars_len
          (fun j : Fin k => mcCPVar u c j.castSucc)
          (fun j₁ j₂ h => by
            have hi := encodeMCSym_inj (a := .cpShare u c j₁.castSucc)
              (b := .cpShare u c j₂.castSucc) h
            injection hi with _ _ hqq
            exact Fin.castSucc_inj.mp hqq)
          l.var hv_in
          (fun j h => by
            rw [hlv_eq] at h
            have hi := encodeMCSym_inj (a := .cpShare u c j.castSucc)
              (b := .cpShare u c (Fin.last k)) h
            injection hi with _ _ hqq
            have hvj : j.val = k := congrArg Fin.val hqq
            exact Nat.ne_of_lt j.isLt hvj)
        rw [hfind]
        dsimp only
        refine ⟨?_, Bool.noConfusion, fun _ => ⟨hnin, Or.inr ⟨u, c, hlv_eq, j_free, rfl⟩⟩⟩
        dsimp only [mcVarOwner]
        rw [hsym, show mcCPVar (n := n) (m := m) (B := B) u c j_free.castSucc =
          encodeMCSym (.cpShare u c j_free.castSucc) from rfl, decodeMCSym_encodeMCSym]

private theorem foldl_xor_flip_one {k : Nat} (f₁ f₂ : Fin k → Bool) (j₀ : Fin k) (d : Bool)
    (h_eq : ∀ j : Fin k, j ≠ j₀ → f₂ j = f₁ j)
    (h_flip : f₂ j₀ = xor (f₁ j₀) d) :
    ∀ (js : List (Fin k)) (hnd : js.Nodup) (hj₀ : j₀ ∈ js) (init : Bool),
      js.foldl (fun acc j => xor acc (f₂ j)) init =
      xor (js.foldl (fun acc j => xor acc (f₁ j)) init) d := by
  intro js
  induction js with
  | nil => intro _ hj; cases hj
  | cons j js' ih =>
      intro hnd hj₀ init
      obtain ⟨hj_nin, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hj₀ with rfl | htl
      · simp only [List.foldl_cons, h_flip]
        have hrest : ∀ (xs : List (Fin k)) (hxs : ∀ x ∈ xs, x ≠ j₀) (a₁ a₂ : Bool),
            a₂ = xor a₁ d →
            xs.foldl (fun acc x => xor acc (f₂ x)) a₂ =
            xor (xs.foldl (fun acc x => xor acc (f₁ x)) a₁) d := by
          intro xs
          induction xs with
          | nil => intro _ a₁ a₂ ha; exact ha
          | cons x xs'' ihx =>
              intro hxs a₁ a₂ ha
              simp only [List.foldl_cons, h_eq x (hxs x List.mem_cons_self)]
              refine ihx (fun y hy => hxs y (List.mem_cons_of_mem x hy)) _ _ ?_
              rw [ha]; cases a₁ <;> cases d <;> cases f₁ x <;> rfl
        refine hrest js' (fun x hx heq => hj_nin (heq ▸ hx)) _ _ ?_
        cases init <;> cases f₁ j₀ <;> cases d <;> rfl
      · have hne : j ≠ j₀ := fun heq => hj_nin (heq ▸ htl)
        simp only [List.foldl_cons, h_eq j hne]
        exact ih hnd' htl (xor init (f₁ j))

private def fixPetalPass1 {n m r B k : Nat} (P : ResKTerm (multiCopyVarCount n m r B k))
    (b : Nat) : Nat :=
  ofBits (multiCopyVarCount n m r B k) fun idx =>
    match P.find? (fun l => isDirectMCVar l.var && decide (l.var.val = idx)) with
    | some l => l.sign
    | none => b.testBit idx

private def fixPetalBits {n m r B k : Nat} (cStar : Fin r → Fin B)
    (P : ResKTerm (multiCopyVarCount n m r B k)) (b : Nat) : Nat :=
  let b₁ := fixPetalPass1 P b
  ofBits (multiCopyVarCount n m r B k) fun idx =>
    match P.find? (fun l => !(isDirectMCVar l.var) &&
        decide ((pivotMCVar P l.var).val = idx)) with
    | some l =>
        xor (b₁.testBit idx) (xor ((mcRho cStar b₁ l.var).getD false) l.sign)
    | none => b₁.testBit idx

private theorem inactive_petal_witness {n m r B k : Nat} (cStar : Fin r → Fin B)
    (P : ResKTerm (multiCopyVarCount n m r B k))
    (hnd : (P.map Lit.var).Nodup) (hlen : P.length ≤ k)
    (hinact : ∀ l ∈ P, (mcVarOwner l.var).2 ≠ cStar (mcVarOwner l.var).1) :
    let M := multiCopyVarCount n m r B k
    let I_P := (P.map (fun l => (pivotMCVar P l.var).val)).dedup
    I_P.Nodup ∧
    I_P.length ≤ k ∧
    (∀ idx ∈ I_P, ∃ h : idx < M, mcVarOwner ⟨idx, h⟩ ∈ termPairList P) ∧
    (∀ b : Nat,
      fixPetalBits cStar P b < 2 ^ M ∧
      (∀ idx < M, idx ∉ I_P → (fixPetalBits cStar P b).testBit idx = b.testBit idx) ∧
      termSatRho cStar (fixPetalBits cStar P b) P = true) := by
  let M := multiCopyVarCount n m r B k
  let I_P := (P.map (fun l => (pivotMCVar P l.var).val)).dedup
  have hinj_lit : ∀ l₁ ∈ P, ∀ l₂ ∈ P, l₁.var = l₂.var → l₁ = l₂ := by
    clear * - hnd
    induction P with
    | nil => intro a ha; cases ha
    | cons x xs ih =>
        obtain ⟨hx_nin, hnd'⟩ := List.nodup_cons.mp hnd
        intro a ha b hb heq
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · exact False.elim (hx_nin (heq ▸ List.mem_map_of_mem hb'))
        · exact False.elim (hx_nin (heq.symm ▸ List.mem_map_of_mem ha'))
        · exact ih hnd' a ha' b hb' heq
  refine ⟨List.nodup_dedup _,
    Nat.le_trans (List.Sublist.length_le (List.dedup_sublist _))
      (by rw [List.length_map]; exact hlen),
    fun idx hidx => ?_,
    fun b => ?_⟩
  · obtain ⟨l, hlP, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hidx)
    refine ⟨(pivotMCVar P l.var).isLt, ?_⟩
    have ho := (pivotMCVar_spec (cStar := cStar) hnd hlen hlP (hinact l hlP)).1
    have heta : (⟨(pivotMCVar P l.var).val, (pivotMCVar P l.var).isLt⟩ : Fin M) =
        pivotMCVar P l.var := Fin.eta _ _
    rw [heta, ho]
    exact (termPairList_spec P).2.2.2 _ |>.mpr ⟨l, hlP, rfl⟩
  · let b₁ := fixPetalPass1 P b
    let b₂ := fixPetalBits cStar P b
    change b₂ < 2 ^ M ∧
      (∀ idx < M, idx ∉ I_P → b₂.testBit idx = b.testBit idx) ∧
      termSatRho cStar b₂ P = true
    refine ⟨by dsimp only [b₂, fixPetalBits]; exact ofBits_lt M _,
      fun idx hidx_lt hnin => ?_, ?_⟩
    · dsimp only [b₂, fixPetalBits]
      rw [testBit_ofBits M _ hidx_lt]
      have hf2 : P.find? (fun l => !(isDirectMCVar l.var) &&
          decide ((pivotMCVar P l.var).val = idx)) = none :=
        List.find?_eq_none.mpr fun l hlP => by
          intro hcond
          rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
          exact hnin (List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hlP, hcond.2⟩))
      rw [hf2]
      dsimp only [b₁, fixPetalPass1]
      rw [testBit_ofBits M _ hidx_lt]
      have hf1 : P.find? (fun l => isDirectMCVar l.var && decide (l.var.val = idx)) = none :=
        List.find?_eq_none.mpr fun l hlP => by
          intro hcond
          rw [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hpv := (pivotMCVar_spec (cStar := cStar) hnd hlen hlP (hinact l hlP)).2.1 hcond.1
          exact hnin (List.mem_dedup.mpr (List.mem_map.mpr ⟨l, hlP, by rw [hpv, hcond.2]⟩))
      rw [hf1]
    · refine List.all_eq_true.mpr fun l₀ hl₀ => ?_
      have hsp₀ := pivotMCVar_spec (cStar := cStar) hnd hlen hl₀ (hinact l₀ hl₀)
      cases hdir : isDirectMCVar l₀.var with
      | true =>
          -- Direct variable: Pass 1 sets bit `l₀.var.val = l₀.sign`, Pass 2 leaves it untouched
          have hb₂_eq : b₂.testBit l₀.var.val = l₀.sign := by
            dsimp only [b₂, fixPetalBits]
            rw [testBit_ofBits M _ l₀.var.isLt]
            have hf2_none : P.find? (fun l => !(isDirectMCVar l.var) &&
                decide ((pivotMCVar P l.var).val = l₀.var.val)) = none :=
              List.find?_eq_none.mpr fun l hlP hcond => by
                rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
                have hpv_nin := ((pivotMCVar_spec (cStar := cStar) hnd hlen hlP
                  (hinact l hlP)).2.2 hcond.1).1
                have hpv_eq : pivotMCVar P l.var = l₀.var := Fin.ext hcond.2
                exact hpv_nin (hpv_eq ▸ List.mem_map_of_mem hl₀)
            rw [hf2_none]
            dsimp only [fixPetalPass1]
            rw [testBit_ofBits M _ l₀.var.isLt]
            cases hf1 : P.find? (fun l => isDirectMCVar l.var &&
                decide (l.var.val = l₀.var.val)) with
            | none =>
                exfalso
                have hfn := List.find?_eq_none.mp hf1 l₀ hl₀
                simp [hdir] at hfn
            | some l' =>
                have hl'_mem := List.mem_of_find?_eq_some hf1
                have hl'_cond := List.find?_some hf1
                rw [Bool.and_eq_true, decide_eq_true_eq] at hl'_cond
                have heq_l : l' = l₀ := hinj_lit l' hl'_mem l₀ hl₀ (Fin.ext hl'_cond.2)
                rw [heq_l]
          -- Evaluate mcRho cStar b₂ l₀.var
          dsimp only [isDirectMCVar] at hdir
          dsimp only [mcRho]
          cases hsym : decodeMCSym l₀.var with
          | payload c x =>
              dsimp only
              have hne_c : c ≠ cStar (refMentionIndex x) := by
                have hin := hinact l₀ hl₀
                dsimp only [mcVarOwner] at hin
                rwa [hsym] at hin
              rw [ite_neg_eq hne_c, hb₂_eq, beq_self_eq_true]
          | pShare u c q =>
              rw [hsym] at hdir
              dsimp only at hdir ⊢
              have hq : q.val < k := of_decide_eq_true hdir
              have hvp : mcPVar (n := n) (m := m) (B := B) (k := k) u c q = l₀.var := by
                have hv_enc := encodeMCSym_decodeMCSym l₀.var
                rwa [hsym] at hv_enc
              rw [ite_pos_eq hq, hvp, hb₂_eq, beq_self_eq_true]
          | cpShare u c q =>
              rw [hsym] at hdir
              dsimp only at hdir ⊢
              have hq : q.val < k := of_decide_eq_true hdir
              have hvc : mcCPVar (n := n) (m := m) (B := B) (k := k) u c q = l₀.var := by
                have hv_enc := encodeMCSym_decodeMCSym l₀.var
                rwa [hsym] at hv_enc
              rw [ite_pos_eq hq, hvc, hb₂_eq, beq_self_eq_true]
      | false =>
          obtain ⟨hpv_nin, hcases⟩ := hsp₀.2.2 hdir
          rcases hcases with ⟨u, c, hlv_eq, j₀, hpv_eq⟩ | ⟨u, c, hlv_eq, j₀, hpv_eq⟩
          · -- pShare at Fin.last k: ONLY j₀ changes among mcPVar u c j.castSucc
            have hcur : mcRho cStar b₁ l₀.var =
                some ((List.finRange k).foldl
                  (fun acc (j : Fin k) =>
                    xor acc (b₁.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
                  (decide (c = cStar u))) := by
              rw [hlv_eq]; dsimp only [mcRho]
              have hd : decodeMCSym (mcPVar (n := n) (m := m) (B := B) u c (Fin.last k)) =
                  .pShare u c (Fin.last k) := decodeMCSym_encodeMCSym (.pShare u c (Fin.last k))
              have hn_last : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
              rw [hd]; dsimp only; rw [ite_neg_eq hn_last]
            have hj_other : ∀ j : Fin k, j ≠ j₀ →
                b₂.testBit (mcPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc).val =
                b₁.testBit (mcPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc).val := by
              intro j hj_ne
              dsimp only [b₂, fixPetalBits, b₁]
              rw [testBit_ofBits M _ (mcPVar u c j.castSucc).isLt]
              have hfn : P.find? (fun l => !(isDirectMCVar l.var) &&
                  decide ((pivotMCVar P l.var).val =
                    (mcPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc).val)) = none :=
                List.find?_eq_none.mpr fun l hlP hcond => by
                  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
                  have hsp_l := (pivotMCVar_spec (cStar := cStar) hnd hlen hlP
                    (hinact l hlP)).2.2 hcond.1
                  rcases hsp_l.2 with ⟨u', c', hlv', j', hpv'⟩ | ⟨u', c', _, j', hpv'⟩
                  · have heq_pv : mcPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcPVar u c j.castSucc := Fin.ext (hpv' ▸ hcond.2)
                    have hi := encodeMCSym_inj (a := .pShare u' c' j'.castSucc)
                      (b := .pShare u c j.castSucc) heq_pv
                    injection hi with huu hcc hjj
                    subst huu hcc
                    have hl_eq : l = l₀ := hinj_lit l hlP l₀ hl₀ (hlv'.trans hlv_eq.symm)
                    subst hl_eq
                    have hj'_eq : j₀ = j := by
                      have h1 : mcPVar (n := n) (m := m) (B := B) (k := k) u' c' j₀.castSucc =
                          mcPVar u' c' j.castSucc := hpv_eq ▸ Fin.ext hcond.2
                      have hi2 := encodeMCSym_inj (a := .pShare u' c' j₀.castSucc)
                        (b := .pShare u' c' j.castSucc) h1
                      injection hi2 with _ _ h2
                      exact Fin.castSucc_inj.mp h2
                    exact hj_ne hj'_eq.symm
                  · have heq_pv : mcCPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcPVar u c j.castSucc := Fin.ext (hpv' ▸ hcond.2)
                    have hi := encodeMCSym_inj (a := .cpShare u' c' j'.castSucc)
                      (b := .pShare u c j.castSucc) heq_pv
                    cases hi
              rw [hfn]
            have hj_flip :
                b₂.testBit (mcPVar (n := n) (m := m) (B := B) (k := k) u c j₀.castSucc).val =
                xor (b₁.testBit (mcPVar (n := n) (m := m) (B := B) (k := k) u c j₀.castSucc).val)
                  (xor ((mcRho cStar b₁ l₀.var).getD false) l₀.sign) := by
              rw [← hpv_eq]
              dsimp only [b₂, fixPetalBits, b₁]
              rw [testBit_ofBits M _ (pivotMCVar P l₀.var).isLt]
              cases hfn : P.find? (fun l => !(isDirectMCVar l.var) &&
                  decide ((pivotMCVar P l.var).val = (pivotMCVar P l₀.var).val)) with
              | none =>
                  exfalso
                  have h0 := List.find?_eq_none.mp hfn l₀ hl₀
                  simp [hdir] at h0
              | some l' =>
                  have hl'_mem := List.mem_of_find?_eq_some hfn
                  have hl'_cond := List.find?_some hfn
                  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl'_cond
                  have hsp_l' := (pivotMCVar_spec (cStar := cStar) hnd hlen hl'_mem
                    (hinact l' hl'_mem)).2.2 hl'_cond.1
                  rcases hsp_l'.2 with ⟨u', c', hlv', j', hpv'⟩ | ⟨u', c', _, j', hpv'⟩
                  · have heq_pv : mcPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcPVar u c j₀.castSucc := Fin.ext (hpv' ▸ hpv_eq ▸ hl'_cond.2)
                    have hi := encodeMCSym_inj (a := .pShare u' c' j'.castSucc)
                      (b := .pShare u c j₀.castSucc) heq_pv
                    injection hi with huu hcc _
                    subst huu hcc
                    have hl'_eq : l' = l₀ := hinj_lit l' hl'_mem l₀ hl₀ (hlv'.trans hlv_eq.symm)
                    rw [hl'_eq]
                  · have heq_pv : mcCPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcPVar u c j₀.castSucc := Fin.ext (hpv' ▸ hpv_eq ▸ hl'_cond.2)
                    cases encodeMCSym_inj (a := .cpShare u' c' j'.castSucc)
                      (b := .pShare u c j₀.castSucc) heq_pv
            have hnew : mcRho cStar b₂ l₀.var = some l₀.sign := by
              rw [hlv_eq]; dsimp only [mcRho]
              have hd : decodeMCSym (mcPVar (n := n) (m := m) (B := B) u c (Fin.last k)) =
                  .pShare u c (Fin.last k) := decodeMCSym_encodeMCSym (.pShare u c (Fin.last k))
              have hn_last : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
              rw [hd]; dsimp only; rw [ite_neg_eq hn_last]
              have hfl := foldl_xor_flip_one
                (fun j => b₁.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val)
                (fun j => b₂.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val)
                j₀ (xor ((mcRho cStar b₁ l₀.var).getD false) l₀.sign)
                hj_other hj_flip (List.finRange k) (List.nodup_finRange k)
                (List.mem_finRange j₀) (decide (c = cStar u))
              rw [hfl, hcur, Option.getD_some]
              congr 1
              cases (List.finRange k).foldl
                (fun acc (j : Fin k) =>
                  xor acc (b₁.testBit (mcPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
                (decide (c = cStar u)) <;> cases l₀.sign <;> rfl
            rw [hnew, beq_self_eq_true]
          · -- cpShare at Fin.last k: symmetric
            have hcur : mcRho cStar b₁ l₀.var =
                some ((List.finRange k).foldl
                  (fun acc (j : Fin k) =>
                    xor acc (b₁.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
                  (decide ((cStar u).val ≤ c.val))) := by
              rw [hlv_eq]; dsimp only [mcRho]
              have hd : decodeMCSym (mcCPVar (n := n) (m := m) (B := B) u c (Fin.last k)) =
                  .cpShare u c (Fin.last k) := decodeMCSym_encodeMCSym (.cpShare u c (Fin.last k))
              have hn_last : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
              rw [hd]; dsimp only; rw [ite_neg_eq hn_last]
            have hj_other : ∀ j : Fin k, j ≠ j₀ →
                b₂.testBit (mcCPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc).val =
                b₁.testBit (mcCPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc).val := by
              intro j hj_ne
              dsimp only [b₂, fixPetalBits, b₁]
              rw [testBit_ofBits M _ (mcCPVar u c j.castSucc).isLt]
              have hfn : P.find? (fun l => !(isDirectMCVar l.var) &&
                  decide ((pivotMCVar P l.var).val =
                    (mcCPVar (n := n) (m := m) (B := B) (k := k) u c j.castSucc).val)) = none :=
                List.find?_eq_none.mpr fun l hlP hcond => by
                  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
                  have hsp_l := (pivotMCVar_spec (cStar := cStar) hnd hlen hlP
                    (hinact l hlP)).2.2 hcond.1
                  rcases hsp_l.2 with ⟨u', c', _, j', hpv'⟩ | ⟨u', c', hlv', j', hpv'⟩
                  · have heq_pv : mcPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcCPVar u c j.castSucc := Fin.ext (hpv' ▸ hcond.2)
                    cases encodeMCSym_inj (a := .pShare u' c' j'.castSucc)
                      (b := .cpShare u c j.castSucc) heq_pv
                  · have heq_pv : mcCPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcCPVar u c j.castSucc := Fin.ext (hpv' ▸ hcond.2)
                    have hi := encodeMCSym_inj (a := .cpShare u' c' j'.castSucc)
                      (b := .cpShare u c j.castSucc) heq_pv
                    injection hi with huu hcc _
                    subst huu hcc
                    have hl_eq : l = l₀ := hinj_lit l hlP l₀ hl₀ (hlv'.trans hlv_eq.symm)
                    subst hl_eq
                    have hj'_eq : j₀ = j := by
                      have h1 : mcCPVar (n := n) (m := m) (B := B) (k := k) u' c' j₀.castSucc =
                          mcCPVar u' c' j.castSucc := hpv_eq ▸ Fin.ext hcond.2
                      have hi2 := encodeMCSym_inj (a := .cpShare u' c' j₀.castSucc)
                        (b := .cpShare u' c' j.castSucc) h1
                      injection hi2 with _ _ h2
                      exact Fin.castSucc_inj.mp h2
                    exact hj_ne hj'_eq.symm
              rw [hfn]
            have hj_flip :
                b₂.testBit (mcCPVar (n := n) (m := m) (B := B) (k := k) u c j₀.castSucc).val =
                xor (b₁.testBit (mcCPVar (n := n) (m := m) (B := B) (k := k) u c j₀.castSucc).val)
                  (xor ((mcRho cStar b₁ l₀.var).getD false) l₀.sign) := by
              rw [← hpv_eq]
              dsimp only [b₂, fixPetalBits, b₁]
              rw [testBit_ofBits M _ (pivotMCVar P l₀.var).isLt]
              cases hfn : P.find? (fun l => !(isDirectMCVar l.var) &&
                  decide ((pivotMCVar P l.var).val = (pivotMCVar P l₀.var).val)) with
              | none =>
                  exfalso
                  have h0 := List.find?_eq_none.mp hfn l₀ hl₀
                  simp [hdir] at h0
              | some l' =>
                  have hl'_mem := List.mem_of_find?_eq_some hfn
                  have hl'_cond := List.find?_some hfn
                  rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hl'_cond
                  have hsp_l' := (pivotMCVar_spec (cStar := cStar) hnd hlen hl'_mem
                    (hinact l' hl'_mem)).2.2 hl'_cond.1
                  rcases hsp_l'.2 with ⟨u', c', _, j', hpv'⟩ | ⟨u', c', hlv', j', hpv'⟩
                  · have heq_pv : mcPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcCPVar u c j₀.castSucc := Fin.ext (hpv' ▸ hpv_eq ▸ hl'_cond.2)
                    cases encodeMCSym_inj (a := .pShare u' c' j'.castSucc)
                      (b := .cpShare u c j₀.castSucc) heq_pv
                  · have heq_pv : mcCPVar (n := n) (m := m) (B := B) (k := k) u' c' j'.castSucc =
                        mcCPVar u c j₀.castSucc := Fin.ext (hpv' ▸ hpv_eq ▸ hl'_cond.2)
                    have hi := encodeMCSym_inj (a := .cpShare u' c' j'.castSucc)
                      (b := .cpShare u c j₀.castSucc) heq_pv
                    injection hi with huu hcc _
                    subst huu hcc
                    have hl'_eq : l' = l₀ := hinj_lit l' hl'_mem l₀ hl₀ (hlv'.trans hlv_eq.symm)
                    rw [hl'_eq]
            have hnew : mcRho cStar b₂ l₀.var = some l₀.sign := by
              rw [hlv_eq]; dsimp only [mcRho]
              have hd : decodeMCSym (mcCPVar (n := n) (m := m) (B := B) u c (Fin.last k)) =
                  .cpShare u c (Fin.last k) := decodeMCSym_encodeMCSym (.cpShare u c (Fin.last k))
              have hn_last : ¬ ((Fin.last k).val < k) := Nat.lt_irrefl k
              rw [hd]; dsimp only; rw [ite_neg_eq hn_last]
              have hfl := foldl_xor_flip_one
                (fun j => b₁.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val)
                (fun j => b₂.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val)
                j₀ (xor ((mcRho cStar b₁ l₀.var).getD false) l₀.sign)
                hj_other hj_flip (List.finRange k) (List.nodup_finRange k)
                (List.mem_finRange j₀) (decide ((cStar u).val ≤ c.val))
              rw [hfl, hcur, Option.getD_some]
              congr 1
              cases (List.finRange k).foldl
                (fun acc (j : Fin k) =>
                  xor acc (b₁.testBit (mcCPVar (n := n) (m := m) (B := B) u c j.castSucc).val))
                (decide ((cStar u).val ≤ c.val)) <;> cases l₀.sign <;> rfl
            rw [hnew, beq_self_eq_true]

/-- Pivot-fiber double-counting inequality: if every failing `b ∈ A` can be repaired inside `A`
by modifying at most `k` bits `I`, then `2 ^ k * (A.filter failPred).card ≤ (2 ^ k - 1) * A.card`. -/
private theorem fiber_fail_step {M k : Nat} (A : Finset Nat) (hA_sub : A ⊆ Finset.range (2 ^ M))
    (I : List Nat) (hI_len : I.length ≤ k)
    (failPred : Nat → Bool)
    (witFn : Nat → Nat)
    (hwit : ∀ b ∈ A, failPred b = true →
      witFn b ∈ A ∧ failPred (witFn b) = false ∧
      ∀ idx < M, idx ∉ I → (witFn b).testBit idx = b.testBit idx) :
    2 ^ k * (A.filter (fun b => failPred b)).card ≤ (2 ^ k - 1) * A.card := by
  let d := I.length
  let B_set := A.filter (fun b => failPred b)
  let G_set := A.filter (fun b => !(failPred b))
  have hpart : B_set.card + G_set.card = A.card := by
    have hp := Finset.card_filter_add_card_filter_not (s := A) (p := fun b => failPred b = true)
    have hG_eq : G_set = A.filter (fun b => ¬(failPred b = true)) := by
      ext b; simp [G_set]
    rw [hG_eq]
    exact hp
  let codeI (b : Nat) : Nat :=
    ofBits d (fun j => if hj : j < d then b.testBit (I[j]'hj) else false)
  have hcode_lt : ∀ b, codeI b ∈ Finset.range (2 ^ d) :=
    fun b => Finset.mem_range.mpr (ofBits_lt d _)
  have hcode_eq_bits : ∀ b₁ b₂, codeI b₁ = codeI b₂ → ∀ idx ∈ I, b₁.testBit idx = b₂.testBit idx := by
    intro b₁ b₂ heq idx hidx
    have hj_lt : I.idxOf idx < d := List.idxOf_lt_length_of_mem hidx
    have hg := List.getElem_idxOf hj_lt
    have ht1 := testBit_ofBits d (fun j => if hj : j < d then b₁.testBit (I[j]'hj) else false) hj_lt
    have ht2 := testBit_ofBits d (fun j => if hj : j < d then b₂.testBit (I[j]'hj) else false) hj_lt
    dsimp only [codeI] at heq
    rw [heq] at ht1
    simp only [hj_lt, ↓reduceDIte] at ht1 ht2
    rw [hg] at ht1 ht2
    exact ht1.symm.trans ht2
  let fB (b : Nat) : Nat × Nat := (witFn b, codeI b)
  let fG (g : Nat) : Nat × Nat := (g, codeI g)
  have hfB_inj : Set.InjOn fB B_set := by
    intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨hb₁A, hfp₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂A, hfp₂⟩ := Finset.mem_filter.mp hb₂
    obtain ⟨hw_eq, hc_eq⟩ := Prod.mk.inj heq
    have hw₁ := hwit b₁ hb₁A hfp₁
    have hw₂ := hwit b₂ hb₂A hfp₂
    refine eq_of_testBit_lt (Finset.mem_range.mp (hA_sub hb₁A))
      (Finset.mem_range.mp (hA_sub hb₂A)) fun idx hidx => ?_
    by_cases hin : idx ∈ I
    · exact hcode_eq_bits b₁ b₂ hc_eq idx hin
    · rw [← hw₁.2.2 idx hidx hin, hw_eq, hw₂.2.2 idx hidx hin]
  have hfG_inj : Set.InjOn fG G_set := fun g₁ _ g₂ _ heq => (Prod.mk.inj heq).1
  have hdisj_img : Disjoint (B_set.image fB) (G_set.image fG) := by
    refine Finset.disjoint_left.mpr fun pr hprB hprG => ?_
    obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hprB
    obtain ⟨g, _, hfg⟩ := Finset.mem_image.mp hprG
    obtain ⟨hbA, hfp_b⟩ := Finset.mem_filter.mp hbB
    obtain ⟨hw_A, hfp_w, hw_out⟩ := hwit b hbA hfp_b
    obtain ⟨hg_eq, hc_eq⟩ := Prod.mk.inj hfg
    subst hg_eq
    have hb_eq_w : b = witFn b :=
      eq_of_testBit_lt (Finset.mem_range.mp (hA_sub hbA)) (Finset.mem_range.mp (hA_sub hw_A))
        fun idx hidx => by
          by_cases hin : idx ∈ I
          · exact (hcode_eq_bits (witFn b) b hc_eq idx hin).symm
          · exact (hw_out idx hidx hin).symm
    rw [← hb_eq_w, hfp_b] at hfp_w; cases hfp_w
  have hsub_prod : B_set.image fB ∪ G_set.image fG ⊆ G_set ×ˢ Finset.range (2 ^ d) := by
    intro pr hpr
    rcases Finset.mem_union.mp hpr with hB | hG
    · obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hbA, hfp_b⟩ := Finset.mem_filter.mp hbB
      obtain ⟨hwA, hfp_w, _⟩ := hwit b hbA hfp_b
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hwA, by rw [hfp_w]; rfl⟩, hcode_lt b⟩
    · obtain ⟨g, hgG, rfl⟩ := Finset.mem_image.mp hG
      exact Finset.mem_product.mpr ⟨hgG, hcode_lt g⟩
  have hcard_u : B_set.card + G_set.card ≤ G_set.card * 2 ^ d := by
    have hle := Finset.card_le_card hsub_prod
    rw [Finset.card_union_of_disjoint hdisj_img, Finset.card_image_of_injOn hfB_inj,
      Finset.card_image_of_injOn hfG_inj, Finset.card_product, Finset.card_range] at hle
    exact hle
  have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have h2d_step : 2 ^ d * B_set.card ≤ (2 ^ d - 1) * A.card := by
    have hmul : (2 ^ d - 1) * A.card = (2 ^ d - 1) * B_set.card + (2 ^ d - 1) * G_set.card := by
      rw [← hpart, Nat.mul_add]
    have hB1 : (2 ^ d - 1) * B_set.card + B_set.card = 2 ^ d * B_set.card := by
      calc (2 ^ d - 1) * B_set.card + B_set.card
          = (2 ^ d - 1) * B_set.card + 1 * B_set.card := by rw [Nat.one_mul]
        _ = ((2 ^ d - 1) + 1) * B_set.card := (Nat.add_mul _ _ _).symm
        _ = 2 ^ d * B_set.card := by rw [Nat.sub_add_cancel hd_pos]
    have hG1 : (2 ^ d - 1) * G_set.card + G_set.card = 2 ^ d * G_set.card := by
      calc (2 ^ d - 1) * G_set.card + G_set.card
          = (2 ^ d - 1) * G_set.card + 1 * G_set.card := by rw [Nat.one_mul]
        _ = ((2 ^ d - 1) + 1) * G_set.card := (Nat.add_mul _ _ _).symm
        _ = 2 ^ d * G_set.card := by rw [Nat.sub_add_cancel hd_pos]
    have hc' : B_set.card + G_set.card ≤ 2 ^ d * G_set.card := by
      rw [Nat.mul_comm]; exact hcard_u
    omega
  have hkd : 2 ^ (k - d) * 2 ^ d = 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hI_len]
  have hkd_pos : 1 ≤ 2 ^ (k - d) := Nat.one_le_pow (k - d) 2 (by decide)
  have hsub_le : 2 ^ (k - d) * (2 ^ d - 1) ≤ 2 ^ k - 1 := by
    rw [Nat.mul_sub, Nat.mul_one, hkd]
    omega
  calc 2 ^ k * B_set.card
      = 2 ^ (k - d) * (2 ^ d * B_set.card) := by rw [← hkd, Nat.mul_assoc]
    _ ≤ 2 ^ (k - d) * ((2 ^ d - 1) * A.card) := Nat.mul_le_mul_left _ h2d_step
    _ = (2 ^ (k - d) * (2 ^ d - 1)) * A.card := (Nat.mul_assoc _ _ _).symm
    _ ≤ (2 ^ k - 1) * A.card := Nat.mul_le_mul_right _ hsub_le

private theorem bernoulli_pow_ge (a : Nat) :
    ∀ m : Nat, 1 ≤ m → a ^ m + m * a ^ (m - 1) ≤ (a + 1) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | d + 2, _ => by
      have ih := bernoulli_pow_ge a (d + 1) (Nat.succ_pos d)
      simp only [Nat.add_sub_cancel] at ih ⊢
      have ha_pow : a ^ d * a = a ^ (d + 1) := (Nat.pow_succ a d).symm
      calc a ^ (d + 2) + (d + 2) * a ^ (d + 1)
          = a ^ (d + 1) * a + a ^ (d + 1) + (d + 1) * (a ^ d * a) := by
              rw [Nat.pow_succ a (d + 1), ha_pow]; ring
        _ ≤ a ^ (d + 1) * a + a ^ (d + 1) + (d + 1) * (a ^ d * a) + (d + 1) * a ^ d :=
            Nat.le_add_right _ _
        _ = (a ^ (d + 1) + (d + 1) * a ^ d) * (a + 1) := by ring
        _ ≤ (a + 1) ^ (d + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
        _ = (a + 1) ^ (d + 2) := (Nat.pow_succ (a + 1) (d + 1)).symm

private theorem garlikP0_exp_decay (w k : Nat) (hk : 1 ≤ k) :
    2 ^ (2 * w + k + 4) * (2 ^ k - 1) ^ (garlikP0 w k) ≤ (2 ^ k) ^ (garlikP0 w k) := by
  let K := 2 ^ k
  have hK2 : 2 ≤ K := by
    dsimp only [K]
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  let a := K - 1
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have haK : a + 1 = K := Nat.sub_add_cancel (by omega)
  have hb := bernoulli_pow_ge a a ha1
  have ha_mul : a * a ^ (a - 1) = a ^ a := by
    calc a * a ^ (a - 1) = a ^ (a - 1) * a := Nat.mul_comm _ _
      _ = a ^ (a - 1 + 1) := (Nat.pow_succ a (a - 1)).symm
      _ = a ^ a := by rw [Nat.sub_add_cancel ha1]
  rw [ha_mul, ← Nat.two_mul, haK] at hb
  have hKK : 2 * a ^ K ≤ K ^ K := by
    calc 2 * a ^ K = (2 * a ^ a) * a := by
          rw [← haK, Nat.pow_succ, Nat.mul_assoc]
      _ ≤ K ^ a * K := Nat.mul_le_mul hb (by omega)
      _ = K ^ K := by rw [← Nat.pow_succ]; exact congrArg (K ^ ·) haK
  have h2K : 2 * a ^ (2 * K) ≤ K ^ (2 * K) := by
    calc 2 * a ^ (2 * K) ≤ 4 * a ^ (2 * K) := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * a ^ K) * (2 * a ^ K) := by rw [Nat.two_mul K, Nat.pow_add]; ring
      _ ≤ K ^ K * K ^ K := Nat.mul_le_mul hKK hKK
      _ = K ^ (2 * K) := by rw [Nat.two_mul K, Nat.pow_add]
  let E := 2 * w + k + 4
  have hp0_eq : garlikP0 w k = 2 * K * E := by
    dsimp only [garlikP0, K, E]
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
  calc 2 ^ E * (2 ^ k - 1) ^ (garlikP0 w k)
      = 2 ^ E * (a ^ (2 * K)) ^ E := by dsimp only [a, K]; rw [hp0_eq, Nat.pow_mul]
    _ = (2 * a ^ (2 * K)) ^ E := (Nat.mul_pow 2 (a ^ (2 * K)) E).symm
    _ ≤ (K ^ (2 * K)) ^ E := Nat.pow_le_pow_left h2K E
    _ = (2 ^ k) ^ (garlikP0 w k) := by dsimp only [K]; rw [← Nat.pow_mul, ← hp0_eq]

private theorem disjoint_inactive_petals_fail_bound {n m r B k : Nat}
    (cStar : Fin r → Fin B) :
    ∀ (petals : List (ResKTerm (multiCopyVarCount n m r B k))),
      (∀ P ∈ petals,
        (P.map Lit.var).Nodup ∧ P.length ≤ k ∧
        ∀ l ∈ P, (mcVarOwner l.var).2 ≠ cStar (mcVarOwner l.var).1) →
      petals.Pairwise (fun P₁ P₂ =>
        ∀ l₁ ∈ P₁, ∀ l₂ ∈ P₂, mcVarOwner l₁.var ≠ mcVarOwner l₂.var) →
      (2 ^ k) ^ petals.length *
        ((Finset.range (2 ^ multiCopyVarCount n m r B k)).filter
          (fun b => petals.all (fun P => !(termSatRho cStar b P)))).card ≤
      (2 ^ k - 1) ^ petals.length * 2 ^ multiCopyVarCount n m r B k := by
  let M := multiCopyVarCount n m r B k
  intro petals
  induction petals with
  | nil => intro _ _; simp
  | cons P rest ih =>
      intro hspec hpw
      obtain ⟨hdisj_head, hpw_rest⟩ := List.pairwise_cons.mp hpw
      have hP := hspec P List.mem_cons_self
      have hrest := fun Q hQ => hspec Q (List.mem_cons_of_mem P hQ)
      let A_rest := (Finset.range (2 ^ M)).filter
        (fun b => rest.all (fun Q => !(termSatRho cStar b Q)))
      obtain ⟨_, hIP_len, hIP_own, hwit_P⟩ :=
        inactive_petal_witness cStar P hP.1 hP.2.1 hP.2.2
      let I_P := (P.map (fun l => (pivotMCVar P l.var).val)).dedup
      have hA_sub : A_rest ⊆ Finset.range (2 ^ M) := Finset.filter_subset _ _
      have hwit_A : ∀ b ∈ A_rest, (!(termSatRho cStar b P)) = true →
          fixPetalBits cStar P b ∈ A_rest ∧
          (!(termSatRho cStar (fixPetalBits cStar P b) P)) = false ∧
          ∀ idx < M, idx ∉ I_P → (fixPetalBits cStar P b).testBit idx = b.testBit idx := by
        intro b hbA _
        obtain ⟨_, hall_rest⟩ := Finset.mem_filter.mp hbA
        obtain ⟨hw_lt, hw_out, hw_satP⟩ := hwit_P b
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hw_lt, ?_⟩,
          by simp [hw_satP], hw_out⟩
        refine List.all_eq_true.mpr fun Q hQ => ?_
        have hQ_prev := List.all_eq_true.mp hall_rest Q hQ
        have hQ_same : termSatRho cStar (fixPetalBits cStar P b) Q = termSatRho cStar b Q := by
          have hrho_Q : ∀ l₂ ∈ Q,
              mcRho cStar (fixPetalBits cStar P b) l₂.var = mcRho cStar b l₂.var := by
            intro l₂ hl₂
            refine mcRho_owner_invariant cStar fun w hw_own => ?_
            refine hw_out w.val w.isLt fun hw_in => ?_
            obtain ⟨hw_lt', hm_tp⟩ := hIP_own w.val hw_in
            have hw_eta : (⟨w.val, hw_lt'⟩ : Fin M) = w := Fin.eta w hw_lt'
            rw [hw_eta] at hm_tp
            obtain ⟨l₁, hl₁, ho₁⟩ := (termPairList_spec P).2.2.2 _ |>.mp hm_tp
            exact hdisj_head Q hQ l₁ hl₁ l₂ hl₂ (ho₁.trans hw_own)
          dsimp only [termSatRho]
          apply Bool.eq_iff_iff.mpr
          simp only [List.all_eq_true]
          exact ⟨fun h l₂ hl₂ => by rw [← hrho_Q l₂ hl₂]; exact h l₂ hl₂,
            fun h l₂ hl₂ => by rw [hrho_Q l₂ hl₂]; exact h l₂ hl₂⟩
        rwa [hQ_same]
      have hstep := fiber_fail_step A_rest hA_sub I_P hIP_len
        (fun b => !(termSatRho cStar b P)) (fixPetalBits cStar P) hwit_A
      have hflt_eq : A_rest.filter (fun b => !(termSatRho cStar b P)) =
          (Finset.range (2 ^ M)).filter
            (fun b => (P :: rest).all (fun Q => !(termSatRho cStar b Q))) := by
        ext b
        simp only [A_rest, Finset.mem_filter, List.all_cons, Bool.and_eq_true]
        tauto
      rw [hflt_eq] at hstep
      have ih_step := ih hrest hpw_rest
      calc (2 ^ k) ^ (P :: rest).length *
              ((Finset.range (2 ^ M)).filter
                (fun b => (P :: rest).all (fun Q => !(termSatRho cStar b Q)))).card
          = (2 ^ k) ^ rest.length *
              (2 ^ k * ((Finset.range (2 ^ M)).filter
                (fun b => (P :: rest).all (fun Q => !(termSatRho cStar b Q)))).card) := by
              rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc]
        _ ≤ (2 ^ k) ^ rest.length * ((2 ^ k - 1) * A_rest.card) :=
              Nat.mul_le_mul_left _ hstep
        _ = (2 ^ k - 1) * ((2 ^ k) ^ rest.length * A_rest.card) := by ring
        _ ≤ (2 ^ k - 1) * ((2 ^ k - 1) ^ rest.length * 2 ^ M) :=
              Nat.mul_le_mul_left _ ih_step
        _ = (2 ^ k - 1) ^ (P :: rest).length * 2 ^ M := by
              rw [List.length_cons, Nat.pow_succ]; ring

private theorem nodup_map_filter {α β : Type} {f : α → β} {p : α → Bool} :
    ∀ {xs : List α}, (xs.map f).Nodup → ((xs.filter p).map f).Nodup
  | [], _ => by simp
  | x :: xs, hnd => by
      obtain ⟨hx_nin, hnd_xs⟩ := List.nodup_cons.mp hnd
      rw [List.filter_cons]
      cases p x
      · exact nodup_map_filter hnd_xs
      · simp only [↓reduceIte, List.map_cons]
        refine List.nodup_cons.mpr ⟨?_, nodup_map_filter hnd_xs⟩
        intro hm
        obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
        exact hx_nin (hfy ▸ List.mem_map_of_mem (List.mem_filter.mp hy).1)

/-- **Simultaneous Coin-Mask Existence (`exists_good_coin_mask`):**
For `1 ≤ k`, any active-copy choice `cStar`, and any list `recs` of at most `2 ^ w` valid
`PluckRecord`s, there exists a bitmask `b₀ < 2 ^ M` such that every `rec ∈ recs` has at least one
petal `t ∈ rec.petalTerms` satisfied directly by `mcRho cStar b₀` (`termSatRho` = `true`), and
therefore satisfied by `mcPatchAssign cStar b₀ β` for every `β : Assignment (refVarCount n m r)`. -/
theorem exists_good_coin_mask {n m w k : Nat} (hk : 1 ≤ k)
    (cStar : Fin (garlikR n w k) → Fin (garlikCopyCount n m w k))
    (recs : List (PluckRecord n m (garlikR n w k) (garlikCopyCount n m w k) k))
    (hrecs_len : recs.length ≤ 2 ^ w)
    (hrecs_valid : ∀ rec ∈ recs, ValidPluckRecord n m w k (garlikCopyCount n m w k) rec) :
    ∃ b₀ : Nat,
      b₀ < 2 ^ multiCopyVarCount n m (garlikR n w k) (garlikCopyCount n m w k) k ∧
      ∀ rec ∈ recs, ∃ t ∈ rec.petalTerms,
        ∀ β : Assignment (refVarCount n m (garlikR n w k)),
          (petalLits rec.coreSet t).eval (mcPatchAssign cStar b₀ β) = true := by
  let r := garlikR n w k
  let B := garlikCopyCount n m w k
  let p₀ := garlikP0 w k
  let M := multiCopyVarCount n m r B k
  let E := 2 * w + k + 4
  let Univ := Finset.range (2 ^ M)
  let badRec (rec : PluckRecord n m r B k) : Finset Nat :=
    Univ.filter (fun b =>
      rec.petalTerms.all (fun t => !(termSatRho cStar b (petalLits rec.coreSet t))))
  have hsingle : ∀ rec ∈ recs, 2 ^ E * (badRec rec).card ≤ 2 ^ M := by
    intro rec hrec
    obtain ⟨_, hpet_len, hpet_nd, hpet_props, hpet_disj⟩ := hrecs_valid rec hrec
    let isInact (t : ResKTerm M) : Bool :=
      (petalLits rec.coreSet t).all (fun l =>
        decide ((mcVarOwner l.var).2 ≠ cStar (mcVarOwner l.var).1))
    let inactTerms := rec.petalTerms.filter isInact
    let actTerms := rec.petalTerms.filter (fun t => !(isInact t))
    have hsplit : rec.petalTerms.length = inactTerms.length + actTerms.length := by
      have haux : ∀ xs : List (ResKTerm M),
          xs.length = (xs.filter isInact).length + (xs.filter (fun t => !(isInact t))).length := by
        intro xs
        induction xs with
        | nil => rfl
        | cons t ts ih =>
            rw [List.filter_cons, List.filter_cons, List.length_cons]
            cases isInact t <;> simp only [Bool.not_false, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact haux rec.petalTerms
    -- At most `r` petals can contain an active variable `(u, cStar u)` by owner-disjointness
    have hact_le_r : actTerms.length ≤ r := by
      by_cases hact_nil : actTerms = []
      · rw [hact_nil]; exact Nat.zero_le r
      · rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
        · exfalso
          rcases hact_cases : actTerms with _ | ⟨t₀, _⟩
          · exact hact_nil hact_cases
          · have ht₀_pet : t₀ ∈ rec.petalTerms :=
              (List.mem_filter.mp (hact_cases ▸ List.mem_cons_self)).1
            have hpos_p := (hpet_props t₀ ht₀_pet).2.2.1
            rcases hp_cases : petalLits rec.coreSet t₀ with _ | ⟨l₀, _⟩
            · rw [hp_cases, List.length_nil] at hpos_p; omega
            · have u₀ : Fin r := (mcVarOwner l₀.var).1
              have hu_lt : u₀.val < r := u₀.isLt
              omega
        · let hitLit (t : ResKTerm M) : Option (Lit M) :=
            (petalLits rec.coreSet t).find? (fun l =>
              decide ((mcVarOwner l.var).2 = cStar (mcVarOwner l.var).1))
          have hhit_some : ∀ t ∈ actTerms, ∃ l, hitLit t = some l ∧
              l ∈ petalLits rec.coreSet t ∧
              (mcVarOwner l.var).2 = cStar (mcVarOwner l.var).1 := by
            intro t ht
            have hnf := (List.mem_filter.mp ht).2
            rw [Bool.not_eq_true'] at hnf
            obtain ⟨l₀, hl₀, hdec_f⟩ := List.all_eq_false.mp hnf
            have heq₀ : (mcVarOwner l₀.var).2 = cStar (mcVarOwner l₀.var).1 := by
              by_contra hne; simp [hne] at hdec_f
            cases hf : hitLit t with
            | none =>
                exfalso
                have h0 := List.find?_eq_none.mp hf l₀ hl₀
                simp [heq₀] at h0
            | some l =>
                have hps := List.find?_some hf
                exact ⟨l, rfl, List.mem_of_find?_eq_some hf, of_decide_eq_true hps⟩
          let hitIdx (t : ResKTerm M) : Fin r :=
            match hitLit t with
            | some l => (mcVarOwner l.var).1
            | none => ⟨0, hr_pos⟩
          have hinj_act : ∀ t₁ ∈ actTerms, ∀ t₂ ∈ actTerms, hitIdx t₁ = hitIdx t₂ → t₁ = t₂ := by
            intro t₁ ht₁ t₂ ht₂ heq_u
            by_contra hne
            obtain ⟨l₁, hf₁, hl₁, hc₁⟩ := hhit_some t₁ ht₁
            obtain ⟨l₂, hf₂, hl₂, hc₂⟩ := hhit_some t₂ ht₂
            dsimp only [hitIdx] at heq_u
            rw [hf₁, hf₂] at heq_u
            dsimp only at heq_u
            have hown_eq : mcVarOwner l₁.var = mcVarOwner l₂.var :=
              Prod.ext heq_u (by rw [hc₁, hc₂, heq_u])
            exact hpet_disj t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1
              hne l₁ hl₁ l₂ hl₂ hown_eq
          have hnd_act : actTerms.Nodup := hpet_nd.filter _
          have hnd_idx : (actTerms.map hitIdx).Nodup := by
            have haux : ∀ xs : List (ResKTerm M), xs.Nodup →
                (∀ a ∈ xs, ∀ b ∈ xs, hitIdx a = hitIdx b → a = b) →
                (xs.map hitIdx).Nodup := by
              intro xs hnd_x hi
              induction xs with
              | nil => simp
              | cons x xs' ih =>
                  obtain ⟨hx_nin, hnd'⟩ := List.nodup_cons.mp hnd_x
                  rw [List.map_cons]
                  refine List.nodup_cons.mpr ⟨?_, ih hnd' (fun a ha b hb =>
                    hi a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
                  intro hm
                  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
                  exact hx_nin ((hi y (List.mem_cons_of_mem x hy) x List.mem_cons_self hyx) ▸ hy)
            exact haux actTerms hnd_act hinj_act
          have hl := nodup_sublist_len_le hnd_idx (fun u _ => List.mem_finRange u)
          rwa [List.length_map, List.length_finRange] at hl
    have hinact_ge : p₀ ≤ inactTerms.length := by omega
    let selTerms := inactTerms.take p₀
    let petals := selTerms.map (petalLits rec.coreSet)
    have hpetals_len : petals.length = p₀ := by
      rw [List.length_map, List.length_take_of_le hinact_ge]
    have hsel_in_inact : ∀ t ∈ selTerms, t ∈ inactTerms := fun _ h => List.mem_of_mem_take h
    have hsel_in_pet : ∀ t ∈ selTerms, t ∈ rec.petalTerms :=
      fun t ht => (List.mem_filter.mp (hsel_in_inact t ht)).1
    have hpetals_spec : ∀ P ∈ petals,
        (P.map Lit.var).Nodup ∧ P.length ≤ k ∧
        ∀ l ∈ P, (mcVarOwner l.var).2 ≠ cStar (mcVarOwner l.var).1 := by
      intro P hP
      obtain ⟨t, ht_sel, rfl⟩ := List.mem_map.mp hP
      have ht_inact := hsel_in_inact t ht_sel
      have ht_pet := hsel_in_pet t ht_sel
      obtain ⟨⟨hnd_v, htk⟩, _, _, _⟩ := hpet_props t ht_pet
      have hin_all := List.all_eq_true.mp (List.mem_filter.mp ht_inact).2
      exact ⟨nodup_map_filter hnd_v,
        Nat.le_trans (List.length_filter_le _ _) htk,
        fun l hl => of_decide_eq_true (hin_all l hl)⟩
    have hpetals_pw : petals.Pairwise (fun P₁ P₂ =>
        ∀ l₁ ∈ P₁, ∀ l₂ ∈ P₂, mcVarOwner l₁.var ≠ mcVarOwner l₂.var) := by
      dsimp only [petals]
      rw [List.pairwise_map]
      have hsel_nd : selTerms.Nodup :=
        (List.take_sublist p₀ inactTerms).nodup (hpet_nd.filter _)
      have haux : ∀ xs : List (ResKTerm M), xs.Nodup → (∀ t ∈ xs, t ∈ rec.petalTerms) →
          xs.Pairwise (fun t₁ t₂ =>
            ∀ l₁ ∈ petalLits rec.coreSet t₁, ∀ l₂ ∈ petalLits rec.coreSet t₂,
              mcVarOwner l₁.var ≠ mcVarOwner l₂.var) := by
        intro xs hnd_x hsub_x
        induction xs with
        | nil => exact List.Pairwise.nil
        | cons x xs' ih =>
            obtain ⟨hx_nin, hnd'⟩ := List.nodup_cons.mp hnd_x
            refine List.pairwise_cons.mpr ⟨fun y hy => ?_,
              ih hnd' (fun z hz => hsub_x z (List.mem_cons_of_mem x hz))⟩
            exact hpet_disj x (hsub_x x List.mem_cons_self)
              y (hsub_x y (List.mem_cons_of_mem x hy)) (fun heq => hx_nin (heq ▸ hy))
      exact haux selTerms hsel_nd hsel_in_pet
    have hfail_bd := disjoint_inactive_petals_fail_bound cStar petals hpetals_spec hpetals_pw
    rw [hpetals_len] at hfail_bd
    have hbad_sub : badRec rec ⊆
        Univ.filter (fun b => petals.all (fun P => !(termSatRho cStar b P))) := by
      intro b hb
      obtain ⟨hbu, hall_pet⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbu, List.all_eq_true.mpr fun P hP => ?_⟩
      obtain ⟨t, ht_sel, rfl⟩ := List.mem_map.mp hP
      exact List.all_eq_true.mp hall_pet t (hsel_in_pet t ht_sel)
    have hbad_card := Finset.card_le_card hbad_sub
    have h1 : (2 ^ k) ^ p₀ * (2 ^ E * (badRec rec).card) ≤ (2 ^ k) ^ p₀ * 2 ^ M := by
      calc (2 ^ k) ^ p₀ * (2 ^ E * (badRec rec).card)
          = 2 ^ E * ((2 ^ k) ^ p₀ * (badRec rec).card) := by ring
        _ ≤ 2 ^ E * ((2 ^ k) ^ p₀ *
              (Univ.filter (fun b => petals.all (fun P => !(termSatRho cStar b P)))).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hbad_card)
        _ ≤ 2 ^ E * ((2 ^ k - 1) ^ p₀ * 2 ^ M) := Nat.mul_le_mul_left _ hfail_bd
        _ = (2 ^ E * (2 ^ k - 1) ^ p₀) * 2 ^ M := (Nat.mul_assoc _ _ _).symm
        _ ≤ (2 ^ k) ^ p₀ * 2 ^ M := Nat.mul_le_mul_right _ (garlikP0_exp_decay w k hk)
    have hkp_pos : 0 < (2 ^ k) ^ p₀ := Nat.pow_pos (Nat.pow_pos (by decide))
    exact Nat.le_of_mul_le_mul_left h1 hkp_pos
  let anyBad : Finset Nat :=
    Univ.filter (fun b => recs.any (fun rec =>
      rec.petalTerms.all (fun t => !(termSatRho cStar b (petalLits rec.coreSet t)))))
  have hany_le : 2 ^ E * anyBad.card ≤ recs.length * 2 ^ M := by
    have haux : ∀ L : List (PluckRecord n m r B k),
        (∀ rec ∈ L, 2 ^ E * (badRec rec).card ≤ 2 ^ M) →
        2 ^ E * (Univ.filter (fun b => L.any (fun rec =>
          rec.petalTerms.all (fun t => !(termSatRho cStar b (petalLits rec.coreSet t)))))).card ≤
        L.length * 2 ^ M := by
      intro L hL
      induction L with
      | nil => simp
      | cons rec rest ih =>
          let restSet := Univ.filter (fun b => rest.any (fun r' =>
            r'.petalTerms.all (fun t => !(termSatRho cStar b (petalLits r'.coreSet t)))))
          have hsub_u : Univ.filter (fun b => (rec :: rest).any (fun r' =>
              r'.petalTerms.all (fun t => !(termSatRho cStar b (petalLits r'.coreSet t))))) ⊆
              badRec rec ∪ restSet := by
            intro b hb
            obtain ⟨hu, hany⟩ := Finset.mem_filter.mp hb
            rw [List.any_cons, Bool.or_eq_true] at hany
            exact hany.elim
              (fun h1 => Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, h1⟩))
              (fun h2 => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, h2⟩))
          have hcu : (Univ.filter (fun b => (rec :: rest).any (fun r' =>
              r'.petalTerms.all (fun t => !(termSatRho cStar b (petalLits r'.coreSet t)))))).card ≤
              (badRec rec).card + restSet.card :=
            Nat.le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
          have h1 := hL rec List.mem_cons_self
          have h2 := ih (fun r' hr' => hL r' (List.mem_cons_of_mem rec hr'))
          calc 2 ^ E * (Univ.filter _).card
              ≤ 2 ^ E * ((badRec rec).card + restSet.card) := Nat.mul_le_mul_left _ hcu
            _ = 2 ^ E * (badRec rec).card + 2 ^ E * restSet.card := Nat.mul_add _ _ _
            _ ≤ 2 ^ M + rest.length * 2 ^ M := Nat.add_le_add h1 h2
            _ = (rec :: rest).length * 2 ^ M := by
                rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    exact haux recs hsingle
  have hw_lt_E : 2 ^ w < 2 ^ E :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by dsimp only [E]; omega)
  have h2M_pos : 0 < 2 ^ M := Nat.pow_pos (by decide)
  have hany_lt : anyBad.card < Univ.card := by
    rw [Finset.card_range]
    by_contra hge
    have hle_M : 2 ^ M ≤ anyBad.card := Nat.le_of_not_lt hge
    have h1 : 2 ^ E * 2 ^ M ≤ 2 ^ E * anyBad.card := Nat.mul_le_mul_left _ hle_M
    have h2 : recs.length * 2 ^ M ≤ 2 ^ w * 2 ^ M := Nat.mul_le_mul_right _ hrecs_len
    have h3 : 2 ^ w * 2 ^ M < 2 ^ E * 2 ^ M := Nat.mul_lt_mul_of_pos_right hw_lt_E h2M_pos
    omega
  obtain ⟨b₀, hb₀_univ, hnot_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hany_lt
  refine ⟨b₀, Finset.mem_range.mp hb₀_univ, fun rec hrec => ?_⟩
  have hnot_all : rec.petalTerms.all
      (fun t => !(termSatRho cStar b₀ (petalLits rec.coreSet t))) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    exact hnot_bad (Finset.mem_filter.mpr ⟨hb₀_univ, List.any_eq_true.mpr ⟨rec, hrec, hall⟩⟩)
  obtain ⟨t, ht_pet, hnf⟩ := List.all_eq_false.mp hnot_all
  have htsat : termSatRho cStar b₀ (petalLits rec.coreSet t) = true := by
    cases h : termSatRho cStar b₀ (petalLits rec.coreSet t) with
    | true => rfl
    | false => rw [h] at hnf; simp at hnf
  refine ⟨t, ht_pet, fun β => (ResKTerm.eval_eq_true_iff _ _).mpr fun l hl => ?_⟩
  have hrho_eq : mcRho cStar b₀ l.var = some l.sign :=
    beq_iff_eq.mp (List.all_eq_true.mp htsat l hl)
  dsimp only [Lit.eval, mcPatchAssign]
  rw [hrho_eq]
  cases l.sign <;> rfl


/-! ## Section 2: Index-Width `DAGRes` Simulation & Exponential `Res(k)` Lower Bound -/

/-- Restrict and project a conjunctive term under `(cStar, b)` onto `refVarCount n m r`. -/
def restrictRenameMCTerm {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (t : ResKTerm (multiCopyVarCount n m r B k)) : Option (ResKTerm (refVarCount n m r)) :=
  if t.any (fun l => mcRho cStar b l.var == some (!l.sign)) then none
  else some (t.filterMap (fun l => (mcRen cStar l.var).map (fun x => ⟨x, l.sign⟩)))

/-- Restrict and project a `k`-DNF line under `(cStar, b)` onto `refVarCount n m r`. -/
def restrictRenameMCDNF {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (G : ResKDNF (multiCopyVarCount n m r B k)) : ResKDNF (refVarCount n m r) :=
  G.filterMap (restrictRenameMCTerm cStar b)

private theorem restrictRenameMCTerm_eval {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (t : ResKTerm (multiCopyVarCount n m r B k)) (β : Assignment (refVarCount n m r)) :
    match restrictRenameMCTerm cStar b t with
    | none => t.eval (mcPatchAssign cStar b β) = false
    | some t' => t'.eval β = t.eval (mcPatchAssign cStar b β) := by
  dsimp only [restrictRenameMCTerm]
  by_cases hkill : t.any (fun l => mcRho cStar b l.var == some (!l.sign)) = true
  · rw [ite_pos_eq hkill]
    obtain ⟨l, hlt, hls⟩ := List.any_eq_true.mp hkill
    have hρ : mcRho cStar b l.var = some (!l.sign) := beq_iff_eq.mp hls
    apply Bool.eq_false_iff.mpr
    intro ht
    have hle := (ResKTerm.eval_eq_true_iff t _).mp ht l hlt
    dsimp only [Lit.eval, mcPatchAssign] at hle
    rw [hρ] at hle
    dsimp only at hle
    cases hs_l : l.sign <;> rw [hs_l] at hle <;> cases hle
  · have hkf : t.any (fun l => mcRho cStar b l.var == some (!l.sign)) = false :=
      Bool.eq_false_iff.mpr hkill
    rw [hkf]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply Bool.eq_iff_iff.mpr
    rw [ResKTerm.eval_eq_true_iff, ResKTerm.eval_eq_true_iff]
    constructor
    · intro hall' l hlt
      cases hρ : mcRho cStar b l.var with
      | some bit =>
          have hne_kill : bit ≠ !l.sign := fun heq =>
            hkill (List.any_eq_true.mpr ⟨l, hlt, by rw [hρ, heq, beq_self_eq_true]⟩)
          have hbs : bit = l.sign := by
            revert hne_kill
            cases bit <;> cases l.sign <;> intro hne_kill
            · rfl
            · exact False.elim (hne_kill rfl)
            · exact False.elim (hne_kill rfl)
            · rfl
          dsimp only [Lit.eval, mcPatchAssign]
          rw [hρ, hbs]
          dsimp only
          exact beq_self_eq_true l.sign
      | none =>
          obtain ⟨x, hren⟩ := Option.isSome_iff_exists.mp
            ((mcRho_none_iff_mcRen cStar b l.var).1.mp hρ)
          have hl' : (⟨x, l.sign⟩ : Lit (refVarCount n m r)) ∈
              t.filterMap (fun u => (mcRen cStar u.var).map (fun y => ⟨y, u.sign⟩)) :=
            List.mem_filterMap.mpr ⟨l, hlt, by rw [hren]; rfl⟩
          have hev' := hall' ⟨x, l.sign⟩ hl'
          dsimp only [Lit.eval, mcPatchAssign] at hev' ⊢
          rw [hρ, hren]; exact hev'
    · intro hall l' hl'
      obtain ⟨l, hlt, hmap⟩ := List.mem_filterMap.mp hl'
      obtain ⟨x, hren, rfl⟩ := Option.map_eq_some_iff.mp hmap
      have hnone := (mcRho_none_iff_mcRen cStar b l.var).2 x hren
      have hev := hall l hlt
      dsimp only [Lit.eval, mcPatchAssign] at hev ⊢
      rw [hnone, hren] at hev; exact hev

private theorem restrictRenameMCDNF_eval {n m r B k : Nat} (cStar : Fin r → Fin B) (b : Nat)
    (G : ResKDNF (multiCopyVarCount n m r B k)) (β : Assignment (refVarCount n m r)) :
    (restrictRenameMCDNF cStar b G).eval β = G.eval (mcPatchAssign cStar b β) := by
  induction G with
  | nil => rfl
  | cons t ts ih =>
      dsimp only [restrictRenameMCDNF] at ih ⊢
      rw [List.filterMap_cons]
      have ht := restrictRenameMCTerm_eval cStar b t β
      dsimp only [ResKDNF.eval] at ih ⊢
      rw [List.any_cons]
      cases hrt : restrictRenameMCTerm cStar b t with
      | none =>
          rw [hrt] at ht
          rw [ht, Bool.false_or, ih]
      | some t' =>
          rw [hrt] at ht
          rw [List.any_cons, ht, ih]

/-- Distinct variables occurring anywhere in a DNF `H`. -/
def dnfVars {N : Nat} (H : ResKDNF N) : List (Fin N) :=
  (H.flatMap (fun t => t.map Lit.var)).dedup

/-- Distinct `REF(F, r)` line indices `u : Fin r` mentioned in a DNF `H`. -/
def dnfRefIndices {n m r : Nat} (H : ResKDNF (refVarCount n m r)) : List (Fin r) :=
  ((dnfVars H).map refMentionIndex).dedup

private theorem dnfRefIndices_restrictRename_le {n m r B k w : Nat}
    (cStar : Fin r → Fin B) (b : Nat)
    (G : ResKDNF (multiCopyVarCount n m r B k))
    (hcStar : ((List.finRange r).filter
      (fun u => decide ((u, cStar u) ∈ (G.flatMap termPairList).dedup))).length ≤ w) :
    (dnfRefIndices (restrictRenameMCDNF cStar b G)).length ≤ w := by
  have hsub : ∀ u ∈ dnfRefIndices (restrictRenameMCDNF cStar b G),
      u ∈ (List.finRange r).filter
        (fun u' => decide ((u', cStar u') ∈ (G.flatMap termPairList).dedup)) := by
    intro u hu
    obtain ⟨x, hx_vars, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
    obtain ⟨t', ht'_mem, hx_t'⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hx_vars)
    obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hx_t'
    obtain ⟨t, htG, hrt⟩ := List.mem_filterMap.mp ht'_mem
    dsimp only [restrictRenameMCTerm] at hrt
    split_ifs at hrt
    injection hrt with ht'_eq
    rw [← ht'_eq] at hlt'
    obtain ⟨l, hlt, hmap⟩ := List.mem_filterMap.mp hlt'
    obtain ⟨y, hren, hly⟩ := Option.map_eq_some_iff.mp hmap
    have hxy : y = lt'.var := congrArg Lit.var hly
    subst hxy
    dsimp only [mcRen] at hren
    cases hsym : decodeMCSym l.var with
    | payload c z =>
        rw [hsym] at hren
        dsimp only at hren
        by_cases hc : c = cStar (refMentionIndex z)
        · rw [ite_pos_eq hc] at hren
          injection hren with hzy
          rw [← hzy]
          have hown : mcVarOwner l.var = (refMentionIndex z, cStar (refMentionIndex z)) := by
            dsimp only [mcVarOwner]; rw [hsym, hc]
          have htp : (refMentionIndex z, cStar (refMentionIndex z)) ∈ termPairList t :=
            (termPairList_spec t).2.2.2 _ |>.mpr ⟨l, hlt, hown⟩
          have hin_S : (refMentionIndex z, cStar (refMentionIndex z)) ∈
              (G.flatMap termPairList).dedup :=
            List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, htG, htp⟩)
          exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hin_S⟩
        · rw [ite_neg_eq hc] at hren; cases hren
    | pShare _ _ _ => rw [hsym] at hren; cases hren
    | cpShare _ _ _ => rw [hsym] at hren; cases hren
  exact Nat.le_trans (nodup_sublist_len_le (List.nodup_dedup _) hsub) hcStar

/-! ### Variable-Support Decision Trees & Index-Width `DAGRes` Simulation -/

private def buildVarsDT {N : Nat} : List (Fin N) → ResKDNF N → Assignment N → ResKDT N
  | [], H, cur => .leaf (H.eval cur)
  | v :: vs, H, cur =>
      .branch v
        (buildVarsDT vs H (fun x => if x = v then false else cur x))
        (buildVarsDT vs H (fun x => if x = v then true else cur x))

private def dnfToDT {N : Nat} (H : ResKDNF N) : ResKDT N :=
  buildVarsDT (dnfVars H) H (fun _ => false)

private def dtVars {N : Nat} : ResKDT N → List (Fin N)
  | .leaf _ => []
  | .branch v lo hi => v :: (dtVars lo ++ dtVars hi)

private theorem dtVars_buildVarsDT_sub {N : Nat} :
    ∀ (vs : List (Fin N)) (H : ResKDNF N) (cur : Assignment N) (u : Fin N),
      u ∈ dtVars (buildVarsDT vs H cur) → u ∈ vs
  | [], _, _, _, hu => by cases hu
  | v :: vs, H, cur, u, hu => by
      dsimp only [buildVarsDT, dtVars] at hu
      rcases List.mem_cons.mp hu with rfl | hrest
      · exact List.mem_cons_self
      · rcases List.mem_append.mp hrest with hlo | hhi
        · exact List.mem_cons_of_mem v (dtVars_buildVarsDT_sub vs H _ u hlo)
        · exact List.mem_cons_of_mem v (dtVars_buildVarsDT_sub vs H _ u hhi)

private theorem dnf_eval_congr {N : Nat} (H : ResKDNF N) {a₁ a₂ : Assignment N}
    (heq : ∀ x ∈ dnfVars H, a₁ x = a₂ x) : H.eval a₁ = H.eval a₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [ResKDNF.eval_eq_true_iff, ResKTerm.eval_eq_true_iff, Lit.eval]
  refine ⟨fun ⟨t, ht, hlits⟩ => ⟨t, ht, fun l hl => ?_⟩,
    fun ⟨t, ht, hlits⟩ => ⟨t, ht, fun l hl => ?_⟩⟩
  · have hx : l.var ∈ dnfVars H :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hl⟩)
    rw [← heq l.var hx]; exact hlits l hl
  · have hx : l.var ∈ dnfVars H :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨t, ht, List.mem_map_of_mem hl⟩)
    rw [heq l.var hx]; exact hlits l hl

private theorem buildVarsDT_eval_aux {N : Nat} (H : ResKDNF N) :
    ∀ (vs : List (Fin N)) (cur a : Assignment N),
      (∀ x ∈ dnfVars H, x ∈ vs ∨ cur x = a x) →
      (buildVarsDT vs H cur).eval a = H.eval a
  | [], cur, a, hcov => by
      dsimp only [buildVarsDT, ResKDT.eval]
      exact dnf_eval_congr H fun x hx => (hcov x hx).elim (fun h => by cases h) id
  | v :: vs, cur, a, hcov => by
      dsimp only [buildVarsDT, ResKDT.eval]
      cases hav : a v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine buildVarsDT_eval_aux H vs _ a fun x hx => ?_
          by_cases hxv : x = v
          · subst hxv; exact Or.inr (by simp [hav])
          · rcases hcov x hx with hmem | hcur
            · exact Or.inl (List.mem_of_ne_of_mem hxv hmem)
            · exact Or.inr (by simp [hxv, hcur])
      | true =>
          simp only [↓reduceIte]
          refine buildVarsDT_eval_aux H vs _ a fun x hx => ?_
          by_cases hxv : x = v
          · subst hxv; exact Or.inr (by simp [hav])
          · rcases hcov x hx with hmem | hcur
            · exact Or.inl (List.mem_of_ne_of_mem hxv hmem)
            · exact Or.inr (by simp [hxv, hcur])

private theorem dnfToDT_eval {N : Nat} (H : ResKDNF N) (a : Assignment N) :
    (dnfToDT H).eval a = H.eval a :=
  buildVarsDT_eval_aux H (dnfVars H) (fun _ => false) a (fun _ hx => Or.inl hx)

private theorem isNonTautClause_iff_local {N : Nat} (C : Clause N) :
    isNonTautClause C = true ↔ ∀ l ∈ C, negLit l ∉ C := by
  dsimp only [isNonTautClause]
  rw [List.all_eq_true]
  exact ⟨(fun h l hl hneg => by
      have h1 := h l hl; rw [memBool_iff_local.mpr hneg] at h1; cases h1),
    (fun h l hl => by
      cases hm : memBool (negLit l) C with
      | false => rfl
      | true => exact False.elim (h l hl (memBool_iff_local.mp hm)))⟩

private theorem falsifyingAssign_eval_false_local {N : Nat} {C : Clause N}
    (hnt : isNonTautClause C = true) : C.eval (falsifyingAssign C) = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff C _).mp ht
  have hno := (isNonTautClause_iff_local C).mp hnt l hl
  rcases l with ⟨u, (_ | _)⟩
  · dsimp only [Lit.eval, falsifyingAssign] at hle
    rw [memBool_iff_local.mpr hl] at hle; cases hle
  · dsimp only [negLit] at hno
    dsimp only [Lit.eval, falsifyingAssign] at hle
    exact hno (memBool_iff_local.mp (by simpa [beq_iff_eq] using hle))

private theorem nonTaut_append_pos_local {N : Nat} {D : Clause N} {v : Fin N}
    (hnt : isNonTautClause D = true) (hnin : (⟨v, false⟩ : Lit N) ∉ D) :
    isNonTautClause (D ++ [⟨v, true⟩]) = true := by
  refine (isNonTautClause_iff_local _).mpr fun l hl hneg => ?_
  rcases List.mem_append.mp hl with h1 | h2 <;>
    rcases List.mem_append.mp hneg with hn1 | hn2
  · exact (isNonTautClause_iff_local D).mp hnt l h1 hn1
  · have heq := List.mem_singleton.mp hn2
    have hl_eq : l = ⟨v, false⟩ := by
      rcases l with ⟨u, (_ | _)⟩ <;> simp [negLit] at heq; subst heq; rfl
    exact hnin (hl_eq ▸ h1)
  · obtain rfl := List.mem_singleton.mp h2; exact hnin hn1
  · obtain rfl := List.mem_singleton.mp h2; cases List.mem_singleton.mp hn2

private theorem nonTaut_append_neg_local {N : Nat} {D : Clause N} {v : Fin N}
    (hnt : isNonTautClause D = true) (hnin : (⟨v, true⟩ : Lit N) ∉ D) :
    isNonTautClause (D ++ [⟨v, false⟩]) = true := by
  refine (isNonTautClause_iff_local _).mpr fun l hl hneg => ?_
  rcases List.mem_append.mp hl with h1 | h2 <;>
    rcases List.mem_append.mp hneg with hn1 | hn2
  · exact (isNonTautClause_iff_local D).mp hnt l h1 hn1
  · have heq := List.mem_singleton.mp hn2
    have hl_eq : l = ⟨v, true⟩ := by
      rcases l with ⟨u, (_ | _)⟩ <;> simp [negLit] at heq; subst heq; rfl
    exact hnin (hl_eq ▸ h1)
  · obtain rfl := List.mem_singleton.mp h2; exact hnin hn1
  · obtain rfl := List.mem_singleton.mp h2; cases List.mem_singleton.mp hn2

private theorem buildVarsDT_zeroBranch_props {N : Nat} (H : ResKDNF N) :
    ∀ (vs : List (Fin N)) (cur : Assignment N) (acc : Clause N),
      vs.Nodup →
      isNonTautClause acc = true →
      (∀ l ∈ acc, l.var ∉ vs) →
      ∀ C ∈ zeroBranchClausesAux (buildVarsDT vs H cur) acc,
        (∀ l ∈ acc, l ∈ C) ∧
        (∀ l ∈ C, l ∈ acc ∨ l.var ∈ vs) ∧
        isNonTautClause C = true ∧
        (∀ a : Assignment N, Clause.eval C a = false → (buildVarsDT vs H cur).eval a = false)
  | [], cur, acc, _, hnt, _, C, hC => by
      dsimp only [buildVarsDT, zeroBranchClausesAux] at hC ⊢
      cases hev : H.eval cur with
      | true => rw [hev] at hC; cases hC
      | false =>
          rw [hev] at hC
          obtain rfl := List.mem_singleton.mp hC
          exact ⟨fun _ h => h, fun _ h => Or.inl h, hnt, fun _ _ => rfl⟩
  | v :: vs, cur, acc, hnd, hnt, hdisj, C, hC => by
      obtain ⟨hv_nin_vs, hnd_vs⟩ := List.nodup_cons.mp hnd
      have hnin_pos : (⟨v, true⟩ : Lit N) ∉ acc :=
        fun hm => hdisj ⟨v, true⟩ hm List.mem_cons_self
      have hnin_neg : (⟨v, false⟩ : Lit N) ∉ acc :=
        fun hm => hdisj ⟨v, false⟩ hm List.mem_cons_self
      dsimp only [buildVarsDT, zeroBranchClausesAux] at hC
      rcases List.mem_append.mp hC with hlo | hhi
      · obtain ⟨hsub, hvars, hntC, hev⟩ :=
          buildVarsDT_zeroBranch_props H vs (fun x => if x = v then false else cur x)
            (acc ++ [⟨v, true⟩]) hnd_vs (nonTaut_append_pos_local hnt hnin_neg)
            (fun l hl hmem_vs => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact hdisj l h1 (List.mem_cons_of_mem v hmem_vs)
              · obtain rfl := List.mem_singleton.mp h2; exact hv_nin_vs hmem_vs)
            C hlo
        refine ⟨fun l hl => hsub l (List.mem_append_left _ hl),
          fun l hl => ?_,
          hntC,
          fun a ha => ?_⟩
        · rcases hvars l hl with hacc' | hvs
          · rcases List.mem_append.mp hacc' with h1 | h2
            · exact Or.inl h1
            · obtain rfl := List.mem_singleton.mp h2; exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem v hvs)
        · have hv_in : (⟨v, true⟩ : Lit N) ∈ C :=
            hsub ⟨v, true⟩ (List.mem_append_right _ List.mem_cons_self)
          have hav : a v = false := by
            cases hb : a v with
            | false => rfl
            | true =>
                have ht := (Clause.eval_eq_true_iff C a).mpr ⟨⟨v, true⟩, hv_in, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          dsimp only [buildVarsDT, ResKDT.eval]
          rw [hav]; exact hev a ha
      · obtain ⟨hsub, hvars, hntC, hev⟩ :=
          buildVarsDT_zeroBranch_props H vs (fun x => if x = v then true else cur x)
            (acc ++ [⟨v, false⟩]) hnd_vs (nonTaut_append_neg_local hnt hnin_pos)
            (fun l hl hmem_vs => by
              rcases List.mem_append.mp hl with h1 | h2
              · exact hdisj l h1 (List.mem_cons_of_mem v hmem_vs)
              · obtain rfl := List.mem_singleton.mp h2; exact hv_nin_vs hmem_vs)
            C hhi
        refine ⟨fun l hl => hsub l (List.mem_append_left _ hl),
          fun l hl => ?_,
          hntC,
          fun a ha => ?_⟩
        · rcases hvars l hl with hacc' | hvs
          · rcases List.mem_append.mp hacc' with h1 | h2
            · exact Or.inl h1
            · obtain rfl := List.mem_singleton.mp h2; exact Or.inr List.mem_cons_self
          · exact Or.inr (List.mem_cons_of_mem v hvs)
        · have hv_in : (⟨v, false⟩ : Lit N) ∈ C :=
            hsub ⟨v, false⟩ (List.mem_append_right _ List.mem_cons_self)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff C a).mpr ⟨⟨v, false⟩, hv_in, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          dsimp only [buildVarsDT, ResKDT.eval]
          rw [hav]; exact hev a ha

private theorem dnfToDT_zeroBranch_spec {n m r : Nat} (H : ResKDNF (refVarCount n m r))
    {C : Clause (refVarCount n m r)} (hC : C ∈ (dnfToDT H).zeroBranchClauses) :
    (∀ l ∈ C, refMentionIndex l.var ∈ dnfRefIndices H) ∧
    isNonTautClause C = true ∧
    (∀ a : Assignment (refVarCount n m r), Clause.eval C a = false → H.eval a = false) := by
  obtain ⟨_, hvars, hnt, hev⟩ :=
    buildVarsDT_zeroBranch_props H (dnfVars H) (fun _ => false) [] (List.nodup_dedup _) rfl
      (fun _ h => by cases h) C hC
  refine ⟨fun l hl => ?_, hnt, fun a ha => (dnfToDT_eval H a).symm.trans (hev a ha)⟩
  rcases hvars l hl with hnil | hdv
  · cases hnil
  · exact List.mem_dedup.mpr (List.mem_map_of_mem hdv)

private structure IdxDAGTrace {n m r : Nat} (cnf : CNF (refVarCount n m r)) (w_idx : Nat) where
  steps : List (DAGResStep (refVarCount n m r))
  valid : dagStepsValid cnf [] steps = true
  idx_le : ∀ st ∈ steps, refClauseIndexWidth st.clause ≤ w_idx

private theorem dagStepsValid_append_idx {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (s₁ s₂ : List (DAGResStep N)),
      dagStepsValid cnf prev (s₁ ++ s₂) =
        (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂)
  | _, [], _ => by simp [dagStepsValid]
  | prev, s :: ss, s₂ => by
      simp only [List.cons_append, List.map_cons, dagStepsValid, Bool.and_assoc]
      rw [dagStepsValid_append_idx cnf (prev ++ [s.clause]) ss s₂, List.append_assoc]
      rfl

private def IdxDerives {n m r : Nat} (cnf : CNF (refVarCount n m r)) (w_idx : Nat)
    (tr : IdxDAGTrace cnf w_idx) (C : Clause (refVarCount n m r)) : Prop :=
  ∃ (tr' : IdxDAGTrace cnf w_idx) (idx : Nat),
    (∃ ext, tr'.steps = tr.steps ++ ext) ∧
    GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C

private def IdxDerivesAll {n m r : Nat} (cnf : CNF (refVarCount n m r)) (w_idx : Nat)
    (tr : IdxDAGTrace cnf w_idx) (cs : List (Clause (refVarCount n m r))) : Prop :=
  ∃ (tr' : IdxDAGTrace cnf w_idx),
    (∃ ext, tr'.steps = tr.steps ++ ext) ∧
    ∀ C ∈ cs, ∃ idx : Nat, GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C

private theorem idxTrace_mono {n m r w_idx : Nat} {cnf : CNF (refVarCount n m r)}
    {tr tr' : IdxDAGTrace cnf w_idx} (hext : ∃ ext, tr'.steps = tr.steps ++ ext)
    {idx : Nat} {C : Clause (refVarCount n m r)}
    (hget : GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C) :
    GetElem?.getElem? (tr'.steps.map DAGResStep.clause) idx = some C := by
  obtain ⟨ext, heq⟩ := hext
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hget
  rw [heq, List.map_append, List.getElem?_append_left hlt]
  exact hget

private theorem ext_trans_idx {α : Type} {a b c : List α}
    (h1 : ∃ e1, b = a ++ e1) (h2 : ∃ e2, c = b ++ e2) : ∃ e, c = a ++ e := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, List.append_assoc a e1 e2⟩

private theorem idxDerives_push {n m r w_idx : Nat} {cnf : CNF (refVarCount n m r)}
    (tr : IdxDAGTrace cnf w_idx) (s : DAGResStep (refVarCount n m r))
    (hv : s.isValid cnf (tr.steps.map DAGResStep.clause) = true)
    (hw : refClauseIndexWidth s.clause ≤ w_idx) :
    IdxDerives cnf w_idx tr s.clause := by
  let tr' : IdxDAGTrace cnf w_idx :=
    { steps := tr.steps ++ [s]
      valid := by
        rw [dagStepsValid_append_idx, List.nil_append, Bool.and_eq_true]
        exact ⟨tr.valid, by dsimp only [dagStepsValid]; rw [hv]; rfl⟩
      idx_le := fun st hst => by
        rcases List.mem_append.mp hst with h1 | h2
        · exact tr.idx_le st h1
        · obtain rfl := List.mem_singleton.mp h2; exact hw }
  refine ⟨tr', tr.steps.length, ⟨[s], rfl⟩, ?_⟩
  rw [List.map_append, List.map_singleton,
    List.getElem?_append_right (by rw [List.length_map]),
    List.length_map, Nat.sub_self, List.getElem?_cons_zero]

private theorem idxDerives_weaken {n m r w_idx : Nat} {cnf : CNF (refVarCount n m r)}
    (tr : IdxDAGTrace cnf w_idx) {idx : Nat} {C₀ C : Clause (refVarCount n m r)}
    (hget : GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₀)
    (hsub : ∀ l ∈ C₀, l ∈ C) (hw : refClauseIndexWidth C ≤ w_idx) :
    IdxDerives cnf w_idx tr C := by
  refine idxDerives_push tr (.weaken idx C) ?_ hw
  dsimp only [DAGResStep.isValid]
  rw [hget]
  exact List.all_eq_true.mpr fun l hl => decide_eq_true (hsub l hl)

private theorem idxDerives_resolve {n m r w_idx : Nat} {cnf : CNF (refVarCount n m r)}
    (tr : IdxDAGTrace cnf w_idx) (v : Fin (refVarCount n m r)) {iL iR : Nat}
    {C : Clause (refVarCount n m r)}
    (hL : GetElem?.getElem? (tr.steps.map DAGResStep.clause) iL = some (C ++ [⟨v, true⟩]))
    (hR : GetElem?.getElem? (tr.steps.map DAGResStep.clause) iR = some (C ++ [⟨v, false⟩]))
    (hw : refClauseIndexWidth C ≤ w_idx) :
    IdxDerives cnf w_idx tr C := by
  refine idxDerives_push tr (.resolve v iL iR C) ?_ hw
  dsimp only [DAGResStep.isValid]
  rw [hL, hR]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨List.mem_append_right _ List.mem_cons_self,
      List.mem_append_right _ List.mem_cons_self⟩, ?_⟩, ?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (List.mem_singleton.mp h2)
  · intro l hl
    rcases List.mem_append.mp hl with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (List.mem_singleton.mp h2)

private theorem refClauseIndexWidth_le_of_support {n m r w_idx : Nat}
    {D : Clause (refVarCount n m r)} {U : List (Fin r)}
    (hD : ∀ l ∈ D, refMentionIndex l.var ∈ U) (hU : U.dedup.length ≤ w_idx) :
    refClauseIndexWidth D ≤ w_idx := by
  dsimp only [refClauseIndexWidth, refClauseIndices]
  refine Nat.le_trans (nodup_sublist_len_le (List.nodup_dedup _) fun u hu => ?_) hU
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hu)
  exact List.mem_dedup.mpr (hD l hl)

private theorem clause_eval_false_of_append_local {N : Nat} {D : Clause N} {s : Lit N}
    {a : Assignment N} (ha : Clause.eval (D ++ [s]) a = false) :
    Clause.eval D a = false ∧ s.eval a = false := by
  refine ⟨Bool.eq_false_iff.mpr fun ht => ?_, Bool.eq_false_iff.mpr fun ht => ?_⟩
  · obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff D a).mp ht
    have ht' := (Clause.eval_eq_true_iff (D ++ [s]) a).mpr ⟨l, List.mem_append_left _ hl, hle⟩
    rw [ht'] at ha; cases ha
  · have ht' := (Clause.eval_eq_true_iff (D ++ [s]) a).mpr
      ⟨s, List.mem_append_right _ List.mem_cons_self, ht⟩
    rw [ht'] at ha; cases ha

private theorem idxDerives_along_second_dt {n m r w_idx : Nat}
    {cnf : CNF (refVarCount n m r)} {T₂ : ResKDT (refVarCount n m r)} {U : List (Fin r)}
    (hU : U.dedup.length ≤ w_idx) :
    ∀ (S₂ : ResKDT (refVarCount n m r)) (acc₂ D : Clause (refVarCount n m r))
      (tr : IdxDAGTrace cnf w_idx),
      (∀ C₂ ∈ T₂.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
      (∀ C₂ ∈ zeroBranchClausesAux S₂ acc₂, C₂ ∈ T₂.zeroBranchClauses) →
      (∀ l ∈ acc₂, l ∈ D) →
      (∀ v ∈ dtVars S₂, refMentionIndex v ∈ U) →
      (∀ l ∈ D, refMentionIndex l.var ∈ U) →
      isNonTautClause D = true →
      (∀ a : Assignment (refVarCount n m r), Clause.eval D a = false → S₂.eval a = false) →
      IdxDerives cnf w_idx tr D
  | .leaf false, acc₂, D, tr, hT₂, hsubZ, haccD, _, hD_U, _, _ => by
      obtain ⟨idx, hidx⟩ := hT₂ acc₂ (hsubZ acc₂ List.mem_cons_self)
      exact idxDerives_weaken tr hidx haccD (refClauseIndexWidth_le_of_support hD_U hU)
  | .leaf true, _, D, _, _, _, _, _, _, hnt, hsem => by
      exfalso
      have hev := hsem (falsifyingAssign D) (falsifyingAssign_eval_false_local hnt)
      cases hev
  | .branch v lo hi, acc₂, D, tr, hT₂, hsubZ, haccD, hS_U, hD_U, hnt, hsem => by
      dsimp only [zeroBranchClausesAux] at hsubZ
      have hv_U : refMentionIndex v ∈ U := hS_U v List.mem_cons_self
      have hlo_U : ∀ u ∈ dtVars lo, refMentionIndex u ∈ U :=
        fun u hu => hS_U u (List.mem_cons_of_mem v (List.mem_append_left _ hu))
      have hhi_U : ∀ u ∈ dtVars hi, refMentionIndex u ∈ U :=
        fun u hu => hS_U u (List.mem_cons_of_mem v (List.mem_append_right _ hu))
      by_cases hpos : (⟨v, true⟩ : Lit (refVarCount n m r)) ∈ D
      · refine idxDerives_along_second_dt hU lo (acc₂ ++ [⟨v, true⟩]) D tr hT₂
          (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_left _ hC₂))
          (fun l hl => (List.mem_append.mp hl).elim (haccD l)
            (fun h => (List.mem_singleton.mp h) ▸ hpos))
          hlo_U hD_U hnt (fun a ha => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, true⟩, hpos, by simp [Lit.eval, hb]⟩
              rw [ht] at ha; cases ha
        have hs := hsem a ha; dsimp only [ResKDT.eval] at hs; rwa [hav] at hs
      · by_cases hneg : (⟨v, false⟩ : Lit (refVarCount n m r)) ∈ D
        · refine idxDerives_along_second_dt hU hi (acc₂ ++ [⟨v, false⟩]) D tr hT₂
            (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_right _ hC₂))
            (fun l hl => (List.mem_append.mp hl).elim (haccD l)
              (fun h => (List.mem_singleton.mp h) ▸ hneg))
            hhi_U hD_U hnt (fun a ha => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          have hs := hsem a ha; dsimp only [ResKDT.eval] at hs; rwa [hav] at hs
        · obtain ⟨tr₁, iL, e₁, hgL⟩ :=
            idxDerives_along_second_dt hU lo (acc₂ ++ [⟨v, true⟩]) (D ++ [⟨v, true⟩]) tr hT₂
              (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_left _ hC₂))
              (fun l hl => (List.mem_append.mp hl).elim
                (fun h => List.mem_append_left _ (haccD l h))
                (List.mem_append_right _))
              hlo_U
              (fun l hl => (List.mem_append.mp hl).elim (hD_U l)
                (fun h => by obtain rfl := List.mem_singleton.mp h; exact hv_U))
              (nonTaut_append_pos_local hnt hneg)
              (fun a ha => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_local ha
                have hav : a v = false := by
                  cases hb : a v with
                  | false => rfl
                  | true => simp [Lit.eval, hb] at hlit
                have hs := hsem a hD; dsimp only [ResKDT.eval] at hs; rwa [hav] at hs)
          obtain ⟨tr₂, iR, e₂, hgR⟩ :=
            idxDerives_along_second_dt hU hi (acc₂ ++ [⟨v, false⟩]) (D ++ [⟨v, false⟩]) tr₁
              (fun C₂ hC₂ => by obtain ⟨idx, hidx⟩ := hT₂ C₂ hC₂; exact ⟨idx, idxTrace_mono e₁ hidx⟩)
              (fun C₂ hC₂ => hsubZ C₂ (List.mem_append_right _ hC₂))
              (fun l hl => (List.mem_append.mp hl).elim
                (fun h => List.mem_append_left _ (haccD l h))
                (List.mem_append_right _))
              hhi_U
              (fun l hl => (List.mem_append.mp hl).elim (hD_U l)
                (fun h => by obtain rfl := List.mem_singleton.mp h; exact hv_U))
              (nonTaut_append_neg_local hnt hpos)
              (fun a ha => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_local ha
                have hav : a v = true := by
                  cases hb : a v with
                  | true => rfl
                  | false => simp [Lit.eval, hb] at hlit
                have hs := hsem a hD; dsimp only [ResKDT.eval] at hs; rwa [hav] at hs)
          have hgL' := idxTrace_mono e₂ hgL
          obtain ⟨tr₃, idx, e₃, hg₃⟩ := idxDerives_resolve tr₂ v hgL' hgR
            (refClauseIndexWidth_le_of_support hD_U hU)
          exact ⟨tr₃, idx, ext_trans_idx e₁ (ext_trans_idx e₂ e₃), hg₃⟩

private theorem idxDerives_along_first_dt {n m r w_idx : Nat}
    {cnf : CNF (refVarCount n m r)} {T₁ T₂ : ResKDT (refVarCount n m r)} {U : List (Fin r)}
    (hU : U.dedup.length ≤ w_idx)
    (hT₂_U : ∀ v ∈ dtVars T₂, refMentionIndex v ∈ U) :
    ∀ (S₁ : ResKDT (refVarCount n m r)) (acc₁ D : Clause (refVarCount n m r))
      (tr : IdxDAGTrace cnf w_idx),
      (∀ C₁ ∈ T₁.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₁) →
      (∀ C₂ ∈ T₂.zeroBranchClauses,
        ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C₂) →
      (∀ C₁ ∈ zeroBranchClausesAux S₁ acc₁, C₁ ∈ T₁.zeroBranchClauses) →
      (∀ l ∈ acc₁, l ∈ D) →
      (∀ v ∈ dtVars S₁, refMentionIndex v ∈ U) →
      (∀ l ∈ D, refMentionIndex l.var ∈ U) →
      isNonTautClause D = true →
      (∀ a : Assignment (refVarCount n m r),
        Clause.eval D a = false → S₁.eval a = true → T₂.eval a = false) →
      IdxDerives cnf w_idx tr D
  | .leaf false, acc₁, D, tr, hT₁, _, hsubZ, haccD, _, hD_U, _, _ => by
      obtain ⟨idx, hidx⟩ := hT₁ acc₁ (hsubZ acc₁ List.mem_cons_self)
      exact idxDerives_weaken tr hidx haccD (refClauseIndexWidth_le_of_support hD_U hU)
  | .leaf true, _, D, tr, _, hT₂, _, _, _, hD_U, hnt, hsem =>
      idxDerives_along_second_dt hU T₂ [] D tr hT₂ (fun _ h => h) (fun _ h => by cases h)
        hT₂_U hD_U hnt (fun a ha => hsem a ha rfl)
  | .branch v lo hi, acc₁, D, tr, hT₁, hT₂, hsubZ, haccD, hS_U, hD_U, hnt, hsem => by
      dsimp only [zeroBranchClausesAux] at hsubZ
      have hv_U : refMentionIndex v ∈ U := hS_U v List.mem_cons_self
      have hlo_U : ∀ u ∈ dtVars lo, refMentionIndex u ∈ U :=
        fun u hu => hS_U u (List.mem_cons_of_mem v (List.mem_append_left _ hu))
      have hhi_U : ∀ u ∈ dtVars hi, refMentionIndex u ∈ U :=
        fun u hu => hS_U u (List.mem_cons_of_mem v (List.mem_append_right _ hu))
      by_cases hpos : (⟨v, true⟩ : Lit (refVarCount n m r)) ∈ D
      · refine idxDerives_along_first_dt hU hT₂_U lo (acc₁ ++ [⟨v, true⟩]) D tr hT₁ hT₂
          (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_left _ hC₁))
          (fun l hl => (List.mem_append.mp hl).elim (haccD l)
            (fun h => (List.mem_singleton.mp h) ▸ hpos))
          hlo_U hD_U hnt (fun a ha hlo => ?_)
        have hav : a v = false := by
          cases hb : a v with
          | false => rfl
          | true =>
              have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, true⟩, hpos, by simp [Lit.eval, hb]⟩
              rw [ht] at ha; cases ha
        refine hsem a ha ?_; dsimp only [ResKDT.eval]; rw [hav]; exact hlo
      · by_cases hneg : (⟨v, false⟩ : Lit (refVarCount n m r)) ∈ D
        · refine idxDerives_along_first_dt hU hT₂_U hi (acc₁ ++ [⟨v, false⟩]) D tr hT₁ hT₂
            (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_right _ hC₁))
            (fun l hl => (List.mem_append.mp hl).elim (haccD l)
              (fun h => (List.mem_singleton.mp h) ▸ hneg))
            hhi_U hD_U hnt (fun a ha hhi => ?_)
          have hav : a v = true := by
            cases hb : a v with
            | true => rfl
            | false =>
                have ht := (Clause.eval_eq_true_iff D a).mpr ⟨⟨v, false⟩, hneg, by simp [Lit.eval, hb]⟩
                rw [ht] at ha; cases ha
          refine hsem a ha ?_; dsimp only [ResKDT.eval]; rw [hav]; exact hhi
        · obtain ⟨tr₁, iL, e₁, hgL⟩ :=
            idxDerives_along_first_dt hU hT₂_U lo (acc₁ ++ [⟨v, true⟩]) (D ++ [⟨v, true⟩]) tr
              hT₁ hT₂
              (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_left _ hC₁))
              (fun l hl => (List.mem_append.mp hl).elim
                (fun h => List.mem_append_left _ (haccD l h))
                (List.mem_append_right _))
              hlo_U
              (fun l hl => (List.mem_append.mp hl).elim (hD_U l)
                (fun h => by obtain rfl := List.mem_singleton.mp h; exact hv_U))
              (nonTaut_append_pos_local hnt hneg)
              (fun a ha hlo => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_local ha
                have hav : a v = false := by
                  cases hb : a v with
                  | false => rfl
                  | true => simp [Lit.eval, hb] at hlit
                refine hsem a hD ?_; dsimp only [ResKDT.eval]; rw [hav]; exact hlo)
          obtain ⟨tr₂, iR, e₂, hgR⟩ :=
            idxDerives_along_first_dt hU hT₂_U hi (acc₁ ++ [⟨v, false⟩]) (D ++ [⟨v, false⟩]) tr₁
              (fun C₁ hC₁ => by obtain ⟨idx, hidx⟩ := hT₁ C₁ hC₁; exact ⟨idx, idxTrace_mono e₁ hidx⟩)
              (fun C₂ hC₂ => by obtain ⟨idx, hidx⟩ := hT₂ C₂ hC₂; exact ⟨idx, idxTrace_mono e₁ hidx⟩)
              (fun C₁ hC₁ => hsubZ C₁ (List.mem_append_right _ hC₁))
              (fun l hl => (List.mem_append.mp hl).elim
                (fun h => List.mem_append_left _ (haccD l h))
                (List.mem_append_right _))
              hhi_U
              (fun l hl => (List.mem_append.mp hl).elim (hD_U l)
                (fun h => by obtain rfl := List.mem_singleton.mp h; exact hv_U))
              (nonTaut_append_neg_local hnt hpos)
              (fun a ha hhi => by
                obtain ⟨hD, hlit⟩ := clause_eval_false_of_append_local ha
                have hav : a v = true := by
                  cases hb : a v with
                  | true => rfl
                  | false => simp [Lit.eval, hb] at hlit
                refine hsem a hD ?_; dsimp only [ResKDT.eval]; rw [hav]; exact hhi)
          have hgL' := idxTrace_mono e₂ hgL
          obtain ⟨tr₃, idx, e₃, hg₃⟩ := idxDerives_resolve tr₂ v hgL' hgR
            (refClauseIndexWidth_le_of_support hD_U hU)
          exact ⟨tr₃, idx, ext_trans_idx e₁ (ext_trans_idx e₂ e₃), hg₃⟩

private theorem idxDerivesAll_from_list {n m r w_idx : Nat} {cnf : CNF (refVarCount n m r)}
    (cs : List (Clause (refVarCount n m r))) (tr : IdxDAGTrace cnf w_idx)
    (hstep : ∀ C ∈ cs, ∀ tr0 : IdxDAGTrace cnf w_idx,
      (∃ ext0, tr0.steps = tr.steps ++ ext0) → IdxDerives cnf w_idx tr0 C) :
    IdxDerivesAll cnf w_idx tr cs := by
  induction cs generalizing tr with
  | nil => exact ⟨tr, ⟨[], (List.append_nil _).symm⟩, fun _ h => by cases h⟩
  | cons C cs ih =>
      obtain ⟨tr₁, idx₁, e₁, hg₁⟩ := hstep C List.mem_cons_self tr ⟨[], (List.append_nil _).symm⟩
      obtain ⟨tr₂, e₂, hall⟩ := ih tr₁ fun C' hC' tr0 he0 =>
        hstep C' (List.mem_cons_of_mem C hC') tr0 (ext_trans_idx e₁ he0)
      refine ⟨tr₂, ext_trans_idx e₁ e₂, fun D hD => ?_⟩
      rcases List.mem_cons.mp hD with rfl | hrest
      · exact ⟨idx₁, idxTrace_mono e₂ hg₁⟩
      · exact hall D hrest

private theorem clause_entails_sub_of_nonTaut {N : Nat} {cl' D : Clause N}
    (hnt : isNonTautClause D = true)
    (hent : ∀ a : Assignment N, Clause.eval D a = false → Clause.eval cl' a = false) :
    ∀ l ∈ cl', l ∈ D := by
  intro l hl'
  by_cases hin : l ∈ D
  · exact hin
  · exfalso
    let a₀ := falsifyingAssign D
    by_cases hneg : negLit l ∈ D
    · have hl_t : l.eval a₀ = true := by
        rcases l with ⟨v, (_ | _)⟩
        · dsimp only [negLit] at hneg
          have hpos_not : memBool ⟨v, false⟩ D = false := by
            cases hm : memBool ⟨v, false⟩ D with
            | false => rfl
            | true =>
                exact False.elim ((isNonTautClause_iff_local D).mp hnt ⟨v, true⟩ hneg
                  (memBool_iff_local.mp hm))
          simp [Lit.eval, a₀, falsifyingAssign, hpos_not]
        · change (⟨v, false⟩ : Lit N) ∈ D at hneg
          dsimp only [Lit.eval, a₀, falsifyingAssign]
          rw [memBool_iff_local.mpr hneg]; rfl
      have hcl_t : cl'.eval a₀ = true := (Clause.eval_eq_true_iff cl' a₀).mpr ⟨l, hl', hl_t⟩
      have hcl_f := hent a₀ (falsifyingAssign_eval_false_local hnt)
      rw [hcl_t] at hcl_f; cases hcl_f
    · let a₁ : Assignment N := fun u => if u = l.var then l.sign else a₀ u
      have hD_f : D.eval a₁ = false := by
        apply Bool.eq_false_iff.mpr
        intro ht
        obtain ⟨m, hm, hme⟩ := (Clause.eval_eq_true_iff D a₁).mp ht
        by_cases hmv : m.var = l.var
        · rcases m with ⟨mv, ms⟩; rcases l with ⟨lv, ls⟩
          dsimp only at hmv; subst hmv
          dsimp only [Lit.eval, a₁] at hme
          rw [ite_pos_eq rfl] at hme
          have hls : ls = ms := beq_iff_eq.mp hme
          subst hls
          exact hin hm
        · have hev₀ : m.eval a₀ = true := by
            dsimp only [Lit.eval, a₁] at hme
            rwa [ite_neg_eq hmv] at hme
          have hDt := (Clause.eval_eq_true_iff D a₀).mpr ⟨m, hm, hev₀⟩
          rw [falsifyingAssign_eval_false_local hnt] at hDt; cases hDt
      have hl_t : l.eval a₁ = true := by simp [Lit.eval, a₁]
      have hcl_t : cl'.eval a₁ = true := (Clause.eval_eq_true_iff cl' a₁).mpr ⟨l, hl', hl_t⟩
      have hcl_f := hent a₁ hD_f
      rw [hcl_t] at hcl_f; cases hcl_f

private theorem resKStepsValid_getElem_local {N k : Nat} {cnf : CNF N} :
    ∀ (prev : List (ResKDNF N)) (steps : List (ResKStep N)),
      resKStepsValid k cnf prev steps = true →
      ∀ idx (hidx : idx < steps.length),
        (steps[idx]'hidx).isValid k cnf (prev ++ (steps.take idx).map ResKStep.dnf) = true
  | _, [], _, _, hidx => absurd hidx (Nat.not_lt_zero _)
  | prev, st :: _, hv, 0, _ => by
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | prev, st :: rest, hv, idx + 1, hidx => by
      simp only [resKStepsValid, Bool.and_eq_true] at hv
      have ih := resKStepsValid_getElem_local (prev ++ [st.dnf]) rest hv.2 idx
        (Nat.lt_of_succ_lt_succ hidx)
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using ih

private theorem resKStep_two_premise_local {N k : Nat} {cnf : CNF N}
    {prev : List (ResKDNF N)} {s : ResKStep N}
    (hv : s.isValid k cnf prev = true) :
    (∃ c ∈ cnf, s = .axiomClause c) ∨
    (∃ (i₁ : Nat) (G₁ : ResKDNF N), prev[i₁]? = some G₁ ∧
      ∀ a : Assignment N, G₁.eval a = true → s.dnf.eval a = true) ∨
    (∃ (i₁ i₂ : Nat) (G₁ G₂ : ResKDNF N),
      prev[i₁]? = some G₁ ∧ prev[i₂]? = some G₂ ∧
      ∀ a : Assignment N, G₁.eval a = true → G₂.eval a = true → s.dnf.eval a = true) := by
  cases s with
  | axiomClause c =>
      dsimp only [ResKStep.isValid] at hv
      rw [Bool.and_eq_true] at hv
      exact Or.inl ⟨c, of_decide_eq_true hv.2, rfl⟩
  | weaken idx F =>
      dsimp only [ResKStep.isValid] at hv
      cases hget : prev[idx]? with
      | none => rw [hget] at hv; cases hv
      | some G =>
          rw [hget] at hv
          obtain ⟨_, hsub⟩ := (Bool.and_eq_true _ _).mp hv
          refine Or.inr (Or.inl ⟨idx, G, hget, fun a ha => ?_⟩)
          obtain ⟨t, ht, hte⟩ := (ResKDNF.eval_eq_true_iff G a).mp ha
          obtain ⟨s₀, hs₀, hsub_st⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub t ht)
          exact (ResKDNF.eval_eq_true_iff F a).mpr
            ⟨s₀, hs₀, ResKTerm.eval_of_sub (termSubBool_eq_true_iff.mp hsub_st) hte⟩
  | andIntro i₁ i₂ t₁ t₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true] at hv
              obtain ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, htF⟩, htlits⟩, hG₁⟩, hG₂⟩ := hv
              refine Or.inr (Or.inr ⟨i₁, i₂, G₁, G₂, h1, h2, fun a ha₁ ha₂ => ?_⟩)
              obtain ⟨s₁, hs₁, he₁⟩ := (ResKDNF.eval_eq_true_iff G₁ a).mp ha₁
              obtain ⟨s₂, hs₂, he₂⟩ := (ResKDNF.eval_eq_true_iff G₂ a).mp ha₂
              rcases hG₁ s₁ hs₁ with rfl | hs₁F
              · rcases hG₂ s₂ hs₂ with rfl | hs₂F
                · refine (ResKDNF.eval_eq_true_iff F a).mpr ⟨t, htF, ?_⟩
                  refine (ResKTerm.eval_eq_true_iff t a).mpr fun l hl => ?_
                  rcases htlits l hl with hl₁ | hl₂
                  · exact (ResKTerm.eval_eq_true_iff s₁ a).mp he₁ l hl₁
                  · exact (ResKTerm.eval_eq_true_iff s₂ a).mp he₂ l hl₂
                · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₂, hs₂F, he₂⟩
              · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₁, hs₁F, he₁⟩
  | cut i₁ i₂ t F =>
      dsimp only [ResKStep.isValid] at hv
      cases h1 : prev[i₁]? with
      | none => rw [h1] at hv; cases hv
      | some G₁ =>
          cases h2 : prev[i₂]? with
          | none => rw [h1, h2] at hv; cases hv
          | some G₂ =>
              rw [h1, h2] at hv
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                Bool.or_eq_true, List.any_eq_true] at hv
              obtain ⟨⟨⟨_, _⟩, hG₁⟩, hG₂⟩ := hv
              refine Or.inr (Or.inr ⟨i₁, i₂, G₁, G₂, h1, h2, fun a ha₁ ha₂ => ?_⟩)
              obtain ⟨s₁, hs₁, he₁⟩ := (ResKDNF.eval_eq_true_iff G₁ a).mp ha₁
              rcases hG₁ s₁ hs₁ with rfl | hs₁F
              · obtain ⟨s₂, hs₂, he₂⟩ := (ResKDNF.eval_eq_true_iff G₂ a).mp ha₂
                rcases hG₂ s₂ hs₂ with ⟨l, hlt, rfl⟩ | hs₂F
                · have hl1 := (ResKTerm.eval_eq_true_iff s₁ a).mp he₁ l hlt
                  have hl2 := (ResKTerm.eval_eq_true_iff [negLit l] a).mp he₂ (negLit l)
                    List.mem_cons_self
                  rw [Lit.eval_negLit, hl1] at hl2; cases hl2
                · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₂, hs₂F, he₂⟩
              · exact (ResKDNF.eval_eq_true_iff F a).mpr ⟨s₁, hs₁F, he₁⟩

private def pluckStepTotal {n m w k B : Nat} (hk : 1 ≤ k)
    (st : ResKStep (multiCopyVarCount n m (garlikR n w k) B k)) :
    ResKDNF (multiCopyVarCount n m (garlikR n w k) B k) ×
      List (PluckRecord n m (garlikR n w k) B k) :=
  if hkdnf : isKDNF k st.dnf = true then
    (pluckDNF hk st.dnf hkdnf).val
  else
    ([], [])

private theorem pluckStepTotal_eq_of_kdnf {n m w k B : Nat} (hk : 1 ≤ k)
    (st : ResKStep (multiCopyVarCount n m (garlikR n w k) B k))
    (hkdnf : isKDNF k st.dnf = true) :
    pluckStepTotal hk st = (pluckDNF hk st.dnf hkdnf).val := by
  dsimp only [pluckStepTotal]
  simp only [hkdnf, ↓reduceDIte]

private theorem flatMap_pluckRecs_le_symbolSize {n m w k B : Nat} (hk : 1 ≤ k) :
    ∀ ss : List (ResKStep (multiCopyVarCount n m (garlikR n w k) B k)),
      (ss.flatMap (fun st => (pluckStepTotal hk st).2)).length ≤ resKStepsSymbolSize ss
  | [] => Nat.le_refl 0
  | s :: ss => by
      rw [List.flatMap_cons, List.length_append]
      dsimp only [resKStepsSymbolSize]
      have ih := flatMap_pluckRecs_le_symbolSize hk ss
      have hhead : (pluckStepTotal hk s).2.length ≤ dnfSize s.dnf := by
        by_cases hkdnf : isKDNF k s.dnf = true
        · rw [pluckStepTotal_eq_of_kdnf hk s hkdnf]
          exact Nat.le_trans (pluckDNF hk s.dnf hkdnf).property.2.2.1
            (Nat.le_of_lt (length_lt_dnfSize s.dnf))
        · have hneg : pluckStepTotal hk s = ([], []) := by
            dsimp only [pluckStepTotal]
            simp only [hkdnf, Bool.false_eq_true, ↓reduceDIte]
          rw [hneg]
          exact Nat.zero_le _
      omega

/-- **Garlík (*CCC 2024* / `arXiv:2003.10230`) Exponential `Res(k)` Lower Bound (`garlikRRefK_unsat_exp_lb`):**
For every `1 ≤ n`, `1 ≤ k`, `garlikR n w k ≤ 2 ^ n`, and unsatisfiable `F : CNF n`, every `Res(k)`
refutation `π : ResKProof k (garlikRRefKCNF F w k)` requires symbol size strictly exceeding `2 ^ w`. -/
theorem garlikRRefK_unsat_exp_lb {n w k : Nat} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hr2 : garlikR n w k ≤ 2 ^ n) (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (π : ResKProof k (garlikRRefKCNF F w k)) :
    2 ^ w < π.symbolSize := by
  by_contra hle_not
  have hpi_le : π.symbolSize ≤ 2 ^ w := Nat.le_of_not_lt hle_not
  let r := garlikR n w k
  let B := garlikCopyCount n F.length w k
  let w_idx := 3 * w + 2
  let cnfMC : CNF (multiCopyVarCount n F.length r B k) := multiCopyRefCNF F r B k
  let π' : ResKProof k cnfMC := π
  have hpi'_le : π'.symbolSize ≤ 2 ^ w := hpi_le
  have hr_pos : 0 < r := by
    dsimp only [r, garlikR, garlikRefW]
    exact Nat.mul_pos (Nat.mul_pos (by decide : 0 < 6) hn) (by omega)
  have hB_pos : 0 < B := garlikCopyCount_pos n F.length w k
  have hsteps_kdnf : ∀ st ∈ π'.steps, isKDNF k st.dnf = true :=
    resKStepsValid_isKDNF_inv k cnfMC π'.steps [] π'.valid
  have hss_le : resKStepsSymbolSize π'.steps ≤ 2 ^ w := by
    dsimp only [ResKProof.symbolSize] at hpi'_le; omega
  let Ks := π'.steps.map (fun st => (((pluckStepTotal hk st).1).flatMap termPairList).dedup)
  have hKs_len : Ks.length ≤ 2 ^ w := by
    dsimp only [Ks]
    rw [List.length_map]
    exact Nat.le_trans (length_le_resKStepsSymbolSize π'.steps) hss_le
  have hKs_card : ∀ S ∈ Ks, S.length ≤ garlikKernelPairs n F.length w k := by
    intro S hS
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hS
    have hkdnf := hsteps_kdnf st hst
    rw [pluckStepTotal_eq_of_kdnf hk st hkdnf]
    exact (pluckDNF hk st.dnf hkdnf).property.2.1
  obtain ⟨cStar, hcStar⟩ := exists_good_active_copies n F.length w k Ks hKs_len hKs_card
  let allRecs := π'.steps.flatMap (fun st => (pluckStepTotal hk st).2)
  have hAllRecs_len : allRecs.length ≤ 2 ^ w :=
    Nat.le_trans (flatMap_pluckRecs_le_symbolSize hk π'.steps) hss_le
  have hAllRecs_valid : ∀ rec ∈ allRecs, ValidPluckRecord n F.length w k B rec := by
    intro rec hrec
    obtain ⟨st, hst, hrec_st⟩ := List.mem_flatMap.mp hrec
    have hkdnf := hsteps_kdnf st hst
    rw [pluckStepTotal_eq_of_kdnf hk st hkdnf] at hrec_st
    exact (pluckDNF hk st.dnf hkdnf).property.2.2.2.1 rec hrec_st
  obtain ⟨b₀, _, hb₀_good⟩ := exists_good_coin_mask hk cStar allRecs hAllRecs_len hAllRecs_valid
  let lineH (st : ResKStep (multiCopyVarCount n F.length r B k)) :
      ResKDNF (refVarCount n F.length r) :=
    restrictRenameMCDNF cStar b₀ (pluckStepTotal hk st).1
  have hlineH_spec : ∀ st ∈ π'.steps,
      (dnfRefIndices (lineH st)).length ≤ w ∧
      ∀ β : Assignment (refVarCount n F.length r),
        (lineH st).eval β = st.dnf.eval (mcPatchAssign cStar b₀ β) := by
    intro st hst
    have hkdnf := hsteps_kdnf st hst
    have hS_in : (((pluckStepTotal hk st).1).flatMap termPairList).dedup ∈ Ks :=
      List.mem_map_of_mem hst
    refine ⟨dnfRefIndices_restrictRename_le cStar b₀ _ (hcStar _ hS_in), fun β => ?_⟩
    dsimp only [lineH]
    rw [restrictRenameMCDNF_eval, pluckStepTotal_eq_of_kdnf hk st hkdnf]
    exact (pluckDNF hk st.dnf hkdnf).property.2.2.2.2 (mcPatchAssign cStar b₀ β) fun rec hrec => by
      have hrec_all : rec ∈ allRecs := List.mem_flatMap.mpr ⟨st, hst, by
        rw [pluckStepTotal_eq_of_kdnf hk st hkdnf]
        exact hrec⟩
      obtain ⟨t, ht, htβ⟩ := hb₀_good rec hrec_all
      exact ⟨t, ht, htβ β⟩
  -- Simulate all prefix steps of `π'.steps` in `IdxDAGTrace (refCNF F r) w_idx`
  have hsim : ∀ (j : Nat) (hj : j ≤ π'.steps.length),
      ∃ tr : IdxDAGTrace (refCNF F r) w_idx,
        ∀ i (hi : i < j),
          ∀ C ∈ (dnfToDT (lineH (π'.steps[i]'(Nat.lt_of_lt_of_le hi hj)))).zeroBranchClauses,
            ∃ idx : Nat, GetElem?.getElem? (tr.steps.map DAGResStep.clause) idx = some C := by
    intro j
    induction j with
    | zero =>
        intro _
        exact ⟨⟨[], rfl, fun _ h => by cases h⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
        intro hj_le
        have hj_lt : j < π'.steps.length := hj_le
        obtain ⟨tr₀, hprev_tr⟩ := ih (Nat.le_of_lt hj_lt)
        let st := π'.steps[j]'hj_lt
        have hst_mem : st ∈ π'.steps := List.getElem_mem hj_lt
        obtain ⟨hHj_w, hHj_sem⟩ := hlineH_spec st hst_mem
        have hv_step := resKStepsValid_getElem_local (cnf := cnfMC)
          [] π'.steps π'.valid j hj_lt
        rw [List.nil_append] at hv_step
        let H_F := lineH st
        let T_F := dnfToDT H_F
        have hstep_all : IdxDerivesAll (refCNF F r) w_idx tr₀ T_F.zeroBranchClauses := by
          rcases resKStep_two_premise_local hv_step with
            ⟨c, hc_cnf, hst_ax⟩ | ⟨i₁, G₁, hget₁, hsem₁⟩ | ⟨i₁, i₂, G₁, G₂, hget₁, hget₂, hsem₁₂⟩
          · -- Case 1: Axiom clause `c ∈ cnfMC`
            have hc_eval : ∀ β : Assignment (refVarCount n F.length r),
                H_F.eval β = c.eval (mcPatchAssign cStar b₀ β) := fun β => by
              dsimp only [H_F]
              rw [hHj_sem β]
              dsimp only [st]
              rw [hst_ax]
              exact clauseToDNF_eval c _
            cases hproj : restrictRenameMCClause cStar b₀ c with
            | none =>
                refine idxDerivesAll_from_list T_F.zeroBranchClauses tr₀ fun C hC _ _ => ?_
                exfalso
                obtain ⟨_, hntC, hevC⟩ := dnfToDT_zeroBranch_spec H_F hC
                have hsat_c := restrictRenameMCClause_eval cStar b₀ c (falsifyingAssign C)
                rw [hproj] at hsat_c
                dsimp only at hsat_c
                have hf_H := hevC (falsifyingAssign C) (falsifyingAssign_eval_false_local hntC)
                rw [hc_eval, hsat_c] at hf_H; cases hf_H
            | some cl' =>
                have hcl'_mem : cl' ∈ refCNF F r :=
                  restrictRenameMCClause_mem_refCNF hr_pos hB_pos cStar b₀ hc_cnf hproj
                have hcl'_w : refClauseIndexWidth cl' ≤ w_idx := by
                  dsimp only [refClauseIndexWidth]
                  rcases refClauseIndices_mem_refCNF_cases hr_pos hcl'_mem with
                    ⟨u, hu⟩ | ⟨a, b, _, hab⟩
                  · rw [hu]; simp only [List.length_cons, List.length_nil, w_idx]; omega
                  · rw [hab]; simp only [List.length_cons, List.length_nil, w_idx]; omega
                have hax_v : (DAGResStep.axiomClause cl').isValid (refCNF F r)
                    (tr₀.steps.map DAGResStep.clause) = true :=
                  decide_eq_true hcl'_mem
                obtain ⟨tr_ax, idx_ax, eax, hg_ax⟩ :=
                  idxDerives_push tr₀ (.axiomClause cl') hax_v hcl'_w
                obtain ⟨tr_z, ez, hall_z⟩ :=
                  idxDerivesAll_from_list T_F.zeroBranchClauses tr_ax fun C hC tr_cur he_cur => by
                    obtain ⟨hC_idx, hntC, hevC⟩ := dnfToDT_zeroBranch_spec H_F hC
                    have hsub_cl : ∀ l ∈ cl', l ∈ C :=
                      clause_entails_sub_of_nonTaut hntC fun β hCf => by
                        have hpr := restrictRenameMCClause_eval cStar b₀ c β
                        rw [hproj] at hpr
                        dsimp only at hpr
                        rw [hpr, ← hc_eval β]
                        exact hevC β hCf
                    have hCw : refClauseIndexWidth C ≤ w_idx :=
                      refClauseIndexWidth_le_of_support hC_idx
                        (Nat.le_trans (List.Sublist.length_le (List.dedup_sublist _))
                          (Nat.le_trans hHj_w (by dsimp only [w_idx]; omega)))
                    exact idxDerives_weaken tr_cur (idxTrace_mono he_cur hg_ax) hsub_cl hCw
                exact ⟨tr_z, ext_trans_idx eax ez, hall_z⟩
          · -- Case 2: 1-premise step (`weaken`)
            obtain ⟨hlt_t, hmap₁⟩ := List.getElem?_eq_some_iff.mp hget₁
            rw [List.length_map, List.length_take] at hlt_t
            have hi₁_j : i₁ < j := Nat.lt_of_lt_of_le hlt_t (Nat.min_le_left _ _)
            have hi₁_lt : i₁ < π'.steps.length := Nat.lt_trans hi₁_j hj_lt
            have hG₁_eq : (π'.steps[i₁]'hi₁_lt).dnf = G₁ := by
              rw [List.getElem_map, List.getElem_take] at hmap₁; exact hmap₁
            let st₁ := π'.steps[i₁]'hi₁_lt
            obtain ⟨hH₁_w, hH₁_sem⟩ := hlineH_spec st₁ (List.getElem_mem hi₁_lt)
            let H₁ := lineH st₁
            let T₁ := dnfToDT H₁
            let U := dnfRefIndices H_F ++ dnfRefIndices H₁
            have hU_len : U.dedup.length ≤ w_idx := by
              refine Nat.le_trans (List.Sublist.length_le (List.dedup_sublist U)) ?_
              have h0 : (dnfRefIndices H_F).length ≤ w := hHj_w
              have h1 : (dnfRefIndices H₁).length ≤ w := hH₁_w
              dsimp only [U]
              rw [List.length_append]
              dsimp only [w_idx]; omega
            have hT₁_U : ∀ v ∈ dtVars T₁, refMentionIndex v ∈ U := fun v hv =>
              List.mem_append_right _ (List.mem_dedup.mpr (List.mem_map_of_mem
                (dtVars_buildVarsDT_sub _ _ _ v hv)))
            refine idxDerivesAll_from_list T_F.zeroBranchClauses tr₀ fun C hC tr_cur he_cur => ?_
            obtain ⟨hC_idx, hntC, hevC⟩ := dnfToDT_zeroBranch_spec H_F hC
            exact idxDerives_along_second_dt hU_len T₁ [] C tr_cur
              (fun C₁ hC₁ => by
                obtain ⟨idx, hidx⟩ := hprev_tr i₁ hi₁_j C₁ hC₁
                exact ⟨idx, idxTrace_mono he_cur hidx⟩)
              (fun _ h => h) (fun _ h => by cases h) hT₁_U
              (fun l hl => List.mem_append_left _ (hC_idx l hl))
              hntC fun β hCf => by
                rw [dnfToDT_eval]
                apply Bool.eq_false_iff.mpr; intro hH₁_t
                have hG₁_t : G₁.eval (mcPatchAssign cStar b₀ β) = true := by
                  rw [← hG₁_eq, ← hH₁_sem β]; exact hH₁_t
                have hHF_t : H_F.eval β = true := by
                  rw [hHj_sem β]; exact hsem₁ _ hG₁_t
                rw [hevC β hCf] at hHF_t; cases hHF_t
          · -- Case 3: 2-premise step (`andIntro` / `cut`)
            obtain ⟨hlt₁, hmap₁⟩ := List.getElem?_eq_some_iff.mp hget₁
            rw [List.length_map, List.length_take] at hlt₁
            have hi₁_j : i₁ < j := Nat.lt_of_lt_of_le hlt₁ (Nat.min_le_left _ _)
            have hi₁_lt : i₁ < π'.steps.length := Nat.lt_trans hi₁_j hj_lt
            have hG₁_eq : (π'.steps[i₁]'hi₁_lt).dnf = G₁ := by
              rw [List.getElem_map, List.getElem_take] at hmap₁; exact hmap₁
            obtain ⟨hlt₂, hmap₂⟩ := List.getElem?_eq_some_iff.mp hget₂
            rw [List.length_map, List.length_take] at hlt₂
            have hi₂_j : i₂ < j := Nat.lt_of_lt_of_le hlt₂ (Nat.min_le_left _ _)
            have hi₂_lt : i₂ < π'.steps.length := Nat.lt_trans hi₂_j hj_lt
            have hG₂_eq : (π'.steps[i₂]'hi₂_lt).dnf = G₂ := by
              rw [List.getElem_map, List.getElem_take] at hmap₂; exact hmap₂
            let st₁ := π'.steps[i₁]'hi₁_lt
            let st₂ := π'.steps[i₂]'hi₂_lt
            obtain ⟨hH₁_w, hH₁_sem⟩ := hlineH_spec st₁ (List.getElem_mem hi₁_lt)
            obtain ⟨hH₂_w, hH₂_sem⟩ := hlineH_spec st₂ (List.getElem_mem hi₂_lt)
            let H₁ := lineH st₁
            let H₂ := lineH st₂
            let T₁ := dnfToDT H₁
            let T₂ := dnfToDT H₂
            let U := dnfRefIndices H_F ++ dnfRefIndices H₁ ++ dnfRefIndices H₂
            have hU_len : U.dedup.length ≤ w_idx := by
              refine Nat.le_trans (List.Sublist.length_le (List.dedup_sublist U)) ?_
              have h0 : (dnfRefIndices H_F).length ≤ w := hHj_w
              have h1 : (dnfRefIndices H₁).length ≤ w := hH₁_w
              have h2 : (dnfRefIndices H₂).length ≤ w := hH₂_w
              dsimp only [U]
              rw [List.length_append, List.length_append]
              dsimp only [w_idx]; omega
            have hT₁_U : ∀ v ∈ dtVars T₁, refMentionIndex v ∈ U := fun v hv =>
              List.mem_append_left _ (List.mem_append_right _
                (List.mem_dedup.mpr (List.mem_map_of_mem (dtVars_buildVarsDT_sub _ _ _ v hv))))
            have hT₂_U : ∀ v ∈ dtVars T₂, refMentionIndex v ∈ U := fun v hv =>
              List.mem_append_right _
                (List.mem_dedup.mpr (List.mem_map_of_mem (dtVars_buildVarsDT_sub _ _ _ v hv)))
            refine idxDerivesAll_from_list T_F.zeroBranchClauses tr₀ fun C hC tr_cur he_cur => ?_
            obtain ⟨hC_idx, hntC, hevC⟩ := dnfToDT_zeroBranch_spec H_F hC
            exact idxDerives_along_first_dt hU_len hT₂_U T₁ [] C tr_cur
              (fun C₁ hC₁ => by
                obtain ⟨idx, hidx⟩ := hprev_tr i₁ hi₁_j C₁ hC₁
                exact ⟨idx, idxTrace_mono he_cur hidx⟩)
              (fun C₂ hC₂ => by
                obtain ⟨idx, hidx⟩ := hprev_tr i₂ hi₂_j C₂ hC₂
                exact ⟨idx, idxTrace_mono he_cur hidx⟩)
              (fun _ h => h) (fun _ h => by cases h) hT₁_U
              (fun l hl => List.mem_append_left _ (List.mem_append_left _ (hC_idx l hl)))
              hntC fun β hCf hT₁_t => by
                rw [dnfToDT_eval] at hT₁_t ⊢
                apply Bool.eq_false_iff.mpr; intro hH₂_t
                have hG₁_t : G₁.eval (mcPatchAssign cStar b₀ β) = true := by
                  rw [← hG₁_eq, ← hH₁_sem β]; exact hT₁_t
                have hG₂_t : G₂.eval (mcPatchAssign cStar b₀ β) = true := by
                  rw [← hG₂_eq, ← hH₂_sem β]; exact hH₂_t
                have hHF_t : H_F.eval β = true := by
                  rw [hHj_sem β]; exact hsem₁₂ _ hG₁_t hG₂_t
                rw [hevC β hCf] at hHF_t; cases hHF_t
        obtain ⟨tr₁, e₁, hall₁⟩ := hstep_all
        refine ⟨tr₁, fun i hi C hC => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hprev | rfl
        · obtain ⟨idx, hidx⟩ := hprev_tr i hprev C hC
          exact ⟨idx, idxTrace_mono e₁ hidx⟩
        · exact hall₁ C hC
  obtain ⟨tr_full, hfull⟩ := hsim π'.steps.length le_rfl
  have hlen_pos : 0 < π'.steps.length := List.length_pos_of_ne_nil π'.nonempty
  let i_last := π'.steps.length - 1
  have hi_last : i_last < π'.steps.length := Nat.sub_lt hlen_pos Nat.zero_lt_one
  have hlast_dnf : (π'.steps[i_last]'hi_last).dnf = [] := by
    simpa [i_last, List.getLast_eq_getElem] using π'.last_nil
  let H_last := lineH (π'.steps[i_last]'hi_last)
  obtain ⟨hHlast_w, hHlast_sem⟩ := hlineH_spec _ (List.getElem_mem hi_last)
  have hU_last : (dnfRefIndices H_last).dedup.length ≤ w_idx :=
    Nat.le_trans (List.Sublist.length_le (List.dedup_sublist _))
      (Nat.le_trans hHlast_w (by dsimp only [w_idx]; omega))
  have hTlast_U : ∀ v ∈ dtVars (dnfToDT H_last), refMentionIndex v ∈ dnfRefIndices H_last :=
    fun v hv => List.mem_dedup.mpr (List.mem_map_of_mem (dtVars_buildVarsDT_sub _ _ _ v hv))
  obtain ⟨tr_nil, idx_nil, _, hget_nil⟩ :=
    idxDerives_along_second_dt hU_last (dnfToDT H_last) [] [] tr_full
      (hfull i_last hi_last) (fun _ h => h) (fun _ h => by cases h) hTlast_U
      (fun _ h => by cases h) rfl (fun a _ => by
        rw [dnfToDT_eval, hHlast_sem a, hlast_dnf]; rfl)
  -- Append `[.weaken idx_nil []]` to guarantee `last_nil` on the final `DAGResProof`
  let s_end : DAGResStep (refVarCount n F.length r) := .weaken idx_nil []
  have hs_end_v : s_end.isValid (refCNF F r) (tr_nil.steps.map DAGResStep.clause) = true := by
    dsimp only [s_end, DAGResStep.isValid]
    rw [hget_nil]; rfl
  let π_ref : DAGResProof (refCNF F r) :=
    { steps := tr_nil.steps ++ [s_end]
      valid := by
        rw [dagStepsValid_append_idx, List.nil_append, Bool.and_eq_true]
        exact ⟨tr_nil.valid, by dsimp only [dagStepsValid]; rw [hs_end_v]; rfl⟩
      nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
      last_nil := by simp [s_end, DAGResStep.clause] }
  obtain ⟨st_bad, hst_bad, hw_ge⟩ :=
    ref_unsat_index_width_lower_bound hn (by dsimp only [garlikRefW]; omega)
      le_rfl hr2 F hunsat π_ref
  have hw_le : refClauseIndexWidth st_bad.clause ≤ w_idx := by
    rcases List.mem_append.mp hst_bad with h1 | h2
    · exact tr_nil.idx_le st_bad h1
    · obtain rfl := List.mem_singleton.mp h2; exact Nat.zero_le _
  dsimp only [garlikRefW, w_idx] at hw_ge hw_le
  omega

end PNP.ResKGarlikRRefLB
