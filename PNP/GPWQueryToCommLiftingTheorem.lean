/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GPWBlockMinEntropyDensityRestore

/-!
# Göös–Pitassi–Watson Deterministic Query-to-Communication Lifting Theorem

This module proves the full deterministic query-to-communication lifting theorem of Göös,
Pitassi, and Watson (*FOCS 2015*, pp. 1077–1088; *SIAM J. Comput.* 47(6):2435–2459, 2018,
`doi:10.1137/16M1082007`), constructively (`[propext, Quot.sound]`, zero `Classical.choice`):

1. **Sequential Coordinate Query Gadget (`queryListDT`) & Simulation Invariant (`SimState`):**
   - Defines `queryListDT` for batching decision-tree queries on a carved block `K`, proves exact
     evaluation equivalence (`queryListDT_eval`), and establishes the additive bound
     `(dtDepth (queryListDT K ρ cont) + offset) * L ≤ bound` (`queryListDT_depth_add_mul_le`).
   - Defines `SimState` tracking `(I, αx, ρ, A, B, t)` with `MDense A (Fin n \ I) M`, Alice density
     `M ^ (5n - 4|I|) ≤ |A| · 2^{2t}`, Bob density `|yFiber I αx ρ| ≤ |B| · 2^{2t}`, and protocol
     correctness on `A × B`.
2. **Constructive Protocol-to-Decision-Tree Simulation (`simBuild`):**
   - Recursively transforms any `DetCommProtocol` `P` solving `liftedRel R (M^5)` with budget
     `P.ccCost ≤ n * Nat.log 2 M` into a `QueryDT n αOut` solving `R` and maintaining the exact
     amortized bound `(dtDepth T + |I|) * Nat.log 2 M ≤ 2 * (t + P.ccCost)`.
   - Handles the large-cost regime `n * Nat.log 2 M < P.ccCost` unconditionally via `fullQueryDT`
     and `indAssign_const_zero`.
3. **Full Lifting Theorems (`gpw_deterministic_query_to_comm_lifting`, Functions, & Search Problems):**
   - **Functions (`gpw_lifting_bool_fn`, `gpw_lifting_bool_fn_tight`):** proves the two-sided
     characterization `D^{cc}(f ∘ Ind_m^n) = Θ(D^{dt}(f) · log m)` for `m = M^5`, `256 * n ≤ M`:
     `D^{dt}(f) · log₂ m ≤ 12 · D^{cc}(f ∘ Ind_m^n)` and
     `D^{cc}(f ∘ Ind_m^n) ≤ D^{dt}(f) · (log₂ m + 2)`.
   - **Search Relations & `QueryTFNP` (`gpw_lifting_rel`, `gpw_lifting_search_problem`):** lifts any
     total search relation `R` and connects directly to `PNP.QueryTFNP.SolvesDT`.

## References

- Mika Göös, Toniann Pitassi, and Thomas Watson (2015 / 2018), *Deterministic communication vs.
  partition number*, 56th IEEE FOCS (2015), pp. 1077–1088, `doi:10.1109/FOCS.2015.70`;
  *SIAM J. Comput.* 47(6):2435–2459 (2018), `doi:10.1137/16M1082007`.
- Ran Raz and Pierre McKenzie (1999), *Separation of the monotone NC hierarchy*, Combinatorica
  19(3):403–435.
- Ankit Garg, Mika Göös, Pritish Kamath, and Dmitry Sokolov (2020), *Monotone circuit lower
  bounds from resolution*, *J. ACM* 67(6), Article 34.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.GPWQueryToCommLiftingTheorem

open PNP.GGKSResolutionLifting
open PNP.FiniteSearch (Assignment)
open PNP.TreeCPDensityCore
open PNP.TreeCPVsDAGCP
open PNP.PyramidPebblingAndDARTCore
open PNP.DeterministicQueryLiftingCore
open PNP.GPWBlockMinEntropyDensityRestore
open PNP.QueryTFNP

/-! ## Section 1: Batch Decision-Tree Queries (`queryListDT`) -/

/-- Query every coordinate `v ∈ K` in order, recording responses into an updated Boolean
assignment extending `ρ`, then continue with `cont`. -/
def queryListDT {n : Nat} {α : Type} :
    List (Fin n) → (Fin n → Bool) → ((Fin n → Bool) → QueryDT n α) → QueryDT n α
  | [], ρ, cont => cont ρ
  | v :: vs, ρ, cont =>
      .branch v fun b =>
        queryListDT vs (fun w => if w = v then b else ρ w) cont

private def updateAssign {n : Nat} :
    List (Fin n) → Assignment n → (Fin n → Bool) → (Fin n → Bool)
  | [], _, ρ => ρ
  | v :: vs, z, ρ => updateAssign vs z (fun w => if w = v then z v else ρ w)

private theorem updateAssign_not_mem {n : Nat} (z : Assignment n) :
    ∀ (K : List (Fin n)) (ρ : Fin n → Bool) (u : Fin n),
      u ∉ K → updateAssign K z ρ u = ρ u
  | [], ρ, _, _ => rfl
  | v :: vs, ρ, u, hu => by
      dsimp only [updateAssign]
      have huv : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
      have hus : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
      rw [updateAssign_not_mem z vs _ u hus]
      simp [huv]

private theorem updateAssign_mem {n : Nat} (z : Assignment n) :
    ∀ (K : List (Fin n)), K.Nodup →
      ∀ (ρ : Fin n → Bool) (u : Fin n), u ∈ K → updateAssign K z ρ u = z u
  | [], _, _, _, h => False.elim (List.not_mem_nil h)
  | v :: vs, hnd, ρ, u, hu => by
      obtain ⟨hv_not, hvs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [updateAssign]
      rcases List.mem_cons.mp hu with rfl | hus
      · rw [updateAssign_not_mem z vs _ u hv_not]
        simp
      · exact updateAssign_mem z vs hvs_nd _ u hus

/-- Exact evaluation semantics of `queryListDT`: evaluating `queryListDT K ρ cont` at `z`
equals `(cont ρ').eval z` for an assignment `ρ'` agreeing with `z` on `K` and with `ρ` outside
`K` (whenever `K.Nodup`). -/
theorem queryListDT_eval {n : Nat} {α : Type} (K : List (Fin n)) (hKnd : K.Nodup)
    (ρ : Fin n → Bool) (cont : (Fin n → Bool) → QueryDT n α) (z : Assignment n) :
    ∃ ρ' : Fin n → Bool,
      (∀ v ∈ K, ρ' v = z v) ∧
      (∀ v : Fin n, v ∉ K → ρ' v = ρ v) ∧
      (queryListDT K ρ cont).eval z = (cont ρ').eval z := by
  refine ⟨updateAssign K z ρ, updateAssign_mem z K hKnd ρ, updateAssign_not_mem z K ρ, ?_⟩
  clear hKnd
  induction K generalizing ρ with
  | nil => rfl
  | cons v vs ih =>
      dsimp only [queryListDT, QueryDT.eval, updateAssign]
      exact ih (fun w => if w = v then z v else ρ w)

/-- Additive depth bound for `queryListDT`: if every continuation branch satisfies
`(dtDepth (cont ρ') + (offset + K.length)) * L ≤ bound`, then
`(dtDepth (queryListDT K ρ cont) + offset) * L ≤ bound`. -/
theorem queryListDT_depth_add_mul_le {n : Nat} {α : Type} (L bound : Nat) :
    ∀ (K : List (Fin n)) (offset : Nat) (ρ : Fin n → Bool)
      (cont : (Fin n → Bool) → QueryDT n α),
      (∀ ρ', (dtDepth (cont ρ') + (offset + K.length)) * L ≤ bound) →
      (dtDepth (queryListDT K ρ cont) + offset) * L ≤ bound
  | [], offset, ρ, cont, h => h ρ
  | v :: vs, offset, ρ, cont, h => by
      dsimp only [queryListDT, dtDepth]
      have hsub : ∀ (_b : Bool) (ρ'),
          (dtDepth (cont ρ') + (offset + 1 + vs.length)) * L ≤ bound := by
        intro _ ρ'
        have h' := h ρ'
        rw [List.length_cons] at h'
        have heq : offset + 1 + vs.length = offset + (vs.length + 1) := by omega
        rwa [heq]
      have hF := queryListDT_depth_add_mul_le L bound vs (offset + 1)
        (fun w => if w = v then false else ρ w) cont (hsub false)
      have hT := queryListDT_depth_add_mul_le L bound vs (offset + 1)
        (fun w => if w = v then true else ρ w) cont (hsub true)
      have h1 :
          max (dtDepth (queryListDT vs (fun w => if w = v then false else ρ w) cont))
            (dtDepth (queryListDT vs (fun w => if w = v then true else ρ w) cont)) + 1 + offset =
          max (dtDepth (queryListDT vs (fun w => if w = v then false else ρ w) cont))
            (dtDepth (queryListDT vs (fun w => if w = v then true else ρ w) cont)) + (offset + 1) := by
        omega
      rw [h1]
      by_cases hcmp :
          dtDepth (queryListDT vs (fun w => if w = v then false else ρ w) cont) ≤
          dtDepth (queryListDT vs (fun w => if w = v then true else ρ w) cont)
      · rw [max_eq_right hcmp]; exact hT
      · rw [max_eq_left (by omega)]; exact hF

/-! ## Section 2: Simulation State Invariant & Constructive Simulation (`simBuild`) -/

private structure SimState (n M : Nat) (αOut : Type) (R : Assignment n → αOut → Prop)
    (t : Nat) (P : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
    (I : List (Fin n)) (αx : XDom n (M ^ 5)) (ρ : Fin n → Bool)
    (A : List (XDom n (M ^ 5))) (B : List (YDom n (M ^ 5))) : Prop where
  ind_nodup : I.Nodup
  a_nodup : A.Nodup
  a_ne : A ≠ []
  a_fixed : ∀ x ∈ A, ∀ v ∈ I, x v = αx v
  a_dense : MDense A ((List.finRange n).filter fun v => decide (v ∉ I)) M
  a_large : M ^ (5 * n - 4 * I.length) ≤ A.length * 2 ^ (2 * t)
  b_nodup : B.Nodup
  b_sub : ∀ y ∈ B, y ∈ yFiber I αx ρ
  b_large : (yFiber I αx ρ).length ≤ B.length * 2 ^ (2 * t)
  solves : ∀ x ∈ A, ∀ y ∈ B, R (indAssign x y) (P.eval x y)

private theorem pow2_le_pow2_iff {a b : Nat} : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hlt
    have hgt : b < a := by omega
    have hp : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
    omega
  · exact Nat.pow_le_pow_right (by decide)

private theorem allXDom_mDense {n M : Nat} (hm : 0 < M ^ 5) :
    MDense (allXDom n (M ^ 5)) ((List.finRange n).filter fun v => decide (v ∉ ([] : List (Fin n)))) M := by
  intro K hKne hKnd _ β
  have hKle : K.length ≤ n := by
    have h := list_nodup_len_le_of_sub K (List.finRange n) hKnd (fun v _ => List.mem_finRange v)
    rwa [List.length_finRange] at h
  have hcard : ((allXDom n (M ^ 5)).filter (xAgree K β)).length ≤ (M ^ 5) ^ (n - K.length) := by
    refine card_xFixed_le _ K β ((allXDom_nodup n (M ^ 5)).filter _) hKnd fun x hx v hv => ?_
    exact eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv)
  have hM1 : 0 < M := by
    by_contra h0
    have hm0 : M = 0 := by omega
    subst hm0; simp at hm
  have hMle : M ^ (4 * K.length) ≤ (M ^ 5) ^ K.length := by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right hM1 (by omega)
  have hprod : ((allXDom n (M ^ 5)).filter (xAgree K β)).length * M ^ (4 * K.length) ≤
      (M ^ 5) ^ (n - K.length) * (M ^ 5) ^ K.length :=
    Nat.mul_le_mul hcard hMle
  have hexp : (M ^ 5) ^ (n - K.length) * (M ^ 5) ^ K.length = (M ^ 5) ^ n := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [hexp] at hprod
  rwa [allXDom_length n (M ^ 5)]

private theorem simState_bob_step {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    {t : Nat} {g : YDom n (M ^ 5) → Bool}
    {l r : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A : List (XDom n (M ^ 5))} {B : List (YDom n (M ^ 5))}
    (hstate : SimState n M αOut R t (.bob g l r) I αx ρ A B)
    (bit : Bool) (B1 : List (YDom n (M ^ 5)))
    (hB1nd : B1.Nodup) (hB1sub : ∀ y ∈ B1, y ∈ B)
    (hB1bit : ∀ y ∈ B1, g y = bit) (hBsplit : B.length ≤ 2 * B1.length) :
    SimState n M αOut R (t + 1) (if bit then r else l) I αx ρ A B1 where
  ind_nodup := hstate.ind_nodup
  a_nodup := hstate.a_nodup
  a_ne := hstate.a_ne
  a_fixed := hstate.a_fixed
  a_dense := hstate.a_dense
  a_large := by
    have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * (t + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hstate.a_large (Nat.mul_le_mul_left _ hpow)
  b_nodup := hB1nd
  b_sub := fun y hy => hstate.b_sub y (hB1sub y hy)
  b_large := by
    have h1 : B.length * 2 ^ (2 * t) ≤ B1.length * (2 * 2 ^ (2 * t)) := by
      calc B.length * 2 ^ (2 * t)
          ≤ (2 * B1.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hBsplit
        _ = B1.length * (2 * 2 ^ (2 * t)) := by ac_rfl
    have h2 : 2 * 2 ^ (2 * t) ≤ 2 ^ (2 * (t + 1)) := by
      have hpow : 2 * 2 ^ (2 * t) = 2 ^ (2 * t + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hstate.b_large (Nat.le_trans h1 (Nat.mul_le_mul_left _ h2))
  solves := fun x hx y hy => by
    have hs := hstate.solves x hx y (hB1sub y hy)
    dsimp only [DetCommProtocol.eval] at hs
    rw [hB1bit y hy] at hs
    cases bit <;> exact hs

private theorem simState_alice_rem {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    {t : Nat} {f : XDom n (M ^ 5) → Bool}
    {l r : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A A1 Rfin : List (XDom n (M ^ 5))} {B : List (YDom n (M ^ 5))}
    (hstate : SimState n M αOut R t (.alice f l r) I αx ρ A B)
    (bit : Bool) (hA1sub : ∀ x ∈ A1, x ∈ A) (hA1bit : ∀ x ∈ A1, f x = bit)
    (hRfnd : Rfin.Nodup) (hRfsub : ∀ x ∈ Rfin, x ∈ A1)
    (hRfbig : A.length ≤ 4 * Rfin.length)
    (hRfdense : MDense Rfin ((List.finRange n).filter fun v => decide (v ∉ I)) M) :
    SimState n M αOut R (t + 1) (if bit then r else l) I αx ρ Rfin B where
  ind_nodup := hstate.ind_nodup
  a_nodup := hRfnd
  a_ne := by
    have hApos := List.length_pos_of_ne_nil hstate.a_ne
    exact List.ne_nil_of_length_pos (by omega)
  a_fixed := fun x hx v hv => hstate.a_fixed x (hA1sub x (hRfsub x hx)) v hv
  a_dense := hRfdense
  a_large := by
    have hpow : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
      have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.pow_succ, show (4 : Nat) = 2 * 2 by rfl]
      rw [Nat.mul_comm _ 2, Nat.mul_comm _ 2, Nat.mul_assoc]
    calc M ^ (5 * n - 4 * I.length)
        ≤ A.length * 2 ^ (2 * t) := hstate.a_large
      _ ≤ (4 * Rfin.length) * 2 ^ (2 * t) := Nat.mul_le_mul_right _ hRfbig
      _ = Rfin.length * (4 * 2 ^ (2 * t)) := by ac_rfl
      _ = Rfin.length * 2 ^ (2 * (t + 1)) := by rw [← hpow]
  b_nodup := hstate.b_nodup
  b_sub := hstate.b_sub
  b_large := by
    have hpow : 2 ^ (2 * t) ≤ 2 ^ (2 * (t + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans hstate.b_large (Nat.mul_le_mul_left _ hpow)
  solves := fun x hx y hy => by
    have hxA1 := hRfsub x hx
    have hs := hstate.solves x (hA1sub x hxA1) y hy
    dsimp only [DetCommProtocol.eval] at hs
    rw [hA1bit x hxA1] at hs
    cases bit <;> exact hs

private theorem simState_alice_piece {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    {t : Nat} {f : XDom n (M ^ 5) → Bool}
    {l r : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut}
    {I : List (Fin n)} {αx : XDom n (M ^ 5)} {ρ : Fin n → Bool}
    {A A1 : List (XDom n (M ^ 5))} {B : List (YDom n (M ^ 5))}
    (hM1 : 1 ≤ M)
    (hstate : SimState n M αOut R t (.alice f l r) I αx ρ A B)
    (bit : Bool) (hA1sub : ∀ x ∈ A1, x ∈ A) (hA1bit : ∀ x ∈ A1, f x = bit)
    (p : CarvedPiece n (M ^ 5))
    (hpKnd : p.K.Nodup)
    (hpKsub : ∀ v ∈ p.K, v ∈ ((List.finRange n).filter fun v => decide (v ∉ I)))
    (hpEnd : p.elems.Nodup) (hpEsub : ∀ x ∈ p.elems, x ∈ A1)
    (hpEfix : ∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v)
    (hpMd : MDense p.elems
      (((List.finRange n).filter fun v => decide (v ∉ I)).filter fun v => decide (v ∉ p.K)) M)
    (hpEbig : 4 * p.elems.length * M ^ (4 * p.K.length) ≥ A.length)
    (ρ' : Fin n → Bool)
    (hBthick : B.length ≤ 2 * 2 ^ p.K.length *
      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length) :
    SimState n M αOut R (t + 1) (if bit then r else l) (I ++ p.K)
      (fun v => if v ∈ I then αx v else p.β v)
      (fun v => if v ∈ I then ρ v else ρ' v)
      p.elems
      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
  have hdisj : ∀ v ∈ p.K, v ∉ I := fun v hv =>
    of_decide_eq_true (List.mem_filter.mp (hpKsub v hv)).2
  have hIK_nd : (I ++ p.K).Nodup := List.nodup_append.mpr
    ⟨hstate.ind_nodup, hpKnd, fun a ha b hb hab => by subst hab; exact hdisj a hb ha⟩
  have hIK_le : I.length + p.K.length ≤ n := by
    have h := list_nodup_len_le_of_sub (I ++ p.K) (List.finRange n) hIK_nd
      (fun v _ => List.mem_finRange v)
    rwa [List.length_append, List.length_finRange] at h
  refine
    { ind_nodup := hIK_nd
      a_nodup := hpEnd
      a_ne := by
        have hApos := List.length_pos_of_ne_nil hstate.a_ne
        by_contra hnil
        have heq0 : p.elems.length = 0 := by rw [hnil, List.length_nil]
        rw [heq0, Nat.mul_zero, Nat.zero_mul] at hpEbig
        omega
      a_fixed := fun x hx v hv => by
        rcases List.mem_append.mp hv with hvI | hvK
        · simp only [hvI, ↓reduceIte]
          exact hstate.a_fixed x (hA1sub x (hpEsub x hx)) v hvI
        · have hvNI : v ∉ I := hdisj v hvK
          simp only [hvNI, ↓reduceIte]
          exact hpEfix x hx v hvK
      a_dense := by
        have hfeq : ((List.finRange n).filter fun v => decide (v ∉ I ++ p.K)) =
            (((List.finRange n).filter fun v => decide (v ∉ I)).filter
              fun v => decide (v ∉ p.K)) := by
          rw [List.filter_filter]
          congr 1
          funext v
          by_cases hvI : v ∈ I <;> by_cases hvK : v ∈ p.K <;> simp [List.mem_append, hvI, hvK]
        rwa [hfeq]
      a_large := by
        have hpow4 : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
          have : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.pow_succ, show (4 : Nat) = 2 * 2 by rfl]
          rw [Nat.mul_comm _ 2, Nat.mul_comm _ 2, Nat.mul_assoc]
        have hMpos : 0 < M ^ (4 * p.K.length) := Nat.pow_pos hM1
        have hsplit : M ^ (5 * n - 4 * (I ++ p.K).length) * M ^ (4 * p.K.length) =
            M ^ (5 * n - 4 * I.length) := by
          rw [← Nat.pow_add, List.length_append]
          congr 1
          omega
        have hmul : M ^ (5 * n - 4 * (I ++ p.K).length) * M ^ (4 * p.K.length) ≤
            (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by
          calc M ^ (5 * n - 4 * (I ++ p.K).length) * M ^ (4 * p.K.length)
              = M ^ (5 * n - 4 * I.length) := hsplit
            _ ≤ A.length * 2 ^ (2 * t) := hstate.a_large
            _ ≤ (4 * p.elems.length * M ^ (4 * p.K.length)) * 2 ^ (2 * t) :=
                Nat.mul_le_mul_right _ hpEbig
            _ = (p.elems.length * (4 * 2 ^ (2 * t))) * M ^ (4 * p.K.length) := by ac_rfl
            _ = (p.elems.length * 2 ^ (2 * (t + 1))) * M ^ (4 * p.K.length) := by rw [← hpow4]
        exact Nat.le_of_mul_le_mul_right hmul hMpos
      b_nodup := hstate.b_nodup.filter _
      b_sub := fun y hy => by
        obtain ⟨hyB, hyK⟩ := List.mem_filter.mp hy
        have hyF := hstate.b_sub y hyB
        obtain ⟨hyY, hyI⟩ := List.mem_filter.mp hyF
        refine List.mem_filter.mpr ⟨hyY, List.all_eq_true.mpr fun v hv => ?_⟩
        rcases List.mem_append.mp hv with hvI | hvK
        · simp only [hvI, ↓reduceIte]
          exact List.all_eq_true.mp hyI v hvI
        · have hvNI : v ∉ I := hdisj v hvK
          simp only [hvNI, ↓reduceIte]
          exact List.all_eq_true.mp hyK v hvK
      b_large := by
        let α' : XDom n (M ^ 5) := fun v => if v ∈ I then αx v else p.β v
        let ρ'' : Fin n → Bool := fun v => if v ∈ I then ρ v else ρ' v
        let B' := B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v
        have hYF_eq : 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length =
            (yFiber I αx ρ).length := by
          have h1 := yFiber_length_mul_pow (I ++ p.K) hIK_nd α' ρ''
          have h2 := yFiber_length_mul_pow I hstate.ind_nodup αx ρ
          have heq : 2 ^ (I ++ p.K).length * (yFiber (I ++ p.K) α' ρ'').length =
              2 ^ I.length * (yFiber I αx ρ).length := h1.trans h2.symm
          rw [List.length_append, Nat.pow_add, Nat.mul_assoc] at heq
          exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) heq
        have hstep1 : 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length ≤
            2 ^ p.K.length * (B'.length * 2 ^ (2 * t + 1)) := by
          have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by
            rw [Nat.pow_succ, Nat.mul_comm]
          calc 2 ^ p.K.length * (yFiber (I ++ p.K) α' ρ'').length
              = (yFiber I αx ρ).length := hYF_eq
            _ ≤ B.length * 2 ^ (2 * t) := hstate.b_large
            _ ≤ (2 * 2 ^ p.K.length * B'.length) * 2 ^ (2 * t) :=
                Nat.mul_le_mul_right _ hBthick
            _ = 2 ^ p.K.length * (B'.length * (2 * 2 ^ (2 * t))) := by ac_rfl
            _ = 2 ^ p.K.length * (B'.length * 2 ^ (2 * t + 1)) := by rw [← hpow]
        have hstep2 : (yFiber (I ++ p.K) α' ρ'').length ≤ B'.length * 2 ^ (2 * t + 1) :=
          Nat.le_of_mul_le_mul_left hstep1 (Nat.pow_pos (by decide))
        have hpow_le : 2 ^ (2 * t + 1) ≤ 2 ^ (2 * (t + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans hstep2 (Nat.mul_le_mul_left _ hpow_le)
      solves := fun x hx y hy => by
        have hxA1 := hpEsub x hx
        have hyB := (List.mem_filter.mp hy).1
        have hs := hstate.solves x (hA1sub x hxA1) y hyB
        dsimp only [DetCommProtocol.eval] at hs
        rw [hA1bit x hxA1] at hs
        cases bit <;> exact hs }

private def simBuild {n M : Nat} {αOut : Type} {R : Assignment n → αOut → Prop}
    (hn : 1 ≤ n) (hM : 256 * n ≤ M) :
    ∀ (P : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
      (t : Nat) (I : List (Fin n)) (αx : XDom n (M ^ 5)) (ρ : Fin n → Bool)
      (A : List (XDom n (M ^ 5))) (B : List (YDom n (M ^ 5))),
      t + P.ccCost ≤ n * Nat.log 2 M →
      SimState n M αOut R t P I αx ρ A B →
      { T : QueryDT n αOut //
        (dtDepth T + I.length) * Nat.log 2 M ≤ 2 * (t + P.ccCost) ∧
        ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) }
  | .leaf out, t, I, αx, ρ, A, B, hbud, hstate =>
      ⟨.leaf out,
        by
          dsimp only [dtDepth, DetCommProtocol.ccCost]
          rw [Nat.zero_add, Nat.add_zero]
          have hIlen : I.length ≤ n := by
            have h := list_nodup_len_le_of_sub I (List.finRange n) hstate.ind_nodup
              (fun v _ => List.mem_finRange v)
            rwa [List.length_finRange] at h
          have hcard := card_xFixed_le A I αx hstate.a_nodup hstate.ind_nodup hstate.a_fixed
          have hcardM : A.length ≤ M ^ (5 * n - 5 * I.length) := by
            have hm_pow : (M ^ 5) ^ (n - I.length) = M ^ (5 * n - 5 * I.length) := by
              rw [← Nat.pow_mul]; congr 1; omega
            rwa [hm_pow] at hcard
          have hsplit : M ^ (5 * n - 4 * I.length) =
              M ^ I.length * M ^ (5 * n - 5 * I.length) := by
            rw [← Nat.pow_add]; congr 1; omega
          have hmul : M ^ I.length * M ^ (5 * n - 5 * I.length) ≤
              2 ^ (2 * t) * M ^ (5 * n - 5 * I.length) := by
            calc M ^ I.length * M ^ (5 * n - 5 * I.length)
                = M ^ (5 * n - 4 * I.length) := hsplit.symm
              _ ≤ A.length * 2 ^ (2 * t) := hstate.a_large
              _ ≤ M ^ (5 * n - 5 * I.length) * 2 ^ (2 * t) :=
                  Nat.mul_le_mul_right _ hcardM
              _ = 2 ^ (2 * t) * M ^ (5 * n - 5 * I.length) := Nat.mul_comm _ _
          have hMI : M ^ I.length ≤ 2 ^ (2 * t) :=
            Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
          have hlogM : 2 ^ (I.length * Nat.log 2 M) ≤ M ^ I.length := by
            rw [Nat.mul_comm, Nat.pow_mul]
            exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) I.length
          exact pow2_le_pow2_iff.mp (Nat.le_trans hlogM hMI),
        fun z hzI => by
          dsimp only [QueryDT.eval]
          let J := (List.finRange n).filter fun v => decide (v ∉ I)
          have hJnd : J.Nodup := (List.nodup_finRange n).filter _
          have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
          have hJcov : ∀ v : Fin n, v ∉ I → v ∈ J := fun v hv =>
            List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
          have ht_le : t ≤ n * Nat.log 2 M := by
            dsimp only [DetCommProtocol.ccCost] at hbud; omega
          exact gpw_dense_rectangle_covers_all_z I J αx ρ A B hn hM ht_le (by omega)
            hstate.ind_nodup hJnd hJdisj hJcov hstate.a_nodup hstate.a_ne hstate.a_fixed
            hstate.a_dense hstate.b_nodup hstate.b_sub hstate.b_large hstate.solves z hzI⟩
  | .bob g l r, t, I, αx, ρ, A, B, hbud, hstate =>
      have hyf_pos : 0 < (yFiber I αx ρ).length := yFiber_length_pos I hstate.ind_nodup αx ρ
      have hBne : B ≠ [] := by
        intro hnil
        have hb := hstate.b_large
        rw [hnil, List.length_nil, Nat.zero_mul] at hb
        omega
      let sp := splitListHalf B g
      have hspec := splitListHalf_spec B hstate.b_nodup hBne g
      have hnext := simState_bob_step hstate sp.1 sp.2 hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2.1
      let res : { T : QueryDT n αOut //
          (dtDepth T + I.length) * Nat.log 2 M ≤ 2 * (t + 1 + (if sp.1 then r else l).ccCost) ∧
          ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) } :=
        match hbit : sp.1 with
        | false =>
            have hbud' : t + 1 + l.ccCost ≤ n * Nat.log 2 M := by
              dsimp only [DetCommProtocol.ccCost] at hbud
              have := Nat.le_max_left l.ccCost r.ccCost
              omega
            have hst' : SimState n M αOut R (t + 1) l I αx ρ A sp.2 := by
              rw [hbit] at hnext
              exact hnext
            let recCall := simBuild hn hM l (t + 1) I αx ρ A sp.2 hbud' hst'
            ⟨recCall.val, by
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact recCall.property⟩
        | true =>
            have hbud' : t + 1 + r.ccCost ≤ n * Nat.log 2 M := by
              dsimp only [DetCommProtocol.ccCost] at hbud
              have := Nat.le_max_right l.ccCost r.ccCost
              omega
            have hst' : SimState n M αOut R (t + 1) r I αx ρ A sp.2 := by
              rw [hbit] at hnext
              exact hnext
            let recCall := simBuild hn hM r (t + 1) I αx ρ A sp.2 hbud' hst'
            ⟨recCall.val, by
              simp only [↓reduceIte]
              exact recCall.property⟩
      ⟨res.val,
        by
          have hdep_le : t + 1 + (if sp.1 then r else l).ccCost ≤
              t + (DetCommProtocol.bob g l r).ccCost := by
            dsimp only [DetCommProtocol.ccCost]
            cases sp.1
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have := Nat.le_max_left l.ccCost r.ccCost; omega
            · simp only [↓reduceIte]
              have := Nat.le_max_right l.ccCost r.ccCost; omega
          exact Nat.le_trans res.property.1 (Nat.mul_le_mul_left 2 hdep_le),
        res.property.2⟩
  | .alice f l r, t, I, αx, ρ, A, B, hbud, hstate =>
      let sp := splitListHalf A f
      have hspec := splitListHalf_spec A hstate.a_nodup hstate.a_ne f
      let J := (List.finRange n).filter fun v => decide (v ∉ I)
      have hJnd : J.Nodup := (List.nodup_finRange n).filter _
      have hJdisj : ∀ v ∈ J, v ∉ I := fun v hv => of_decide_eq_true (List.mem_filter.mp hv).2
      let part := gpwDensityPartition sp.2.length J M sp.2
      if hRf : 2 * part.1.length ≥ sp.2.length then
        have hsplit := gpw_density_restoring_half_split J M hJnd A sp.2 hspec.1 hspec.2.2.2.1
        have hcase1 : part.1.Nodup ∧ (∀ x ∈ part.1, x ∈ sp.2) ∧
            A.length ≤ 4 * part.1.length ∧ MDense part.1 J M := by
          rcases hsplit with ⟨h1, h2, _, h4, h5⟩ | ⟨hsmall, _⟩
          · exact ⟨h1, h2, h4, h5⟩
          · dsimp only [part, gpwDensityPartition] at hRf
            exact False.elim (by omega)
        have hnext := simState_alice_rem hstate sp.1 hspec.2.1 hspec.2.2.1
          hcase1.1 hcase1.2.1 hcase1.2.2.1 hcase1.2.2.2
        let res : { T : QueryDT n αOut //
            (dtDepth T + I.length) * Nat.log 2 M ≤ 2 * (t + 1 + (if sp.1 then r else l).ccCost) ∧
            ∀ z : Assignment n, (∀ v ∈ I, z v = ρ v) → R z (T.eval z) } :=
          match hbit : sp.1 with
          | false =>
              have hbud' : t + 1 + l.ccCost ≤ n * Nat.log 2 M := by
                dsimp only [DetCommProtocol.ccCost] at hbud
                have := Nat.le_max_left l.ccCost r.ccCost
                omega
              have hst' : SimState n M αOut R (t + 1) l I αx ρ part.1 B := by
                rw [hbit] at hnext
                exact hnext
              let recCall := simBuild hn hM l (t + 1) I αx ρ part.1 B hbud' hst'
              ⟨recCall.val, by
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact recCall.property⟩
          | true =>
              have hbud' : t + 1 + r.ccCost ≤ n * Nat.log 2 M := by
                dsimp only [DetCommProtocol.ccCost] at hbud
                have := Nat.le_max_right l.ccCost r.ccCost
                omega
              have hst' : SimState n M αOut R (t + 1) r I αx ρ part.1 B := by
                rw [hbit] at hnext
                exact hnext
              let recCall := simBuild hn hM r (t + 1) I αx ρ part.1 B hbud' hst'
              ⟨recCall.val, by
                simp only [↓reduceIte]
                exact recCall.property⟩
        ⟨res.val,
          by
            have hdep_le : t + 1 + (if sp.1 then r else l).ccCost ≤
                t + (DetCommProtocol.alice f l r).ccCost := by
              dsimp only [DetCommProtocol.ccCost]
              cases sp.1
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have := Nat.le_max_left l.ccCost r.ccCost; omega
              · simp only [↓reduceIte]
                have := Nat.le_max_right l.ccCost r.ccCost; omega
            exact Nat.le_trans res.property.1 (Nat.mul_le_mul_left 2 hdep_le),
          res.property.2⟩
      else
        have hsplit := gpw_density_restoring_half_split J M hJnd A sp.2 hspec.1 hspec.2.2.2.1
        have hcase2 : (∀ p ∈ part.2,
              p.K ≠ [] ∧ p.K.Nodup ∧ (∀ v ∈ p.K, v ∈ J) ∧
              p.elems.Nodup ∧ (∀ x ∈ p.elems, x ∈ sp.2) ∧
              (∀ x ∈ p.elems, ∀ v ∈ p.K, x v = p.β v) ∧
              MDense p.elems (J.filter fun v => decide (v ∉ p.K)) M ∧
              4 * p.elems.length * M ^ (4 * p.K.length) ≥ A.length) ∧
            (part.2.flatMap CarvedPiece.elems).Nodup ∧
            A.length ≤ 4 * (part.2.flatMap CarvedPiece.elems).length := by
          rcases hsplit with ⟨_, _, hbig, _, _⟩ | ⟨_, h2, h3, h4⟩
          · exact False.elim (hRf hbig)
          · exact ⟨h2, h3, h4⟩
        have hproj : ∃ p : CarvedPiece n (M ^ 5),
            findThickPiece? B part.2 = some p ∧ p ∈ part.2 ∧
            ∀ ρ' : Fin n → Bool,
              B.length ≤ 2 * 2 ^ p.K.length *
                (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
          have ht_le : t ≤ n * Nat.log 2 M := by
            dsimp only [DetCommProtocol.ccCost] at hbud; omega
          have hBbig' : (yFiber I αx ρ).length ≤ B.length * 2 ^ (2 * t + 1) :=
            Nat.le_trans hstate.b_large
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
          refine gpw_dense_pieces_universal_projection I J αx ρ A B part.2 hn hM ht_le
            hstate.ind_nodup hJdisj hstate.a_dense hstate.a_ne hstate.b_nodup hstate.b_sub hBbig'
            (fun p hp => ?_) hcase2.2.1 (by omega)
          obtain ⟨h1, h2, h3, _, h5, h6, _, _⟩ := hcase2.1 p hp
          exact ⟨h1, h2, h3, fun x hx => hspec.2.1 x (h5 x hx), h6⟩
        match hopt : findThickPiece? B part.2 with
        | none =>
            False.elim (by
              obtain ⟨_, hsome, _⟩ := hproj
              rw [hopt] at hsome
              cases hsome)
        | some p =>
            have hp_prop : p ∈ part.2 ∧ ∀ ρ' : Fin n → Bool,
                B.length ≤ 2 * 2 ^ p.K.length *
                  (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v).length := by
              obtain ⟨p', hp'some, hp'mem, hp'all⟩ := hproj
              rw [hopt] at hp'some
              have hp'eq : p' = p := Option.some.inj hp'some.symm
              subst hp'eq
              exact ⟨hp'mem, hp'all⟩
            have hp_all := hcase2.1 p hp_prop.1
            let subCall : ∀ ρ' : Fin n → Bool,
                { T' : QueryDT n αOut //
                  (dtDepth T' + (I ++ p.K).length) * Nat.log 2 M ≤
                    2 * (t + 1 + (if sp.1 then r else l).ccCost) ∧
                  ∀ z : Assignment n,
                    (∀ v ∈ I ++ p.K, z v = (if v ∈ I then ρ v else ρ' v)) →
                    R z (T'.eval z) } := fun ρ' =>
              have hnext := simState_alice_piece (by omega) hstate sp.1 hspec.2.1 hspec.2.2.1
                p hp_all.2.1 hp_all.2.2.1 hp_all.2.2.2.1 hp_all.2.2.2.2.1
                hp_all.2.2.2.2.2.1 hp_all.2.2.2.2.2.2.1 hp_all.2.2.2.2.2.2.2
                ρ' (hp_prop.2 ρ')
              match hbit : sp.1 with
              | false =>
                  have hbud' : t + 1 + l.ccCost ≤ n * Nat.log 2 M := by
                    dsimp only [DetCommProtocol.ccCost] at hbud
                    have := Nat.le_max_left l.ccCost r.ccCost
                    omega
                  have hst' : SimState n M αOut R (t + 1) l (I ++ p.K)
                      (fun v => if v ∈ I then αx v else p.β v)
                      (fun v => if v ∈ I then ρ v else ρ' v)
                      p.elems
                      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
                    rw [hbit] at hnext
                    exact hnext
                  let recCall := simBuild hn hM l (t + 1) (I ++ p.K)
                    (fun v => if v ∈ I then αx v else p.β v)
                    (fun v => if v ∈ I then ρ v else ρ' v)
                    p.elems
                    (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v)
                    hbud' hst'
                  ⟨recCall.val, by
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    exact recCall.property⟩
              | true =>
                  have hbud' : t + 1 + r.ccCost ≤ n * Nat.log 2 M := by
                    dsimp only [DetCommProtocol.ccCost] at hbud
                    have := Nat.le_max_right l.ccCost r.ccCost
                    omega
                  have hst' : SimState n M αOut R (t + 1) r (I ++ p.K)
                      (fun v => if v ∈ I then αx v else p.β v)
                      (fun v => if v ∈ I then ρ v else ρ' v)
                      p.elems
                      (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v) := by
                    rw [hbit] at hnext
                    exact hnext
                  let recCall := simBuild hn hM r (t + 1) (I ++ p.K)
                    (fun v => if v ∈ I then αx v else p.β v)
                    (fun v => if v ∈ I then ρ v else ρ' v)
                    p.elems
                    (B.filter fun y => p.K.all fun v => y v (p.β v) == ρ' v)
                    hbud' hst'
                  ⟨recCall.val, by
                    simp only [↓reduceIte]
                    exact recCall.property⟩
            ⟨queryListDT p.K ρ fun ρ' => (subCall ρ').val,
              by
                refine queryListDT_depth_add_mul_le (Nat.log 2 M)
                  (2 * (t + (DetCommProtocol.alice f l r).ccCost)) p.K I.length ρ
                  (fun ρ' => (subCall ρ').val) fun ρ' => ?_
                have hdep_le : t + 1 + (if sp.1 then r else l).ccCost ≤
                    t + (DetCommProtocol.alice f l r).ccCost := by
                  dsimp only [DetCommProtocol.ccCost]
                  cases sp.1
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    have := Nat.le_max_left l.ccCost r.ccCost; omega
                  · simp only [↓reduceIte]
                    have := Nat.le_max_right l.ccCost r.ccCost; omega
                simpa only [List.length_append] using
                  Nat.le_trans (subCall ρ').property.1 (Nat.mul_le_mul_left 2 hdep_le),
              fun z hzI => by
                obtain ⟨ρ', hρ'K, _, hev⟩ :=
                  queryListDT_eval p.K hp_all.2.1 ρ (fun ρ' => (subCall ρ').val) z
                rw [hev]
                apply (subCall ρ').property.2 z
                intro v hv
                rcases List.mem_append.mp hv with hvI | hvK
                · simp only [hvI, ↓reduceIte]; exact hzI v hvI
                · have hvNI : v ∉ I := hJdisj v (hp_all.2.2.1 v hvK)
                  simp only [hvNI, ↓reduceIte]
                  exact (hρ'K v hvK).symm⟩

/-! ## Section 3: Main GPW Deterministic Query-to-Communication Lifting Theorems -/

private theorem log2_pow5_le_six_log2 {n M : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M) :
    Nat.log 2 (M ^ 5) ≤ 6 * Nat.log 2 M := by
  have hlog8 : 8 ≤ Nat.log 2 M := by
    by_contra hlt
    have hle : Nat.log 2 M + 1 ≤ 8 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have h256 : 2 ^ 8 = 256 := by decide
    omega
  have hlt : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by decide) M
  have hlt5 : M ^ 5 < (2 ^ (Nat.log 2 M + 1)) ^ 5 := Nat.pow_lt_pow_left hlt (by decide)
  rw [← Nat.pow_mul] at hlt5
  have hlog5 : Nat.log 2 (M ^ 5) < (Nat.log 2 M + 1) * 5 := by
    by_contra hge
    have hle : (Nat.log 2 M + 1) * 5 ≤ Nat.log 2 (M ^ 5) := by omega
    have hm5pos : 0 < M ^ 5 := Nat.pow_pos (by omega)
    have hpow := (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle).trans
      (Nat.pow_log_le_self 2 (by omega))
    omega
  omega

/-- **GPW Deterministic Query-to-Communication Lifting Theorem (`gpw_deterministic_query_to_comm_lifting`):**
For any `1 ≤ n`, `256 * n ≤ M` (`m = M^5`), and any deterministic communication protocol `P`
solving the lifted relation `liftedRel R (M^5)`, there exists a query decision tree `T` solving `R`
satisfying both `dtDepth T * Nat.log 2 M ≤ 2 * P.ccCost` and
`dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.ccCost`. -/
theorem gpw_deterministic_query_to_comm_lifting {n M : Nat} {αOut : Type}
    {R : Assignment n → αOut → Prop} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (P : DetCommProtocol (XDom n (M ^ 5)) (YDom n (M ^ 5)) αOut)
    (hsol : P.SolvesRel (liftedRel R (M ^ 5))) :
    ∃ T : QueryDT n αOut,
      dtSolvesRel T R ∧
      dtDepth T * Nat.log 2 M ≤ 2 * P.ccCost ∧
      dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.ccCost := by
  have hm : 0 < M ^ 5 := Nat.pow_pos (by omega)
  by_cases hbud : P.ccCost ≤ n * Nat.log 2 M
  · let α0 : XDom n (M ^ 5) := fun _ => ⟨0, hm⟩
    let ρ0 : Fin n → Bool := fun _ => false
    have hinit : SimState n M αOut R 0 P [] α0 ρ0 (allXDom n (M ^ 5)) (allYDom n (M ^ 5)) :=
      { ind_nodup := List.nodup_nil
        a_nodup := allXDom_nodup n (M ^ 5)
        a_ne := List.ne_nil_of_length_pos (by
          rw [allXDom_length]; exact Nat.pow_pos hm)
        a_fixed := fun _ _ _ hv => False.elim (List.not_mem_nil hv)
        a_dense := allXDom_mDense hm
        a_large := by
          simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one,
            allXDom_length, Nat.pow_mul]
          exact Nat.le_refl _
        b_nodup := allYDom_nodup n (M ^ 5)
        b_sub := fun y hy => List.mem_filter.mpr ⟨hy, by simp⟩
        b_large := by
          simp only [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, yFiber, List.all_nil, List.filter_true]
          exact Nat.le_refl _
        solves := fun x _ y _ => hsol x y }
    let res := simBuild hn hM P 0 [] α0 ρ0 (allXDom n (M ^ 5)) (allYDom n (M ^ 5))
      (by omega) hinit
    have hmul : dtDepth res.val * Nat.log 2 M ≤ 2 * P.ccCost := by
      simpa only [List.length_nil, Nat.add_zero, Nat.zero_add] using res.property.1
    have hmul5 : dtDepth res.val * Nat.log 2 (M ^ 5) ≤ 12 * P.ccCost := by
      calc dtDepth res.val * Nat.log 2 (M ^ 5)
          ≤ dtDepth res.val * (6 * Nat.log 2 M) :=
            Nat.mul_le_mul_left _ (log2_pow5_le_six_log2 hn hM)
        _ = 6 * (dtDepth res.val * Nat.log 2 M) := by ac_rfl
        _ ≤ 6 * (2 * P.ccCost) := Nat.mul_le_mul_left 6 hmul
        _ = 12 * P.ccCost := by omega
    exact ⟨res.val, fun z => res.property.2 z fun _ hv => False.elim (List.not_mem_nil hv),
      hmul, hmul5⟩
  · let wFn : Assignment n → αOut := fun w => P.eval (fun _ => ⟨0, hm⟩) (fun v _ => w v)
    let T := fullQueryDT wFn
    have hspec := fullQueryDT_spec wFn
    have hsolT : dtSolvesRel T R := fun w => by
      rw [hspec.2 w]
      have hidx : indAssign (fun _ : Fin n => (⟨0, hm⟩ : Fin (M ^ 5))) (fun v _ => w v) = w :=
        indAssign_const_zero hm w
      have hp := hsol (fun _ => ⟨0, hm⟩) (fun v _ => w v)
      dsimp only [liftedRel] at hp
      rwa [hidx] at hp
    have hmul : dtDepth T * Nat.log 2 M ≤ 2 * P.ccCost := by
      have h1 : dtDepth T * Nat.log 2 M ≤ n * Nat.log 2 M :=
        Nat.mul_le_mul_right _ hspec.1
      omega
    have hmul5 : dtDepth T * Nat.log 2 (M ^ 5) ≤ 12 * P.ccCost := by
      calc dtDepth T * Nat.log 2 (M ^ 5)
          ≤ dtDepth T * (6 * Nat.log 2 M) :=
            Nat.mul_le_mul_left _ (log2_pow5_le_six_log2 hn hM)
        _ = 6 * (dtDepth T * Nat.log 2 M) := by ac_rfl
        _ ≤ 6 * (2 * P.ccCost) := Nat.mul_le_mul_left 6 hmul
        _ = 12 * P.ccCost := by omega
    exact ⟨T, hsolT, hmul, hmul5⟩

/-- **GPW Lifting Theorem for Functions (`gpw_lifting_bool_fn`):**
For any function `f : Assignment n → α` (`1 ≤ n`, `256 * n ≤ M`, `m = M^5`) and any `c`-bit
deterministic communication protocol solving `liftedFn f (M^5)`, there exists a decision tree
computing `f` of depth `d` with `d * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem gpw_lifting_bool_fn {n M c : Nat} {α : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {f : Assignment n → α} (hcc : HasCCCost (liftedFn f (M ^ 5)) c) :
    ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨P, hPcc, hPcomp⟩ := hcc
  let R : Assignment n → α → Prop := fun z out => out = f z
  have hsolR : P.SolvesRel (liftedRel R (M ^ 5)) := fun x y => hPcomp x y
  obtain ⟨T, hTsol, hmul, hmul5⟩ := gpw_deterministic_query_to_comm_lifting hn hM P hsolR
  refine ⟨dtDepth T, ⟨T, Nat.le_refl _, fun z => hTsol z⟩, ?_, ?_⟩
  · exact Nat.le_trans hmul (Nat.mul_le_mul_left 2 hPcc)
  · exact Nat.le_trans hmul5 (Nat.mul_le_mul_left 12 hPcc)

/-- **Two-Sided Asymptotic Tightness `D^{cc}(f ∘ Ind_m^n) = Θ(D^{dt}(f) · log m)`:**
Pairs the lifted lower bound (`gpw_lifting_bool_fn`) with the trivial pointer-transmission upper
bound (`gpw_trivial_cc_upper_bound_fn`):
1. If `HasDTDepth f d`, then `HasCCCost (liftedFn f (M^5)) (d * (Nat.log 2 (M^5) + 2))`
   and `d * (Nat.log 2 (M^5) + 2) ≤ 2 * d * Nat.log 2 (M^5)`.
2. If `HasCCCost (liftedFn f (M^5)) c`, then `∃ d, HasDTDepth f d ∧ d * Nat.log 2 (M^5) ≤ 12 * c`. -/
theorem gpw_lifting_bool_fn_tight {n M : Nat} {α : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (f : Assignment n → α) :
    (∀ d : Nat, HasDTDepth f d →
      HasCCCost (liftedFn f (M ^ 5)) (d * (Nat.log 2 (M ^ 5) + 2)) ∧
      d * (Nat.log 2 (M ^ 5) + 2) ≤ 2 * (d * Nat.log 2 (M ^ 5))) ∧
    (∀ c : Nat, HasCCCost (liftedFn f (M ^ 5)) c →
      ∃ d : Nat, HasDTDepth f d ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c) := by
  have hm : 0 < M ^ 5 := Nat.pow_pos (by omega)
  have hlog_ge2 : 2 ≤ Nat.log 2 (M ^ 5) := by
    by_contra hlt
    have hle : Nat.log 2 (M ^ 5) + 1 ≤ 2 := by omega
    have hpow := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M ^ 5)).trans_le
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle)
    have hM4 : 4 ≤ M := by omega
    have hM5 : 4 ≤ M ^ 5 := Nat.le_trans hM4 (Nat.le_self_pow (by decide) M)
    have h22 : 2 ^ 2 = 4 := by decide
    omega
  refine ⟨fun d hdt => ⟨gpw_trivial_cc_upper_bound_fn hm hdt, ?_⟩,
    fun c hcc => by
      obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_bool_fn hn hM hcc
      exact ⟨d, hdt, hmul5⟩⟩
  calc d * (Nat.log 2 (M ^ 5) + 2)
      ≤ d * (Nat.log 2 (M ^ 5) + Nat.log 2 (M ^ 5)) :=
        Nat.mul_le_mul_left d (Nat.add_le_add_left hlog_ge2 _)
    _ = 2 * (d * Nat.log 2 (M ^ 5)) := by
        rw [← Nat.two_mul]
        ac_rfl

/-- **GPW Lifting Theorem for Total Search Relations (`gpw_lifting_rel`):**
If `liftedRel R (M^5)` admits a cost-`c` deterministic communication protocol (`1 ≤ n`,
`256 * n ≤ M`), then `R` admits a query decision tree of depth `d` satisfying
`d * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem gpw_lifting_rel {n M c : Nat} {α : Type} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    {R : Assignment n → α → Prop} (hcc : HasRelCCCost (liftedRel R (M ^ 5)) c) :
    ∃ d : Nat, HasRelDTDepth R d ∧ d * Nat.log 2 M ≤ 2 * c ∧ d * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨P, hPcc, hPsol⟩ := hcc
  obtain ⟨T, hTsol, hmul, hmul5⟩ := gpw_deterministic_query_to_comm_lifting hn hM P hPsol
  refine ⟨dtDepth T, ⟨T, Nat.le_refl _, hTsol⟩, ?_, ?_⟩
  · exact Nat.le_trans hmul (Nat.mul_le_mul_left 2 hPcc)
  · exact Nat.le_trans hmul5 (Nat.mul_le_mul_left 12 hPcc)

/-- **QueryTFNP Search-Problem Lifting (`gpw_lifting_search_problem`):**
For any `QueryTFNPProblem` `S` on `n` Boolean queries (`S.Q = Fin n`, `S.Ans = Bool`) with
`1 ≤ n` and `256 * n ≤ M`, any `c`-bit deterministic communication protocol solving the lifted
search relation yields `SolvesDT d S'` with `d * Nat.log 2 (M ^ 5) ≤ 12 * c`. -/
theorem gpw_lifting_search_problem {n M c : Nat} (hn : 1 ≤ n) (hM : 256 * n ≤ M)
    (S : QueryTFNPProblem) (hQ : S.Q = Fin n) (hAns : S.Ans = Bool)
    (hcc : HasRelCCCost (liftedRel (fun (x : Assignment n) (s : S.Sol) =>
      S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s) (M ^ 5)) c) :
    ∃ d : Nat,
      SolvesDT d (QueryTFNPProblem.mk (Fin n) Bool S.Sol
        (fun x s => S.Verify (fun q => cast hAns.symm (x (cast hQ q))) s)
        (fun x => S.total (fun q => cast hAns.symm (x (cast hQ q))))) ∧
      d * Nat.log 2 (M ^ 5) ≤ 12 * c := by
  obtain ⟨d, hdt, _, hmul5⟩ := gpw_lifting_rel hn hM hcc
  exact ⟨d, (hasRelDTDepth_iff_solvesDT S hQ hAns d).mp hdt, hmul5⟩

end PNP.GPWQueryToCommLiftingTheorem
