/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rice53RicesTheoremCore
import PNP.Post43NormalReductionCore
import PNP.Fortune79SparseCoNPGraphCore
import PNP.GJS76PlanarAndDegreeGraphCore
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# HRU '76 Access-Matrix Safety & Take–Grant Linear Island–Bridge Core
1. **LTS & `FinTM2` Bridge:** `TM2Decidable` to mathlib `ComputablePred`.
2. **HRU '76 Undecidability (`doi:10.1145/360303.360333`):** `not_tm2Decidable_safety`
   discharging `HRUSafetyUndecidabilityWanted.lean`.
3. **HRU '76 Fragments:** Mono-operational decidability & `EnterOnly` `NP`-completeness.
4. **Take–Grant (`TakeGrant.lean#L33`), Bishop '95/'96, BLP, Lattice & RBAC0:** `O(|V| + |E|)`
   island–bridge closure (`Lipton–Snyder '77` `doi:10.1145/322017.322025`, `Snyder '81`
   `doi:10.1109/TC.1981.1675753`, `Bishop '95/'96` `doi:10.3233/JCS-1994/1995-3405`,
   `doi:10.3233/JCS-1996-4404`) exercising `.create`, plus BLP, Lattice, and RBAC0.
-/
set_option autoImplicit false
namespace PNP.HRU76SafetyAndTakeGrantLinearCore
open Encodable Denumerable Relation Turing Computability
private theorem mtl {α : Type*} {s : Finset α} {x : α} : x ∈ s.toList ↔ x ∈ s := Finset.mem_toList
private theorem lmtf {α : Type*} [DecidableEq α] {l : List α} {x : α} : x ∈ l.toFinset ↔ x ∈ l := List.mem_toFinset
private theorem mem2 {α : Type*} {x a b : α} : x ∈ [a, b] ↔ x = a ∨ x = b := by simp
private theorem mem3 {α : Type*} {x a b c : α} : x ∈ [a, b, c] ↔ x = a ∨ x = b ∨ x = c := by simp
private theorem mIns {α : Type*} {x a : α} {s : Set α} : x ∈ insert a s ↔ x = a ∨ x ∈ s := Set.mem_insert_iff
private theorem fms {α : Type*} {x a : α} : x ∈ ({a} : Finset α) ↔ x = a := Finset.mem_singleton
private theorem fuSelf {α : Type*} [DecidableEq α] {β : α → Type*} (f : ∀ a, β a) (a : α) (v : β a) :
    Function.update f a v a = v := Function.update_self _ _ _
private theorem fmIns {α} [DecidableEq α] {s : Finset α} {a b : α} : a ∈ insert b s ↔ a = b ∨ a ∈ s := Finset.mem_insert
private theorem fmsd {α} [DecidableEq α] {s t : Finset α} {a : α} : a ∈ s \ t ↔ a ∈ s ∧ a ∉ t := Finset.mem_sdiff
private theorem fmuR {α} [DecidableEq α] {s t : Finset α} {a : α} (h : a ∈ t) : a ∈ s ∪ t := Finset.mem_union_right _ h

/-! ## Section 1: Labelled Transition Systems & `FinTM2` Computability Bridge -/
/-- A labelled transition system over states `State` and transition labels `Label`. -/
@[ext] structure LTS (State : Type*) (Label : Type*) where
  Tr : State → Label → State → Prop
namespace LTS
variable {State Label : Type*}
/-- Multistep transition relation along a finite list of labels. -/
inductive MTr (lts : LTS State Label) : State → List Label → State → Prop where
  | refl {s : State} : lts.MTr s [] s
  | stepL {s₁ : State} {μ : Label} {s₂ : State} {μs : List Label} {s₃ : State} :
      lts.Tr s₁ μ s₂ → lts.MTr s₂ μs s₃ → lts.MTr s₁ (μ :: μs) s₃
/-- Concatenation decomposition for `LTS.MTr`. -/
theorem MTr.append_iff {lts : LTS State Label} {s₁ s₃ : State} {μs₁ μs₂ : List Label} :
    lts.MTr s₁ (μs₁ ++ μs₂) s₃ ↔ ∃ s₂, lts.MTr s₁ μs₁ s₂ ∧ lts.MTr s₂ μs₂ s₃ := by
  induction μs₁ generalizing s₁ with
  | nil => simp only [List.nil_append]; exact ⟨fun h => ⟨s₁, .refl, h⟩, fun ⟨_, h₁, h₂⟩ => by cases h₁; exact h₂⟩
  | cons μ _ ih => simp only [List.cons_append]; exact ⟨fun h => by cases h with | stepL h1 h2 =>
      obtain ⟨m, a, b⟩ := ih.mp h2; exact ⟨m, .stepL h1 a, b⟩, fun ⟨m, a, b⟩ => by cases a with | stepL h1 h2 =>
      exact .stepL h1 (ih.mpr ⟨m, h2, b⟩)⟩
/-- Reachability in an `LTS`: existence of some finite trace from `s₁` to `s₂`. -/
def CanReach (lts : LTS State Label) (s₁ s₂ : State) : Prop := ∃ μs : List Label, lts.MTr s₁ μs s₂
/-- Reflexivity of `LTS.CanReach`. -/
theorem CanReach.refl (lts : LTS State Label) (s : State) : lts.CanReach s s := ⟨[], .refl⟩
/-- Transitivity of `LTS.CanReach`. -/
theorem CanReach.trans {lts : LTS State Label} {s₁ s₂ s₃ : State} (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) :
    lts.CanReach s₁ s₃ := let ⟨_, hm₁⟩ := h₁; let ⟨_, hm₂⟩ := h₂; ⟨_, MTr.append_iff.2 ⟨s₂, hm₁, hm₂⟩⟩
end LTS
/-- Multi-stack Turing-machine decidability matching `Cslib.Decidability.TM2Decidable`: a predicate `p` on a
`Primcodable` type `α` is decided by a bundled `FinTM2` computing an indicator `f : ℕ → ℕ` in binary (`encodeNat`). -/
def TM2Decidable {α : Type*} [Primcodable α] (p : α → Prop) : Prop := ∃ f : ℕ → ℕ,
    Nonempty (TM2Computable encodeNat encodeNat f) ∧ ∀ a, f (encode a) = 1 ↔ p a
section TM2ToComputable
private abbrev fR := @List.finRange
private theorem encNb1 (n : Num) : encodeNum n.bit1 = true :: encodeNum n := by cases n <;> rfl
private theorem encNb0 {n : Num} (hn : n ≠ 0) : encodeNum n.bit0 = false :: encodeNum n := by
  cases n with | zero => exact absurd rfl hn | pos _ => rfl
private theorem encNcons {n : ℕ} (hn : n ≠ 0) : encodeNat n = decide (n % 2 = 1) :: encodeNat (n / 2) := by
  have key : ∀ b m, encodeNat (Nat.bit b m) = if b = false ∧ m = 0 then [] else b :: encodeNat m := fun b m => by
    unfold encodeNat; rw [← Num.ofNat'_eq, ← Num.ofNat'_eq, Num.ofNat'_bit]; cases b
    · by_cases hm : m = 0; subst hm; simp [Num.ofNat'_zero]; rfl
      have hnz : ((m : ℕ) : Num) ≠ 0 := fun h => hm (by simpa using congrArg ((↑) : Num → ℕ) h)
      simp only [Bool.cond_false, hm, and_false, ↓reduceIte]; rw [Num.ofNat'_eq, encNb0 hnz]
    · simp [encNb1]
  have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
  conv_lhs => rw [← hbit]
  rw [key]; have hne : ¬ (decide (n % 2 = 1) = false ∧ n / 2 = 0) := by rintro ⟨h1, _⟩; simp at h1; omega
  simp only [hne, ↓reduceIte]
/-- Binary encoding `encodeNat : ℕ → List Bool` is primitive recursive. -/
theorem primrec_encodeNat : Primrec encodeNat := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ hist =>
    let n := hist.length; if n = 0 then some [] else (hist[n / 2]?).map fun prev => decide (n % 2 = 1) :: prev
  have hg : Primrec₂ g := by
    have hn : Primrec (fun p : Unit × List (List Bool) => p.2.length) := Primrec.list_length.comp Primrec.snd
    have hget : Primrec (fun p : Unit × List (List Bool) => p.2[p.2.length / 2]?) :=
      Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div.comp hn (Primrec.const 2))
    have hbit : Primrec (fun p : Unit × List (List Bool) => decide (p.2.length % 2 = 1)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp hn (Primrec.const 2)) (Primrec.const 1)).decide
    exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some ([] : List Bool)))
      (Primrec.option_map hget (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd))
  refine (Primrec.nat_strong_rec (fun (_ : Unit) n => encodeNat n) hg fun _ n => by
    simp only [g, List.length_map, List.length_range]; by_cases hn0 : n = 0; subst hn0; rfl
    have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
    simp only [hn0, ↓reduceIte, List.getElem?_map, List.getElem?_range hdiv, Option.map_some]
    exact congrArg some (encNcons hn0).symm).comp (Primrec.const ()) Primrec.id
private def decPosN : List Bool → ℕ
  | [] => 1 | b :: rest => if b then (if rest = [] then 1 else 2 * decPosN rest + 1) else 2 * decPosN rest
private theorem decPN_eq (l : List Bool) (hl : l ≠ []) : decPosN l = (decodePosNum l : ℕ) := by
  induction l with | nil => exact absurd rfl hl | cons b rest ih => cases b <;> by_cases hr : rest = [] <;>
    first | (subst hr; rfl) | simp [decPosN, decodePosNum, hr, PosNum.cast_bit0, PosNum.cast_bit1, ih hr, Nat.two_mul]
/-- Binary decoding `Computability.decodeNat : List Bool → ℕ` is primitive recursive. -/
theorem primrec_decodeNat : Primrec Computability.decodeNat := by
  let step : List Bool × Bool × List Bool × ℕ → ℕ := fun p =>
    if p.2.1 then (if p.2.2.1 = [] then 1 else 2 * p.2.2.2 + 1) else 2 * p.2.2.2
  have hstep : Primrec step := by
    have htwo : Primrec (fun p : List Bool × Bool × List Bool × ℕ => 2 * p.2.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)) (Primrec.ite
        (Primrec.eq.comp
      (Primrec.fst.comp
          (Primrec.snd.comp Primrec.snd)) (Primrec.const [])) (Primrec.const 1) (Primrec.succ.comp htwo)) htwo
  have hpos : Primrec decPosN := by
    refine (Primrec.list_rec Primrec.id (Primrec.const 1) ((hstep.comp ((Primrec.const
        ([] : List Bool)).pair Primrec.snd)).to₂)).of_eq fun l => ?_
    induction l with | nil => rfl | cons b rest ih => exact (congrArg (fun n => step ([], b, rest, n)) ih).trans (by
        cases b <;> simp [decPosN, step])
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const [])) (Primrec.const 0) hpos).of_eq fun l => ?_
  by_cases hl : l = []; subst hl; rfl; simp [decodeNat, decodeNum, hl, decPN_eq l hl]
private def tblL {B : Type*} (tbl : List B) (dflt : B) (i : ℕ) : B := (tbl[i]?).getD dflt
private theorem prTbl {B : Type*} [Primcodable B] (tbl : List B) (dflt : B) : Primrec (tblL tbl dflt) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const tbl) Primrec.id) (Primrec.const dflt)
private theorem tblMap {B : Type*} {n : ℕ} (f : Fin n → B) (dflt : B) (i : Fin n) :
    tblL ((fR n).map f) dflt i.val = f i := by simp [tblL]
private noncomputable def idxS {α : Type*} (xs : List α) (x : α) : ℕ := by
  classical
  exact match xs with | [] => 0 | y :: ys => if y = x then 0 else idxS ys x + 1
private abbrev fC (α : Type) [Fintype α] := Fintype.card α
private theorem idxSLt {α : Type*} {xs : List α} {x : α} (hx : x ∈ xs) : idxS xs x < xs.length := by
  classical
  induction xs with | nil => cases hx | cons y ys ih =>
    simp only [idxS, List.length_cons]; by_cases hy : y = x; simp [hy]
    simp only [hy, ↓reduceIte]; exact Nat.succ_lt_succ (ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hy)))
private theorem get?_idxS {α : Type*} {xs : List α} {x : α} (hx : x ∈ xs) : xs[idxS xs x]? = some x := by
  classical
  induction xs with | nil => cases hx | cons y ys ih =>
    simp only [idxS]; by_cases hy : y = x; subst hy; simp; simp only [hy, ↓reduceIte, List.getElem?_cons_succ]
    exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hy))
private theorem get_idxS {α : Type*} {xs : List α} {x : α} (hx : x ∈ xs) : xs.get ⟨idxS xs x, idxSLt hx⟩ = x := by
  have h := get?_idxS hx; rw [List.getElem?_eq_getElem (idxSLt hx), Option.some.injEq] at h; exact h
private noncomputable def sSym {K : Type} {Γ : K →
    Type} {Λ σ : Type} [DecidableEq K] [Fintype σ] (eσ : σ ≃ Fin (fC σ)) (k : K) : TM2.Stmt Γ Λ σ → List (Γ k)
  | .push k' f q => if h : k' = k then (fR (fC σ)).map (fun i => h ▸ f (eσ.symm i)) ++ sSym eσ k q else sSym eσ k q
  | .peek _ _ q | .pop _ _ q | .load _ q => sSym eσ k q | .branch _ q₁ q₂ => sSym eσ k q₁ ++ sSym eσ k q₂
  | .goto _ | .halt => []
private def SSIn {K : Type} {Γ : K → Type} {Λ σ : Type} (syms : ∀ k : K, List (Γ k)) : TM2.Stmt Γ Λ σ → Prop
  | .push k f q => (∀ v : σ, f v ∈ syms k) ∧ SSIn syms q | .peek _ _ q | .pop _ _ q | .load _ q => SSIn syms q
  | .branch _ q₁ q₂ => SSIn syms q₁ ∧ SSIn syms q₂ | .goto _ | .halt => True
private theorem ssInSub {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K] [Fintype σ] (eσ : σ ≃ Fin (fC σ))
    (syms : ∀ k, List (Γ k)) (st : TM2.Stmt Γ Λ σ) (hsub : ∀ k x, x ∈ sSym eσ k st → x ∈ syms k) : SSIn syms st := by
  induction st with
  | push k' f q ih => refine ⟨fun v => hsub k' (f v) (by
      simp only [sSym, ↓reduceDIte, List.mem_append, List.mem_map]; exact Or.inl ⟨eσ v, List.mem_finRange _,
          by simp⟩), ih fun k x hx => hsub k x (by simp only [sSym]; split_ifs <;> simp [hx])⟩
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih fun k' x hx => hsub k' x hx
  | branch _ _ _ ih₁ ih₂ =>
    refine ⟨ih₁ fun k x hx => hsub k x (by simp [sSym, hx]), ih₂ fun k x hx => hsub k x (by simp [sSym, hx])⟩
  | goto _ | halt => trivial
private noncomputable def allS (tm : FinTM2) (eσ : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin))
    (eΛ : tm.Λ ≃ Fin (@Fintype.card tm.Λ tm.ΛFin)) (eΓ₀ : tm.Γ tm.k₀ ≃ Fin (@Fintype.card (tm.Γ tm.k₀) tm.Γk₀Fin))
    (k : tm.K) : List (tm.Γ k) :=
  letI := tm.kDecidableEq; letI := tm.σFin; letI := tm.ΛFin; letI := tm.Γk₀Fin
  (if h : k = tm.k₀ then (fR (fC (tm.Γ tm.k₀))).map (fun i => h ▸ eΓ₀.symm i) else []) ++
    (fR (fC tm.Λ)).flatMap (fun i => sSym eσ k (tm.m (eΛ.symm i)))
private theorem memAllS₀ (tm : FinTM2) (eσ : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin))
    (eΛ : tm.Λ ≃ Fin (@Fintype.card tm.Λ tm.ΛFin)) (eΓ₀ : tm.Γ tm.k₀ ≃ Fin (@Fintype.card (tm.Γ tm.k₀) tm.Γk₀Fin))
    (x : tm.Γ tm.k₀) : x ∈ allS tm eσ eΛ eΓ₀ tm.k₀ := by
  let _ : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin; simp only [allS, ↓reduceDIte, List.mem_append, List.mem_map]
  exact Or.inl ⟨eΓ₀ x, List.mem_finRange _, by simp⟩
private theorem ssAll (tm : FinTM2) (eσ : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin))
    (eΛ : tm.Λ ≃ Fin (@Fintype.card tm.Λ tm.ΛFin)) (eΓ₀ : tm.Γ tm.k₀ ≃ Fin (@Fintype.card (tm.Γ tm.k₀) tm.Γk₀Fin))
    (l : tm.Λ) : SSIn (allS tm eσ eΛ eΓ₀) (tm.m l) := by
  let _ := tm.kDecidableEq; let _ := tm.σFin; let _ := tm.ΛFin
  exact ssInSub eσ (allS tm eσ eΛ eΓ₀) (tm.m l) fun k x hx => by
    simp only [allS, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨eΛ l, List.mem_finRange _, by simpa using hx⟩
private noncomputable def pkV {K σ : Type} {Γ : K → Type} [Fintype σ] (eσ : σ ≃ Fin (fC σ)) {k : K} (symsk : List
    (Γ k)) (f : σ → Option (Γ k) → σ) (v : ℕ) (hd : Option ℕ) : ℕ := match hd with
  | none => tblL ((fR (fC σ)).map fun i => (eσ (f (eσ.symm i) none)).val) 0 v
  | some j =>
    tblL ((fR (fC σ)).map fun i => tblL ((fR symsk.length).map fun j' =>
        (eσ (f (eσ.symm i) (some (symsk.get j')))).val) 0 j) 0 v
private theorem prPkV {K σ : Type} {Γ : K → Type} [Fintype σ] (eσ : σ ≃ Fin (fC σ)) {k : K} (symsk : List
    (Γ k)) (f : σ → Option (Γ k) → σ) : Primrec₂ (pkV eσ symsk f) := by
  have hnone : Primrec (fun p : ℕ × Option ℕ => tblL ((fR (fC σ)).map fun i =>
      (eσ (f (eσ.symm i) none)).val) 0 p.1) := (prTbl _ 0).comp Primrec.fst
  let tblF := (fR (fC σ)).map fun i => (fR symsk.length).map fun j' => (eσ (f (eσ.symm i) (some (symsk.get j')))).val
  have hsome : Primrec₂ (fun (p : ℕ × Option ℕ) (j : ℕ) => tblL ((fR (fC σ)).map fun i =>
      tblL ((fR symsk.length).map fun j' => (eσ (f (eσ.symm i) (some (symsk.get j')))).val) 0 j) 0 p.1) := by
    refine (Primrec.option_getD.comp (Primrec.list_getElem?.comp ((prTbl tblF []).comp
        (Primrec.fst.comp Primrec.fst)) Primrec.snd) (Primrec.const 0)).of_eq fun ⟨p, j⟩ => ?_
    simp only [tblF, tblL, List.getElem?_map]; cases GetElem?.getElem? (fR (fC σ)) p.1 <;> simp
  exact (Primrec.option_casesOn Primrec.snd hnone hsome).of_eq fun ⟨v, hd⟩ => by cases hd <;> rfl
private theorem pkV_sp {K σ : Type} {Γ : K → Type} [Fintype σ] (eσ : σ ≃ Fin (fC σ)) {k : K} (symsk : List
    (Γ k)) (f : σ → Option (Γ k) → σ) (v : σ) (stk : List (Γ k)) (hmem : ∀ x ∈ stk, x ∈ symsk) :
    pkV eσ symsk f (eσ v).val ((stk.map (idxS symsk)).head?) = (eσ (f v stk.head?)).val := by
  cases stk with | nil => simp [pkV, tblMap] | cons x _ =>
    have hx := hmem x (by simp); simp only [List.map_cons, List.head?_cons, pkV]
    rw [tblMap _ 0 (eσ v), Equiv.symm_apply_apply]
    let jFin : Fin symsk.length := ⟨idxS symsk x, idxSLt hx⟩; change tblL ((fR symsk.length).map fun j' =>
        (eσ (f v (some (symsk.get j')))).val) 0 jFin.val = _; rw [tblMap _ 0 jFin, get_idxS hx]
section TM2Inner
private abbrev EqFin (α : Type) [Fintype α] := α ≃ Fin (fC α)
private abbrev CSt := ℕ × List (List ℕ)
private abbrev CCfg := Option ℕ × CSt
variable {K : Type} {Γ : K → Type} {Λ σ : Type} [Fintype K] [Fintype Λ] [Fintype σ]
private abbrev Syms (Γ : K → Type) := ∀ k, List (Γ k)
private noncomputable def ssc (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ)
    (syms : Syms Γ) : TM2.Stmt Γ Λ σ → CSt → CCfg
  | .halt, p => (none, p)
  | .goto f, (v, S) => (some (tblL ((fR (fC σ)).map fun i => (eΛ (f (eσ.symm i))).val) 0 v), v, S)
  | .load a q, (v, S) => ssc eK eΛ eσ syms q (tblL ((fR (fC σ)).map fun i => (eσ (a (eσ.symm i))).val) 0 v, S)
  | .branch p q₁ q₂, (v, S) => if tblL ((fR (fC σ)).map fun i => p (eσ.symm i)) false v
      then ssc eK eΛ eσ syms q₁ (v, S) else ssc eK eΛ eσ syms q₂ (v, S)
  | .push k f q, (v, S) =>
    let ki := (eK k).val; let sIdx := tblL ((fR (fC σ)).map fun i => idxS (syms k) (f (eσ.symm i))) 0 v
    ssc eK eΛ eσ syms q (v, S.set ki (sIdx :: S[ki]?.getD []))
  | .peek k f q, (v, S) => ssc eK eΛ eσ syms q (pkV eσ (syms k) f v (S[(eK k).val]?.getD []).head?, S)
  | .pop k f q, (v, S) =>
    let ki := (eK k).val; let stk := S[ki]?.getD []
    ssc eK eΛ eσ syms q (pkV eσ (syms k) f v stk.head?, S.set ki stk.tail)
private theorem prSSC (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ)
    (syms : Syms Γ) (stmt : TM2.Stmt Γ Λ σ) : Primrec (ssc eK eΛ eσ syms stmt) := by
  induction stmt with
  | halt => exact (Primrec.const none).pair (Primrec.fst.pair Primrec.snd)
  | goto f => exact (Primrec.option_some.comp ((prTbl _ 0).comp Primrec.fst)).pair (Primrec.fst.pair Primrec.snd)
  | load a q ih => exact ih.comp (((prTbl _ 0).comp Primrec.fst).pair Primrec.snd)
  | branch p q₁ q₂ ih₁ ih₂ =>
    have hb := (prTbl ((fR (fC σ)).map fun i => p (eσ.symm i)) false).comp (Primrec.fst (α := ℕ) (β := List (List ℕ)))
    refine (Primrec.cond hb ih₁ ih₂).of_eq fun ⟨v, S⟩ => ?_; simp only [ssc]
    cases tblL ((fR (fC σ)).map fun i => p (eσ.symm i)) false v <;> rfl
  | push k f q ih =>
    have hsIdx : Primrec (fun p : CSt => tblL ((fR (fC σ)).map fun i =>
        idxS (syms k) (f (eσ.symm i))) 0 p.1) := (prTbl _ 0).comp Primrec.fst
    have hstk : Primrec (fun p : CSt => p.2[(eK k).val]?.getD []) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const (eK k).val)) (Primrec.const [])
    exact ih.comp (Primrec.fst.pair (Primrec.list_set.comp Primrec.snd ((Primrec.const (eK k).val).pair
        (Primrec.list_cons.comp hsIdx hstk))))
  | peek k f q ih =>
    have hhd : Primrec (fun p : CSt =>
        (p.2[(eK k).val]?.getD []).head?) := Primrec.list_head?.comp (Primrec.option_getD.comp
            (Primrec.list_getElem?.comp Primrec.snd (Primrec.const (eK k).val)) (Primrec.const []))
    exact ih.comp (((prPkV eσ (syms k) f).comp Primrec.fst hhd).pair Primrec.snd)
  | pop k f q ih =>
    have hstk : Primrec (fun p : CSt => p.2[(eK k).val]?.getD []) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const (eK k).val)) (Primrec.const [])
    exact ih.comp (((prPkV eσ (syms k) f).comp Primrec.fst (Primrec.list_head?.comp hstk)).pair
        (Primrec.list_set.comp Primrec.snd ((Primrec.const (eK k).val).pair (Primrec.list_tail.comp hstk))))
private noncomputable def sbl (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ)
    (syms : Syms Γ) : List (TM2.Stmt Γ Λ σ) → ℕ → CSt → CCfg
  | [], _, p => (none, p)
  | st :: rest, l, p => if l = 0 then ssc eK eΛ eσ syms st p else sbl eK eΛ eσ syms rest (l - 1) p
private theorem prSBL (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ) (syms : Syms Γ)
    (stmts : List (TM2.Stmt Γ Λ σ)) : Primrec (fun q : ℕ × CSt => sbl eK eΛ eσ syms stmts q.1 q.2) := by
  induction stmts with
  | nil => exact (Primrec.const none).pair Primrec.snd
  | cons st _ ih => exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      ((prSSC eK eΛ eσ syms st).comp Primrec.snd) (ih.comp
          ((Primrec.pred.comp Primrec.fst).pair Primrec.snd))).of_eq fun ⟨_, _⟩ => rfl
private theorem sblGet (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ) (syms : Syms Γ)
    (stmts : List (TM2.Stmt Γ Λ σ)) {l : ℕ} (hl : l <
        stmts.length) (p : CSt) : sbl eK eΛ eσ syms stmts l p = ssc eK eΛ eσ syms (stmts.get ⟨l, hl⟩) p := by
  induction stmts generalizing l with | nil => cases hl | cons _ _ ih => cases l with | zero => simp [sbl] | succ _ =>
    simp [sbl, ih (Nat.lt_of_succ_lt_succ hl)]
private noncomputable def sc (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ) (syms : Syms Γ) (m : Λ →
    TM2.Stmt Γ Λ σ) (cc : CCfg) : CCfg :=
  Option.casesOn cc.1 cc fun l => sbl eK eΛ eσ syms ((fR (fC Λ)).map (m ∘ eΛ.symm)) l cc.2
private theorem prSC (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ)
    (syms : Syms Γ) (m : Λ → TM2.Stmt Γ Λ σ) : Primrec (sc eK eΛ eσ syms m) := by
  let stmts := (fR (fC Λ)).map (m ∘ eΛ.symm)
  have hg : Primrec₂ (fun (cc : CCfg) (l : ℕ) => sbl eK eΛ eσ syms stmts l cc.2) :=
    (prSBL eK eΛ eσ syms stmts).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))
  refine (Primrec.option_casesOn Primrec.fst Primrec.id hg).of_eq fun cc => ?_; cases h : cc.1 <;> simp [sc, h]; rfl
private theorem scNone (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ) (syms : Syms Γ) (m : Λ → TM2.Stmt Γ Λ σ) (k : ℕ)
    (cc : CCfg) (h : cc.1 = none) : (sc eK eΛ eσ syms m)^[k] cc = cc := by
  induction k with | zero => rfl | succ k ih => rw [Function.iterate_succ_apply, sc, h]; exact ih
private def StkM (syms : Syms Γ) (eK : EqFin K) (S : ∀ k : K, List (Γ k)) (sCoded : List (List ℕ)) : Prop :=
  sCoded.length = fC K ∧ ∀ k : K, (∀ x ∈ S k, x ∈ syms k) ∧ sCoded[(eK k).val]?.getD [] = (S k).map (idxS (syms k))
private def CodM (syms : Syms Γ) (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ) (c : TM2.Cfg Γ Λ σ) (cc : CCfg) : Prop :=
  cc.1 = c.l.map (fun l => (eΛ l).val) ∧ cc.2.1 = (eσ c.var).val ∧ StkM syms eK c.stk cc.2.2
private theorem cmAux [DecidableEq K] (syms : Syms Γ) (eK : EqFin K) (eΛ : EqFin Λ) (eσ : EqFin σ) (st : TM2.Stmt Γ Λ σ)
    (hst : SSIn syms st) (v : σ) (vCoded : ℕ) (hv : vCoded = (eσ v).val) (S : ∀ k : K,
        List (Γ k)) (sCoded : List (List ℕ)) (hS : StkM syms eK S sCoded) :
    CodM syms eK eΛ eσ (TM2.stepAux st v S) (ssc eK eΛ eσ syms st (vCoded, sCoded)) := by
  induction st generalizing v vCoded S sCoded with
  | halt => exact ⟨rfl, hv, hS⟩
  | goto f =>
    subst hv; refine ⟨?_, rfl, hS⟩; simp only [TM2.stepAux, ssc, Option.map_some]
    rw [tblMap _ 0 (eσ v), Equiv.symm_apply_apply]
  | load a q ih => subst hv; exact ih hst (a v) _ (by rw [tblMap _ 0 (eσ v), Equiv.symm_apply_apply]) S sCoded hS
  | branch p q₁ q₂ ih₁ ih₂ =>
    subst hv; simp only [TM2.stepAux, ssc]; rw [tblMap _ false (eσ v), Equiv.symm_apply_apply]
    cases p v <;> [exact ih₂ hst.2 v _ rfl S sCoded hS; exact ih₁ hst.1 v _ rfl S sCoded hS]
  | push k f q ih =>
    subst hv; refine ih hst.2 v _ rfl (Function.update S k (f v :: S k)) _ ⟨by simp [hS.1], fun k' => ?_⟩
    by_cases hk : k' = k
    · subst hk; have hlen : (eK k').val < sCoded.length := by rw [hS.1]; exact (eK k').isLt
      have hI : tblL ((fR (fC σ)).map fun i => idxS (syms k') (f (eσ.symm i))) 0 (eσ v).val = idxS (syms k') (f v) := by
        rw [tblMap _ 0 (eσ v), Equiv.symm_apply_apply]
      refine ⟨fun x hx => by
          rw [Function.update_self, List.mem_cons] at hx; exact hx.elim (· ▸ hst.1 v) ((hS.2 k').1 x), ?_⟩
      simp only [hI, List.getElem?_set_self hlen, Option.getD_some, Function.update_self, List.map_cons, (hS.2 k').2]
    · have hne : (eK k').val ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext h))
      exact ⟨fun x hx => by
          rw [Function.update_of_ne hk] at hx
          exact (hS.2 k').1 x hx, by rw [List.getElem?_set_ne hne.symm, Function.update_of_ne hk]; exact (hS.2 k').2⟩
  | peek k f q ih =>
    subst hv; have hv' := pkV_sp eσ (syms k) f v (S k) (hS.2 k).1; rw [← (hS.2 k).2] at hv'
    exact ih hst (f v (S k).head?) _ hv' S sCoded hS
  | pop k f q ih =>
    subst hv; have hv' := pkV_sp eσ (syms k) f v (S k) (hS.2 k).1; rw [← (hS.2 k).2] at hv'
    refine ih hst (f v (S k).head?) _ hv' (Function.update S k (S k).tail) _ ⟨by simp [hS.1], fun k' => ?_⟩
    by_cases hk : k' = k
    · subst hk; have hlen : (eK k').val < sCoded.length := by rw [hS.1]; exact (eK k').isLt
      refine ⟨fun x hx => by rw [Function.update_self] at hx; exact (hS.2 k').1 x (List.mem_of_mem_tail hx), ?_⟩
      simp only [List.getElem?_set_self hlen, Option.getD_some, Function.update_self, (hS.2 k').2, List.map_tail]
    · have hne : (eK k').val ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext h))
      exact ⟨fun x hx => by
          rw [Function.update_of_ne hk] at hx
          exact (hS.2 k').1 x hx, by rw [List.getElem?_set_ne hne.symm, Function.update_of_ne hk]; exact (hS.2 k').2⟩
end TM2Inner
private theorem iterBNone {α : Type*} (f : α → Option α) (k : ℕ) : (flip bind f)^[k] none = none := by
  induction k with | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply]; exact ih
private theorem cmIter {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
    (syms : ∀ k : K, List (Γ k)) (eK : EqFin K) (eΛ : EqFin Λ)
    (eσ : EqFin σ) (m : Λ → TM2.Stmt Γ Λ σ) (hm : ∀ l, SSIn syms (m l)) :
    ∀ k c c' cc, CodM syms eK eΛ eσ c cc → (flip bind (TM2.step m))^[k] (some c) = some c' →
      CodM syms eK eΛ eσ c' ((sc eK eΛ eσ syms m)^[k] cc) := by
  intro k; induction k with
  | zero => intro _ _ _ hcc heq; cases heq; exact hcc
  | succ k ih =>
    intro c c' cc hcc heq; rw [Function.iterate_succ_apply] at heq ⊢; rcases c with ⟨lopt, var, stk⟩
    cases lopt with
    | none => change (flip bind (TM2.step m))^[k] none = some c' at heq; rw [iterBNone] at heq; cases heq
    | some l₀ =>
      change (flip bind (TM2.step m))^[k] (some (TM2.stepAux (m l₀) var stk)) = some c' at heq
      have hstepCC : sc eK eΛ eσ syms m cc = ssc eK eΛ eσ syms (m l₀) cc.2 := by
        have hcc1 : cc.1 = some (eΛ l₀).val := hcc.1; simp only [sc, hcc1]
        rw [sblGet _ _ _ _ _ (by simp : (eΛ l₀).val < _)]; simp
      rw [hstepCC]; exact ih _ c' _ (cmAux syms eK eΛ eσ (m l₀) (hm l₀) var cc.2.1 hcc.2.1 stk cc.2.2 hcc.2.2) heq
/-- **TM2-to-Computable Bridge:** Any unary natural-number function computed by a mathlib
bundled multi-stack Turing machine (`TM2Computable encodeNat encodeNat`) is `Computable`. -/
theorem computable_of_tm2Computable {f : ℕ → ℕ} (h : Nonempty (TM2Computable encodeNat encodeNat f)) :
    Computable f := by
  rcases h with ⟨tm2c⟩; let tm := tm2c.tm
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK := Fintype.equivFin tm.K; let eΛ := Fintype.equivFin tm.Λ
  let eσ := Fintype.equivFin tm.σ; let eΓ₀ := Fintype.equivFin (tm.Γ tm.k₀)
  let syms := allS tm eσ eΛ eΓ₀; let idxFalse := idxS (syms tm.k₀) (tm2c.inputAlphabet.symm false)
  let idxTrue := idxS (syms tm.k₀) (tm2c.inputAlphabet.symm true)
  let outTbl : List Bool := (syms tm.k₁).map tm2c.outputAlphabet
  let initC : ℕ → CCfg := fun n => (some (eΛ tm.main).val, (eσ tm.initialState).val,
    (List.replicate (fC tm.K) []).set (eK tm.k₀).val ((encodeNat n).map fun b => bif b then idxTrue else idxFalse))
  have hInitPrim : Primrec initC := by
    have hinp : Primrec (fun n : ℕ => (encodeNat n).map fun b => bif b then idxTrue else idxFalse) :=
      Primrec.list_map primrec_encodeNat (Primrec.cond Primrec.snd (Primrec.const idxTrue) (Primrec.const idxFalse))
    exact (Primrec.const (some (eΛ tm.main).val)).pair ((Primrec.const (eσ tm.initialState).val).pair
      (Primrec.list_set.comp (Primrec.const _) ((Primrec.const (eK tm.k₀).val).pair hinp)))
  let runC : ℕ → ℕ → CCfg := fun n s => (sc eK eΛ eσ syms tm.m)^[s] (initC n)
  have hRunPrim : Primrec₂ runC := (Primrec.nat_iterate Primrec.snd (hInitPrim.comp Primrec.fst)
    ((prSC eK eΛ eσ syms tm.m).comp Primrec.snd).to₂).of_eq fun _ => rfl
  let probe : ℕ → ℕ → Option ℕ := fun n s => Option.casesOn (runC n s).1
    (some (decodeNat (((runC n s).2.2[(eK tm.k₁).val]?.getD []).map fun idx => tblL outTbl false idx))) (fun _ => none)
  have hProbePrim : Primrec₂ probe := by
    have houtIdx : Primrec (fun p : ℕ × ℕ => (runC p.1 p.2).2.2[(eK tm.k₁).val]?.getD []) := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp hRunPrim)) (Primrec.const
          (eK tm.k₁).val)) (Primrec.const [])
    have hval : Primrec (fun p : ℕ × ℕ => some (decodeNat (((runC p.1 p.2).2.2[(eK tm.k₁).val]?.getD []).map fun idx =>
        tblL outTbl false idx))) := Primrec.option_some.comp (primrec_decodeNat.comp
      (Primrec.list_map houtIdx ((prTbl outTbl false).comp Primrec.snd)))
    exact (Primrec.option_casesOn (Primrec.fst.comp hRunPrim) hval (Primrec.const none).to₂).of_eq fun _ => rfl
  refine (Partrec.rfindOpt hProbePrim.to_comp).of_eq fun n => ?_
  have hmono : ∀ {y m s : ℕ}, m ≤ s → y ∈ probe n m → y ∈ probe n s := fun {y m s} hms hy => by
    simp only [probe, Option.mem_def] at hy ⊢; cases hnone : (runC n m).1
    · have hs : runC n s = runC n m := by
        dsimp only [runC]; rw [← Nat.sub_add_cancel hms, Function.iterate_add_apply,
          scNone eK eΛ eσ syms tm.m (s - m) _ hnone]
      simpa [hs, hnone] using hy
    · simp [hnone] at hy
  let inp := (encodeNat n).map tm2c.inputAlphabet.invFun
  have hInitMatch : CodM syms eK eΛ eσ (initList tm inp) (initC n) := by
    refine ⟨rfl, rfl, by simp [initC, List.length_set, List.length_replicate], fun k => ?_⟩; by_cases hk : k = tm.k₀
    · subst hk; have hlen : (eK tm.k₀).val < (List.replicate (fC tm.K) ([] : List ℕ)).length := by simp
      have hstk : (initList tm inp).stk tm.k₀ = inp := by simp [initList]
      refine ⟨by rw [hstk]; exact fun x _ => memAllS₀ tm eσ eΛ eΓ₀ x, ?_⟩
      simp only [initC, hstk, List.getElem?_set_self hlen, Option.getD_some, inp, List.map_map]
      exact List.map_congr_left fun b _ => by cases b <;> rfl
    · have hne : (eK k).val ≠ (eK tm.k₀).val := fun h => hk (eK.injective (Fin.ext h))
      have hstk : (initList tm inp).stk k = [] := dite_eq_right_iff.mpr fun h => absurd h hk
      rw [hstk]; simp only [initC, List.getElem?_set_ne hne.symm, List.map_nil]
      exact ⟨fun _ hx => by simp at hx, by simp [(eK k).isLt]⟩
  obtain ⟨steps, hsteps⟩ := tm2c.outputsFun n; let outp := (encodeNat (f n)).map tm2c.outputAlphabet.invFun
  have hMO := cmIter syms eK eΛ eσ tm.m (ssAll tm eσ eΛ eΓ₀) steps _ _ _ hInitMatch hsteps
  have hPS : f n ∈ probe n steps := by
    simp only [probe, runC, Option.mem_def, hMO.1]; have hk₁ := hMO.2.2.2 tm.k₁
    have hstk : (haltList tm outp).stk tm.k₁ = outp := by simp [haltList]
    have hmem₁ : ∀ x ∈ outp, x ∈ syms tm.k₁ := hstk ▸ hk₁.1
    rw [show ((sc eK eΛ eσ syms tm.m)^[steps] (initC n)).2.2[(eK tm.k₁).val]?.getD [] =
      outp.map (idxS (syms tm.k₁)) from hstk ▸ hk₁.2]
    have hid : List.map (fun b => tblL outTbl false (idxS (syms tm.k₁) (tm2c.outputAlphabet.invFun b)))
        (encodeNat (f n)) = (encodeNat (f n)).map id := List.map_congr_left fun b hb => by
      have hmx : tm2c.outputAlphabet.symm b ∈ syms tm.k₁ := hmem₁ _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      simp only [outTbl, tblL, List.getElem?_map, get?_idxS hmx, Equiv.invFun_as_coe, Option.map_some,
        Option.getD_some, Equiv.apply_symm_apply, id_eq]
    dsimp only [outp]; rw [List.map_map, List.map_map]
    exact congrArg some (by simpa [Function.comp_def, decode_encodeNat] using congrArg decodeNat hid)
  change Nat.rfindOpt (probe n) = Part.some (f n); exact Part.ext fun y => by
    rw [Part.mem_some_iff, Nat.rfindOpt_mono hmono]; exact ⟨fun ⟨m, hm⟩ => Option.some.inj
      ((hmono (le_max_left m steps) hm).symm.trans (hmono (le_max_right m steps) hPS)), fun h => h ▸ ⟨steps, hPS⟩⟩
/-- **TM2-to-Mathlib Predicate Decidability Bridge:** Every `TM2Decidable` predicate on a
`Primcodable` type is a Mathlib `ComputablePred`. -/
theorem computablePred_of_tm2Decidable {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : TM2Decidable p) : ComputablePred p := by
  obtain ⟨f, htm, hiff⟩ := hp; have hf : Computable f := computable_of_tm2Computable htm
  exact ((Primrec.beq.to_comp.comp (hf.comp Computable.encode) (Computable.const 1)).of_eq fun a => by
    by_cases h' : f (encode a) = 1 <;> simp [h']).computablePred.of_eq hiff
end TM2ToComputable

/-! ## Section 2: HRU '76 Access-Matrix Model & Safety Undecidability -/
section HRUBasic
/-- Primitive operations of the HRU access-matrix protection model. -/
inductive PrimOp (R α : Type*) where
  | enter (r : R) (s o : α) | delete (r : R) (s o : α) | createSubject (s : α)
  | createObject (o : α) | destroySubject (s : α) | destroyObject (o : α) deriving DecidableEq
namespace PrimOp
variable {R α β : Type*}
/-- Substitute actual parameter names for formal parameters in a primitive operation. -/
def map (f : α → β) : PrimOp R α → PrimOp R β
  | enter r s o => enter r (f s) (f o) | delete r s o => delete r (f s) (f o)
  | createSubject s => createSubject (f s) | createObject o => createObject (f o)
  | destroySubject s => destroySubject (f s) | destroyObject o => destroyObject (f o)
end PrimOp
/-- An access-matrix configuration `(S, O, P)` with finite objects `O ⊇ S` and matrix
`P[s, o] ⊆ R` supported inside `S × O`. -/
@[ext] structure Configuration (R N : Type*) where
  subjects : Set N
  objects : Set N
  objects_finite : objects.Finite
  subjects_subset_objects : subjects ⊆ objects
  matrix : N → N → Set R
  mem_of_mem_matrix {s o : N} {r : R} : r ∈ matrix s o → s ∈ subjects ∧ o ∈ objects
namespace PrimOp
variable {R N : Type*}
/-- Single-operation transition relation `Q ⇒_op Q'` in the HRU model. -/
def Yields : PrimOp R N → Configuration R N → Configuration R N → Prop
  | enter r s o, Q, Q' => s ∈ Q.subjects ∧ o ∈ Q.objects ∧ Q'.subjects = Q.subjects ∧ Q'.objects = Q.objects ∧
        Q'.matrix s o = insert r (Q.matrix s o) ∧ ∀ s₁ o₁, (s₁, o₁) ≠ (s, o) → Q'.matrix s₁ o₁ = Q.matrix s₁ o₁
  | delete r s o, Q, Q' => s ∈ Q.subjects ∧ o ∈ Q.objects ∧ Q'.subjects = Q.subjects ∧ Q'.objects = Q.objects ∧
        Q'.matrix s o = Q.matrix s o \ {r} ∧ ∀ s₁ o₁, (s₁, o₁) ≠ (s, o) → Q'.matrix s₁ o₁ = Q.matrix s₁ o₁
  | createSubject s, Q, Q' => s ∉ Q.objects ∧ Q'.subjects = insert s Q.subjects ∧ Q'.objects = insert s Q.objects ∧
        (∀ s₁ ∈ Q.subjects, ∀ o₁ ∈ Q.objects, Q'.matrix s₁ o₁ = Q.matrix s₁ o₁) ∧
        (∀ o₁ ∈ Q'.objects, Q'.matrix s o₁ = ∅) ∧ ∀ s₁ ∈ Q'.subjects, Q'.matrix s₁ s = ∅
  | createObject o, Q, Q' => o ∉ Q.objects ∧ Q'.subjects = Q.subjects ∧ Q'.objects = insert o Q.objects ∧
        (∀ s₁ ∈ Q.subjects, ∀ o₁ ∈ Q.objects, Q'.matrix s₁ o₁ = Q.matrix s₁ o₁) ∧ ∀ s₁ ∈ Q'.subjects, Q'.matrix s₁ o = ∅
  | destroySubject s, Q, Q' => s ∈ Q.subjects ∧ Q'.subjects = Q.subjects \ {s} ∧ Q'.objects = Q.objects \ {s} ∧
        ∀ s₁ ∈ Q'.subjects, ∀ o₁ ∈ Q'.objects, Q'.matrix s₁ o₁ = Q.matrix s₁ o₁
  | destroyObject o, Q, Q' => o ∈ Q.objects ∧ o ∉ Q.subjects ∧ Q'.subjects = Q.subjects ∧
        Q'.objects = Q.objects \ {o} ∧ ∀ s₁ ∈ Q'.subjects, ∀ o₁ ∈ Q'.objects, Q'.matrix s₁ o₁ = Q.matrix s₁ o₁
/-- Labelled transition system of HRU primitive operations. -/
def lts : LTS (Configuration R N) (PrimOp R N) where Tr Q op Q' := op.Yields Q Q'
/-- Only `enter r into (s, o)` can insert `r` into a previously absent cell `(s, o)`. -/
theorem Yields.eq_enter_of_notMem_of_mem {op : PrimOp R N} {Q Q' : Configuration R N}
    (h : op.Yields Q Q') {r : R} {s o : N} (hQ : r ∉ Q.matrix s o) (hQ' : r ∈ Q'.matrix s o) : op = enter r s o := by
  cases op with
  | enter r' s' o' =>
    obtain ⟨-, -, -, -, hcell, hrest⟩ := h; by_cases hso : (s, o) = (s', o')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hso; rw [hcell, mIns] at hQ'
      exact congrArg (fun x => enter x s o) (hQ'.resolve_right hQ).symm
    · exact absurd (hrest s o hso ▸ hQ') hQ
  | delete r' s' o' =>
    obtain ⟨-, -, -, -, hcell, hrest⟩ := h; by_cases hso : (s, o) = (s', o')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hso; exact absurd (hcell ▸ hQ').1 hQ
    · exact absurd (hrest s o hso ▸ hQ') hQ
  | createSubject s' =>
    obtain ⟨-, hS, hO, hold, hrow, hcol⟩ := h; obtain ⟨hs, ho⟩ := Q'.mem_of_mem_matrix hQ'
    by_cases hss : s = s'; subst hss; exact absurd (hrow o ho ▸ hQ') (Set.notMem_empty r)
    by_cases hos : o = s'; subst hos; exact absurd (hcol s hs ▸ hQ') (Set.notMem_empty r)
    rw [hS, mIns] at hs; rw [hO, mIns] at ho
    exact absurd (hold s (hs.resolve_left hss) o (ho.resolve_left hos) ▸ hQ') hQ
  | createObject o' =>
    obtain ⟨-, hS, hO, hold, hcol⟩ := h; obtain ⟨hs, ho⟩ := Q'.mem_of_mem_matrix hQ'
    by_cases hoo : o = o'; subst hoo; exact absurd (hcol s hs ▸ hQ') (Set.notMem_empty r)
    rw [hO, mIns] at ho; exact absurd (hold s (hS ▸ hs) o (ho.resolve_left hoo) ▸ hQ') hQ
  | destroySubject _ =>
    obtain ⟨-, -, -, hkeep⟩ := h; obtain ⟨hs, ho⟩ := Q'.mem_of_mem_matrix hQ'; exact absurd (hkeep s hs o ho ▸ hQ') hQ
  | destroyObject _ =>
    obtain ⟨-, -, -, -, hkeep⟩ := h; obtain ⟨hs, ho⟩ := Q'.mem_of_mem_matrix hQ'
    exact absurd (hkeep s hs o ho ▸ hQ') hQ
end PrimOp
/-- An HRU command with `arity` formal parameters, positive condition tests, and body ops. -/
structure Command (R : Type*) where
  arity : ℕ
  condition : List (R × Fin arity × Fin arity)
  body : List (PrimOp R (Fin arity))
  deriving DecidableEq
namespace Command
variable {R N : Type*}
/-- Whether every condition test `(r, i, j)` of command `α` holds at actuals `x` in `Q`. -/
def Holds (α : Command R) (x : Fin α.arity →
    N) (Q : Configuration R N) : Prop := ∀ t ∈ α.condition, t.1 ∈ Q.matrix (x t.2.1) (x t.2.2)
/-- Command transition `Q ⊢_{α(x)} Q'`: identity if the condition fails, else body execution. -/
def Yields (α : Command R) (x : Fin α.arity → N) (Q Q' : Configuration R N) : Prop :=
  (¬ α.Holds x Q ∧ Q' = Q) ∨ (α.Holds x Q ∧ (PrimOp.lts (R := R) (N := N)).MTr Q (α.body.map (PrimOp.map x)) Q')
/-- Command `α` leaks right `r` from `Q` if some valid instantiation executes a prefix up to an op inserting `r`
into an absent cell. -/
def Leaks (α : Command R) (r : R) (Q : Configuration R N) : Prop := ∃ x : Fin α.arity → N, α.Holds x Q ∧
    ∃ (pre : List (PrimOp R (Fin α.arity))) (op : PrimOp R (Fin α.arity)) (post : List (PrimOp R (Fin α.arity))),
      α.body = pre ++ op :: post ∧ ∃ Q₁ Q₂ : Configuration R N, (PrimOp.lts (R := R) (N :=
          N)).MTr Q (pre.map (PrimOp.map x)) Q₁ ∧
        (op.map x).Yields Q₁ Q₂ ∧ ∃ s o, r ∉ Q₁.matrix s o ∧ r ∈ Q₂.matrix s o
end Command
/-- An HRU protection system is a finite set of commands over generic rights `R`. -/
structure ProtectionSystem (R : Type*) where commands : Finset (Command R)
namespace ProtectionSystem
variable {R N : Type*} (ps : ProtectionSystem R)
/-- The transition system induced by running commands of `ps`. -/
def lts : LTS (Configuration R N) (Σ α : Command R, Fin α.arity →
    N) where Tr Q a Q' := a.1 ∈ ps.commands ∧ a.1.Yields a.2 Q Q'
/-- A configuration `Q` leaks right `r` in `ps` if some command `α ∈ ps.commands` leaks `r`. -/
def Leaks (r : R) (Q : Configuration R N) : Prop := ∃ α ∈ ps.commands, α.Leaks r Q
/-- A configuration `Q₀` is unsafe for `r` if a reachable configuration leaks `r`. -/
def Unsafe (r : R) (Q₀ : Configuration R N) : Prop := ∃ Q, (ps.lts (N := N)).CanReach Q₀ Q ∧ ps.Leaks r Q
/-- Direct leak implies unsafety. -/
theorem Leaks.unsafe {ps : ProtectionSystem R} {r : R} {Q : Configuration R N} (h : ps.Leaks r Q) : ps.Unsafe r Q := ⟨Q,
    LTS.CanReach.refl _ Q, h⟩
/-- Unsafety propagates backwards along command reachability. -/
theorem Unsafe.of_canReach {ps : ProtectionSystem R} {r : R} {Q₀ Q : Configuration R N}
    (hQ : (ps.lts (N := N)).CanReach Q₀ Q) (h : ps.Unsafe r Q) : ps.Unsafe r Q₀ := let ⟨Q', hQQ', hl⟩ := h
    ⟨Q', hQ.trans hQQ', hl⟩
end ProtectionSystem
/-- Finite operation syntax `(tag, right, s, o)` for encoded HRU safety inputs. -/
abbrev OperationDescription := Fin 6 × ℕ × ℕ × ℕ
/-- Finite command syntax `(arity - 1, condition, body)`. -/
abbrev CommandDescription := ℕ × List (ℕ × ℕ × ℕ) × List OperationDescription
/-- Finite configuration syntax `(subjects, objects, matrixEntries)`. -/
abbrev ConfigurationDescription := List ℕ × List ℕ × List (ℕ × ℕ × ℕ)
/-- Finite HRU safety problem `(rights - 1, commands, initialConfig, designatedRight)`. -/
abbrev SafetyInput := ℕ × List CommandDescription × ConfigurationDescription × ℕ
/-- Decode an `OperationDescription` into a primitive operation over `Fin (k + 1)` rights. -/
def OperationDescription.decode (k a : ℕ) (d : OperationDescription) : PrimOp (Fin (k + 1)) (Fin (a + 1)) :=
  let r := Fin.ofNat (k + 1) d.2.1; let s := Fin.ofNat (a + 1) d.2.2.1; let o := Fin.ofNat (a + 1) d.2.2.2
  match d.1.val with
  | 0 => .enter r s o | 1 => .delete r s o | 2 => .createSubject s
  | 3 => .destroySubject s | 4 => .createObject s | _ => .destroyObject s
/-- Decode a `CommandDescription` into an HRU `Command`. -/
def CommandDescription.decode (k : ℕ) (d : CommandDescription) : Command (Fin (k + 1)) where
  arity := d.1 + 1
  condition := d.2.1.map fun t => (Fin.ofNat (k + 1) t.1, Fin.ofNat (d.1 + 1) t.2.1, Fin.ofNat (d.1 + 1) t.2.2)
  body := d.2.2.map (OperationDescription.decode k d.1)
/-- Decode a `ConfigurationDescription` into an HRU `Configuration`. -/
def ConfigurationDescription.decode (k : ℕ) (d : ConfigurationDescription) : Configuration (Fin (k + 1)) ℕ where
  subjects := {s | s ∈ d.1 ∧ s ∈ d.2.1}; objects := {o | o ∈ d.2.1}; objects_finite := d.2.1.finite_toSet
  subjects_subset_objects := fun _ h => h.2
  matrix := fun s o => {r | (s ∈ d.1 ∧ s ∈ d.2.1) ∧ o ∈ d.2.1 ∧
    ∃ t ∈ d.2.2, t.1 = s ∧ t.2.1 = o ∧ Fin.ofNat (k + 1) t.2.2 = r}
  mem_of_mem_matrix := fun h => ⟨h.1, h.2.1⟩
/-- Decode the protection system component of a `SafetyInput`. -/
def SafetyInput.system (d : SafetyInput) : ProtectionSystem (Fin (d.1 +
    1)) where commands := (d.2.1.map (CommandDescription.decode d.1)).toFinset
/-- Safety predicate: the designated right cannot leak from the decoded initial configuration. -/
def SafetyInput.Safe (d : SafetyInput) : Prop := ¬ d.system.Unsafe (Fin.ofNat (d.1 +
    1) d.2.2.2) (ConfigurationDescription.decode d.1 d.2.2.1)
private theorem decHolds {N : Type*} {k : ℕ} {d : CommandDescription} {x : Fin (d.1 + 1) →
    N} {Q : Configuration (Fin (k + 1)) N} :
    (CommandDescription.decode k d).Holds x Q ↔ ∀ t ∈ d.2.1, Fin.ofNat (k + 1) t.1 ∈ Q.matrix (x (Fin.ofNat (d.1 +
        1) t.2.1)) (x (Fin.ofNat (d.1 + 1) t.2.2)) :=
  ⟨fun h t ht => h _ (List.mem_map.mpr ⟨t, ht, rfl⟩), fun h e he => by
      obtain ⟨t, ht, heq⟩ := List.mem_map.mp he; cases heq; exact h t ht⟩
private theorem decCond {N : Type*} {k : ℕ} {d : CommandDescription} {t : ℕ × ℕ × ℕ} (ht : t ∈ d.2.1)
    {x : Fin (d.1 + 1) → N} {Q : Configuration (Fin (k + 1)) N} (h : (CommandDescription.decode k d).Holds x Q) :
    Fin.ofNat (k + 1) t.1 ∈ Q.matrix (x (Fin.ofNat (d.1 + 1) t.2.1)) (x (Fin.ofNat (d.1 +
        1) t.2.2)) := decHolds.mp h t ht
end HRUBasic
local notation "decCfg" => ConfigurationDescription.decode
local notation "decCmd" => CommandDescription.decode
local notation "decOp" => OperationDescription.decode
section HRUSimulation
open PNP.Post43
private noncomputable def hrRB (M : FinTM Bool) : ℕ := Fintype.card M.State + Fintype.card M.TapeSym + 3
private abbrev EQ (M : FinTM Bool) := M.State ≃ Fin (Fintype.card M.State)
private abbrev EA (M : FinTM Bool) := M.TapeSym ≃ Fin (Fintype.card M.TapeSym)
private noncomputable abbrev rM (M : FinTM Bool) (n : ℕ) : Fin (hrRB M + 1) := Fin.ofNat (hrRB M + 1) n
private noncomputable abbrev HruCfg (M : FinTM Bool) := Configuration (Fin (hrRB M + 1)) ℕ
private noncomputable abbrev HruMTr (M : FinTM Bool) := (PrimOp.lts (R := Fin (hrRB M + 1)) (N := ℕ)).MTr
private def iQ (M : FinTM Bool) (eQ : EQ M) (q : M.State) : ℕ := (eQ q).val
private def iA (M : FinTM Bool) (eA : EA M) (a : M.TapeSym) : ℕ := Fintype.card M.State + (eA a).val
private def iN (M : FinTM Bool) : ℕ := Fintype.card M.State + Fintype.card M.TapeSym
private def iL (M : FinTM Bool) : ℕ := Fintype.card M.State + Fintype.card M.TapeSym + 1
private def iR (M : FinTM Bool) : ℕ := Fintype.card M.State + Fintype.card M.TapeSym + 2
private noncomputable def hCH (M : FinTM Bool) (eQ : EQ M)
    (eA : EA M) (q : M.State) (a : M.TapeSym) : CommandDescription :=
  (0, [(iQ M eQ q, 0, 0), (iA M eA a, 0, 0)], [(⟨0, by decide⟩, hrRB M, 0, 0)])
private noncomputable def hCW (M : FinTM Bool) (eQ : EQ M)
    (eA : EA M) (q q' : M.State) (a b : M.TapeSym) : CommandDescription :=
  (0, [(iQ M eQ q, 0, 0), (iA M eA a, 0, 0)],
    [(⟨1, by decide⟩, iQ M eQ q, 0, 0), (⟨0, by decide⟩, iQ M eQ q', 0, 0),
     (⟨1, by decide⟩, iA M eA a, 0, 0), (⟨0, by decide⟩, iA M eA b, 0, 0)])
private noncomputable def hCMI (M : FinTM Bool) (eQ : EQ M) (eA : EA M) (q q' : M.State) (a : M.TapeSym) (src dst : ℕ) :
    CommandDescription :=
  (1, [(iQ M eQ q, src, src), (iA M eA a, src, src), (iN M, 0, 1)],
    [(⟨1, by decide⟩, iQ M eQ q, src, src), (⟨0, by decide⟩, iQ M eQ q', dst, dst)])
private noncomputable def hCMB (M : FinTM Bool) (eQ : EQ M) (eA : EA M) (q q' : M.State) (a : M.TapeSym) (endTag : ℕ)
    (nextS nextO : ℕ) : CommandDescription :=
  (1, [(iQ M eQ q, 0, 0), (iA M eA a, 0, 0), (endTag, 0, 0)],
    [(⟨2, by decide⟩, 0, 1, 0), (⟨0, by decide⟩, iA M eA M.blank, 1, 1),
     (⟨0, by decide⟩, iN M, nextS, nextO), (⟨1, by decide⟩, endTag, 0, 0),
     (⟨0, by decide⟩, endTag, 1, 1), (⟨1, by decide⟩, iQ M eQ q, 0, 0), (⟨0, by decide⟩, iQ M eQ q', 1, 1)])
private noncomputable def hrCmdsOf (M : FinTM Bool) (eQ : EQ M)
    (eA : EA M) (q : M.State) (a : M.TapeSym) : List CommandDescription :=
  match M.stepFn q a with
  | none => [hCH M eQ eA q a] | some (q', .write b) => [hCW M eQ eA q q' a b]
  | some (q', .move .right) => [hCMI M eQ eA q q' a 0 1, hCMB M eQ eA q q' a (iR M) 0 1]
  | some (q', .move .left) => [hCMI M eQ eA q q' a 1 0, hCMB M eQ eA q q' a (iL M) 1 0]
private noncomputable def hrCmds (M : FinTM Bool) (eQ : EQ M) (eA : EA M) : List CommandDescription :=
  (List.finRange (Fintype.card M.State)).flatMap fun iq =>
    (List.finRange (Fintype.card M.TapeSym)).flatMap fun ia => hrCmdsOf M eQ eA (eQ.symm iq) (eA.symm ia)
private noncomputable def hrInitD (M : FinTM Bool) (eQ : EQ M) (eA : EA M) (x : ℕ) : ConfigurationDescription :=
  let nNodes := if x = 0 then 1 else x; let nodes := List.range nNodes
  let symCell : M.TapeSym := if x = 0 then M.blank else M.inSym true; let stateEntry := [(0, 0, iQ M eQ M.initState)]
  let symEntries := nodes.map fun i => (i, i, iA M eA symCell)
  let nextEntries := (List.range (nNodes - 1)).map fun i => (i, i + 1, iN M)
  let endEntries := [(0, 0, iL M), (nNodes - 1, nNodes - 1, iR M)]
  (nodes, nodes, stateEntry ++ symEntries ++ nextEntries ++ endEntries)
private noncomputable def hrSimIn (M : FinTM Bool) (eQ : EQ M) (eA : EA M) (x : ℕ) : SafetyInput :=
  (hrRB M, hrCmds M eQ eA, hrInitD M eQ eA x, hrRB M)
private theorem primrec_hruSimSafetyInput (M : FinTM Bool) (eQ : EQ M) (eA : EA M) : Primrec (hrSimIn M eQ eA) := by
  let rblank := iA M eA M.blank; let rtrue := iA M eA (M.inSym true)
  let rnext := iN M; let rle := iL M; let rre := iR M; let nx : ℕ → ℕ := fun x => if x = 0 then 1 else x
  have hnNodes : Primrec nx := Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) Primrec.id
  have hnodes := Primrec.list_range.comp hnNodes; have hm1 := Primrec.pred.comp hnNodes
  have hsymEntries : Primrec (fun x : ℕ => (List.range (nx x)).map fun i => (i, i, if x = 0 then rblank else rtrue)) :=
    Primrec.list_map hnodes (Primrec.snd.pair (Primrec.snd.pair (Primrec.ite (Primrec.eq.comp Primrec.fst
        (Primrec.const 0)) (Primrec.const rblank) (Primrec.const rtrue))))
  have hnextEntries : Primrec (fun x : ℕ => (List.range (nx x - 1)).map fun i => (i, i + 1, rnext)) :=
    Primrec.list_map (Primrec.list_range.comp hm1) (Primrec.snd.pair ((Primrec.succ.comp Primrec.snd).pair
        (Primrec.const rnext)))
  have hendEntries := Primrec.list_cons.comp (Primrec.const (0, 0,
      rle)) (Primrec.list_cons.comp (hm1.pair (hm1.pair (Primrec.const rre))) (Primrec.const []))
  have hcfg : Primrec (hrInitD M eQ eA) :=
    (hnodes.pair (hnodes.pair (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.const [(0, 0, iQ M eQ M.initState)]) hsymEntries) hnextEntries) hendEntries))).of_eq fun x => by
      have hsymEq : (List.range (nx x)).map (fun i => (i, i, if x = 0 then rblank else rtrue)) =
          (List.range (nx x)).map (fun i => (i, i, iA M eA (if x = 0 then M.blank else M.inSym true))) :=
        List.map_congr_left fun i _ => by split_ifs <;> rfl
      dsimp only [hrInitD, rnext, rle, rre, nx] at *; rw [hsymEq]; simp only [Nat.pred_eq_sub_one]
  exact ((Primrec.const (hrRB M)).pair ((Primrec.const (hrCmds M eQ eA)).pair (hcfg.pair (Primrec.const
      (hrRB M))))).of_eq fun _ => rfl
private theorem gdEq {α : Type*} {l : List α} {i : ℕ} {d : α} (hi : i < l.length) :
    l.getD i d = l[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
private theorem getDMem {α : Type*} {l : List α} {i : ℕ} {d : α} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [gdEq hi]; exact List.getElem_mem hi
private theorem getElem_inj_of_nodup {α : Type*} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => by cases hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hl, 0, _ + 1, _, hj, h => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hl h
    exact absurd (h ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj)) hl.1
  | _ :: _, hl, _ + 1, 0, hi, _, h => by
    simp only [List.nodup_cons, List.getElem_cons_zero, List.getElem_cons_succ] at hl h
    exact absurd (h.symm ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)) hl.1
  | _ :: _, hl, _ + 1, _ + 1, _, _, h => congrArg Nat.succ (getElem_inj_of_nodup (List.nodup_cons.mp hl).2 _ _ h)
private theorem nInj {α : Type*} {l : List α} (hl : l.Nodup) {i j : ℕ} {d : α}
    (hi : i < l.length) (hj : j < l.length) (h : l.getD i d = l.getD j d) : i = j := by
  rw [gdEq hi, gdEq hj] at h; exact getElem_inj_of_nodup hl hi hj h
private theorem getD_set_self {α : Type*} {l : List α} {i : ℕ} {x d : α} (hi : i < l.length) :
    (l.set i x).getD i d = x := by rw [gdEq (by simp [hi]), List.getElem_set_self]
private theorem getD_set_ne {α : Type*} {l : List α} {i j : ℕ} {x d : α} (hi : i < l.length) (hne : j ≠ i) :
    (l.set j x).getD i d = l.getD i d := by
  rw [gdEq (by simp [hi]), List.getElem_set_ne hne, gdEq hi]
private theorem getD_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [gdEq (by rw [List.length_append]; omega), List.getElem_append_left hi, gdEq hi]
private theorem getD_append_last {α : Type*} {l : List α} {x d : α} : (l ++ [x]).getD l.length d = x := by
  rw [gdEq (by simp), List.getElem_append_right (le_refl _)]; simp
private theorem gdR {n i : ℕ} (hi : i < n) : (List.range n).getD i 0 = i := by
  rw [gdEq (by simpa using hi), List.getElem_range]
private theorem hruFin_val {k m : ℕ} (hm : m ≤ k) : (Fin.ofNat (k + 1) m).val = m := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm)]
private theorem hruFin_inj {M : FinTM Bool} {m n : ℕ} (hm : m ≤ hrRB M) (hn : n ≤ hrRB M)
    (h : rM M m = rM M n) : m = n := by
  have hv := congrArg Fin.val h; rwa [hruFin_val hm, hruFin_val hn] at hv
private theorem hrQ_le (M : FinTM Bool) (eQ : EQ M) (q : M.State) :
    iQ M eQ q ≤ hrRB M := by have := (eQ q).isLt; dsimp [iQ, hrRB]; omega
private theorem hrA_le (M : FinTM Bool) (eA : EA M) (a : M.TapeSym) :
    iA M eA a ≤ hrRB M := by have := (eA a).isLt; dsimp [iA, hrRB]; omega
private theorem hrQ_eq {M : FinTM Bool} {eQ : EQ M} {q₁ q₂ : M.State} : rM M (iQ M eQ q₁) =
      rM M (iQ M eQ q₂) ↔ q₁ = q₂ :=
  ⟨fun h => eQ.injective (Fin.ext (hruFin_inj (hrQ_le M eQ q₁) (hrQ_le M eQ q₂) h)), congrArg (rM M ∘ iQ M eQ)⟩
private theorem hrA_eq {M : FinTM Bool} {eA : EA M} {a₁ a₂ : M.TapeSym} : rM M (iA M eA a₁) =
      rM M (iA M eA a₂) ↔ a₁ = a₂ := ⟨fun h => eA.injective (Fin.ext (by
    have := hruFin_inj (hrA_le M eA a₁) (hrA_le M eA a₂) h; dsimp [iA] at this; omega)),
   congrArg (rM M ∘ iA M eA)⟩
private def hrTKNat (nQ nA r : ℕ) : ℕ := if r < nQ then 0 else if r < nQ + nA then 1
  else if r = nQ + nA then 2 else if r = nQ + nA + 1 then 3 else if r = nQ + nA + 2 then 4 else 5
private def hruTagKind (nQ nA : ℕ) (r : Fin (nQ + nA + 4)) : ℕ := hrTKNat nQ nA r.val
private abbrev hrTK (M : FinTM Bool) := hruTagKind (Fintype.card M.State) (Fintype.card M.TapeSym)
private theorem tQ {M : FinTM Bool} (eQ : EQ M) (q : M.State) : hrTK M (rM M (iQ M eQ q)) = 0 := by
  have := (eQ q).isLt; change hrTKNat _ _ (rM M (iQ M eQ q)).val = 0; rw [hruFin_val (hrQ_le M eQ q)]
  dsimp [hrTKNat, iQ]; split_ifs; omega
private theorem tA {M : FinTM Bool} (eA : EA M) (a : M.TapeSym) : hrTK M (rM M (iA M eA a)) = 1 := by
  have := (eA a).isLt; change hrTKNat _ _ (rM M (iA M eA a)).val = 1; rw [hruFin_val (hrA_le M eA a)]
  dsimp [hrTKNat, iA]; split_ifs <;> omega
private theorem tN (M : FinTM Bool) : hrTK M (rM M (iN M)) = 2 := by
  change hrTKNat _ _ (rM M (iN M)).val = 2; rw [hruFin_val (by dsimp [iN, hrRB]; omega)]; dsimp [hrTKNat, iN]
  split_ifs <;> omega
private theorem tLE (M : FinTM Bool) : hrTK M (rM M (iL M)) = 3 := by
  change hrTKNat _ _ (rM M (iL M)).val = 3; rw [hruFin_val (by dsimp [iL, hrRB]; omega)]; dsimp [hrTKNat, iL]
  split_ifs <;> omega
private theorem tRE (M : FinTM Bool) : hrTK M (rM M (iR M)) = 4 := by
  change hrTKNat _ _ (rM M (iR M)).val = 4; rw [hruFin_val (by dsimp [iR, hrRB]; omega)]; dsimp [hrTKNat, iR]
  split_ifs <;> omega
private theorem tL (M : FinTM Bool) : hrTK M (rM M (hrRB M)) = 5 := by
  change hrTKNat _ _ (rM M (hrRB M)).val = 5; rw [hruFin_val (le_refl _)]; dsimp [hrTKNat, hrRB]; split_ifs <;> omega
private theorem neK {nQ nA : ℕ} {r₁ r₂ : Fin (nQ + nA + 4)} {k₁ k₂ : ℕ}
    (h1 : hruTagKind nQ nA r₁ = k₁) (h2 : hruTagKind nQ nA r₂ = k₂) (hne : k₁ ≠ k₂) : r₁ ≠ r₂ :=
  fun heq => hne (h1 ▸ h2 ▸ congrArg (hruTagKind nQ nA) heq)
private def hrNeD {α : Sort*} {M : FinTM Bool} {r₁ r₂ : Fin (hrRB M + 1)} {k₁ k₂ : ℕ}
    (h1 : hrTK M r₁ = k₁) (h2 : hrTK M r₂ = k₂) (heq : r₁ = r₂) (hne : k₁ ≠ k₂ := by
        decide) : α := False.elim (neK h1 h2 hne heq)
private def simMat (M : FinTM Bool) (eQ : EQ M) (eA : EA M)
    (nodes : List ℕ) (q : M.State) (syms : List M.TapeSym) (headIdx : ℕ) (s o : ℕ) : Set (Fin (hrRB M + 1)) := {r |
    (r = rM M (iQ M eQ q) ∧ s = nodes.getD headIdx 0 ∧ o = s) ∨ (∃ a₁ i, r = rM M (iA M eA a₁) ∧
      i < nodes.length ∧ s = nodes.getD i 0 ∧ o = s ∧ syms.getD i M.blank = a₁) ∨
    (r = rM M (iN M) ∧ ∃ i, i + 1 < nodes.length ∧ s = nodes.getD i 0 ∧ o = nodes.getD (i + 1) 0) ∨
    (r = rM M (iL M) ∧ s = nodes.getD 0 0 ∧ o = s) ∨ (r = rM M (iR M) ∧ s = nodes.getD (nodes.length - 1) 0 ∧ o = s)}
private def HruSimInv (M : FinTM Bool) (eQ : EQ M) (eA : EA M)
    (Q : HruCfg M) (q : M.State) (syms : List M.TapeSym) (headIdx : ℕ) : Prop := ∃ nodes : List ℕ,
    nodes.Nodup ∧ 0 < nodes.length ∧ headIdx < nodes.length ∧ syms.length = nodes.length ∧
    Q.subjects = {v | v ∈ nodes} ∧ Q.objects = {v | v ∈ nodes} ∧ Q.matrix = simMat M eQ eA nodes q syms headIdx
private def cfgEnter {R : Type*} (r : R) (s o : ℕ) (Q : Configuration R ℕ) (hs : s ∈ Q.subjects) (ho : o ∈ Q.objects) :
    Configuration R ℕ :=
  ⟨Q.subjects, Q.objects, Q.objects_finite, Q.subjects_subset_objects, fun s₁ o₁ => if s₁ = s ∧ o₁ =
      o then insert r (Q.matrix s o) else Q.matrix s₁ o₁,
   fun {s₁ o₁ _} hr => by
     by_cases hso : s₁ = s ∧ o₁ = o; obtain ⟨rfl, rfl⟩ := hso; exact ⟨hs, ho⟩; simp only [hso, ↓reduceIte] at hr
     exact Q.mem_of_mem_matrix hr⟩
private theorem pyEnter {R : Type*} {r : R} {s o : ℕ} {Q Q' : Configuration R ℕ} :
    (PrimOp.enter r s o).Yields Q Q' ↔ ∃ (hs : s ∈ Q.subjects) (ho : o ∈ Q.objects), Q' = cfgEnter r s o Q hs ho := by
  constructor
  · rintro ⟨hs, ho, hS, hO, hc, hr⟩; refine ⟨hs, ho, Configuration.ext hS hO ?_⟩; funext s₁ o₁
    by_cases hso : s₁ = s ∧ o₁ = o; obtain ⟨rfl, rfl⟩ := hso; simp [cfgEnter, hc]
    simp [cfgEnter, hso, hr s₁ o₁ fun h => hso ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩]
  · rintro ⟨hs, ho, rfl⟩
    exact ⟨hs, ho, rfl, rfl, by simp [cfgEnter], fun s₁ o₁ hp => by
        simp [cfgEnter, show ¬(s₁ = s ∧ o₁ = o) from fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)]⟩
private def cfgDelete {R : Type*} (r : R) (s o : ℕ) (Q : Configuration R ℕ) : Configuration R ℕ :=
  ⟨Q.subjects, Q.objects, Q.objects_finite, Q.subjects_subset_objects, fun s₁ o₁ => if s₁ = s ∧ o₁ =
      o then Q.matrix s o \ {r} else Q.matrix s₁ o₁,
   fun {s₁ o₁ _} hr => by
     by_cases hso : s₁ = s ∧ o₁ = o; obtain ⟨rfl, rfl⟩ := hso; simp only [and_self, ↓reduceIte] at hr
     exact Q.mem_of_mem_matrix hr.1; simp only [hso, ↓reduceIte] at hr; exact Q.mem_of_mem_matrix hr⟩
private theorem pyDel {R : Type*} {r : R} {s o : ℕ} {Q Q' : Configuration R ℕ} :
    (PrimOp.delete r s o).Yields Q Q' ↔ s ∈ Q.subjects ∧ o ∈ Q.objects ∧ Q' = cfgDelete r s o Q := by
  constructor
  · rintro ⟨hs, ho, hS, hO, hc, hr⟩; refine ⟨hs, ho, Configuration.ext hS hO ?_⟩; funext s₁ o₁
    by_cases hso : s₁ = s ∧ o₁ = o; obtain ⟨rfl, rfl⟩ := hso; simp [cfgDelete, hc]
    simp [cfgDelete, hso, hr s₁ o₁ fun h => hso ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩]
  · rintro ⟨hs, ho, rfl⟩
    exact ⟨hs, ho, rfl, rfl, by simp [cfgDelete], fun s₁ o₁ hp => by
        simp [cfgDelete, show ¬(s₁ = s ∧ o₁ = o) from fun ⟨h1, h2⟩ => hp (Prod.ext h1 h2)]⟩
private def cCS {R : Type*} (s : ℕ) (Q : Configuration R ℕ) : Configuration R ℕ :=
  ⟨insert s Q.subjects, insert s Q.objects, Q.objects_finite.insert s,
      Set.insert_subset_insert Q.subjects_subset_objects, fun s₁ o₁ => if s₁ = s ∨ o₁ = s then ∅ else Q.matrix s₁ o₁,
   fun {s₁ o₁ _} hr => by
     by_cases hs : s₁ = s ∨ o₁ = s; simp [hs] at hr; simp only [hs, ↓reduceIte] at hr; have hm := Q.mem_of_mem_matrix hr
     exact ⟨Set.mem_insert_of_mem _ hm.1, Set.mem_insert_of_mem _ hm.2⟩⟩
private theorem pyCS {R : Type*} {s : ℕ} {Q Q' : Configuration R ℕ} : (PrimOp.createSubject s).Yields Q Q' ↔
    s ∉ Q.objects ∧ Q' = cCS s Q := by
  constructor
  · rintro ⟨hfr, hS, hO, hold, hrow, hcol⟩; refine ⟨hfr, Configuration.ext hS hO ?_⟩; funext s₁ o₁
    by_cases hss : s₁ = s; subst hss; by_cases ho₁ : o₁ ∈ Q'.objects; simp [cCS, hrow o₁ ho₁]
    simp [cCS]; ext r; exact ⟨fun hr => False.elim (ho₁ (Q'.mem_of_mem_matrix hr).2), False.elim⟩
    by_cases hos : o₁ = s; subst hos; by_cases hs₁ : s₁ ∈ Q'.subjects; simp [cCS, hcol s₁ hs₁]
    simp [cCS]; ext r; exact ⟨fun hr => False.elim (hs₁ (Q'.mem_of_mem_matrix hr).1), False.elim⟩
    by_cases hm : s₁ ∈ Q.subjects ∧ o₁ ∈ Q.objects; simp [cCS, hss, hos, hold s₁ hm.1 o₁ hm.2]
    have hnot : ¬ (s₁ ∈ Q'.subjects ∧ o₁ ∈ Q'.objects) := by
      rw [hS, hO]; rintro ⟨h1, h2⟩; exact hm ⟨(mIns.mp h1).resolve_left hss, (mIns.mp h2).resolve_left hos⟩
    simp only [cCS, hss, hos, or_self, ↓reduceIte]; ext r
    exact ⟨fun hr => absurd (Q'.mem_of_mem_matrix hr) hnot, fun hr => absurd (Q.mem_of_mem_matrix hr) hm⟩
  · rintro ⟨hfr, rfl⟩
    refine ⟨hfr, rfl, rfl, fun s₁ hs₁ o₁ ho₁ => by
        simp [cCS, show s₁ ≠ s from fun h => hfr (h ▸ Q.subjects_subset_objects hs₁), show o₁ ≠ s from fun h =>
            hfr (h ▸ ho₁)], fun _ _ => by simp [cCS], fun _ _ => by simp [cCS]⟩
private theorem mCfgEnt {R : Type*} {r : R} {s o s₁ o₁ : ℕ} {Q : Configuration R ℕ} {hs : s ∈ Q.subjects}
    {ho : o ∈ Q.objects} {r₁ : R} :
    r₁ ∈ (cfgEnter r s o Q hs ho).matrix s₁ o₁ ↔ (s₁ = s ∧ o₁ = o ∧ r₁ = r) ∨ r₁ ∈ Q.matrix s₁ o₁ := by
  dsimp only [cfgEnter]; split_ifs with h; obtain ⟨rfl, rfl⟩ := h; simp
  exact ⟨Or.inr, fun hr => hr.elim (fun h1 => absurd ⟨h1.1, h1.2.1⟩ h) id⟩
private theorem mCfgDel {R : Type*} {r : R} {s o s₁ o₁ : ℕ} {Q : Configuration R ℕ} {r₁ : R} :
    r₁ ∈ (cfgDelete r s o Q).matrix s₁ o₁ ↔ r₁ ∈ Q.matrix s₁ o₁ ∧ ¬ (s₁ = s ∧ o₁ = o ∧ r₁ = r) := by
  dsimp only [cfgDelete]; split_ifs with h; obtain ⟨rfl, rfl⟩ := h; simp [Set.mem_sdiff]
  exact ⟨fun hr => ⟨hr, fun h1 => h ⟨h1.1, h1.2.1⟩⟩, And.left⟩
private theorem mCfgCS {R : Type*} {s s₁ o₁ : ℕ} {Q : Configuration R ℕ} {r₁ : R} : r₁ ∈ (cCS s Q).matrix s₁ o₁ ↔
    ¬ (s₁ = s ∨ o₁ = s) ∧ r₁ ∈ Q.matrix s₁ o₁ := by
  dsimp only [cCS]; split_ifs with h <;> simp [h]
private abbrev Configuration.sso {R N} (Q : Configuration R N) := Q.subjects_subset_objects
private theorem mtr_nil_iff {S L : Type*} {lts : LTS S L} {s₁ s₂ : S} : lts.MTr s₁ [] s₂ ↔ s₂ = s₁ := ⟨fun h => by
    cases h; rfl, fun h => h ▸ LTS.MTr.refl⟩
private theorem mtr_cons_iff {S L : Type*} {lts : LTS S L} {s₁ s₃ : S} {μ : L} {μs : List L} :
    lts.MTr s₁ (μ :: μs) s₃ ↔ ∃ s₂, lts.Tr s₁ μ s₂ ∧ lts.MTr s₂ μs s₃ :=
  ⟨fun h => by cases h with | stepL h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ => LTS.MTr.stepL h1 h2⟩
private def tapeOfSyms {Γ : Type*} [Inhabited Γ] (syms : List Γ) (hi : ℕ) : Tape Γ :=
  Tape.mk₂ (syms.take hi).reverse (syms.drop hi)
private theorem tSymHead {Γ : Type*} [Inhabited Γ] {syms : List Γ} {hi : ℕ} (h : hi <
    syms.length) : (tapeOfSyms syms hi).head = syms[hi] := by
  simp only [tapeOfSyms, Tape.mk₂, Tape.mk'_head]; rw [List.drop_eq_getElem_cons h]; rfl
private theorem listBlank_mk_singleton_default {Γ : Type*} [Inhabited Γ] : ListBlank.mk [(default : Γ)] =
    ListBlank.mk [] := Quotient.sound' (Or.inr ⟨1, by simp⟩)
private theorem drop_set_of_lt {Γ} : ∀ (l : List Γ) i (b : Γ), i < l.length → (l.set i b).drop i = b :: l.drop (i + 1)
  | [], _, _, hi => by cases hi
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, b, hi =>
    by simp only [List.set_cons_succ, List.drop_succ_cons]; exact drop_set_of_lt xs i b (Nat.lt_of_succ_lt_succ hi)
private theorem take_succ_of_lt {Γ : Type*} : ∀ (l : List Γ) i (hi : i < l.length), l.take (i + 1) = l.take i ++ [l[i]]
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (x :: ·) (take_succ_of_lt xs i (Nat.lt_of_succ_lt_succ hi))
private theorem tSymWrite {Γ : Type*} [Inhabited Γ] {syms : List Γ} {hi : ℕ} (h : hi <
    syms.length) (b : Γ) : (tapeOfSyms syms hi).write b = tapeOfSyms (syms.set hi b) hi := by
  simp only [tapeOfSyms, Tape.mk₂, Tape.write_mk', List.take_set_of_le (le_refl hi), drop_set_of_lt syms hi b h]
  rw [List.drop_eq_getElem_cons h]; rfl
private theorem tSymRLt {Γ : Type*} [Inhabited Γ] {syms : List Γ} {hi : ℕ} (h : hi + 1 <
    syms.length) : (tapeOfSyms syms hi).move .right = tapeOfSyms syms (hi + 1) := by
  have h0 : hi < syms.length := Nat.lt_of_succ_lt h; simp only [tapeOfSyms, Tape.mk₂, Tape.move_right_mk']
  rw [List.drop_eq_getElem_cons h0, take_succ_of_lt syms hi h0, List.reverse_append]; rfl
private theorem tSymRLast {Γ : Type*} [Inhabited Γ] {syms : List Γ} {hi : ℕ} (h : hi + 1 =
    syms.length) : (tapeOfSyms syms hi).move .right = tapeOfSyms (syms ++ [default]) (hi + 1) := by
  have h0 : hi < syms.length := (by omega); simp only [tapeOfSyms, Tape.mk₂, Tape.move_right_mk']
  have hdrop0 : syms.drop hi = [syms[hi]] := by rw [List.drop_eq_getElem_cons h0, List.drop_of_length_le (by omega)]
  have htake : (syms ++ [default]).take (hi + 1) = syms := by simp [h]
  have hdrop1 : (syms ++ [default]).drop (hi + 1) = [default] := by rw [h, List.drop_left]
  rw [htake, hdrop1, hdrop0, listBlank_mk_singleton_default]; have htake' := take_succ_of_lt syms hi h0
  rw [h, List.take_length] at htake'
  conv_rhs => rw [htake', List.reverse_append]
  rfl
private theorem tSymLSucc {Γ : Type*} [Inhabited Γ] {syms : List Γ} {i : ℕ} (h : i + 1 <
    syms.length) : (tapeOfSyms syms (i + 1)).move .left = tapeOfSyms syms i := by
  have hi : i < syms.length := Nat.lt_of_succ_lt h; simp only [tapeOfSyms, Tape.mk₂, Tape.move_left_mk']
  rw [take_succ_of_lt syms i hi, List.reverse_append, List.drop_eq_getElem_cons hi]; rfl
private theorem tSymLZero {Γ : Type*} [Inhabited Γ] {syms : List Γ} : (tapeOfSyms syms 0).move .left =
    tapeOfSyms (default :: syms) 0 := by simp only [tapeOfSyms, Tape.mk₂, Tape.move_left_mk']; rfl
private theorem simMat_rLeak_notMem {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {nodes : List ℕ} {q : M.State}
    {syms : List M.TapeSym} {headIdx s o : ℕ} : rM M (hrRB M) ∉ simMat M eQ eA nodes q syms headIdx s o := by
  simp only [simMat, Set.mem_ofPred_eq]; rintro (⟨h, _⟩ | ⟨a₁, _, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  exacts [hrNeD (tL M) (tQ eQ q) h, hrNeD (tL M) (tA eA a₁) h,
    hrNeD (tL M) (tN M) h, hrNeD (tL M) (tLE M) h, hrNeD (tL M) (tRE M) h]
private theorem simMat_decode {M : FinTM Bool} {eQ : EQ M}
    {eA : EA M} {nodes : List ℕ} {q : M.State} {syms : List M.TapeSym} {headIdx : ℕ} :
    (∀ q₁ s o, rM M (iQ M eQ q₁) ∈
        simMat M eQ eA nodes q syms headIdx s o → q₁ = q ∧ s = nodes.getD headIdx 0 ∧ o = s) ∧
    (∀ a₁ s o, rM M (iA M eA a₁) ∈ simMat M eQ eA nodes q syms headIdx s o →
        ∃ i < nodes.length, s = nodes.getD i 0 ∧ o = s ∧ syms.getD i M.blank = a₁) ∧
    (∀ s o, rM M (iN M) ∈ simMat M eQ eA nodes q syms headIdx s o →
        ∃ i, i + 1 < nodes.length ∧ s = nodes.getD i 0 ∧ o = nodes.getD (i + 1) 0) ∧
    (∀ s o, rM M (iL M) ∈ simMat M eQ eA nodes q syms headIdx s o → s = nodes.getD 0 0 ∧ o = s) ∧
    (∀ s o, rM M (iR M) ∈ simMat M eQ eA nodes q syms headIdx s o → s = nodes.getD (nodes.length - 1) 0 ∧ o = s) := by
  refine ⟨fun q₁ s o h => ?_, fun a₁ s o h => ?_, fun s o h => ?_, fun s o h => ?_, fun s o h => ?_⟩ <;>
    simp only [simMat, Set.mem_ofPred_eq] at h
  · rcases h with ⟨heq, hs, ho⟩ | ⟨a₂, _, heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩; exact ⟨hrQ_eq.mp heq, hs, ho⟩
    all_goals exact absurd heq (neK (tQ eQ q₁) (by
        first | exact tA eA _ | exact tN M | exact tLE M | exact tRE M) (by decide))
  · rcases h with ⟨heq, _⟩ | ⟨a₂, i, heq, hi, hs, ho, ha⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
    exact hrNeD (tA eA a₁) (tQ eQ q) heq
    · exact ⟨i, hi, hs, ho, ha.trans (hrA_eq.mp heq).symm⟩
    all_goals exact absurd heq (neK (tA eA a₁) (by first | exact tN M | exact tLE M | exact tRE M) (by decide))
  · rcases h with ⟨heq, _⟩ | ⟨a₂, _, heq, _⟩ | ⟨_, hi⟩ | ⟨heq, _⟩ | ⟨heq, _⟩; exact hrNeD (tN M) (tQ eQ q) heq
    · exact hrNeD (tN M) (tA eA a₂) heq
    · exact hi
    all_goals exact absurd heq (neK (tN M) (by first | exact tLE M | exact tRE M) (by decide))
  · rcases h with ⟨heq, _⟩ | ⟨a₂, _, heq, _⟩ | ⟨heq, _⟩ | ⟨_, hs⟩ | ⟨heq, _⟩
    all_goals first | exact hs | exact absurd heq (neK (tLE M) (by
        first | exact tQ eQ q | exact tA eA _ | exact tN M | exact tRE M) (by decide))
  · rcases h with ⟨heq, _⟩ | ⟨a₂, _, heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, hs⟩
    all_goals first | exact hs | exact absurd heq (neK (tRE M) (by
        first | exact tQ eQ q | exact tA eA _ | exact tN M | exact tLE M) (by decide))
private theorem stepEnter {R : Type*} {r : R} {s o : ℕ} {Q Q₂ : Configuration R ℕ} {ops : List (PrimOp R ℕ)}
    (hs : s ∈ Q.subjects) (ho : o ∈ Q.objects)
    (h : (PrimOp.lts (R := R) (N := ℕ)).MTr (cfgEnter r s o Q hs ho) ops Q₂) :
    (PrimOp.lts (R := R) (N := ℕ)).MTr Q (.enter r s o :: ops) Q₂ :=
  .stepL (pyEnter.mpr ⟨hs, ho, rfl⟩) h
private theorem stepDelete {R : Type*} {r : R} {s o : ℕ} {Q Q₂ : Configuration R ℕ} {ops : List (PrimOp R ℕ)}
    (hs : s ∈ Q.subjects) (ho : o ∈ Q.objects) (h : (PrimOp.lts (R := R) (N := ℕ)).MTr (cfgDelete r s o Q) ops Q₂) :
    (PrimOp.lts (R := R) (N := ℕ)).MTr Q (.delete r s o :: ops) Q₂ :=
  .stepL (pyDel.mpr ⟨hs, ho, rfl⟩) h
private theorem stepCreateSubject {R : Type*} {s : ℕ} {Q Q₂ : Configuration R ℕ} {ops : List (PrimOp R ℕ)}
    (hf : s ∉ Q.objects) (h : (PrimOp.lts (R := R) (N := ℕ)).MTr (cCS s Q) ops Q₂) :
    (PrimOp.lts (R := R) (N := ℕ)).MTr Q (.createSubject s :: ops) Q₂ :=
  .stepL (pyCS.mpr ⟨hf, rfl⟩) h
private theorem hrInitInv (M : FinTM Bool) (eQ : EQ M) (eA : EA M) (x : ℕ) :
    let _ : Inhabited M.TapeSym := ⟨M.blank⟩; let syms₀ := if x = 0 then [M.blank] else List.replicate x (M.inSym true)
    HruSimInv M eQ eA (decCfg (hrRB M) (hrInitD M eQ eA x)) M.initState syms₀ 0 ∧
      tapeOfSyms syms₀ 0 = Tape.mk₁ ((List.replicate x true).map M.inSym) := by
  dsimp only; let syms₀ := if x = 0 then [M.blank] else List.replicate x (M.inSym true)
  let nN := if x = 0 then 1 else x; let nodes := List.range nN; have hnPos : 0 < nN := by cases x <;> simp [nN]
  have hnLen : nodes.length = nN := List.length_range
  have hGetS : ∀ i, i < nN → syms₀.getD i M.blank = if x = 0 then M.blank else M.inSym true := fun i hi => by
    dsimp [syms₀]; split_ifs with hx
    · have : i = 0 := (by simp [nN, hx] at hi; omega); subst this; rfl
    · have hix : i < x := (by simp [nN, hx] at hi; exact hi); rw [gdEq (by simp [hix]), List.getElem_replicate]
  refine ⟨⟨nodes, List.nodup_range, hnLen ▸ hnPos, hnLen ▸ hnPos, by dsimp [syms₀, nodes, nN]; split_ifs <;> simp,
    by ext s; simp [ConfigurationDescription.decode, hrInitD, nodes, nN],
    by ext o; simp [ConfigurationDescription.decode, hrInitD, nodes, nN], ?_⟩, ?_⟩
  · funext s o; ext r; simp only [ConfigurationDescription.decode, hrInitD, simMat, Set.mem_ofPred_eq,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range]; constructor
    · rintro ⟨⟨_, _⟩, _, t, hmem, rfl, rfl, rfl⟩; rcases hmem with ((rfl | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | (rfl | rfl)
      exacts [Or.inl ⟨rfl, (gdR hnPos).symm, rfl⟩, Or.inr (Or.inl ⟨_, i, rfl, hnLen ▸ hi, (gdR hi).symm, rfl,
          hGetS i hi⟩),
        Or.inr (Or.inr (Or.inl ⟨rfl, i, by rw [hnLen]; omega, (gdR (by omega)).symm, (gdR (by omega)).symm⟩)),
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (gdR hnPos).symm, rfl⟩))),
        Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by rw [hnLen]; exact (gdR (Nat.sub_lt hnPos (by decide))).symm, rfl⟩)))]
    · rintro (⟨rfl, rfl,
        rfl⟩ | ⟨a₁, i, rfl, hi, rfl, rfl, ha⟩ | ⟨rfl, i, hi, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · rw [gdR hnPos]; exact ⟨⟨hnPos, hnPos⟩, hnPos, _, Or.inl (Or.inl (Or.inl rfl)), rfl, rfl, rfl⟩
      · have hi' : i < nN := hnLen ▸ hi; rw [gdR hi']
        exact ⟨⟨hi', hi'⟩, hi', (i, i, iA M eA a₁), Or.inl (Or.inl (Or.inr ⟨i, hi', by rw [← ha, hGetS i hi']⟩)), rfl,
            rfl, rfl⟩
      · have hi1 : i + 1 < nN := hnLen ▸ hi; have hi0 : i < nN := Nat.lt_of_succ_lt hi1; rw [gdR hi0, gdR hi1]
        exact ⟨⟨hi0, hi0⟩, hi1, (i, i + 1, iN M), Or.inl (Or.inr ⟨i, Nat.lt_sub_of_add_lt hi1, rfl⟩), rfl, rfl, rfl⟩
      · rw [gdR hnPos]; exact ⟨⟨hnPos, hnPos⟩, hnPos, _, Or.inr (Or.inl rfl), rfl, rfl, rfl⟩
      · have hrm : nN - 1 < nN := Nat.sub_lt hnPos (by decide); rw [hnLen, gdR hrm]
        exact ⟨⟨hrm, hrm⟩, hrm, _, Or.inr (Or.inr rfl), rfl, rfl, rfl⟩
  · dsimp only [syms₀, tapeOfSyms, Tape.mk₂]; by_cases hx : x = 0; subst hx; simp [Tape.mk₁]; rfl
    simp only [hx, ↓reduceIte]
    cases x with | zero => exact absurd rfl hx | succ k => simp [Tape.mk₁, List.map_replicate]; rfl
private theorem mtrConsEnt {R : Type*} {r : R} {s o : ℕ} {Q Q' : Configuration R ℕ}
    {ops : List (PrimOp R ℕ)} (h : (PrimOp.lts (R := R) (N := ℕ)).MTr Q (.enter r s o :: ops) Q') :
    ∃ (hs : s ∈ Q.subjects) (ho : o ∈ Q.objects),
      (PrimOp.lts (R := R) (N := ℕ)).MTr (cfgEnter r s o Q hs ho) ops Q' := by
  rw [mtr_cons_iff] at h; obtain ⟨Q1, h1, hrest⟩ := h; change PrimOp.Yields (.enter r s o) Q Q1 at h1
  rw [pyEnter] at h1; obtain ⟨hs, ho, rfl⟩ := h1; exact ⟨hs, ho, hrest⟩
private theorem mtrConsDel {R : Type*} {r : R} {s o : ℕ} {Q Q' : Configuration R ℕ}
    {ops : List (PrimOp R ℕ)} (h : (PrimOp.lts (R := R) (N := ℕ)).MTr Q (.delete r s o :: ops) Q') :
    s ∈ Q.subjects ∧ o ∈ Q.objects ∧ (PrimOp.lts (R := R) (N := ℕ)).MTr (cfgDelete r s o Q) ops Q' := by
  rw [mtr_cons_iff] at h; obtain ⟨Q1, h1, hrest⟩ := h; change PrimOp.Yields (.delete r s o) Q Q1 at h1
  rw [pyDel] at h1; obtain ⟨hs, ho, rfl⟩ := h1; exact ⟨hs, ho, hrest⟩
private theorem mtrConsCS {R : Type*} {s : ℕ} {Q Q' : Configuration R ℕ}
    {ops : List (PrimOp R ℕ)} (h : (PrimOp.lts (R := R) (N := ℕ)).MTr Q (.createSubject s :: ops) Q') :
    s ∉ Q.objects ∧ (PrimOp.lts (R := R) (N := ℕ)).MTr (cCS s Q) ops Q' := by
  rw [mtr_cons_iff] at h; obtain ⟨Q1, h1, hrest⟩ := h; change PrimOp.Yields (.createSubject s) Q Q1 at h1
  rw [pyCS] at h1; obtain ⟨hf, rfl⟩ := h1; exact ⟨hf, hrest⟩
private theorem cmdCastMtr {R N : Type*} {α α' : Command R} (heq : α' = α) (x : Fin α.arity → N)
    {Q Q' : Configuration R N} (hH : α.Holds x Q)
    (hM : (PrimOp.lts (R := R) (N := N)).MTr Q (α.body.map (PrimOp.map x)) Q') :
    ∃ x' : Fin α'.arity → N, α'.Holds x' Q ∧ (PrimOp.lts (R := R) (N := N)).MTr Q (α'.body.map (PrimOp.map x')) Q' := by
  subst heq; exact ⟨x, hH, hM⟩
private theorem mSysIff {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {α : Command (Fin (hrRB M + 1))} :
    α ∈ (hrSimIn M eQ eA 0).system.commands ↔ ∃ q₀ a₀, α ∈ (hrCmdsOf M eQ eA q₀ a₀).map (decCmd (hrRB M)) := by
  change α ∈ ((hrCmds M eQ eA).map (decCmd (hrRB M))).toFinset ↔ _
  rw [lmtf]; simp only [hrCmds, List.mem_map, List.mem_flatMap]
  exact ⟨fun ⟨d, ⟨iq, _, ia, _, hd⟩, hdec⟩ => ⟨eQ.symm iq, eA.symm ia, d, hd, hdec⟩,
    fun ⟨q₀, a₀, d, hd, hdec⟩ => ⟨d, ⟨eQ q₀, List.mem_finRange _, eA a₀, List.mem_finRange _, by simpa using hd⟩, hdec⟩⟩
private theorem simMat_mem_nodes {M : FinTM Bool} {eQ : EQ M}
    {eA : EA M} {nodes : List ℕ} {q : M.State} {syms : List M.TapeSym}
    {headIdx s o : ℕ} {r : Fin (hrRB M + 1)} (hPos : 0 < nodes.length) (hHead : headIdx < nodes.length)
    (hr : r ∈ simMat M eQ eA nodes q syms headIdx s o) : s ∈ nodes ∧ o ∈ nodes := by
  rcases hr with ⟨_, rfl, rfl⟩ | ⟨_, i, _, hi, rfl, rfl, _⟩ | ⟨_, i, hi, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  exacts [⟨getDMem (d := 0) hHead, getDMem (d := 0) hHead⟩, ⟨getDMem (d := 0) hi, getDMem (d := 0) hi⟩,
    ⟨getDMem (d := 0) (by omega), getDMem (d := 0) hi⟩, ⟨getDMem (d := 0) hPos, getDMem (d := 0) hPos⟩,
    ⟨getDMem (d := 0) (Nat.sub_lt hPos (by decide)), getDMem (d := 0) (Nat.sub_lt hPos (by decide))⟩]
private theorem hrStepW {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {Q Q' : HruCfg M} {q q' : M.State}
    {syms : List M.TapeSym} {hi : ℕ} {b : M.TapeSym} {ns : List ℕ} (hNd : ns.Nodup) (hPos : 0 < ns.length)
    (hHd : hi < ns.length) (hLen : syms.length = ns.length) (hS : Q.subjects = {v | v ∈ ns}) (hO : Q.objects =
        {v | v ∈ ns})
    (hM : Q.matrix = simMat M eQ eA ns q syms hi) (hMtr : HruMTr M Q
      [.delete (rM M (iQ M eQ q)) (ns.getD hi 0) (ns.getD hi 0),
          .enter (rM M (iQ M eQ q')) (ns.getD hi 0) (ns.getD hi 0),
       .delete (rM M (iA M eA (syms.getD hi M.blank))) (ns.getD hi 0) (ns.getD hi 0),
       .enter (rM M (iA M eA b)) (ns.getD hi 0) (ns.getD hi 0)] Q') : HruSimInv M eQ eA Q' q' (syms.set hi b) hi := by
  let v := ns.getD hi 0; obtain ⟨_, _, hMtr⟩ := mtrConsDel hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr
  obtain ⟨_, _, hMtr⟩ := mtrConsDel hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr; rw [mtr_nil_iff] at hMtr; subst hMtr
  refine ⟨ns, hNd, hPos, hHd, by simp [hLen], hS, hO, ?_⟩; funext s o; ext r; simp only [mCfgEnt, mCfgDel, hM]
  by_cases hso : s = v ∧ o = v
  · obtain ⟨rfl, rfl⟩ := hso; simp only [simMat, Set.mem_ofPred_eq]; constructor
    · rintro (⟨_, _, rfl⟩ | ⟨(⟨_, _, rfl⟩ | ⟨hBase, hnq⟩), hna⟩)
      · exact Or.inr (Or.inl ⟨b, hi, rfl, hHd, rfl, trivial, getD_set_self (hLen ▸ hHd)⟩)
      · exact Or.inl ⟨rfl, rfl, trivial⟩
      · rcases hBase with ⟨rfl, _⟩ | ⟨a₁, i, rfl, hi', hs, _, ha⟩ | hN | hL | hR; exact absurd ⟨rfl, rfl, rfl⟩ hnq
        · obtain rfl := nInj hNd hi' hHd hs.symm; exact absurd ⟨rfl, rfl, by rw [ha]⟩ hna
        exacts [Or.inr (Or.inr (Or.inl hN)), Or.inr (Or.inr (Or.inr (Or.inl hL))), Or.inr (Or.inr (Or.inr (Or.inr hR)))]
    · rintro (⟨rfl, _⟩ | ⟨a₁, i, rfl, hi', hs, _, ha⟩ | ⟨rfl, hN⟩ | ⟨rfl, hL⟩ | ⟨rfl, hR⟩)
      · exact Or.inr ⟨Or.inl ⟨rfl, rfl, rfl⟩, fun ⟨_, _, h⟩ => hrNeD (tQ eQ q') (tA eA _) h⟩
      · obtain rfl := nInj hNd hi' hHd hs.symm; rw [getD_set_self (hLen ▸ hi')] at ha; subst ha
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inl ⟨rfl, hN⟩)), fun ⟨_, _, h⟩ => hrNeD (tN M) (tQ eQ q) h⟩,
          fun ⟨_, _, h⟩ => hrNeD (tN M) (tA eA _) h⟩
      · exact Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hL⟩))), fun ⟨_, _, h⟩ => hrNeD (tLE M) (tQ eQ q) h⟩,
          fun ⟨_, _, h⟩ => hrNeD (tLE M) (tA eA _) h⟩
      · exact Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hR⟩))), fun ⟨_, _, h⟩ => hrNeD (tRE M) (tQ eQ q) h⟩,
          fun ⟨_, _, h⟩ => hrNeD (tRE M) (tA eA _) h⟩
  · have hnso : ∀ p : Prop, ¬ (s = v ∧ o = v ∧ p) := fun _ ⟨h1, h2, _⟩ => hso ⟨h1, h2⟩
    simp only [simMat, Set.mem_ofPred_eq]; constructor
    · rintro (⟨h1, h2, _⟩ | ⟨(⟨h1, h2, _⟩ | ⟨hBase, _⟩), _⟩); exact absurd ⟨h1, h2⟩ hso; exact absurd ⟨h1, h2⟩ hso
      rcases hBase with ⟨rfl, hs, ho⟩ | ⟨a₁, i, rfl, hi', hs, ho, ha⟩ | hN | hL | hR; exact absurd ⟨hs, ho.trans hs⟩ hso
      · have hine : i ≠ hi := fun h => hso ⟨hs.trans (h ▸ rfl), (ho.trans hs).trans (h ▸ rfl)⟩
        exact Or.inr (Or.inl ⟨a₁, i, rfl, hi', hs, ho, by rw [← ha, getD_set_ne (hLen ▸ hi') hine.symm]⟩)
      exacts [Or.inr (Or.inr (Or.inl hN)), Or.inr (Or.inr (Or.inr (Or.inl hL))), Or.inr (Or.inr (Or.inr (Or.inr hR)))]
    · rintro (⟨rfl, hs, ho⟩ | ⟨a₁, i, rfl, hi', hs, ho, ha⟩ | hN | hL | hR); exact absurd ⟨hs, ho.trans hs⟩ hso
      · have hine : i ≠ hi := fun h => hso ⟨hs.trans (h ▸ rfl), (ho.trans hs).trans (h ▸ rfl)⟩
        exact Or.inr ⟨Or.inr ⟨Or.inr (Or.inl ⟨a₁, i, rfl, hi', hs, ho,
            by rw [← ha, getD_set_ne (hLen ▸ hi') hine.symm]⟩), hnso _⟩, hnso _⟩
      exacts [Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inl hN)), hnso _⟩, hnso _⟩,
        Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inl hL))), hnso _⟩,
            hnso _⟩, Or.inr ⟨Or.inr ⟨Or.inr (Or.inr (Or.inr (Or.inr hR))), hnso _⟩, hnso _⟩]
private theorem hrStepMI {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {Q Q' : HruCfg M}
    {q q' : M.State} {syms : List M.TapeSym} {srcIdx dstIdx : ℕ} {nodes : List ℕ}
    (hNodup : nodes.Nodup) (hPos : 0 < nodes.length) (_hSrc : srcIdx < nodes.length)
    (hDst : dstIdx < nodes.length) (_hNe : srcIdx ≠ dstIdx) (hLen : syms.length = nodes.length)
    (hSubj : Q.subjects = {v | v ∈ nodes}) (hObj : Q.objects = {v | v ∈ nodes})
    (hMat : Q.matrix = simMat M eQ eA nodes q syms srcIdx) (hMtr : HruMTr M Q
      [.delete (Fin.ofNat _ (iQ M eQ q)) (nodes.getD srcIdx 0) (nodes.getD srcIdx 0),
       .enter (Fin.ofNat _ (iQ M eQ q')) (nodes.getD dstIdx 0) (nodes.getD dstIdx 0)] Q') :
    HruSimInv M eQ eA Q' q' syms dstIdx := by
  obtain ⟨_, _, hMtr⟩ := mtrConsDel hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr
  rw [mtr_nil_iff] at hMtr; subst hMtr; refine ⟨nodes, hNodup, hPos, hDst, hLen, hSubj, hObj, ?_⟩
  funext s o; ext r; simp only [mCfgEnt, mCfgDel, hMat, simMat, Set.mem_ofPred_eq]; constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨(⟨rfl, hs, ho⟩ | hrest), hnd⟩)
    exacts [Or.inl ⟨rfl, rfl, rfl⟩, absurd ⟨hs, ho.trans hs, rfl⟩ hnd, Or.inr hrest]
  · rintro (⟨rfl, rfl, rfl⟩ | hrest); exact Or.inl ⟨rfl, rfl, rfl⟩; refine Or.inr ⟨Or.inr hrest, fun ⟨_, _, h⟩ => ?_⟩
    rcases hrest with ⟨a₂, _, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> subst h
    exacts [neK (tA eA a₂) (tQ eQ q) (by decide) h1.symm, neK (tN M) (tQ eQ q) (by decide) h1.symm,
      neK (tLE M) (tQ eQ q) (by decide) h1.symm, neK (tRE M) (tQ eQ q) (by decide) h1.symm]
private theorem hrStepBM {M : FinTM Bool} (eQ : EQ M) (eA : EA M) {Q Q' : HruCfg M}
    {q q' : M.State} {rend : Fin (hrRB M + 1)} {v y ns no : ℕ} (hvy : v ≠ y)
    (hnne : ns ≠ v ∨ no ≠ v) (hny : ns = y ∨ no = y)
    (hMtr : HruMTr M Q [.createSubject y, .enter (rM M (iA M eA M.blank)) y y,
       .enter (rM M (iN M)) ns no, .delete rend v v, .enter rend y y,
       .delete (rM M (iQ M eQ q)) v v, .enter (rM M (iQ M eQ q')) y y] Q') :
    y ∉ Q.objects ∧ Q'.subjects = insert y Q.subjects ∧ Q'.objects = insert y Q.objects ∧ ∀ s o r, r ∈ Q'.matrix s o ↔
      (s = y ∧ o = y ∧ (r = rM M (iQ M eQ q') ∨ r = rend ∨ r = rM M (iA M eA M.blank))) ∨
      (s = ns ∧ o = no ∧ r = rM M (iN M)) ∨
      (¬ (s = y ∨ o = y) ∧ r ∈ Q.matrix s o ∧ ¬ (s = v ∧ o = v ∧ (r = rM M (iQ M eQ q) ∨ r = rend))) := by
  obtain ⟨hyObj, hMtr⟩ := mtrConsCS hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr
  obtain ⟨_, _, hMtr⟩ := mtrConsDel hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr
  obtain ⟨_, _, hMtr⟩ := mtrConsDel hMtr; obtain ⟨_, _, hMtr⟩ := mtrConsEnt hMtr; rw [mtr_nil_iff] at hMtr; subst hMtr
  refine ⟨hyObj, rfl, rfl, fun s o r => ?_⟩
  simp only [mCfgEnt, mCfgDel, mCfgCS]; constructor
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨(⟨rfl, rfl, rfl⟩ | ⟨h34, hne_rend⟩), hne_rq⟩)
    · exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
    · rcases h34 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hs, hM⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
      · exact Or.inr (Or.inr ⟨hs, hM, fun ⟨hsv, hov, hrr⟩ =>
          hrr.elim (fun hq => hne_rq ⟨hsv, hov, hq⟩) (fun hr => hne_rend ⟨hsv, hov, hr⟩)⟩)
  · rintro (⟨rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨hs, hM, hnd⟩)
    exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr ⟨Or.inl ⟨rfl, rfl, rfl⟩, fun ⟨h1, _⟩ => hvy h1.symm⟩,
      Or.inr ⟨Or.inr ⟨Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), fun ⟨h1, _⟩ => hvy h1.symm⟩, fun ⟨h1, _⟩ => hvy h1.symm⟩,
      Or.inr ⟨Or.inr ⟨Or.inl ⟨rfl, rfl, rfl⟩, fun ⟨h1, h2, _⟩ => hnne.elim (fun ha => ha h1) fun hb => hb h2⟩,
        fun ⟨h1, h2, _⟩ => hnne.elim (fun ha => ha h1) fun hb => hb h2⟩,
      Or.inr ⟨Or.inr ⟨Or.inr (Or.inr ⟨hs, hM⟩), fun ⟨h1, h2, h3⟩ => hnd ⟨h1, h2, Or.inr h3⟩⟩,
        fun ⟨h1, h2, h3⟩ => hnd ⟨h1, h2, Or.inl h3⟩⟩]
private theorem hrNN {ns : List ℕ} {y a b : ℕ} (hy : y ∉ ns) (ha : a ∈ ns) (hb : b ∈ ns) : ¬(a = y ∨ b = y) :=
  not_or.mpr ⟨fun e => hy (e ▸ ha), fun e => hy (e ▸ hb)⟩
private theorem hrNe2 {M : FinTM Bool} {s u₁ o u₂ : ℕ} {r₁ r₂ r₃ : Fin (hrRB M + 1)} {k k2 k3 : ℕ} (hk : hrTK M r₁ = k)
    (h2 : hrTK M r₂ = k2) (h3 : hrTK M r₃ = k3) (hn2 : k ≠ k2) (hn3 : k ≠ k3) :
    ¬(s = u₁ ∧ o = u₂ ∧ (r₁ = r₂ ∨ r₁ = r₃)) :=
  fun ⟨_, _, h⟩ => h.elim (fun a => absurd a (neK hk h2 hn2)) (fun b => absurd b (neK hk h3 hn3))
private theorem hrStepRB {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {Q Q' : HruCfg M}
    {q q' : M.State} {syms : List M.TapeSym} {ns : List ℕ} {y : ℕ}
    (hNd : ns.Nodup) (hPos : 0 < ns.length) (hLen : syms.length = ns.length)
    (hS : Q.subjects = {v | v ∈ ns}) (hO : Q.objects = {v | v ∈ ns}) (hM : Q.matrix =
        simMat M eQ eA ns q syms (ns.length - 1))
    (hMtr : HruMTr M Q [.createSubject y, .enter (rM M (iA M eA M.blank)) y y,
       .enter (rM M (iN M)) (ns.getD (ns.length - 1) 0) y,
       .delete (rM M (iR M)) (ns.getD (ns.length - 1) 0) (ns.getD (ns.length - 1) 0), .enter (rM M (iR M)) y y,
       .delete (rM M (iQ M eQ q)) (ns.getD (ns.length - 1) 0) (ns.getD (ns.length - 1) 0), .enter (rM M
           (iQ M eQ q')) y y] Q') :
    HruSimInv M eQ eA Q' q' (syms ++ [M.blank]) ns.length := by
  have hyO : y ∉ Q.objects := (mtrConsCS hMtr).1; have hyN : y ∉ ns := by rwa [hO] at hyO
  have hvy : ns.getD (ns.length - 1) 0 ≠ y := fun h => hyN (h ▸ getDMem (d := 0) (Nat.sub_lt hPos (by decide)))
  obtain ⟨_, hS', hO', hM'⟩ := hrStepBM eQ eA hvy (Or.inr hvy.symm) (Or.inr rfl) hMtr
  let ns' := ns ++ [y]; let syms' := syms ++ [M.blank]
  have hNG : ∀ i, i < ns.length → ns'.getD i 0 = ns.getD i 0 := fun _ hi => getD_append_left hi
  have hNL : ns'.getD ns.length 0 = y := getD_append_last; have hNE : ns'.getD (ns'.length - 1) 0 = y := by
    change (ns ++ [y]).getD ((ns ++ [y]).length - 1) 0 = y
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel]; exact hNL
  have hSG : ∀ i, i < ns.length → syms'.getD i M.blank = syms.getD i M.blank := fun _ hi => getD_append_left (hLen ▸ hi)
  have hSL : syms'.getD ns.length M.blank = M.blank := by
    change (syms ++ [M.blank]).getD ns.length M.blank = M.blank; rw [← hLen]; exact getD_append_last
  refine ⟨ns', List.nodup_append.mpr ⟨hNd, List.nodup_singleton y,
      fun _ ha _ hb heq => hyN ((List.mem_singleton.mp hb ▸ heq) ▸ ha)⟩,
    by simp [ns'], by simp [ns'], by simp [ns', hLen], by ext v; simp [ns', hS', hS, or_comm],
    by ext v; simp [ns', hO', hO, or_comm], ?_⟩
  funext s o; ext r; rw [hM', hM]; simp only [simMat, Set.mem_ofPred_eq]; constructor
  · rintro (⟨rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, hbase, hnd⟩)
    exacts [Or.inl ⟨rfl, hNL.symm, rfl⟩, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hNE.symm, rfl⟩))),
      Or.inr (Or.inl ⟨M.blank, ns.length, rfl, by simp [ns'], hNL.symm, rfl, hSL⟩),
      Or.inr (Or.inr (Or.inl ⟨rfl, ns.length - 1, by simp [ns', hPos], (hNG _ (Nat.sub_lt hPos (by decide))).symm,
        by rw [Nat.sub_add_cancel hPos, hNL]⟩)), by
        rcases hbase with ⟨rfl, hs, ho⟩ | ⟨a₁, i, rfl, hi, hs, ho, ha⟩ | ⟨rfl, i, hi, hs, ho⟩ | ⟨rfl, hs, ho⟩ | ⟨rfl,
            hs, ho⟩
        exacts [absurd ⟨hs, ho.trans hs, Or.inl rfl⟩ hnd,
          Or.inr (Or.inl ⟨a₁, i, rfl,
              by dsimp only [ns']; simp [Nat.lt_succ_of_lt hi], by rw [hs, hNG i hi], ho, by rw [← ha, hSG i hi]⟩),
          Or.inr (Or.inr (Or.inl ⟨rfl, i, by dsimp only [ns']; simp [Nat.lt_succ_of_lt hi],
            by rw [hs, hNG i (by omega)], by rw [ho, hNG (i + 1) hi]⟩)),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by rw [hs, hNG 0 hPos], ho⟩))), absurd ⟨hs, ho.trans hs,
              Or.inr rfl⟩ hnd]]
  · rintro (⟨rfl, hs, ho⟩ | ⟨a₁, i, rfl, hi, hs, ho, ha⟩ | ⟨rfl, i, hi, hs, ho⟩ | ⟨rfl, hs, ho⟩ | ⟨rfl, hs, ho⟩)
    · rw [ho, hs, hNL]; exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    · have hi' : i < ns.length + 1 := by simpa [ns'] using hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | rfl
      · rw [hNG i hlt] at hs; rw [hSG i hlt] at ha; have hm := getDMem (d := 0) hlt
        exact Or.inr (Or.inr ⟨hrNN hyN (hs ▸ hm) ((ho.trans hs) ▸ hm), Or.inr (Or.inl ⟨a₁, i, rfl, hlt, hs, ho, ha⟩),
          fun h => hrNe2 (tA eA a₁) (tQ eQ q) (tRE M) (by decide) (by decide) ⟨h.1, h.2.1, h.2.2⟩⟩)
      · rw [hSL] at ha; subst ha; rw [ho, hs, hNL]; exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
    · have hi' : i + 1 < ns.length + 1 := by simpa [ns'] using hi
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
      · rw [hNG i (by omega)] at hs; rw [hNG (i + 1) hlt] at ho
        exact Or.inr (Or.inr ⟨hrNN hyN (hs ▸ getDMem (d := 0) (by omega)) (ho ▸ getDMem (d := 0) hlt),
          Or.inr (Or.inr (Or.inl ⟨rfl, i, hlt, hs, ho⟩)),
          fun h => hrNe2 (tN M) (tQ eQ q) (tRE M) (by decide) (by decide) ⟨h.1, h.2.1, h.2.2⟩⟩)
      · rw [heq, hNL] at ho; rw [show i = ns.length - 1 by omega, hNG _ (Nat.sub_lt hPos (by decide))] at hs
        rw [hs, ho]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · rw [hNG 0 hPos] at hs; have hm := getDMem (d := 0) hPos
      exact Or.inr (Or.inr ⟨hrNN hyN (hs ▸ hm) ((ho.trans hs) ▸ hm), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hs, ho⟩))),
        fun h => hrNe2 (tLE M) (tQ eQ q) (tRE M) (by decide) (by decide) ⟨h.1, h.2.1, h.2.2⟩⟩)
    · rw [ho, hs, hNE]; exact Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
private theorem hrStepLB {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {Q Q' : HruCfg M}
    {q q' : M.State} {syms : List M.TapeSym} {ns : List ℕ} {y : ℕ}
    (hNd : ns.Nodup) (hPos : 0 < ns.length) (hLen : syms.length = ns.length)
    (hS : Q.subjects = {v | v ∈ ns}) (hO : Q.objects = {v | v ∈ ns}) (hM : Q.matrix = simMat M eQ eA ns q syms 0)
    (hMtr : HruMTr M Q [.createSubject y, .enter (rM M (iA M eA M.blank)) y y, .enter (rM M (iN M)) y (ns.getD 0 0),
       .delete (rM M (iL M)) (ns.getD 0 0) (ns.getD 0 0), .enter (rM M (iL M)) y y,
       .delete (rM M (iQ M eQ q)) (ns.getD 0 0) (ns.getD 0 0), .enter (rM M (iQ M eQ q')) y y] Q') :
    HruSimInv M eQ eA Q' q' (M.blank :: syms) 0 := by
  have hyO : y ∉ Q.objects := (mtrConsCS hMtr).1; have hyN : y ∉ ns := by rwa [hO] at hyO
  have hvy : ns.getD 0 0 ≠ y := fun h => hyN (h ▸ getDMem (d := 0) hPos)
  obtain ⟨_, hS', hO', hM'⟩ := hrStepBM eQ eA hvy (Or.inl hvy.symm) (Or.inl rfl) hMtr
  let ns' := y :: ns; have hNE : ns'.getD (ns'.length - 1) 0 = ns.getD (ns.length - 1) 0 := by
    have hl1 : (y :: ns).length - 1 = ns.length - 1 + 1 := by simp; omega
    change (y :: ns).getD ((y :: ns).length - 1) 0 = _; rw [hl1, List.getD_cons_succ]
  refine ⟨ns', List.nodup_cons.mpr ⟨hyN, hNd⟩, by simp [ns'], by simp [ns'], by simp [ns', hLen],
    by ext v; simp [ns', hS', hS], by ext v; simp [ns', hO', hO], ?_⟩
  funext s o; ext r; rw [hM', hM]; simp only [simMat, Set.mem_ofPred_eq]; constructor
  · rintro (⟨rfl, rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨_, hbase, hnd⟩)
    exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))),
      Or.inr (Or.inl ⟨M.blank, 0, rfl, by simp [ns'], rfl, rfl, rfl⟩), Or.inr (Or.inr (Or.inl ⟨rfl, 0,
          by simp [ns', hPos], rfl, rfl⟩)),
      by rcases hbase with ⟨rfl, hs, ho⟩ | ⟨a₁, i, rfl, hi, hs, ho, ha⟩ |
             ⟨rfl, i, hi, hs, ho⟩ | ⟨rfl, hs, ho⟩ | ⟨rfl, hs, ho⟩
         exacts [absurd ⟨hs, ho.trans hs, Or.inl rfl⟩ hnd, Or.inr (Or.inl ⟨a₁, i + 1, rfl,
             by dsimp only [ns']; simp [hi], hs, ho, ha⟩),
           Or.inr (Or.inr (Or.inl ⟨rfl, i + 1, by dsimp only [ns']; simp [hi], hs, ho⟩)), absurd ⟨hs, ho.trans hs,
               Or.inr rfl⟩ hnd,
           Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hNE.symm ▸ hs, ho⟩)))]]
  · rintro (⟨rfl, hs, ho⟩ | ⟨a₁, i, rfl, hi, hs, ho, ha⟩ | ⟨rfl, i, hi, hs, ho⟩ | ⟨rfl, hs, ho⟩ | ⟨rfl, hs, ho⟩)
    · rw [ho, hs]; exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
    · cases i with
      | zero =>
        simp only [List.getD_cons_zero] at hs ho ha; subst ha; rw [ho, hs]; exact Or.inl ⟨rfl, rfl, Or.inr (Or.inr rfl)⟩
      | succ j =>
        have hj : j < ns.length := by simpa [ns'] using hi
        change s = ns.getD j 0 at hs; change (M.blank :: syms).getD (j + 1) M.blank = a₁ at ha
        have hm := getDMem (d := 0) hj
        exact Or.inr (Or.inr ⟨hrNN hyN (hs ▸ hm) ((ho.trans hs) ▸ hm), Or.inr (Or.inl ⟨a₁, j, rfl, hj, hs, ho, ha⟩),
          fun h => hrNe2 (tA eA a₁) (tQ eQ q) (tLE M) (by decide) (by decide) ⟨h.1, h.2.1, h.2.2⟩⟩)
    · cases i with
      | zero => rw [hs, ho]; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      | succ j =>
        have hj : j + 1 < ns.length := by simpa [ns'] using hi
        change s = ns.getD j 0 at hs; change o = ns.getD (j + 1) 0 at ho
        exact Or.inr (Or.inr ⟨hrNN hyN (hs ▸ getDMem (d := 0) (by omega)) (ho ▸ getDMem (d := 0) hj),
          Or.inr (Or.inr (Or.inl ⟨rfl, j, hj, hs, ho⟩)),
          fun h => hrNe2 (tN M) (tQ eQ q) (tLE M) (by decide) (by decide) ⟨h.1, h.2.1, h.2.2⟩⟩)
    · rw [ho, hs]; exact Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
    · rw [hNE] at hs; have hpm : ns.length - 1 < ns.length := Nat.sub_lt hPos (by decide)
      have hm := getDMem (l := ns) (d := 0) hpm
      exact Or.inr (Or.inr ⟨hrNN hyN (hs ▸ hm) ((ho.trans hs) ▸ hm), Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hs, ho⟩))),
        fun h => hrNe2 (tRE M) (tQ eQ q) (tLE M) (by decide) (by decide) ⟨h.1, h.2.1, h.2.2⟩⟩)
private theorem hrNeL {M : FinTM Bool} {r₀ : ℕ} (hlt : r₀ < hrRB M) : rM M r₀ ≠ rM M (hrRB M) :=
  fun h => Nat.ne_of_lt hlt (hruFin_inj (Nat.le_of_lt hlt) (le_refl _) h)
private theorem hrStReach {M : FinTM Bool} {eQ : EQ M} {eA : EA M} {q : M.State} {a : M.TapeSym}
    {cmdD : CommandDescription} (hcmd : cmdD ∈ hrCmdsOf M eQ eA q a) {Q Q' : HruCfg M}
    (xfn : Fin (cmdD.1 + 1) → ℕ) (hHolds : (decCmd (hrRB M) cmdD).Holds xfn Q)
    (hMtr : HruMTr M Q ((decCmd (hrRB M) cmdD).body.map (PrimOp.map xfn)) Q') :
    ((hrSimIn M eQ eA 0).system.lts (N := ℕ)).CanReach Q Q' :=
  ⟨[⟨CommandDescription.decode (hrRB M) cmdD, xfn⟩],
    LTS.MTr.stepL ⟨mSysIff.mpr ⟨q, a, List.mem_map.mpr ⟨cmdD, hcmd, rfl⟩⟩, Or.inr ⟨hHolds, hMtr⟩⟩ LTS.MTr.refl⟩
private theorem fresh_foldr_notMem (l : List ℕ) : (l.foldr max 0) + 1 ∉ l := fun hl => by
  have hle : ∀ (l : List ℕ) (u : ℕ), u ∈ l → u ≤ l.foldr max 0 := fun l => by
    induction l with
    | nil => intro _ hu; cases hu
    | cons a _ ih =>
      intro u hu; rcases List.mem_cons.mp hu with rfl | has
      exacts [le_max_left _ _, le_trans (ih _ has) (le_max_right _ _)]
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hle l _ hl) (Nat.lt_succ_self _))
private theorem hrTmStep {M : FinTM Bool} [Inhabited M.State] [Inhabited M.TapeSym]
    {cfg : TM0.Cfg M.TapeSym M.State} {syms : List M.TapeSym} {headIdx : ℕ} {q' : M.State}
    {stmt : TM0.Stmt M.TapeSym} (hTape : cfg.Tape = tapeOfSyms syms headIdx) (hHead : headIdx < syms.length)
    (hfn : M.stepFn cfg.q (syms.getD headIdx M.blank) = some (q', stmt))
    (t' : Tape M.TapeSym) (ht : match stmt with
      | .write b => (tapeOfSyms syms headIdx).write b = t'
      | .move d => (tapeOfSyms syms headIdx).move d = t') :
    TM0.step M.stepFn cfg = some ({ q := q', Tape := t' } : TM0.Cfg M.TapeSym M.State) := by
  dsimp only [TM0.step]; rw [hTape, tSymHead hHead, ← gdEq hHead, hfn]
  cases stmt <;> simp only [Option.map_some, Option.some.injEq] <;> exact congrArg _ ht
private theorem hrFwdStep {M : FinTM Bool} [Inhabited M.State] [Inhabited M.TapeSym]
    (hBl : (default : M.TapeSym) = M.blank) (eQ : EQ M) (eA : EA M) {Q : HruCfg M} {q : M.State}
    {syms : List M.TapeSym} {hi : ℕ} (hInv : HruSimInv M eQ eA Q q syms hi) : ∀ cfg',
    TM0.step M.stepFn ⟨q, tapeOfSyms syms hi⟩ = some cfg' → ∃ Q' syms' hi',
      ((hrSimIn M eQ eA 0).system.lts (N := ℕ)).CanReach Q Q' ∧ HruSimInv M eQ eA Q' cfg'.q syms' hi' ∧
      cfg'.Tape = tapeOfSyms syms' hi' := by
  intro cfg' hst; rcases hInv with ⟨ns, hNd, hPos, hHd, hLen, hS, hO, hM⟩; have hHS : hi < syms.length := hLen ▸ hHd
  have hMem : ∀ {k}, k < ns.length → ns.getD k 0 ∈ Q.subjects ∧ ns.getD k 0 ∈ Q.objects :=
    fun hk => ⟨hS ▸ getDMem (d := 0) hk, hO ▸ getDMem (d := 0) hk⟩
  dsimp only [TM0.step] at hst; rw [tSymHead hHS, ← gdEq hHS] at hst
  cases hfn : M.stepFn q (syms.getD hi M.blank) with | none => rw [hfn] at hst; cases hst | some p =>
    rw [hfn] at hst; simp only [Option.map_some, Option.some.injEq] at hst; rcases p with ⟨q', stmt⟩; subst hst
    let rq := rM M (iQ M eQ q); let rq' := rM M (iQ M eQ q'); let rbl := rM M (iA M eA M.blank)
    let rnx := rM M (iN M); let rle := rM M (iL M); let rre := rM M (iR M); cases stmt with
    | write b =>
      let v := ns.getD hi 0; obtain ⟨hvS, hvO⟩ := hMem hHd
      let ra := rM M (iA M eA (syms.getD hi M.blank)); let rb := rM M (iA M eA b)
      let Q4 := cfgEnter rb v v (cfgDelete ra v v (cfgEnter rq' v v (cfgDelete rq v v Q) hvS hvO)) hvS hvO
      have hm : HruMTr M Q [.delete rq v v, .enter rq' v v, .delete ra v v, .enter rb v v] Q4 :=
        stepDelete hvS hvO <| stepEnter hvS hvO <| stepDelete hvS hvO <| stepEnter hvS hvO .refl
      let c := hCW M eQ eA q q' (syms.getD hi M.blank) b
      have hH : (decCmd (hrRB M) c).Holds (fun _ => v) Q := decHolds.mpr fun t ht => by
        simp only [c, hCW, mem2] at ht; rcases ht with rfl | rfl <;> rw [hM]
        exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨_, hi, rfl, hHd, rfl, rfl, rfl⟩)]
      have hm' : HruMTr M Q ((decCmd (hrRB M) c).body.map (PrimOp.map fun _ => v)) Q4 := by
        simpa [c, hCW, CommandDescription.decode, OperationDescription.decode, PrimOp.map, rq, rq', ra, rb] using hm
      exact ⟨Q4, syms.set hi b, hi, hrStReach (by dsimp only [hrCmdsOf]; rw [hfn]; simp [c]) _ hH hm',
        hrStepW hNd hPos hHd hLen hS hO hM hm, tSymWrite hHS b⟩
    | move dir => cases dir with
      | right =>
        by_cases hInt : hi + 1 < ns.length
        · let v₀ := ns.getD hi 0; let v₁ := ns.getD (hi + 1) 0
          obtain ⟨hv₀S, hv₀O⟩ := hMem hHd; obtain ⟨hv₁S, hv₁O⟩ := hMem hInt
          let Q2 := cfgEnter rq' v₁ v₁ (cfgDelete rq v₀ v₀ Q) hv₁S hv₁O; have hm : HruMTr M Q [.delete rq v₀ v₀,
              .enter rq' v₁ v₁] Q2 := stepDelete hv₀S hv₀O <| stepEnter hv₁S hv₁O .refl
          let c := hCMI M eQ eA q q' (syms.getD hi M.blank) 0 1
          let xf : Fin (c.1 + 1) → ℕ := fun i => if i.val = 0 then v₀ else v₁
          have hH : (decCmd (hrRB M) c).Holds xf Q := decHolds.mpr fun t ht => by
            simp only [c, hCMI, mem3] at ht; rcases ht with rfl | rfl | rfl <;> rw [hM]
            exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨_, hi, rfl, hHd, rfl, rfl, rfl⟩),
                Or.inr (Or.inr (Or.inl ⟨rfl, hi, hInt, rfl, rfl⟩))]
          have hm' : HruMTr M Q ((decCmd (hrRB M) c).body.map (PrimOp.map xf)) Q2 := by
            simpa [c, hCMI, CommandDescription.decode, OperationDescription.decode, PrimOp.map, xf, rq, rq'] using hm
          exact ⟨Q2, syms, hi + 1, hrStReach (by dsimp only [hrCmdsOf]; rw [hfn]; simp [c]) xf hH hm',
            hrStepMI hNd hPos hHd hInt (by omega) hLen hS hO hM hm, tSymRLt (hLen ▸ hInt)⟩
        · have hEnd : hi = ns.length - 1 := by omega
          have hEnd1 : hi + 1 = syms.length := by rw [hLen, hEnd]; exact Nat.sub_add_cancel hPos
          subst hEnd; let y := (ns.foldr max 0) + 1; let vL := ns.getD (ns.length - 1) 0
          have hyF : y ∉ Q.objects := by rw [hO]; exact fresh_foldr_notMem ns
          obtain ⟨hvS, hvO⟩ := hMem (Nat.sub_lt hPos (by decide : 0 < 1)); let Q1 := cCS y Q
          have hyS1 : y ∈ Q1.subjects := Set.mem_insert _ _; have hyO1 : y ∈ Q1.objects := Set.mem_insert _ _
          have hvS1 := Set.mem_insert_of_mem y hvS; have hvO1 := Set.mem_insert_of_mem y hvO
          let Q7 := cfgEnter rq' y y (cfgDelete rq vL vL (cfgEnter rre y y (cfgDelete rre vL vL
            (cfgEnter rnx vL y (cfgEnter rbl y y Q1 hyS1 hyO1) hvS1 hyO1)) hyS1 hyO1)) hyS1 hyO1
          have hm : HruMTr M Q [.createSubject y, .enter rbl y y, .enter rnx vL y, .delete rre vL vL,
              .enter rre y y, .delete rq vL vL, .enter rq' y y] Q7 :=
            stepCreateSubject hyF <| stepEnter hyS1 hyO1 <| stepEnter hvS1 hyO1 <| stepDelete hvS1 hvO1 <|
              stepEnter hyS1 hyO1 <| stepDelete hvS1 hvO1 <| stepEnter hyS1 hyO1 .refl
          let c := hCMB M eQ eA q q' (syms.getD (ns.length - 1) M.blank) (iR M) 0 1
          let xf : Fin (c.1 + 1) → ℕ := fun i => if i.val = 0 then vL else y
          have hH : (decCmd (hrRB M) c).Holds xf Q := decHolds.mpr fun t ht => by
            simp only [c, hCMB, mem3] at ht; rcases ht with rfl | rfl | rfl <;> rw [hM]
            exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨_, ns.length - 1, rfl, Nat.sub_lt hPos (by decide), rfl,
                rfl, rfl⟩),
              Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))]
          have hm' : HruMTr M Q ((decCmd (hrRB M) c).body.map (PrimOp.map xf)) Q7 := by
            simpa [c, hCMB, CommandDescription.decode, OperationDescription.decode, PrimOp.map, xf, rq, rq', rbl, rnx,
                rre] using hm
          exact ⟨Q7, syms ++ [M.blank], ns.length, hrStReach (by dsimp only [hrCmdsOf]; rw [hfn]; simp [c]) xf hH hm',
            hrStepRB hNd hPos hLen hS hO hM hm, by dsimp only; rw [tSymRLast hEnd1, hBl, Nat.sub_add_cancel hPos]⟩
      | left => cases hHC : hi with
        | zero =>
          subst hHC; let y := (ns.foldr max 0) + 1; let vF := ns.getD 0 0
          have hyF : y ∉ Q.objects := by rw [hO]; exact fresh_foldr_notMem ns
          obtain ⟨hvS, hvO⟩ := hMem hPos; let Q1 := cCS y Q
          have hyS1 : y ∈ Q1.subjects := Set.mem_insert _ _; have hyO1 : y ∈ Q1.objects := Set.mem_insert _ _
          have hvS1 := Set.mem_insert_of_mem y hvS; have hvO1 := Set.mem_insert_of_mem y hvO
          let Q7 := cfgEnter rq' y y (cfgDelete rq vF vF (cfgEnter rle y y (cfgDelete rle vF vF
            (cfgEnter rnx y vF (cfgEnter rbl y y Q1 hyS1 hyO1) hyS1 hvO1)) hyS1 hyO1)) hyS1 hyO1
          have hm : HruMTr M Q [.createSubject y, .enter rbl y y, .enter rnx y vF, .delete rle vF vF,
              .enter rle y y, .delete rq vF vF, .enter rq' y y] Q7 :=
            stepCreateSubject hyF <| stepEnter hyS1 hyO1 <| stepEnter hyS1 hvO1 <| stepDelete hvS1 hvO1 <|
              stepEnter hyS1 hyO1 <| stepDelete hvS1 hvO1 <| stepEnter hyS1 hyO1 .refl
          let c := hCMB M eQ eA q q' (syms.getD 0 M.blank) (iL M) 1 0
          let xf : Fin (c.1 + 1) → ℕ := fun i => if i.val = 0 then vF else y
          have hH : (decCmd (hrRB M) c).Holds xf Q := decHolds.mpr fun t ht => by
            simp only [c, hCMB, mem3] at ht; rcases ht with rfl | rfl | rfl <;> rw [hM]
            exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨_, 0, rfl, hPos, rfl, rfl, rfl⟩),
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))]
          have hm' : HruMTr M Q ((decCmd (hrRB M) c).body.map (PrimOp.map xf)) Q7 := by
            simpa [c, hCMB, CommandDescription.decode, OperationDescription.decode, PrimOp.map, xf, rq, rq', rbl, rnx,
                rle] using hm
          exact ⟨Q7, M.blank :: syms, 0, hrStReach (by dsimp only [hrCmdsOf]; rw [hfn]; simp [c]) xf hH hm',
            hrStepLB hNd hPos hLen hS hO hM hm, by dsimp only; rw [tSymLZero, hBl]⟩
        | succ i =>
          subst hHC; have hi1 : i + 1 < ns.length := hHd; have hi' : i < ns.length := Nat.lt_of_succ_lt hi1
          let v₀ := ns.getD i 0; let v₁ := ns.getD (i + 1) 0; obtain ⟨hv₀S, hv₀O⟩ := hMem hi'
          obtain ⟨hv₁S, hv₁O⟩ := hMem hi1; let Q2 := cfgEnter rq' v₀ v₀ (cfgDelete rq v₁ v₁ Q) hv₀S hv₀O
          have hm : HruMTr M Q [.delete rq v₁ v₁,
              .enter rq' v₀ v₀] Q2 := stepDelete hv₁S hv₁O <| stepEnter hv₀S hv₀O .refl
          let c := hCMI M eQ eA q q' (syms.getD (i + 1) M.blank) 1 0
          let xf : Fin (c.1 + 1) → ℕ := fun j => if j.val = 0 then v₀ else v₁
          have hH : (decCmd (hrRB M) c).Holds xf Q := decHolds.mpr fun t ht => by
            simp only [c, hCMI, mem3] at ht; rcases ht with rfl | rfl | rfl <;> rw [hM]
            exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨_, i + 1, rfl, hi1, rfl, rfl, rfl⟩),
                Or.inr (Or.inr (Or.inl ⟨rfl, i, hi1, rfl, rfl⟩))]
          have hm' : HruMTr M Q ((decCmd (hrRB M) c).body.map (PrimOp.map xf)) Q2 := by
            simpa [c, hCMI, CommandDescription.decode, OperationDescription.decode, PrimOp.map, xf, rq, rq'] using hm
          exact ⟨Q2, syms, i, hrStReach (by dsimp only [hrCmdsOf]; rw [hfn]; simp [c]) xf hH hm',
            hrStepMI hNd hPos hi1 hi' (by omega) hLen hS hO hM hm, by dsimp only; exact tSymLSucc (hLen ▸ hi1)⟩
private theorem hrFwdUns {M : FinTM Bool} (eQ : EQ M) (eA : EA M)
    (x : ℕ) (hAcc : M.Accepts (List.replicate x true)) : ¬ (hrSimIn M eQ eA x).Safe := by
  let _ : Inhabited M.State := ⟨M.initState⟩; let _ : Inhabited M.TapeSym := ⟨M.blank⟩
  have hdom : (StateTransition.eval (TM0.step M.stepFn) (TM0.init ((List.replicate x true).map M.inSym))).Dom := by
    simpa [FinTM.Accepts, TM0.eval] using hAcc
  obtain ⟨cEnd, hcEnd⟩ := Part.dom_iff_mem.mp hdom; obtain ⟨hReach, hHalt⟩ := StateTransition.mem_eval.mp hcEnd
  obtain ⟨hInv₀, hTape₀⟩ := hrInitInv M eQ eA x; have hInitCfg : TM0.init ((List.replicate x true).map M.inSym) =
      ⟨M.initState, tapeOfSyms (if x = 0 then [M.blank] else List.replicate x (M.inSym true)) 0⟩ := by
    dsimp only [TM0.init]; rw [hTape₀]; rfl
  have hReachSim : ∀ c, TM0.Reaches M.stepFn (TM0.init ((List.replicate x true).map M.inSym)) c → ∃ Q syms headIdx,
        ((hrSimIn M eQ eA x).system.lts (N := ℕ)).CanReach
          (decCfg (hrRB M) (hrInitD M eQ eA x)) Q ∧
        HruSimInv M eQ eA Q c.q syms headIdx ∧ c.Tape = tapeOfSyms syms headIdx := by
    intro c hc; induction hc with
    | refl => exact ⟨_, _, 0, .refl _ _, hInv₀, by rw [hInitCfg]⟩
    | @tail mid next _ hstep ih =>
      obtain ⟨Qmid, symsMid, headMid, hReachQ, hInvMid, hTapeMid⟩ := ih
      obtain ⟨Q', syms', head', hReachStep, hInv', hTape'⟩ := hrFwdStep rfl eQ eA hInvMid next (hTapeMid ▸ hstep)
      exact ⟨Q', syms', head', hReachQ.trans hReachStep, hInv', hTape'⟩
  obtain ⟨Qend, symsEnd, headEnd, hReachEnd, hInvEnd, hTapeEnd⟩ := hReachSim cEnd hReach
  rcases hInvEnd with ⟨nodes, _, hPos, hHead, hLen, hSubj, hObj, hMat⟩
  have hHeadSyms : headEnd < symsEnd.length := hLen ▸ hHead; dsimp only [TM0.step] at hHalt
  rw [hTapeEnd, tSymHead hHeadSyms, ← gdEq (d := M.blank) hHeadSyms] at hHalt
  have hNone : M.stepFn cEnd.q (symsEnd.getD headEnd M.blank) = none := by
    cases h : M.stepFn cEnd.q (symsEnd.getD headEnd M.blank) <;> simp_all
  let v := nodes.getD headEnd 0; let cmdD := hCH M eQ eA cEnd.q (symsEnd.getD headEnd M.blank)
  let cmd := decCmd (hrRB M) cmdD; have hcmdMem : cmd ∈ (hrSimIn M eQ eA x).system.commands :=
    mSysIff.mpr ⟨cEnd.q, symsEnd.getD headEnd M.blank, List.mem_map.mpr
      ⟨cmdD, by dsimp only [hrCmdsOf]; rw [hNone]; simp [cmdD, hCH], rfl⟩⟩
  have hHolds : cmd.Holds (fun _ => v) Qend := decHolds.mpr fun t ht => by
    simp only [cmdD, hCH, List.mem_cons, List.not_mem_nil, or_false] at ht; rcases ht with rfl | rfl <;> rw [hMat]
    exacts [Or.inl ⟨rfl, rfl, rfl⟩, Or.inr (Or.inl ⟨_, headEnd, rfl, hHead, rfl, rfl, rfl⟩)]
  let rleak := rM M (hrRB M); have hvS : v ∈ Qend.subjects := by rw [hSubj]; exact getDMem (d := 0) hHead
  have hvO : v ∈ Qend.objects := by rw [hObj]; exact getDMem (d := 0) hHead
  exact fun hSafe => hSafe ⟨Qend, hReachEnd, ⟨cmd, hcmdMem, fun _ => v, hHolds,
    [], .enter rleak ⟨0, by simp [cmd, CommandDescription.decode, cmdD, hCH]⟩
      ⟨0, by simp [cmd, CommandDescription.decode, cmdD, hCH]⟩, [], rfl, Qend,
    cfgEnter rleak v v Qend hvS hvO, .refl, pyEnter.mpr ⟨hvS, hvO, rfl⟩,
    v, v, hMat ▸ simMat_rLeak_notMem, mCfgEnt.mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩⟩
private theorem opDesc_map_ne_rLeak {M : FinTM Bool} {k : ℕ}
    {dOp : OperationDescription} {x : Fin (k + 1) → ℕ} {s o : ℕ} (h : dOp.1.val ≠ 0 ∨ dOp.2.1 < hrRB M) :
    (decOp (hrRB M) k dOp).map x ≠
      .enter (rM M (hrRB M)) s o := by
  rcases dOp with ⟨⟨tag, htag⟩, r, i, j⟩; dsimp only at h
  have hne : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 := by omega
  rcases hne with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [OperationDescription.decode, PrimOp.map]
  intro hr _ _; have hr_lt := h.resolve_left (by simp); have hval : (rM M r).val = (rM M (hrRB M)).val := by
    simpa using congrArg Fin.val hr
  rw [hruFin_val (Nat.le_of_lt hr_lt), hruFin_val (le_refl _)] at hval; exact absurd hval (Nat.ne_of_lt hr_lt)
private theorem hrCmdsRL {M : FinTM Bool} {eQ : EQ M}
    {eA : EA M} {q₀ : M.State} {a₀ : M.TapeSym} {d : CommandDescription} (hd : d ∈ hrCmdsOf M eQ eA q₀ a₀)
    {pre post : List (PrimOp (Fin (hrRB M + 1)) (Fin (d.1 + 1)))}
    {op : PrimOp (Fin (hrRB M + 1)) (Fin (d.1 + 1))} {x : Fin (d.1 + 1) → ℕ} {s o : ℕ}
    (hBody : (decCmd (hrRB M) d).body = pre ++ op :: post) (hOp : op.map x = .enter (rM M (hrRB M)) s o) :
    M.stepFn q₀ a₀ = none ∧ pre = [] := by
  dsimp only [hrCmdsOf] at hd; cases hfn : M.stepFn q₀ a₀ with
  | none =>
    rw [hfn, List.mem_singleton] at hd; subst hd
    simp only [hCH, CommandDescription.decode, OperationDescription.decode, List.map_cons, List.map_nil] at hBody
    cases pre with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ tail => injection hBody with _ htail; cases tail <;> cases htail
  | some p =>
    exfalso; rcases p with ⟨q', stmt⟩; rw [hfn] at hd
    have hqLt : iQ M eQ q' < hrRB M := by have := (eQ q').isLt; dsimp [iQ, hrRB]; omega
    have hbLt : iA M eA M.blank < hrRB M := by have := (eA M.blank).isLt; dsimp [iA, hrRB]; omega
    have hnLt : iN M < hrRB M := (by dsimp [iN, hrRB]; omega); have hleLt : iL M < hrRB M := by dsimp [iL, hrRB]; omega
    have hreLt : iR M < hrRB M := by dsimp [iR, hrRB]; omega
    have hBodyMem : op ∈ d.2.2.map (decOp (hrRB M) d.1) := by
      dsimp only [CommandDescription.decode] at hBody; rw [hBody]; simp
    obtain ⟨dOp, hdOpMem, rfl⟩ := List.mem_map.mp hBodyMem; have hdOpOk : dOp.1.val ≠ 0 ∨ dOp.2.1 < hrRB M := by
      cases stmt with
      | write b =>
        rw [List.mem_singleton] at hd; subst hd; have hb'Lt : iA M eA b < hrRB M := by
          have := (eA b).isLt; dsimp [iA, hrRB]; omega
        simp only [hCW, List.mem_cons, List.not_mem_nil, or_false] at hdOpMem
        rcases hdOpMem with rfl | rfl | rfl | rfl <;> simp [hqLt, hb'Lt]
      | move dir =>
        cases dir <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hd <;> rcases hd with rfl | rfl <;>
          simp only [hCMI, hCMB, List.mem_cons, List.not_mem_nil, or_false] at hdOpMem <;>
          rcases hdOpMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hqLt, hbLt, hnLt, hleLt, hreLt]
    exact opDesc_map_ne_rLeak (k := d.1) hdOpOk hOp
private theorem hrSimHead {M : FinTM Bool} {eQ : EQ M}
    {eA : EA M} {nodes : List ℕ} {q : M.State} {syms : List M.TapeSym}
    {headIdx : ℕ} (hNodup : nodes.Nodup) (hHead : headIdx < nodes.length) {q₀ : M.State} {a₀ : M.TapeSym} {s₀ : ℕ}
    (hQ : rM M (iQ M eQ q₀) ∈ simMat M eQ eA nodes q syms headIdx s₀ s₀)
    (hA : rM M (iA M eA a₀) ∈ simMat M eQ eA nodes q syms headIdx s₀ s₀) :
    q₀ = q ∧ a₀ = syms.getD headIdx M.blank ∧ s₀ = nodes.getD headIdx 0 := by
  have hDec := simMat_decode (M := M) (eQ := eQ) (eA := eA) (nodes := nodes) (q := q)
    (syms := syms) (headIdx := headIdx)
  obtain ⟨rfl, hs0, _⟩ := hDec.1 q₀ _ _ hQ; obtain ⟨i, hi, hsi, _, haEq⟩ := hDec.2.1 a₀ _ _ hA
  obtain rfl := nInj hNodup hi hHead (hsi.symm.trans hs0); exact ⟨rfl, haEq.symm, hs0⟩
private theorem hrDecHead {M : FinTM Bool} {eQ : EQ M} {eA : EA M}
    {nodes : List ℕ} {q q₀ : M.State} {syms : List M.TapeSym} {a₀ : M.TapeSym}
    {headIdx : ℕ} {d : CommandDescription} {xfn : Fin (d.1 + 1) → ℕ}
    {Q : HruCfg M} (hNodup : nodes.Nodup) (hHead : headIdx < nodes.length)
    (hMat : Q.matrix = simMat M eQ eA nodes q syms headIdx) (hHolds : (decCmd (hrRB M) d).Holds xfn Q) (idx : ℕ)
    (htQ : (iQ M eQ q₀, idx, idx) ∈ d.2.1) (htA : (iA M eA a₀, idx, idx) ∈ d.2.1) :
    q₀ = q ∧ a₀ = syms.getD headIdx M.blank ∧ xfn (Fin.ofNat (d.1 + 1) idx) = nodes.getD headIdx 0 :=
  hrSimHead hNodup hHead (hMat ▸ decCond htQ hHolds)
    (hMat ▸ decCond htA hHolds)
private theorem hrBwdUns {M : FinTM Bool} (eQ : EQ M) (eA : EA M)
    (x : ℕ) (hUnsafe : ¬ (hrSimIn M eQ eA x).Safe) : M.Accepts (List.replicate x true) := by
  let _ : Inhabited M.State := ⟨M.initState⟩; let _ : Inhabited M.TapeSym := ⟨M.blank⟩
  have hBlank : (default : M.TapeSym) = M.blank := rfl; simp only [SafetyInput.Safe, not_not] at hUnsafe
  obtain ⟨Qend, ⟨μs, hMtr⟩, hLeak⟩ := hUnsafe; obtain ⟨hInv₀, hTape₀⟩ := hrInitInv M eQ eA x
  let Q₀ := decCfg (hrRB M) (hrInitD M eQ eA x)
  let t₀ := tapeOfSyms (if x = 0 then [M.blank] else List.replicate x (M.inSym true)) 0
  have hInitCfg : TM0.init ((List.replicate x true).map M.inSym) = ⟨M.initState, t₀⟩ := by
    dsimp only [TM0.init, t₀]; rw [hTape₀]; rfl
  have hInvOfReach : ∀ μs (Q₁ Q₂ : HruCfg M), ((hrSimIn M eQ eA x).system.lts (N := ℕ)).MTr Q₁ μs Q₂ →
      (M.Accepts (List.replicate x true) ∨ ∃ cfg syms hi, TM0.Reaches M.stepFn
        (TM0.init ((List.replicate x true).map M.inSym)) cfg ∧ HruSimInv M eQ eA Q₁ cfg.q syms hi ∧ cfg.Tape =
            tapeOfSyms syms hi) →
      M.Accepts (List.replicate x true) ∨ ∃ cfg syms hi, TM0.Reaches M.stepFn
        (TM0.init ((List.replicate x true).map M.inSym)) cfg ∧ HruSimInv M eQ eA Q₂ cfg.q syms hi ∧ cfg.Tape =
            tapeOfSyms syms hi := by
    intro μs'; induction μs' with | nil => intro _ _ hm hB; cases hm; exact hB | cons a _ ih =>
    intro Q₁ Q₂ hm hB; cases hm with | stepL htr hmRest =>
    apply ih _ Q₂ hmRest; rcases hB with hA | ⟨cfg, syms, hi, hR, hInv, hT⟩; exact Or.inl hA
    rcases htr with ⟨haM, ⟨_, rfl⟩ | ⟨hH, hmB⟩⟩; exact Or.inr ⟨cfg, syms, hi, hR, hInv, hT⟩
    rcases hInv with ⟨ns, hNd, hPos, hHd, hLen, hS, hO, hM⟩; have hHS : hi < syms.length := hLen ▸ hHd
    have hDec := simMat_decode (M := M) (eQ := eQ) (eA := eA) (nodes := ns) (q := cfg.q) (syms := syms) (headIdx := hi)
    cases hfn : M.stepFn cfg.q (syms.getD hi M.blank) with
    | none => left; simpa [FinTM.Accepts, TM0.eval] using Part.dom_iff_mem.mpr ⟨cfg, StateTransition.mem_eval.mpr
        ⟨hR, by dsimp only [TM0.step]; rw [hT, tSymHead hHS, ← gdEq hHS, hfn]; rfl⟩⟩
    | some p =>
      rcases p with ⟨q', stmt⟩; obtain ⟨q₀, a₀, hcmd⟩ := mSysIff.mp (haM : a.1 ∈ (hrSimIn M eQ eA 0).system.commands)
      rcases List.mem_map.mp hcmd with ⟨d, hd, hdec⟩; obtain ⟨xfn, hH, hmB⟩ := cmdCastMtr hdec a.2 hH hmB
      dsimp only [hrCmdsOf] at hd; cases hfn₀ : M.stepFn q₀ a₀ with
      | none =>
        rw [hfn₀, List.mem_singleton] at hd; subst hd
        obtain ⟨rfl, rfl, _⟩ := hrDecHead (q₀ := q₀) (a₀ := a₀) hNd hHd hM hH 0 (by simp [hCH]) (by simp [hCH])
        rw [hfn] at hfn₀; cases hfn₀
      | some p₀ =>
        rcases p₀ with ⟨_, stmt₀⟩; rw [hfn₀] at hd; cases stmt₀ with
        | write b₀ =>
          rw [List.mem_singleton] at hd; subst hd; obtain ⟨rfl, rfl, hs0⟩ := hrDecHead (q₀ := q₀) (a₀ := a₀)
            hNd hHd hM hH 0 (by simp [hCW]) (by simp [hCW]); rw [hfn] at hfn₀; cases hfn₀
          simp only [hCW, CommandDescription.decode, OperationDescription.decode, PrimOp.map, List.map] at hmB
          change xfn (Fin.ofNat 1 0) = ns.getD hi 0 at hs0; rw [hs0] at hmB
          exact Or.inr ⟨_, syms.set hi b₀, hi, hR.tail (hrTmStep hT hHS hfn _ (tSymWrite hHS b₀)),
            hrStepW (b := b₀) (q' := q') hNd hPos hHd hLen hS hO hM hmB, rfl⟩
        | move dir₀ => cases dir₀ with
          | right =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl
            · obtain ⟨rfl, rfl, hs0⟩ := hrDecHead (q₀ := q₀) (a₀ := a₀)
                hNd hHd hM hH 0 (by simp [hCMI]) (by simp [hCMI]); rw [hfn] at hfn₀; cases hfn₀
              obtain ⟨j, hj, hsj, hoj⟩ := hDec.2.2.1 _ _ (hM ▸ decCond (t := (iN M, 0, 1)) (by simp [hCMI]) hH)
              have hj_eq : j = hi := nInj hNd (by omega) hHd (hsj.symm.trans hs0); rw [hj_eq] at hj hoj
              simp only [hCMI, CommandDescription.decode, OperationDescription.decode, PrimOp.map, List.map] at hmB
              change xfn (Fin.ofNat 2 0) = ns.getD hi 0 at hs0; change xfn (Fin.ofNat 2 1) = ns.getD (hi + 1) 0 at hoj
              rw [hs0, hoj] at hmB
              exact Or.inr ⟨_, syms, hi + 1, hR.tail (hrTmStep hT hHS hfn _ (tSymRLt (hLen ▸ hj))),
                hrStepMI (q' := q') hNd hPos hHd hj (by omega) hLen hS hO hM hmB, rfl⟩
            · obtain ⟨rfl, rfl, hs0⟩ := hrDecHead (q₀ := q₀) (a₀ := a₀)
                hNd hHd hM hH 0 (by simp [hCMB]) (by simp [hCMB]); rw [hfn] at hfn₀; cases hfn₀
              obtain ⟨hsEnd, _⟩ := hDec.2.2.2.2 _ _ (hM ▸ decCond (t := (iR M, 0, 0)) (by simp [hCMB]) hH)
              have hhd_eq : hi = ns.length - 1 := nInj hNd hHd (Nat.sub_lt hPos (by decide)) (hs0.symm.trans hsEnd)
              subst hhd_eq
              simp only [hCMB, CommandDescription.decode, OperationDescription.decode, PrimOp.map, List.map] at hmB
              change xfn (Fin.ofNat 2 0) = ns.getD (ns.length - 1) 0 at hs0; rw [hs0] at hmB
              have hml := tSymRLast (show ns.length - 1 + 1 = syms.length by rw [hLen]; omega)
              simp only [hBlank] at hml; rw [Nat.sub_add_cancel hPos] at hml
              exact Or.inr ⟨_, syms ++ [M.blank], ns.length, hR.tail (hrTmStep hT hHS hfn _ hml),
                hrStepRB (q' := q') hNd hPos hLen hS hO hM hmB, rfl⟩
          | left =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; rcases hd with rfl | rfl
            · obtain ⟨rfl, rfl, hs1⟩ := hrDecHead (q₀ := q₀) (a₀ := a₀)
                hNd hHd hM hH 1 (by simp [hCMI]) (by simp [hCMI]); rw [hfn] at hfn₀; cases hfn₀
              obtain ⟨j, hj, hsj, hoj⟩ := hDec.2.2.1 _ _ (hM ▸ decCond (t := (iN M, 0, 1)) (by simp [hCMI]) hH)
              have hhd_eq : hi = j + 1 := (nInj hNd hj hHd (hoj.symm.trans hs1)).symm; subst hhd_eq
              simp only [hCMI, CommandDescription.decode, OperationDescription.decode, PrimOp.map, List.map] at hmB
              change xfn (Fin.ofNat 2 1) = ns.getD (j + 1) 0 at hs1; change xfn (Fin.ofNat 2 0) = ns.getD j 0 at hsj
              rw [hs1, hsj] at hmB; exact Or.inr ⟨_, syms, j, hR.tail (hrTmStep hT hHS hfn _ (tSymLSucc (hLen ▸ hj))),
                hrStepMI (q' := q') hNd hPos hj (Nat.lt_of_succ_lt hj) (by omega) hLen hS hO hM hmB, rfl⟩
            · obtain ⟨rfl, rfl, hs0⟩ := hrDecHead (q₀ := q₀) (a₀ := a₀)
                hNd hHd hM hH 0 (by simp [hCMB]) (by simp [hCMB]); rw [hfn] at hfn₀; cases hfn₀
              obtain ⟨hsEnd, _⟩ := hDec.2.2.2.1 _ _ (hM ▸ decCond (t := (iL M, 0, 0)) (by simp [hCMB]) hH)
              have hhd_eq : hi = 0 := nInj hNd hHd hPos (hs0.symm.trans hsEnd); subst hhd_eq
              simp only [hCMB, CommandDescription.decode, OperationDescription.decode, PrimOp.map, List.map] at hmB
              change xfn (Fin.ofNat 2 0) = ns.getD 0 0 at hs0; rw [hs0] at hmB
              exact Or.inr ⟨_, M.blank :: syms, 0, hR.tail (hrTmStep hT hHS hfn _ (by
                  dsimp only; rw [tSymLZero, hBlank]; rfl)),
                hrStepLB (q' := q') hNd hPos hLen hS hO hM hmB, rfl⟩
  have hEnd := hInvOfReach μs Q₀ Qend hMtr (Or.inr ⟨⟨M.initState, t₀⟩, _, 0, by rw [hInitCfg]; exact .refl, hInv₀, rfl⟩)
  rcases hEnd with hA | ⟨cfg, syms, hi, hR, hInv, hT⟩; exact hA
  rcases hLeak with ⟨α, hαM, xfn, hH, pre, op, post, hBody, Q₁, Q₂, hPreMtr, hOpY, s, o, hNot, hMem⟩
  obtain ⟨q₀, a₀, hcmd⟩ := mSysIff.mp (hαM : α ∈ (hrSimIn M eQ eA 0).system.commands)
  rcases List.mem_map.mp hcmd with ⟨d, hd, hdec⟩
  have hLeakCmd : α.Leaks (rM M (hrRB M)) Qend := ⟨xfn, hH, pre, op, post, hBody, Q₁, Q₂, hPreMtr, hOpY, s, o, hNot,
      hMem⟩
  rw [← hdec] at hLeakCmd
  rcases hLeakCmd with ⟨xfn', hH', pre', op', post', hBody', Q₁', Q₂', hPreMtr', hOpY', s', o', hNot', hMem'⟩
  obtain ⟨hNone₀, hPreNil⟩ := hrCmdsRL hd hBody' (PrimOp.Yields.eq_enter_of_notMem_of_mem hOpY' hNot' hMem')
  subst hPreNil; cases hPreMtr'; dsimp only [hrCmdsOf] at hd; rw [hNone₀, List.mem_singleton] at hd; subst hd
  rcases hInv with ⟨ns, hNd, hPos, hHd, hLen, _, _, hM⟩
  obtain ⟨rfl, rfl, _⟩ := hrSimHead hNd hHd (hM ▸ decCond (t := (iQ M eQ q₀, 0, 0))
    (by simp [hCH]) hH') (hM ▸ decCond (t := (iA M eA a₀, 0, 0)) (by simp [hCH]) hH')
  have hHS : hi < syms.length := hLen ▸ hHd; simpa [FinTM.Accepts, TM0.eval] using Part.dom_iff_mem.mpr ⟨cfg,
    StateTransition.mem_eval.mpr ⟨hR, by dsimp only [TM0.step]; rw [hT, tSymHead hHS, ← gdEq hHS, hNone₀]; rfl⟩⟩
end HRUSimulation
/-- **HRU '76 Safety Undecidability (Discharge of `HRUSafetyUndecidabilityWanted.lean` L93):**
No multi-stack Turing machine (`TM2Decidable`) decides `SafetyInput.Safe`. -/
theorem not_tm2Decidable_safety : ¬ TM2Decidable SafetyInput.Safe := by
  intro hDec; have hCompSafe : ComputablePred SafetyInput.Safe := computablePred_of_tm2Decidable hDec
  obtain ⟨instDec, hDecSafe⟩ := hCompSafe; let L_K : Set (List Bool) := {w : List Bool | w.length ∈ PNP.Rice53.K}
  have hRE_LK : REPred (fun w : List Bool => w ∈ L_K) := PNP.Rice53.K_isRE.comp Primrec.list_length.to_comp
  obtain ⟨M_K, hMK⟩ := PNP.Post43.re_to_finTM hRE_LK; let eQ := Fintype.equivFin M_K.State
  let eA := Fintype.equivFin M_K.TapeSym; let comp : ℕ → SafetyInput := hrSimIn M_K eQ eA
  have hCompRed : Computable comp := (primrec_hruSimSafetyInput M_K eQ eA).to_comp
  have hIff : ∀ x : ℕ, x ∈ PNP.Rice53.K ↔ ¬ (comp x).Safe := fun x => by
    have hx : x ∈ PNP.Rice53.K ↔ M_K.Accepts (List.replicate x true) := by simpa [L_K] using hMK (List.replicate x true)
    exact hx.trans ⟨hrFwdUns eQ eA x, hrBwdUns eQ eA x⟩
  have hSafeComp : ComputablePred fun x : ℕ => (comp x).Safe :=
    @Computable.computablePred ℕ _ (fun x => (comp x).Safe) (fun x => instDec (comp x)) (hDecSafe.comp hCompRed)
  exact PNP.Rice53.K_not_computable (hSafeComp.not.of_eq fun x => (hIff x).symm)

/-! ## Section 3: Mono-Operational Decidability & Finite-Domain `EnterOnly` `NP`-Completeness -/
section HRUVariants
open PNP.Fortune79 PNP.GJS76PlanarAndDegreeGraphCore
private abbrev EoCfg (k : ℕ) := Configuration (Fin (k + 1)) ℕ
private abbrev EoMTr (k : ℕ) := (PrimOp.lts (R := Fin (k + 1)) (N := ℕ)).MTr
private abbrev CfgN (R : Type*) := Configuration R ℕ
private abbrev RchN {R : Type*} (ps : ProtectionSystem R) := (ps.lts (N := ℕ)).CanReach
/-- Predicate characterizing mono-operational HRU protection systems (each command body has `≤ 1` op). -/
def IsMonoOperational {R : Type*} (ps : ProtectionSystem R) : Prop := ∀ α ∈ ps.commands, α.body.length ≤ 1
/-- Boolean check deciding mono-operationality of a `SafetyInput`. -/
def SafetyInput.isMonoOp (d : SafetyInput) : Bool := d.2.1.all fun c => decide (c.2.2.length ≤ 1)
/-- `SafetyInput.isMonoOp = true` holds iff `d.system` is mono-operational. -/
theorem SafetyInput.isMonoOp_iff (d : SafetyInput) : d.isMonoOp = true ↔ IsMonoOperational d.system := by
  simp only [SafetyInput.isMonoOp, IsMonoOperational, SafetyInput.system, lmtf, List.mem_map,
    List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h _ hα => by rcases hα with ⟨c, hc, rfl⟩; simpa [CommandDescription.decode] using h c hc,
    fun h c hc => by simpa [CommandDescription.decode] using h _ ⟨c, hc, rfl⟩⟩
private def cCO {R : Type*} (o : ℕ) (Q : CfgN R) : CfgN R where
  subjects := Q.subjects; objects := insert o Q.objects; objects_finite := Q.objects_finite.insert o
  subjects_subset_objects := Q.sso.trans (Set.subset_insert o Q.objects)
  matrix s₁ o₁ := if o₁ = o then ∅ else Q.matrix s₁ o₁
  mem_of_mem_matrix {s₁ o₁ _} hr := by
    by_cases ho : o₁ = o; simp [ho] at hr; simp only [ho, ↓reduceIte] at hr
    exact ⟨(Q.mem_of_mem_matrix hr).1, Set.mem_insert_of_mem _ (Q.mem_of_mem_matrix hr).2⟩
private theorem pyCO {R : Type*} {o : ℕ} {Q Q' : CfgN R} :
    (PrimOp.createObject o).Yields Q Q' ↔ o ∉ Q.objects ∧ Q' = cCO o Q := by
  constructor
  · rintro ⟨hf, hS, hO, hold, hcol⟩; refine ⟨hf, Configuration.ext hS hO ?_⟩; funext s₁ o₁
    by_cases ho : o₁ = o
    · subst ho; by_cases hs₁ : s₁ ∈ Q'.subjects; simp [cCO, hcol s₁ hs₁]
      simp only [cCO, ↓reduceIte]; ext r; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun hr => hs₁ (Q'.mem_of_mem_matrix hr).1
    · by_cases hm : s₁ ∈ Q.subjects ∧ o₁ ∈ Q.objects; simp [cCO, ho, hold s₁ hm.1 o₁ hm.2]
      have hnot : ¬ (s₁ ∈ Q'.subjects ∧ o₁ ∈ Q'.objects) := by
        rw [hS, hO]; rintro ⟨hs₁', ho₁'⟩; exact hm ⟨hs₁', (mIns.mp ho₁').resolve_left ho⟩
      simp only [cCO, ho, ↓reduceIte]; ext r
      exact ⟨fun hr => absurd (Q'.mem_of_mem_matrix hr) hnot, fun hr => absurd (Q.mem_of_mem_matrix hr) hm⟩
  · rintro ⟨hf, rfl⟩; refine ⟨hf, rfl, rfl, fun s₁ _ o₁ ho₁ => ?_, fun _ _ => by simp [cCO]⟩
    simp [cCO, show o₁ ≠ o from fun h => hf (h ▸ ho₁)]
private noncomputable def fresh2 {R : Type*} (Q₀ : CfgN R) :
    { p : ℕ × ℕ // p.1 ∉ Q₀.objects ∧ p.2 ∉ Q₀.objects ∧ p.1 ≠ p.2 } := by
  classical
  let m := Q₀.objects_finite.toFinset.sup id
  have hm : ∀ v ∈ Q₀.objects, v ≤ m := fun _ hv => Finset.le_sup (f := id) (Q₀.objects_finite.mem_toFinset.mpr hv)
  exact ⟨(m + 1, m + 2), fun h => by have := hm _ h; omega, fun h => by have := hm _ h; omega, by omega⟩
private theorem flt_card_le {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hpq : ∀ x ∈ s, P x → Q x) : (s.filter P).card ≤ (s.filter Q).card :=
  Finset.card_le_card fun x hx => by simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, hpq x hx.1 hx.2⟩
private theorem flt_card_lt {α : Type*} (s : Finset α) (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] (hpq : ∀ x ∈ s, P x → Q x)
    (hex : ∃ x ∈ s, Q x ∧ ¬ P x) : (s.filter P).card < (s.filter Q).card := by
  obtain ⟨x, hx, hqx, hnpx⟩ := hex; exact Finset.card_lt_card
    ⟨fun y hy => by simp only [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hpq y hy.1 hy.2⟩,
     fun h => hnpx (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hx, hqx⟩))).2⟩
/-- Finite-domain closure specification for a mono-operational HRU system over `Q₀.objects ∪ {s*, o*}`. -/
def MonoOpClosed {R : Type*} (ps : ProtectionSystem R) (sₛ oₛ : ℕ) (Q₀ Q : CfgN R) : Prop :=
  (ps.lts (N := ℕ)).CanReach Q₀ Q ∧ Q.subjects ⊆ Q₀.objects ∪ {sₛ} ∧
  Q.objects ⊆ Q₀.objects ∪ {sₛ, oₛ} ∧ (sₛ ∈ Q.objects → sₛ ∈ Q.subjects) ∧
  (∀ v ∈ Q₀.objects, (v ∈ Q.subjects ↔ v ∈ Q₀.subjects) ∧ v ∈ Q.objects) ∧
  (∀ s o r, r ∈ Q₀.matrix s o → r ∈ Q.matrix s o) ∧
  (∀ u v r, r ∉ Q₀.matrix u v → r ∈ Q.matrix u v → ∃ Q', (ps.lts (N := ℕ)).CanReach Q₀ Q' ∧
    Q'.subjects ⊆ Q₀.objects ∪ {sₛ, oₛ} ∧ Q'.objects ⊆ Q₀.objects ∪ {sₛ, oₛ} ∧ ps.Leaks r Q') ∧
  (∀ α ∈ ps.commands, ∀ i, α.body = [.createSubject i] →
    (∀ t ∈ α.condition, t.2.1 ≠ i ∧ t.2.2 ≠ i) → (∃ x : Fin α.arity → ℕ, α.Holds x Q) → sₛ ∈ Q.objects) ∧
  (∀ α ∈ ps.commands, ∀ i, α.body = [.createObject i] →
    (∀ t ∈ α.condition, t.2.1 ≠ i ∧ t.2.2 ≠ i) → (∃ x : Fin α.arity → ℕ, α.Holds x Q) → oₛ ∈ Q.objects) ∧
  (∀ α ∈ ps.commands, ∀ r i j, α.body = [.enter r i j] → ∀ x : Fin α.arity → ℕ,
    α.Holds x Q → x i ∈ Q.subjects → x j ∈ Q.objects → r ∈ Q.matrix (x i) (x j))
private theorem monoOp_closed {R : Type*} [DecidableEq R] (ps : ProtectionSystem R) (Q₀ : CfgN R) {sₓ oₓ : ℕ}
    (hs₀ : sₓ ∉ Q₀.objects) (_ho₀ : oₓ ∉ Q₀.objects) (hne : sₓ ≠ oₓ) : ∃ Q, MonoOpClosed ps sₓ oₓ Q₀ Q := by
  classical
  let V₀ : Finset ℕ := Q₀.objects_finite.toFinset ∪ {sₓ, oₓ}
  let psR : Finset R := ps.commands.biUnion fun α =>
    (α.body.filterMap fun | .enter r _ _ => some r | _ => none).toFinset
  let E₀ := V₀ ×ˢ V₀ ×ˢ psR; let matF (Q : CfgN R) := E₀.filter fun p => p.2.2 ∈ Q.matrix p.1 p.2.1
  let meas (Q : CfgN R) : ℕ := (V₀.filter (· ∈ Q.subjects)).card + (V₀.filter (· ∈ Q.objects)).card + (matF Q).card
  let maxM := V₀.card + V₀.card + E₀.card; have hMax : ∀ Q, meas Q ≤ maxM := fun Q =>
    Nat.add_le_add (Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)) (Finset.card_filter_le _ _)
  have hInd : ∀ k (Q : CfgN R), RchN ps Q₀ Q → Q.subjects ⊆ Q₀.objects ∪ {sₓ} → Q.objects ⊆ Q₀.objects ∪ {sₓ, oₓ} →
      (sₓ ∈ Q.objects → sₓ ∈ Q.subjects) → (∀ v ∈ Q₀.objects, (v ∈ Q.subjects ↔ v ∈ Q₀.subjects) ∧ v ∈ Q.objects) →
      (∀ s o r, r ∈ Q₀.matrix s o → r ∈ Q.matrix s o) →
      (∀ u v r, r ∉ Q₀.matrix u v → r ∈ Q.matrix u v → ∃ Q', RchN ps Q₀ Q' ∧ Q'.subjects ⊆ Q₀.objects ∪ {sₓ, oₓ} ∧
          Q'.objects ⊆ Q₀.objects ∪ {sₓ,
              oₓ} ∧ ps.Leaks r Q') → maxM - meas Q ≤ k → ∃ Q', MonoOpClosed ps sₓ oₓ Q₀ Q' := by
    intro k; induction k with
    | zero =>
      intro Q hR hS hO hSS hK hM hLk _; have h1 := Finset.card_filter_le V₀ (· ∈ Q.subjects)
      have h2 := Finset.card_filter_le V₀ (· ∈ Q.objects)
      have h3 : (matF Q).card ≤ E₀.card := Finset.card_filter_le _ _; dsimp only [matF] at h3
      have hFull : meas Q = maxM := (by have := hMax Q; omega); dsimp only [meas, maxM, matF] at hFull
      have hEqO : V₀.filter (· ∈ Q.objects) = V₀ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hEqM : matF Q = E₀ := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by dsimp only [matF]; omega)
      have hsV₀ : sₓ ∈ V₀ := fmuR (Finset.mem_insert_self _ _)
      have hoV₀ : oₓ ∈ V₀ := fmuR (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); rw [← hEqO] at hsV₀ hoV₀
      refine ⟨Q, hR, hS, hO, hSS, hK, hM, hLk, fun _ _ _ _ _ _ => (Finset.mem_filter.mp hsV₀).2,
        fun _ _ _ _ _ _ => (Finset.mem_filter.mp hoV₀).2, fun α hα r i j hB x _ hxs hxo => ?_⟩
      have hxV : x i ∈ V₀ := by rcases hS hxs with h | rfl <;> simp [V₀, Q₀.objects_finite.mem_toFinset, *]
      have hoV : x j ∈ V₀ := by rcases hO hxo with h | rfl | rfl <;> simp [V₀, Q₀.objects_finite.mem_toFinset, *]
      have hm : (x i, x j, r) ∈ E₀ := Finset.mem_product.mpr ⟨hxV, Finset.mem_product.mpr ⟨hoV,
        Finset.mem_biUnion.mpr ⟨α, hα, lmtf.mpr (List.mem_filterMap.mpr ⟨.enter r i j, by simp [hB]⟩)⟩⟩⟩
      rw [← hEqM] at hm; exact (Finset.mem_filter.mp hm).2
    | succ k ih =>
      intro Q hR hS hO hSS hK hM hLk hk
      by_cases hCE : ∃ α ∈ ps.commands, ∃ r i j, α.body = [.enter r i j] ∧ ∃ x : Fin α.arity → ℕ,
          α.Holds x Q ∧ x i ∈ Q.subjects ∧ x j ∈ Q.objects ∧ r ∉ Q.matrix (x i) (x j)
      · rcases hCE with ⟨α, hα, r, i, j, hB, x, hx, hxs, hxo, hNot⟩; let Q' := cfgEnter r (x i) (x j) Q hxs hxo
        have hStep : (ps.lts (N := ℕ)).Tr Q ⟨α, x⟩ Q' :=
          ⟨hα, Or.inr ⟨hx, by rw [hB]; exact .stepL (pyEnter.mpr ⟨hxs, hxo, rfl⟩) .refl⟩⟩
        have hxV : x i ∈ V₀ := by rcases hS hxs with h | rfl <;> simp [V₀, Q₀.objects_finite.mem_toFinset, *]
        have hoV : x j ∈ V₀ := by rcases hO hxo with h | rfl | rfl <;> simp [V₀, Q₀.objects_finite.mem_toFinset, *]
        have h3 := flt_card_lt E₀ (fun p => p.2.2 ∈ Q.matrix p.1 p.2.1) (fun p => p.2.2 ∈ Q'.matrix p.1 p.2.1)
          (fun _ _ h => mCfgEnt.mpr (Or.inr h)) ⟨(x i, x j, r), Finset.mem_product.mpr ⟨hxV,
            Finset.mem_product.mpr ⟨hoV, Finset.mem_biUnion.mpr ⟨α, hα, by simp [hB]⟩⟩⟩,
          mCfgEnt.mpr (Or.inl ⟨rfl, rfl, rfl⟩), hNot⟩
        have hMeas : meas Q < meas Q' := by
          have hS' : (V₀.filter (· ∈ Q'.subjects)).card = (V₀.filter (· ∈ Q.subjects)).card := rfl
          have hO' : (V₀.filter (· ∈ Q'.objects)).card = (V₀.filter (· ∈ Q.objects)).card := rfl
          dsimp only [meas, matF]; rw [hS', hO']; omega
        refine ih Q' (hR.trans ⟨[⟨α, x⟩], .stepL hStep .refl⟩) hS hO hSS hK
          (fun s o r' h => mCfgEnt.mpr (Or.inr (hM s o r' h))) (fun u v r' hr0 hr' => ?_) (by omega)
        rcases mCfgEnt.mp hr' with ⟨rfl, rfl, rfl⟩ | hOld
        exacts [⟨Q, hR, hS.trans (fun _ h => h.elim Or.inl fun e => Or.inr (Or.inl e)), hO, α, hα, x, hx, [],
          .enter r' i j, [], hB, Q, Q', .refl, pyEnter.mpr ⟨hxs, hxo, rfl⟩,
          x i, x j, hNot, mCfgEnt.mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩, hLk u v r' hr0 hOld]
      by_cases hCS : sₓ ∉ Q.objects ∧ ∃ α ∈ ps.commands, ∃ i, α.body = [.createSubject i] ∧
          (∀ t ∈ α.condition, t.2.1 ≠ i ∧ t.2.2 ≠ i) ∧ ∃ x : Fin α.arity → ℕ, α.Holds x Q
      · obtain ⟨hsNot, α, hα, i, hB, hNC, x, hx⟩ := hCS; let x' := fun m => if m = i then sₓ else x m
        have hx' : α.Holds x' Q := fun t ht => by obtain ⟨h1, h2⟩ := hNC t ht; simpa [x', h1, h2] using hx t ht
        let Q' := cCS sₓ Q; have hStep : (ps.lts (N := ℕ)).Tr Q ⟨α, x'⟩ Q' := ⟨hα, Or.inr ⟨hx',
          by rw [show α.body.map (PrimOp.map x') = [.createSubject sₓ] by rw [hB]; simp [x', PrimOp.map]]
             exact .stepL (pyCS.mpr ⟨hsNot, rfl⟩) .refl⟩⟩
        have hMPr : ∀ {s o r}, r ∈ Q.matrix s o → r ∈ Q'.matrix s o := fun {s o r} hp => by
          have hm := Q.mem_of_mem_matrix hp; exact mCfgCS.mpr ⟨fun h => h.elim (fun h1 => hsNot (Q.sso (h1 ▸ hm.1)))
            (fun h2 => hsNot (h2 ▸ hm.2)), hp⟩
        have h1 := flt_card_le V₀ (· ∈ Q.subjects) (· ∈ Q'.subjects) fun _ _ => Set.mem_insert_of_mem _
        have h2 := flt_card_lt V₀ (· ∈ Q.objects) (· ∈ Q'.objects) (fun _ _ => Set.mem_insert_of_mem _) ⟨sₓ,
          fmuR (Finset.mem_insert_self _ _), Set.mem_insert _ _, hsNot⟩
        have h3 : (matF Q).card ≤ (matF Q').card := flt_card_le E₀ _ _ fun _ _ hp => hMPr hp
        have hMeas : meas Q < meas Q' := by dsimp only [meas]; omega
        refine ih Q' (hR.trans ⟨[⟨α, x'⟩], .stepL hStep .refl⟩)
          (fun _ hv => (mIns.mp hv).elim Or.inr fun h => hS h)
          (fun _ hv => (mIns.mp hv).elim (fun e => Or.inr (Or.inl e)) fun h => hO h) (fun _ => Set.mem_insert _ _)
          (fun v hv₀ => ⟨⟨fun hvs => (mIns.mp hvs).elim (fun e => absurd (e ▸ hv₀) hs₀) (hK v hv₀).1.mp,
            fun hvs => Set.mem_insert_of_mem _ ((hK v hv₀).1.mpr hvs)⟩, Set.mem_insert_of_mem _ (hK v hv₀).2⟩)
          (fun _ _ _ h => hMPr (hM _ _ _ h)) (fun u v r' hr0 hr' => hLk u v r' hr0 (mCfgCS.mp hr').2) (by omega)
      by_cases hCO : oₓ ∉ Q.objects ∧ ∃ α ∈ ps.commands, ∃ i, α.body = [.createObject i] ∧
          (∀ t ∈ α.condition, t.2.1 ≠ i ∧ t.2.2 ≠ i) ∧ ∃ x : Fin α.arity → ℕ, α.Holds x Q
      · obtain ⟨hoNot, α, hα, i, hB, hNC, x, hx⟩ := hCO; let x' := fun m => if m = i then oₓ else x m
        have hx' : α.Holds x' Q := fun t ht => by obtain ⟨h1, h2⟩ := hNC t ht; simpa [x', h1, h2] using hx t ht
        let Q' := cCO oₓ Q; have hStep : (ps.lts (N := ℕ)).Tr Q ⟨α, x'⟩ Q' := ⟨hα, Or.inr ⟨hx',
          by rw [show α.body.map (PrimOp.map x') = [.createObject oₓ] by rw [hB]; simp [x', PrimOp.map]]
             exact .stepL (pyCO.mpr ⟨hoNot, rfl⟩) .refl⟩⟩
        have hMPr : ∀ {s o r}, r ∈ Q.matrix s o → r ∈ Q'.matrix s o := fun {s o r} hp => by
          have hm := Q.mem_of_mem_matrix hp; dsimp only [Q', cCO]; split_ifs with ho
          exact absurd (ho ▸ hm.2) hoNot; exact hp
        have h1 := flt_card_le V₀ (· ∈ Q.subjects) (· ∈ Q'.subjects) fun _ _ h => h
        have h2 := flt_card_lt V₀ (· ∈ Q.objects) (· ∈ Q'.objects) (fun _ _ => Set.mem_insert_of_mem _) ⟨oₓ,
          fmuR (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), Set.mem_insert _ _, hoNot⟩
        have h3 : (matF Q).card ≤ (matF Q').card := flt_card_le E₀ _ _ fun _ _ hp => hMPr hp
        have hMeas : meas Q < meas Q' := by dsimp only [meas]; omega
        refine ih Q' (hR.trans ⟨[⟨α, x'⟩], .stepL hStep .refl⟩) hS
          (fun _ hv => (mIns.mp hv).elim (fun e => Or.inr (Or.inr e)) fun h => hO h)
          (fun hs => (mIns.mp hs).elim (fun h => absurd h hne) hSS)
          (fun v hv₀ => ⟨(hK v hv₀).1, Set.mem_insert_of_mem _ (hK v hv₀).2⟩) (fun _ _ _ h => hMPr (hM _ _ _ h))
          (fun u v r' hr0 hr' => by
              dsimp only [Q', cCO] at hr'; split_ifs at hr'; exact False.elim hr'; exact hLk u v r' hr0 hr')
          (by omega)
      · exact ⟨Q, hR, hS, hO, hSS, hK, hM, hLk,
          fun _ hα i hB hNC hx => by_contra fun h => hCS ⟨h, _, hα, i, hB, hNC, hx⟩,
          fun _ hα i hB hNC hx => by_contra fun h => hCO ⟨h, _, hα, i, hB, hNC, hx⟩,
          fun _ hα r i j hB x hx hxs hxo => by_contra fun h => hCE ⟨_, hα, r, i, j, hB, x, hx, hxs, hxo, h⟩⟩
  exact hInd maxM Q₀ (.refl _ _) (Q₀.sso.trans Set.subset_union_left) Set.subset_union_left
    (fun h => absurd h hs₀) (fun _ hv => ⟨Iff.rfl, hv⟩) (fun _ _ _ h => h) (fun _ _ _ hn hr => absurd hr hn) (by omega)
open Classical in
private def MonoReachInv {R : Type*} (ps : ProtectionSystem R) (sₛ oₛ : ℕ)
    (Q₀ Qₛ : CfgN R) (kp : Set ℕ) (Q : CfgN R) : Prop :=
  kp ⊆ Q₀.objects ∧ kp ⊆ Q.objects ∧ (∀ v ∈ kp, v ∈ Q.subjects ↔ v ∈ Q₀.subjects) ∧
  ((∃ v ∈ Q.subjects, v ∉ kp) → sₛ ∈ Qₛ.subjects) ∧ ((∃ v ∈ Q.objects, v ∉ kp ∧ v ∉ Q.subjects) → oₛ ∈ Qₛ.objects) ∧
  (∀ s o r, r ∈ Q.matrix s o → r ∈ Qₛ.matrix (if s ∈ kp then s else sₛ)
    (if o ∈ kp then o else if o ∈ Q.subjects then sₛ else oₛ)) ∧
  (∀ u ∈ kp, ∀ v ∈ kp, ∀ r, r ∈ Q₀.matrix u v → r ∉ Q.matrix u v → ∃ β ∈ ps.commands, ∃ a b,
    β.body = [.delete r a b] ∧ ∃ y : Fin β.arity → ℕ, β.Holds y Qₛ ∧ y a = u ∧ y b = v)
private theorem monoOp_step {R : Type*} {ps : ProtectionSystem R} (hMono : IsMonoOperational ps) {sₓ oₓ : ℕ}
    {Q₀ Qₛ Q₁ Q₂ : CfgN R} (hCl : MonoOpClosed ps sₓ oₓ Q₀ Qₛ) (a : Σ α : Command R, Fin α.arity → ℕ)
    (htr : (ps.lts (N := ℕ)).Tr Q₁ a Q₂) {kp : Set ℕ} (hInv : MonoReachInv ps sₓ oₓ Q₀ Qₛ kp Q₁) :
    ∃ kp', MonoReachInv ps sₓ oₓ Q₀ Qₛ kp' Q₂ := by
  classical
  rcases htr with ⟨hα, ⟨_, rfl⟩ | ⟨hHolds, hBody⟩⟩; exact ⟨kp, hInv⟩
  rcases hInv with ⟨hk0, hkQ, hkS, hExS, hExO, hMat, hDel⟩; rcases hCl with ⟨_, _, _, hSS, hK0, _, _, hCS, hCO, hEnt⟩
  let φ (k : Set ℕ) (Q : CfgN R) (v : ℕ) := if v ∈ k then v else if v ∈ Q.subjects then sₓ else oₓ
  have hHφ : ∀ α' ∈ ps.commands, ∀ (x' : Fin α'.arity → ℕ), α'.Holds x' Q₁ → α'.Holds (φ kp Q₁ ∘ x') Qₛ :=
    fun _ _ x' hx' t ht => by
      have ht1 := hx' t ht; have hm := Q₁.mem_of_mem_matrix ht1; simpa [φ, Q₁.sso hm.1, hm.1] using hMat _ _ _ ht1
  have hφS : ∀ v ∈ Q₁.subjects, φ kp Q₁ v ∈ Qₛ.subjects := fun v hv => by
    dsimp only [φ]; by_cases hvk : v ∈ kp; simp only [hvk, ↓reduceIte]
    exact (hK0 v (hk0 hvk)).1.mpr ((hkS v hvk).mp hv)
    simp only [hvk, hv, ↓reduceIte]; exact hExS ⟨v, hv, hvk⟩
  have hφO : ∀ v ∈ Q₁.objects, φ kp Q₁ v ∈ Qₛ.objects := fun v hv => by
    dsimp only [φ]; by_cases hvk : v ∈ kp; simp only [hvk, ↓reduceIte]; exact (hK0 v (hk0 hvk)).2
    by_cases hvs : v ∈ Q₁.subjects; simp only [hvk, hvs, ↓reduceIte]; exact Qₛ.sso (hExS ⟨v, hvs, hvk⟩)
    simp only [hvk, hvs, ↓reduceIte]; exact hExO ⟨v, hv, hvk, hvs⟩
  have hNC : ∀ {i : Fin a.1.arity}, a.2 i ∉ Q₁.objects → ∀ t ∈ a.1.condition, t.2.1 ≠ i ∧ t.2.2 ≠ i := fun hf t ht => by
    have hm := Q₁.mem_of_mem_matrix (hHolds t ht); exact ⟨fun h => hf (Q₁.sso (h ▸ hm.1)), fun h => hf (h ▸ hm.2)⟩
  have hLen := hMono a.1 hα; cases hb : a.1.body with
  | nil => rw [hb, List.map_nil] at hBody; cases hBody; exact ⟨kp, hk0, hkQ, hkS, hExS, hExO, hMat, hDel⟩
  | cons op ops =>
    cases ops with | cons _ _ => rw [hb] at hLen; simp at hLen | nil =>
    rw [hb, List.map_cons, List.map_nil] at hBody; cases hBody with | stepL hOpY hNil => cases hNil; cases op with
    | enter r i j =>
      dsimp only [PrimOp.map] at hOpY; obtain ⟨hiS, hjO, hS2, hO2, hCell, hRest⟩ := hOpY
      have hR := hEnt a.1 hα r i j hb _ (hHφ a.1 hα a.2 hHolds) (hφS _ hiS) (hφO _ hjO)
      refine ⟨kp, hk0, hO2 ▸ hkQ, fun v hv => hS2 ▸ hkS v hv, fun ⟨v, h1, h2⟩ => hExS ⟨v, hS2 ▸ h1, h2⟩,
        fun ⟨v, h1, h2, h3⟩ => hExO ⟨v, hO2 ▸ h1, h2, hS2 ▸ h3⟩, fun s o r' hr => ?_, fun u hu v hv r' hr0 hnot => ?_⟩
      · by_cases hso : (s, o) = (a.2 i, a.2 j); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hso; rw [hCell, mIns] at hr
        rcases hr with rfl | hr1; rw [hS2]; simpa [φ, hiS] using hR; simpa [hS2] using hMat _ _ _ hr1
        simpa [hS2] using hMat s o r' (hRest s o hso ▸ hr)
      · by_cases hso : (u, v) = (a.2 i, a.2 j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hso
          exact hDel _ hu _ hv r' hr0 fun hr1 => hnot (hCell ▸ Set.mem_insert_of_mem _ hr1)
        · exact hDel u hu v hv r' hr0 fun hr1 => hnot (hRest u v hso ▸ hr1)
    | delete r i j =>
      dsimp only [PrimOp.map] at hOpY; obtain ⟨_, _, hS2, hO2, hCell, hRest⟩ := hOpY
      refine ⟨kp, hk0, hO2 ▸ hkQ, fun v hv => hS2 ▸ hkS v hv, fun ⟨v, h1, h2⟩ => hExS ⟨v, hS2 ▸ h1, h2⟩,
        fun ⟨v, h1, h2, h3⟩ => hExO ⟨v, hO2 ▸ h1, h2, hS2 ▸ h3⟩, fun s o r' hr => ?_, fun u hu v hv r' hr0 hnot => ?_⟩
      · by_cases hso : (s, o) = (a.2 i, a.2 j); obtain ⟨rfl, rfl⟩ := Prod.mk.inj hso; rw [hCell] at hr
        simpa [hS2] using hMat _ _ _ hr.1; simpa [hS2] using hMat s o r' (hRest s o hso ▸ hr)
      · by_cases hso : (u, v) = (a.2 i, a.2 j)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hso; rw [hCell] at hnot; by_cases hrr : r' = r
          · subst hrr; exact ⟨a.1, hα, i, j, hb, φ kp Q₁ ∘ a.2, hHφ a.1 hα a.2 hHolds, by simp [φ, hu], by simp [φ, hv]⟩
          · exact hDel _ hu _ hv r' hr0 fun hr1 => hnot ⟨hr1, hrr⟩
        · exact hDel u hu v hv r' hr0 fun hr1 => hnot (hRest u v hso ▸ hr1)
    | createSubject i =>
      dsimp only [PrimOp.map] at hOpY; obtain ⟨hf, hS2, hO2, hOld, hRow, hCol⟩ := hOpY
      have hsₛ := hSS (hCS a.1 hα i hb (hNC hf) ⟨_, hHφ a.1 hα a.2 hHolds⟩)
      refine ⟨kp, hk0, hkQ.trans (hO2 ▸ Set.subset_insert _ _),
        fun v hv => by have hne : v ≠ a.2 i := fun h => hf (h ▸ hkQ hv); rw [hS2, mIns]; simp [hne, hkS v hv],
        fun _ => hsₛ, fun ⟨v, h1, h2, h3⟩ => hExO ⟨v, (mIns.mp (hO2 ▸ h1)).resolve_left
          (fun e => h3 (hS2 ▸ e ▸ Set.mem_insert _ _)), h2, fun h => h3 (hS2 ▸ Set.mem_insert_of_mem _ h)⟩,
        fun s o r' hr => ?_, fun u hu v hv r' hr0 hnot => hDel u hu v hv r' hr0
          fun hr1 => hnot (hOld u ((hkS u hu).mpr (Q₀.mem_of_mem_matrix hr0).1) v (hkQ hv) ▸ hr1)⟩
      have hm := Q₂.mem_of_mem_matrix hr; by_cases hsi : s = a.2 i; subst hsi; nomatch (hRow o hm.2 ▸ hr)
      by_cases hoi : o = a.2 i; subst hoi; nomatch (hCol s hm.1 ▸ hr)
      simpa [hS2, hoi] using hMat s o r'
        (hOld s ((mIns.mp (hS2 ▸ hm.1)).resolve_left hsi) o ((mIns.mp (hO2 ▸ hm.2)).resolve_left hoi) ▸ hr)
    | createObject i =>
      dsimp only [PrimOp.map] at hOpY; obtain ⟨hf, hS2, hO2, hOld, hCol⟩ := hOpY
      have hoₛ := hCO a.1 hα i hb (hNC hf) ⟨_, hHφ a.1 hα a.2 hHolds⟩
      refine ⟨kp, hk0, hkQ.trans (hO2 ▸ Set.subset_insert _ _), fun v hv => hS2 ▸ hkS v hv,
        fun ⟨v, h1, h2⟩ => hExS ⟨v, hS2 ▸ h1, h2⟩, fun ⟨v, h1, h2, h3⟩ => (mIns.mp (hO2 ▸ h1)).elim
          (fun _ => hoₛ) (fun h1' => hExO ⟨v, h1', h2, hS2 ▸ h3⟩), fun s o r' hr => ?_,
        fun u hu v hv r' hr0 hnot => hDel u hu v hv r' hr0
          fun hr1 => hnot (hOld u ((hkS u hu).mpr (Q₀.mem_of_mem_matrix hr0).1) v (hkQ hv) ▸ hr1)⟩
      have hm := Q₂.mem_of_mem_matrix hr; by_cases hoi : o = a.2 i; subst hoi; nomatch (hCol s hm.1 ▸ hr)
      simpa [hS2, hoi] using hMat s o r' (hOld s (hS2 ▸ hm.1) o ((mIns.mp (hO2 ▸ hm.2)).resolve_left hoi) ▸ hr)
    | destroySubject i =>
      dsimp only [PrimOp.map] at hOpY; obtain ⟨_, hS2, hO2, hOld⟩ := hOpY
      refine ⟨kp \ {a.2 i}, Set.sdiff_subset.trans hk0, hO2 ▸ Set.sdiff_subset_sdiff_left hkQ,
        fun v hv => by rw [hS2]; exact ⟨fun h => (hkS v hv.1).mp h.1, fun h => ⟨(hkS v hv.1).mpr h, hv.2⟩⟩,
        fun ⟨v, h1, h2⟩ => by rw [hS2] at h1; exact hExS ⟨v, h1.1, fun h => h2 ⟨h, h1.2⟩⟩,
        fun ⟨v, h1, h2, h3⟩ => by
          rw [hO2] at h1; rw [hS2] at h3; exact hExO ⟨v, h1.1, fun h => h2 ⟨h, h1.2⟩, fun h => h3 ⟨h, h1.2⟩⟩,
        fun s o r' hr => by
          have hm := Q₂.mem_of_mem_matrix hr
          simpa [(hS2 ▸ hm.1).2, (hO2 ▸ hm.2).2, hS2] using hMat s o r' (hOld s hm.1 o hm.2 ▸ hr),
        fun u hu v hv r' hr0 hnot => hDel u hu.1 v hv.1 r' hr0 fun hr1 =>
          hnot (hOld u (hS2 ▸ ⟨(hkS u hu.1).mpr (Q₀.mem_of_mem_matrix hr0).1, hu.2⟩) v (hO2 ▸ ⟨hkQ hv.1, hv.2⟩) ▸ hr1)⟩
    | destroyObject i =>
      dsimp only [PrimOp.map] at hOpY; obtain ⟨_, hoS, hS2, hO2, hOld⟩ := hOpY
      refine ⟨kp \ {a.2 i}, Set.sdiff_subset.trans hk0, hO2 ▸ Set.sdiff_subset_sdiff_left hkQ, fun v hv =>
          hS2 ▸ hkS v hv.1,
        fun ⟨v, h1, h2⟩ => by rw [hS2] at h1; exact hExS ⟨v, h1, fun h => h2 ⟨h, fun e => hoS (e ▸ h1)⟩⟩,
        fun ⟨v, h1, h2, h3⟩ => by rw [hO2] at h1; rw [hS2] at h3; exact hExO ⟨v, h1.1, fun h => h2 ⟨h, h1.2⟩, h3⟩,
        fun s o r' hr => by
          have hm := Q₂.mem_of_mem_matrix hr; have hs' : s ≠ a.2 i := fun e => hoS (e ▸ hS2 ▸ hm.1)
          simpa [hs', (hO2 ▸ hm.2).2, hS2] using hMat s o r' (hOld s hm.1 o hm.2 ▸ hr),
        fun u hu v hv r' hr0 hnot => hDel u hu.1 v hv.1 r' hr0 fun hr1 =>
          hnot (hOld u (hS2 ▸ (hkS u hu.1).mpr (Q₀.mem_of_mem_matrix hr0).1) v (hO2 ▸ ⟨hkQ hv.1, hv.2⟩) ▸ hr1)⟩
private theorem monoOp_le {R : Type*} {ps : ProtectionSystem R} (hMono : IsMonoOperational ps)
    {sₛ oₛ : ℕ} {Q₀ Qₛ : CfgN R} (hCl : MonoOpClosed ps sₛ oₛ Q₀ Qₛ)
    {μs : List (Σ α : Command R, Fin α.arity → ℕ)} {Q : CfgN R}
    (hMtr : (ps.lts (N := ℕ)).MTr Q₀ μs Q) : ∃ kp, MonoReachInv ps sₛ oₛ Q₀ Qₛ kp Q := by
  have hGen : ∀ μs Q₁ Q₂, (ps.lts (N := ℕ)).MTr Q₁ μs Q₂ →
      (∃ k, MonoReachInv ps sₛ oₛ Q₀ Qₛ k Q₁) → ∃ k', MonoReachInv ps sₛ oₛ Q₀ Qₛ k' Q₂ := by
    intro μs'; induction μs' with
    | nil => intro _ _ hm h; cases hm; exact h
    | cons a _ ih => intro _ _ hm ⟨_, hk⟩; cases hm with | stepL htr hmR =>
        exact ih _ _ hmR (monoOp_step hMono hCl a htr hk)
  refine hGen μs Q₀ Q hMtr ⟨Q₀.objects, .rfl, .rfl, fun _ _ => .rfl, fun ⟨_, hvS, hnk⟩ => absurd (Q₀.sso hvS) hnk,
    fun ⟨_, hvO, hnk, _⟩ => absurd hvO hnk, fun s o r hr => ?_, fun _ _ _ _ _ hr hn => absurd hr hn⟩
  have hm := Q₀.mem_of_mem_matrix hr; simpa [Q₀.sso hm.1, hm.2] using hCl.2.2.2.2.2.1 s o r hr
/-- **HRU '76 Theorem 1 (Mono-Operational Finite-Domain Decidability Collapse):**
Under `IsMonoOperational ps`, unsafety of `Q₀` for right `r₀` is equivalent to reachability and
leakage strictly within the finite domain `Q₀.objects ∪ {s*, o*}`. -/
theorem monoOp_unsafe_iff_finite_domain {R : Type*} [DecidableEq R]
    {ps : ProtectionSystem R} (hMono : IsMonoOperational ps) (r₀ : R) (Q₀ : CfgN R) :
    ps.Unsafe r₀ Q₀ ↔ ∃ sₛ oₛ, sₛ ∉ Q₀.objects ∧ oₛ ∉ Q₀.objects ∧ sₛ ≠ oₛ ∧
        ∃ Q, (ps.lts (N := ℕ)).CanReach Q₀ Q ∧ Q.subjects ⊆ Q₀.objects ∪ {sₛ, oₛ} ∧ Q.objects ⊆ Q₀.objects ∪ {sₛ,
            oₛ} ∧ ps.Leaks r₀ Q := by
  classical
  constructor
  · rintro ⟨Q, ⟨μs, hMtr⟩, α, hα, x, hHolds, pre, op, post, hBody, Q₁, _, hPreMtr, hOpY, _, _, hNot, hMem⟩
    obtain ⟨⟨sₛ, oₛ⟩, hs₀, ho₀, hne⟩ := fresh2 Q₀; obtain ⟨Qₛ, hCl⟩ := monoOp_closed ps Q₀ hs₀ ho₀ hne
    have hLen := hMono α hα
    have hPreNil : pre = [] := by cases pre with | nil => rfl | cons _ _ => rw [hBody] at hLen; simp at hLen
    subst hPreNil; cases hPreMtr; simp only [List.nil_append] at hBody
    have hEq := PrimOp.Yields.eq_enter_of_notMem_of_mem hOpY hNot hMem
    have hOpE : ∃ r' i' j', op = .enter r' i' j' := by
      cases op with | enter r' i' j' => exact ⟨r', i', j', rfl⟩ | _ => simp [PrimOp.map] at hEq
    obtain ⟨r', i', j', rfl⟩ := hOpE
    obtain ⟨hrEq, hsi, hoj⟩ := PrimOp.enter.inj (by simpa [PrimOp.map] using hEq); subst r'
    have hPostNil : post = [] := by cases post with | nil => rfl | cons _ _ => rw [hBody] at hLen; simp at hLen
    subst hPostNil; obtain ⟨hsS, hoO, _⟩ := pyEnter.mp hOpY
    obtain ⟨kp, hk0, _, hkS, hExS, hExO, hMat, hDel⟩ := monoOp_le hMono hCl hMtr
    let φ := fun v => if v ∈ kp then v else if v ∈ Q.subjects then sₛ else oₛ
    have hφHolds : α.Holds (φ ∘ x) Qₛ := fun t ht => by
      have ht1 := hHolds t ht; have hm := Q.mem_of_mem_matrix ht1; simpa [φ, Q.sso hm.1, hm.1] using hMat _ _ _ ht1
    have hφS : φ (x i') ∈ Qₛ.subjects := by
      have hxs : x i' ∈ Q.subjects := hsi ▸ hsS; dsimp only [φ]; split_ifs with h1
      exact (hCl.2.2.2.2.1 _ (hk0 h1)).1.mpr ((hkS _ h1).mp hxs); exact hExS ⟨_, hxs, h1⟩
    have hφO : φ (x j') ∈ Qₛ.objects := by
      have hxo : x j' ∈ Q.objects := hoj ▸ hoO; dsimp only [φ]; split_ifs with h1 h2; exact (hCl.2.2.2.2.1 _ (hk0 h1)).2
      exact Qₛ.sso (hExS ⟨_, h2, h1⟩); exact hExO ⟨_, hxo, h1, h2⟩
    by_cases hr0 : r₀ ∈ Q₀.matrix (φ (x i')) (φ (x j'))
    · have hmu := Q₀.mem_of_mem_matrix hr0; have hxs' : x i' ∈ Q.subjects := hsS
      have huK : x i' ∈ kp := by
        by_contra hk; have hmuO := Q₀.sso hmu.1; dsimp [φ] at hmuO; simp [hk, hxs'] at hmuO; exact hs₀ hmuO
      have hvK : x j' ∈ kp := by
        by_contra hk; dsimp only [φ] at hr0; simp only [hk, ↓reduceIte] at hr0; split_ifs at hr0
        exact hs₀ (Q₀.mem_of_mem_matrix hr0).2; exact ho₀ (Q₀.mem_of_mem_matrix hr0).2
      have hφu : φ (x i') = x i' := (by simp [φ, huK])
      have hφv : φ (x j') = x j' := (by simp [φ, hvK]); rw [hφu, hφv] at hr0 hmu
      obtain ⟨β, hβ, iβ, jβ, hBβ, y, hyH, hya, hyb⟩ := hDel (x i') huK (x j') hvK r₀ hr0 (by rw [hsi, hoj]; exact hNot)
      have huS' : x i' ∈ Qₛ.subjects := (hCl.2.2.2.2.1 _ (Q₀.sso hmu.1)).1.mpr hmu.1
      have hvO' : x j' ∈ Qₛ.objects := (hCl.2.2.2.2.1 _ hmu.2).2; let Qdel := cfgDelete r₀ (x i') (x j') Qₛ
      have hStep : (ps.lts (N := ℕ)).Tr Qₛ ⟨β, y⟩ Qdel := ⟨hβ, Or.inr ⟨hyH, by
        rw [hBβ]; dsimp only [PrimOp.map]; exact .stepL (pyDel.mpr ⟨hya ▸ huS', hyb ▸ hvO', by rw [hya, hyb]⟩) .refl⟩⟩
      have hφInj : ∀ {v w}, w ∈ kp → φ v = w → v = w := fun {v w} hw h => by
        dsimp only [φ] at h; split_ifs at h; exact h; exact absurd (h ▸ hk0 hw) hs₀; exact absurd (h ▸ hk0 hw) ho₀
      have hHdel : α.Holds (φ ∘ x) Qdel := fun t ht => mCfgDel.mpr ⟨hφHolds t ht, by
        rintro ⟨ht1, ht2, htr⟩; have hx1 := hφInj huK ht1; have hx2 := hφInj hvK ht2; have ht1' := hHolds t ht
        rw [hx1, hx2, htr, hsi, hoj] at ht1'; exact hNot ht1'⟩
      refine ⟨sₛ, oₛ, hs₀, ho₀, hne, Qdel, hCl.1.trans ⟨[⟨β, y⟩], .stepL hStep .refl⟩, hCl.2.1.trans (fun _ h =>
          h.elim Or.inl fun e => Or.inr (Or.inl e)),
        hCl.2.2.1, α, hα, φ ∘ x, hHdel, [], .enter r₀ i' j', [], hBody, Qdel, cfgEnter _ _ _ Qdel huS' hvO', .refl,
        by simp only [PrimOp.map, Function.comp_apply, hφu, hφv]
           exact pyEnter.mpr ⟨huS', hvO', rfl⟩,
        x i', x j', by simp [Qdel, cfgDelete], mCfgEnt.mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · have hrS := hCl.2.2.2.2.2.2.2.2.2 α hα r₀ i' j' hBody _ hφHolds hφS hφO
      obtain ⟨Q', hR', hS', hO', hL'⟩ := hCl.2.2.2.2.2.2.1 _ _ r₀ hr0 hrS
      exact ⟨sₛ, oₛ, hs₀, ho₀, hne, Q', hR', hS', hO', hL'⟩
  · rintro ⟨_, _, _, _, _, Q, hR, _, _, hL⟩; exact ⟨Q, hR, hL⟩
/-- Decidability of `SafetyInput.Safe` on mono-operational inputs (`HRU '76 Theorem 1`). -/
noncomputable def monoOp_safetyInput_decidable (d : SafetyInput) (_h : IsMonoOperational d.system) :
    Decidable d.Safe := by
  classical
  exact inferInstance

/-! ### Section 3.2: Finite-Domain `EnterOnly` `NP`-Completeness (`HRU '76 Theorem 2`) -/
/-- Predicate characterizing `EnterOnly` HRU protection systems (every body op is `.enter`). -/
def EnterOnly {R : Type*} (ps : ProtectionSystem R) : Prop :=
  ∀ α ∈ ps.commands, ∀ op ∈ α.body, ∃ r i j, op = .enter r i j
/-- Computable Boolean check deciding `EnterOnly` syntax on a `SafetyInput`. -/
def SafetyInput.isEnterOnly (d : SafetyInput) : Bool := d.2.1.all fun c => c.2.2.all fun op => decide (op.1.val = 0)
/-- `SafetyInput.isEnterOnly = true` iff `d.system` is `EnterOnly`. -/
theorem SafetyInput.isEnterOnly_iff (d : SafetyInput) : d.isEnterOnly = true ↔ EnterOnly d.system := by
  simp only [SafetyInput.isEnterOnly, EnterOnly, SafetyInput.system, lmtf, List.mem_map,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro h α ⟨c, hc, rfl⟩ op hop; obtain ⟨dOp, hdOp, rfl⟩ := List.mem_map.mp hop
    have h0 := h c hc dOp hdOp; dsimp only [OperationDescription.decode]; rw [h0]; exact ⟨_, _, _, rfl⟩
  · intro h c hc dOp hdOp; obtain ⟨_, _, _, heq⟩ := h _ ⟨c, hc, rfl⟩ _ (List.mem_map.mpr ⟨dOp, hdOp, rfl⟩)
    dsimp only [OperationDescription.decode] at heq; rcases dOp with ⟨⟨tag, _⟩, _, _, _⟩
    have hc6 : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 := by omega
    rcases hc6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at heq ⊢
private theorem eoOpsInv {R : Type*} {Q Q' : CfgN R} {ops : List (PrimOp R ℕ)}
    (hEnt : ∀ op ∈ ops, ∃ r s o, op = .enter r s o) (hm : (PrimOp.lts (R := R) (N := ℕ)).MTr Q ops Q') :
    Q'.subjects = Q.subjects ∧ Q'.objects = Q.objects ∧ (∀ s o, Q.matrix s o ⊆ Q'.matrix s o) ∧
      (∀ s o r, r ∈ Q'.matrix s o → r ∈ Q.matrix s o ∨ .enter r s o ∈ ops) := by
  induction ops generalizing Q with
  | nil => cases hm; exact ⟨rfl, rfl, fun _ _ => .rfl, fun _ _ _ h => Or.inl h⟩
  | cons op _ ih =>
    cases hm with | stepL hop hrest =>
    obtain ⟨r, s, o, rfl⟩ := hEnt op List.mem_cons_self; obtain ⟨_, _, rfl⟩ := pyEnter.mp hop
    obtain ⟨hS, hO, hM, hB⟩ := ih (fun x hx => hEnt x (List.mem_cons_of_mem _ hx)) hrest
    refine ⟨hS, hO, fun s₁ o₁ r₁ hr₁ => hM s₁ o₁ (mCfgEnt.mpr (Or.inr hr₁)), fun s₁ o₁ r₁ hr₁ => ?_⟩
    rcases hB s₁ o₁ r₁ hr₁ with hE | hR
    · rcases mCfgEnt.mp hE with ⟨rfl, rfl, rfl⟩ | hQ
      exacts [Or.inr List.mem_cons_self, Or.inl hQ]
    · exact Or.inr (List.mem_cons_of_mem _ hR)
private theorem eoStInv {R : Type*} {ps : ProtectionSystem R} (hEnt : EnterOnly ps)
    {Q₁ Q₂ : CfgN R} {a : Σ α : Command R, Fin α.arity → ℕ} (htr : (ps.lts (N := ℕ)).Tr Q₁ a Q₂) :
    Q₂.subjects = Q₁.subjects ∧ Q₂.objects = Q₁.objects ∧ ∀ s o, Q₁.matrix s o ⊆ Q₂.matrix s o := by
  rcases htr with ⟨ha, ⟨_, rfl⟩ | ⟨_, hMtr⟩⟩; exact ⟨rfl, rfl, fun _ _ => .rfl⟩
  have h := eoOpsInv (ops := a.1.body.map (PrimOp.map a.2)) (fun op hop => by
    obtain ⟨op₀, hop₀, rfl⟩ := List.mem_map.mp hop; obtain ⟨r, i, j, rfl⟩ := hEnt a.1 ha op₀ hop₀
    exact ⟨r, a.2 i, a.2 j, rfl⟩) hMtr
  exact ⟨h.1, h.2.1, h.2.2.1⟩
private theorem eoObjEq {R : Type*} {ps : ProtectionSystem R} (hEnt : EnterOnly ps)
    {Q₀ Q : CfgN R} {μs : List (Σ α : Command R, Fin α.arity → ℕ)}
    (hMtr : (ps.lts (N := ℕ)).MTr Q₀ μs Q) : Q.objects = Q₀.objects := by
  induction μs generalizing Q₀ with
  | nil => cases hMtr; rfl
  | cons _ _ ih => cases hMtr with | stepL htr hm => exact (ih hm).trans (eoStInv hEnt htr).2.1
/-- **HRU '76 Bounded-Reach Theorem (`EnterOnly`):** Every reachable configuration of a finite-right
`EnterOnly` protection system is reached in at most `|Q₀.objects|² · |R|` command steps. -/
theorem enterOnly_bounded_reach {R : Type*} [Fintype R] [DecidableEq R] {ps : ProtectionSystem R}
    (hEnt : EnterOnly ps) {Q₀ Q : CfgN R} (hReach : (ps.lts (N := ℕ)).CanReach Q₀ Q) :
    ∃ μs : List (Σ α : Command R, Fin α.arity → ℕ), (ps.lts (N := ℕ)).MTr Q₀ μs Q ∧
      μs.length ≤ Q₀.objects_finite.toFinset.card * Q₀.objects_finite.toFinset.card * Fintype.card R := by
  classical
  let O₀ := Q₀.objects_finite.toFinset; let maxT := O₀.card * O₀.card * Fintype.card R
  let triples (Q' : CfgN R) := (O₀ ×ˢ O₀ ×ˢ Finset.univ).filter fun p => p.2.2 ∈ Q'.matrix p.1 p.2.1
  have hCardLe : ∀ Q', (triples Q').card ≤ maxT := fun Q' => by
    simpa [maxT, Finset.card_product, Finset.card_univ, Nat.mul_assoc] using
      Finset.card_filter_le (O₀ ×ˢ O₀ ×ˢ (Finset.univ : Finset R)) (fun p => p.2.2 ∈ Q'.matrix p.1 p.2.1)
  have hCompress : ∀ μs Q₁, (ps.lts (N := ℕ)).MTr Q₁ μs Q → Q₁.subjects = Q₀.subjects →
      Q₁.objects = Q₀.objects → ∃ μs', (ps.lts (N := ℕ)).MTr Q₁ μs' Q ∧ μs'.length ≤ maxT - (triples Q₁).card := by
    intro μs; induction μs with
    | nil => intro Q₁ hm _ _; cases hm; exact ⟨[], .refl, Nat.zero_le _⟩
    | cons a _ ih =>
      intro Q₁ hm hS1 hO1; cases hm with | stepL htr hmRest =>
      rename_i Qm; obtain ⟨hSm, hOm, hMm⟩ := eoStInv hEnt htr
      by_cases heq : Qm = Q₁; subst heq; exact ih _ hmRest hS1 hO1
      obtain ⟨rest', hRest', hLen'⟩ := ih Qm hmRest (hSm.trans hS1) (hOm.trans hO1)
      have hSub : triples Q₁ ⊂ triples Qm := ⟨fun p hp => by
          simp only [triples, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hMm _ _ hp.2⟩,
        fun hEq => heq (Configuration.ext hSm hOm (funext fun s => funext fun o => Set.ext fun r => ⟨fun hr => by
          have hmQ := Qm.mem_of_mem_matrix hr; have hsO := Q₀.objects_finite.mem_toFinset.mpr (hO1 ▸ hOm ▸ Qm.sso hmQ.1)
          have hoO := Q₀.objects_finite.mem_toFinset.mpr (hO1 ▸ hOm ▸ hmQ.2)
          have hMemP : (s, o, r) ∈ triples Qm := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsO,
              Finset.mem_product.mpr ⟨hoO, Finset.mem_univ r⟩⟩, hr⟩
          exact (Finset.mem_filter.mp (hEq hMemP)).2, fun hr => hMm s o hr⟩))⟩
      have := Finset.card_lt_card hSub; have := hCardLe Qm; exact ⟨a :: rest', .stepL htr hRest', by simp; omega⟩
  obtain ⟨μs, hMtr⟩ := hReach; obtain ⟨μs', hMtr', hLen'⟩ := hCompress μs Q₀ hMtr rfl rfl
  exact ⟨μs', hMtr', hLen'.trans (Nat.sub_le _ _)⟩
private def encNat3 (t : ℕ × ℕ × ℕ) : Word := encNat t.1 ++ (encNat t.2.1 ++ encNat t.2.2)
private def encOpDesc (op : OperationDescription) : Word := encNat op.1.val ++ encNat3 op.2
private def encCmdDesc (c : CommandDescription) : Word :=
  encNat c.1 ++ (encList encNat3 c.2.1 ++ encList encOpDesc c.2.2)
/-- Prefix-free encoding of a `SafetyInput` into a binary `Word`. -/
def encSafetyInput (d : SafetyInput) : Word := encNat d.1 ++ (encList encCmdDesc d.2.1 ++
    (encList encNat d.2.2.1.1 ++ (encList encNat d.2.2.1.2.1 ++ (encList encNat3 d.2.2.1.2.2 ++ encNat d.2.2.2))))
private def decNat3 (w : Word) : Option ((ℕ × ℕ × ℕ) × Word) := do
  let (a, r1) ← decNat w; let (b, r2) ← decNat r1; let (c, r3) ← decNat r2; some ((a, b, c), r3)
private def decOpDesc (w : Word) : Option (OperationDescription × Word) := do
  let (tag, r1) ← decNat w; if h : tag < 6 then do let (t, r2) ← decNat3 r1; some ((⟨tag, h⟩, t), r2) else none
private def decCmdDesc (w : Word) : Option (CommandDescription × Word) := do
  let (a, r1) ← decNat w; let (cond, r2) ← decList decNat3 r1
  let (body, r3) ← decList decOpDesc r2; some ((a, cond, body), r3)
/-- Prefix-free decoder for `EnterOnly` `SafetyInput` instances requiring zero trailing bits. -/
def decSafetyInputEnterOnly (w : Word) : Option SafetyInput := do
  let (k, r1) ← decNat w; let (cmds, r2) ← decList decCmdDesc r1
  let (subjs, r3) ← decList decNat r2; let (objs, r4) ← decList decNat r3
  let (trips, r5) ← decList decNat3 r4; let (rLeak, r6) ← decNat r5
  match r6 with
  | [] => if SafetyInput.isEnterOnly (k, cmds, (subjs, objs, trips), rLeak) then
      some (k, cmds, (subjs, objs, trips), rLeak) else none
  | _ :: _ => none
private theorem decNatLen {w : Word} {n : ℕ} {rest : Word} (h : decNat w = some (n, rest)) :
    rest.length + (n + 1) ≤ w.length := by
  induction w generalizing n rest with
  | nil => simp [decNat] at h
  | cons b bs ih => cases b with
    | false => simp only [decNat, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
    | true =>
      simp only [decNat] at h; cases hd : decNat bs with | none => simp [hd] at h | some p =>
      rcases p with ⟨m, r'⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; have := ih hd; simp; omega
private theorem decList_bound {α : Type} {dec : Word → Option (α × Word)} {P : ℕ → α → Prop}
    (hdec : ∀ x r1 r2, dec r1 = some (x, r2) → r2.length + 1 ≤ r1.length ∧ P r1.length x)
    (hMono : ∀ {m n x}, m ≤ n → P m x → P n x) {w : Word} {xs : List α} {rest : Word}
    (h : decList dec w = some (xs, rest)) : rest.length + xs.length + 1 ≤ w.length ∧ ∀ x ∈ xs, P w.length x := by
  have hN : ∀ len r xs' rest', decListN dec len r = some (xs', rest') →
      xs'.length = len ∧ rest'.length + xs'.length ≤ r.length ∧ ∀ x ∈ xs', P r.length x := by
    intro len; induction len with
    | zero =>
      intro _ _ _ h0; simp only [decListN, Option.some.injEq, Prod.mk.injEq] at h0; rcases h0 with ⟨rfl, rfl⟩; simp
    | succ k ih =>
      intro r xs' r2 h1; simp only [decListN] at h1; cases hd : dec r with | none => simp [hd] at h1 | some p =>
      rcases p with ⟨x, r1⟩; rw [hd] at h1; dsimp only at h1
      cases hl : decListN dec k r1 with | none => simp [hl] at h1 | some q =>
      rcases q with ⟨ys, r2'⟩; simp only [hl, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
      obtain ⟨h1', h2'⟩ := hdec x r r1 hd; obtain ⟨h3', h4', h5'⟩ := ih r1 ys r2' hl
      exact ⟨by simp [h3'], by simp; omega, fun z hz =>
        (List.mem_cons.mp hz).elim (· ▸ h2') fun hzs => hMono (by omega) (h5' z hzs)⟩
  unfold decList at h; cases hd : decNat w with | none => simp [hd] at h | some p =>
  rcases p with ⟨len, r1⟩; rw [hd] at h; dsimp only at h
  obtain ⟨_, h2, h3⟩ := hN len r1 xs rest h; have := decNatLen hd
  exact ⟨by omega, fun x hx => hMono (by omega) (h3 x hx)⟩
private theorem decListLen {α : Type} {dec : Word → Option (α × Word)}
    (hdec : ∀ x r1 r2, dec r1 = some (x, r2) → r2.length + 1 ≤ r1.length) {w : Word} {xs : List α} {rest : Word}
    (h : decList dec w = some (xs, rest)) : rest.length + xs.length + 1 ≤ w.length :=
  (decList_bound (P := fun _ _ => True) (fun x r1 r2 h => ⟨hdec x r1 r2 h, trivial⟩) (fun _ _ => trivial) h).1
private theorem dBind {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : o >>= f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩
private theorem decNat3_len_le : ∀ t r1 r2, decNat3 r1 = some (t, r2) → r2.length + 1 ≤ r1.length := fun t r1 r2 h => by
  unfold decNat3 at h; obtain ⟨⟨_, r1'⟩, h1, h⟩ := dBind h; obtain ⟨⟨_, r2'⟩, h2, h⟩ := dBind h
  obtain ⟨⟨_, r3'⟩, h3, h⟩ := dBind h; simp only [Option.some.injEq] at h; cases h
  have := decNatLen h1; have := decNatLen h2; have := decNatLen h3; omega
private theorem decEO_unpack {x : Word} {d : SafetyInput} (h : decSafetyInputEnterOnly x = some d) :
    ∃ k cmds subjs objs trips rLeak r1 r2 r3 r4 r5, decNat x = some (k, r1) ∧ decList decCmdDesc r1 = some (cmds, r2) ∧
      decList decNat r2 = some (subjs, r3) ∧ decList decNat r3 = some (objs, r4) ∧ decList decNat3 r4 = some (trips,
          r5) ∧
      decNat r5 = some (rLeak, []) ∧ d = (k, cmds, (subjs, objs, trips), rLeak) ∧ d.isEnterOnly = true := by
  unfold decSafetyInputEnterOnly at h
  obtain ⟨⟨k, r1⟩, h1, h⟩ := dBind h; obtain ⟨⟨cmds, r2⟩, h2, h⟩ := dBind h; obtain ⟨⟨subjs, r3⟩, h3, h⟩ := dBind h
  obtain ⟨⟨objs, r4⟩, h4, h⟩ := dBind h; obtain ⟨⟨trips, r5⟩, h5, h⟩ := dBind h; obtain ⟨⟨rLeak, r6⟩, h6, h⟩ := dBind h
  cases r6 with | cons _ _ => cases h | nil =>
  by_cases hE : SafetyInput.isEnterOnly (k, cmds, (subjs, objs, trips), rLeak) = true
  · simp only [hE, ↓reduceIte, Option.some.injEq] at h; subst h
    exact ⟨k, cmds, subjs, objs, trips, rLeak, r1, r2, r3, r4, r5, h1, h2, h3, h4, h5, h6, rfl, hE⟩
  · simp only [hE] at h; cases h
private theorem decEO_bnds {x : Word} {d : SafetyInput} (h : decSafetyInputEnterOnly x = some d) :
    d.1 + 1 ≤ x.length ∧ d.2.1.length + 1 ≤ x.length ∧ d.2.2.1.2.1.length + 1 ≤ x.length ∧ ∀ cd ∈ d.2.1, cd.1 + 1 ≤
        x.length ∧ cd.2.2.length + 1 ≤ x.length := by
  have hOp : ∀ op r1 r2, decOpDesc r1 = some (op, r2) → r2.length + 1 ≤ r1.length := fun op r1 r2 ho => by
    unfold decOpDesc at ho; obtain ⟨⟨tag, r1'⟩, h1, ho⟩ := dBind ho; dsimp only at ho; split_ifs at ho
    obtain ⟨⟨t, r2'⟩, h2, ho⟩ := dBind ho; simp only [Option.some.injEq] at ho
    have hr : r2' = r2 := congrArg Prod.snd ho; subst hr; have := decNatLen h1; have := decNat3_len_le t r1' r2' h2
    omega
  have hCmd : ∀ c r1 r2, decCmdDesc r1 = some (c, r2) → r2.length + 1 ≤ r1.length ∧ (c.1 + 1 ≤ r1.length ∧
      c.2.2.length + 1 ≤ r1.length) := fun c r1 r2 hc => by
    unfold decCmdDesc at hc; obtain ⟨⟨a, r1'⟩, h1, hc⟩ := dBind hc; obtain ⟨⟨cond, r2'⟩, h2, hc⟩ := dBind hc
    obtain ⟨⟨body, r3'⟩, h3, hc⟩ := dBind hc; simp only [Option.some.injEq] at hc; rcases c with ⟨ca, cc, cb⟩
    rcases Prod.mk.inj hc with ⟨he, hr⟩; rcases Prod.mk.inj he with ⟨haEq, he2⟩; rcases Prod.mk.inj he2 with ⟨_, hbEq⟩
    subst haEq; subst hbEq; subst hr
    have hL1 := decNatLen h1; have hL2 := decListLen decNat3_len_le h2; have hL3 := decListLen hOp h3; dsimp only; omega
  obtain ⟨k, cmds, subjs, objs, trips, rLeak, r1, r2, r3, r4, r5, h1, h2, h3, h4, _, _, rfl, _⟩ := decEO_unpack h
  have hL1 := decNatLen h1; obtain ⟨hL2, hCd⟩ := decList_bound (P := fun b c => c.1 + 1 ≤ b ∧ c.2.2.length + 1 ≤
      b) hCmd (fun hm ⟨a, b⟩ => ⟨by omega, by omega⟩) h2
  have hL3 := decListLen (fun _ _ _ hn => by have := decNatLen hn; omega) h3
  have hL4 := decListLen (fun _ _ _ hn => by have := decNatLen hn; omega) h4
  dsimp only; exact ⟨by omega, by omega, by omega,
    fun cd hcd => ⟨by have := (hCd cd hcd).1; omega, by have := (hCd cd hcd).2; omega⟩⟩
private theorem decEO_isE {x} {d : SafetyInput} (h : decSafetyInputEnterOnly x = some d) : d.isEnterOnly = true :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE⟩ := decEO_unpack h; hE
private theorem decEO_enc {d : SafetyInput} (hE : d.isEnterOnly = true) :
    decSafetyInputEnterOnly (encSafetyInput d) = some d := by
  have hN3 : ∀ t r, decNat3 (encNat3 t ++ r) = some (t, r) := fun ⟨_, _, _⟩ _ => by
    simp [decNat3, encNat3, List.append_assoc, decNat_encNat_append]
  have hOp : ∀ op r, decOpDesc (encOpDesc op ++ r) = some (op, r) := fun ⟨⟨_, htag⟩, _, _, _⟩ _ => by
    simp [decOpDesc, encOpDesc, List.append_assoc, decNat_encNat_append, hN3, htag]
  have hCmd : ∀ c r, decCmdDesc (encCmdDesc c ++ r) = some (c, r) := fun c r => by
    dsimp only [decCmdDesc, encCmdDesc, bind, Option.bind]; rw [List.append_assoc, decNat_encNat_append]; dsimp only
    rw [List.append_assoc, decList_encList_append _ decNat3 hN3]; dsimp only
    rw [decList_encList_append _ decOpDesc hOp]
  rcases d with ⟨k, cmds, ⟨subjs, objs, trips⟩, rLeak⟩
  dsimp only [decSafetyInputEnterOnly, encSafetyInput, bind, Option.bind]; rw [decNat_encNat_append]; dsimp only
  rw [decList_encList_append _ decCmdDesc hCmd]; dsimp only
  rw [decList_encList_append encNat decNat decNat_encNat_append]; dsimp only
  rw [decList_encList_append encNat decNat decNat_encNat_append]; dsimp only
  rw [decList_encList_append _ decNat3 hN3]; dsimp only
  have hk := decNat_encNat_append rLeak []; simp only [List.append_nil] at hk; rw [hk]; simp [hE]
/-- Word-level `EnterOnly` HRU safety problem language (`EnterOnlyUnsafe`). -/
noncomputable def enterOnlyUnsafeLang (w : Word) : Bool :=
  match decSafetyInputEnterOnly w with
  | some d => @decide (¬ d.Safe) (Classical.propDecidable _) | none => false
private def encTC (steps : List (ℕ × List ℕ)) (lci : ℕ) (largs : List ℕ) (oi : ℕ) : Word :=
  encList (fun p : ℕ × List ℕ => encNat p.1 ++ encList encNat p.2) steps ++
    encNat lci ++ encList encNat largs ++ encNat oi
private def decTraceStep (w : Word) : Option ((ℕ × List ℕ) × Word) := do
  let (ci, r1) ← decNat w; let (args, r2) ← decList decNat r1; some ((ci, args), r2)
private def decTC (w : Word) : Option (List (ℕ × List ℕ) × ℕ × List ℕ × ℕ) := do
  let (steps, r1) ← decList decTraceStep w; let (lci, r2) ← decNat r1
  let (largs, r3) ← decList decNat r2; let (oi, r4) ← decNat r3
  match r4 with | [] => some (steps, lci, largs, oi) | _ :: _ => none
private theorem decTC_enc (steps lci largs oi) : decTC (encTC steps lci largs oi) = some (steps, lci, largs, oi) := by
  have hSt : ∀ p r, decTraceStep ((encNat p.1 ++ encList encNat p.2) ++ r) = some (p, r) := fun ⟨_, _⟩ _ => by
    simp [decTraceStep, bind, Option.bind, List.append_assoc, decNat_encNat_append,
      decList_encList_append encNat decNat decNat_encNat_append]
  simp only [decTC, encTC, bind, Option.bind, List.append_assoc]
  rw [decList_encList_append _ decTraceStep hSt]; dsimp only; rw [decNat_encNat_append]
  dsimp only; rw [decList_encList_append encNat decNat decNat_encNat_append]; dsimp only
  have hk := decNat_encNat_append oi []; simp only [List.append_nil] at hk; rw [hk]
private theorem encFlatLe {α : Type} (enc : α → Word) (xs : List α) (B : ℕ)
    (h : ∀ x ∈ xs, (enc x).length ≤ B) : (encList enc xs).length ≤ (xs.length + 1) + xs.length * B := by
  have hfl : (xs.flatMap enc).length ≤ xs.length * B := by
    induction xs with | nil => simp | cons _ _ ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have := h _ List.mem_cons_self; have := ih fun z hz => h z (List.mem_cons_of_mem _ hz); nlinarith
  simp only [encList, List.length_append, encNat_length]; omega
private abbrev eoXf (objs args : List ℕ) (a : ℕ) : Fin (a + 1) → ℕ := fun i => objs.getD (args.getD i.val 0) 0
private def runEnterOps (k : ℕ) (subjs objs : List ℕ) (trips : List (ℕ × ℕ × Fin (k + 1)))
    (xfn : ℕ → ℕ) : List OperationDescription → Option (List (ℕ × ℕ × Fin (k + 1)))
  | [] => some trips
  | op :: rest =>
      let s := xfn op.2.2.1; let o := xfn op.2.2.2; let r := Fin.ofNat (k + 1) op.2.1
      if op.1.val = 0 ∧ s ∈ subjs ∧ s ∈ objs ∧ o ∈ objs then
        runEnterOps k subjs objs ((s, o, r) :: trips) xfn rest
      else none
private def eoOkArgs (objs : List ℕ) (cd : CommandDescription) (args : List ℕ) : Bool :=
  decide (args.length = cd.1 + 1 ∧ ∀ a ∈ args, a < objs.length)
private def eoHolds (k : ℕ) (subjs objs : List ℕ) (trips : List (ℕ × ℕ × Fin (k + 1)))
    (cd : CommandDescription) (args : List ℕ) : Bool :=
  let xf := fun i => objs.getD (args.getD (i % (cd.1 + 1)) 0) 0
  cd.2.1.all fun t => decide (xf t.2.1 ∈ subjs ∧ xf t.2.1 ∈ objs ∧ xf t.2.2 ∈ objs ∧
    (xf t.2.1, xf t.2.2, Fin.ofNat (k + 1) t.1) ∈ trips)
private def eoExec (d : SafetyInput) (trips : List (ℕ × ℕ × Fin (d.1 + 1))) :
    List (ℕ × List ℕ) → Option (List (ℕ × ℕ × Fin (d.1 + 1)))
  | [] => some trips
  | (ci, args) :: rest => match d.2.1[ci]? with
    | none => none
    | some cd => if eoOkArgs d.2.2.1.2.1 cd args then
        if eoHolds d.1 d.2.2.1.1 d.2.2.1.2.1 trips cd args then
          match runEnterOps d.1 d.2.2.1.1 d.2.2.1.2.1 trips
              (fun i => d.2.2.1.2.1.getD (args.getD (i % (cd.1 + 1)) 0) 0) cd.2.2 with
          | some trips' => eoExec d trips' rest | none => none
        else eoExec d trips rest
      else none
private def EOInv (d : SafetyInput) (Q : EoCfg d.1) (trips : List (ℕ × ℕ × Fin (d.1 + 1))) : Prop :=
  Q.subjects = {s | s ∈ d.2.2.1.1 ∧ s ∈ d.2.2.1.2.1} ∧ Q.objects = {o | o ∈ d.2.2.1.2.1} ∧
    ∀ s o r, r ∈ Q.matrix s o ↔ s ∈ Q.subjects ∧ o ∈ Q.objects ∧ (s, o, r) ∈ trips
private theorem eoMTrEnt {d : SafetyInput} {Q : EoCfg d.1} {trips : List (ℕ × ℕ × Fin (d.1 + 1))}
    (hMatch : EOInv d Q trips) {r : Fin (d.1 + 1)} {s o : ℕ} (hs : s ∈ Q.subjects) (ho : o ∈ Q.objects) :
    EOInv d (cfgEnter r s o Q hs ho) ((s, o, r) :: trips) :=
  ⟨hMatch.1, hMatch.2.1, fun s1 o1 r1 => by rw [mCfgEnt, hMatch.2.2]; exact ⟨fun h => h.elim
        (fun h' => by rcases h' with ⟨rfl, rfl, rfl⟩; exact ⟨hs, ho, List.mem_cons_self⟩)
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, List.mem_cons_of_mem _ h3⟩, fun ⟨h1, h2, h3⟩ => (List.mem_cons.mp h3).elim
          (fun h3' => by rcases Prod.mk.inj h3' with ⟨rfl, h3''⟩; rcases Prod.mk.inj h3'' with ⟨rfl, rfl⟩
                         exact Or.inl ⟨rfl, rfl, rfl⟩) fun h3' => Or.inr ⟨h1, h2, h3'⟩⟩⟩
private theorem eoRun_fwd {d : SafetyInput} {Q Q' : EoCfg d.1} {trips : List (ℕ × ℕ × Fin (d.1 + 1))}
    {cd : CommandDescription} {args : List ℕ} {ops : List OperationDescription} (hMatch : EOInv d Q trips)
    (hOp0 : ∀ op ∈ ops, op.1.val = 0) (hm : EoMTr d.1 Q (ops.map fun op =>
      (decOp d.1 cd.1 op).map (eoXf d.2.2.1.2.1 args cd.1)) Q') :
    ∃ trips', runEnterOps d.1 d.2.2.1.1 d.2.2.1.2.1 trips (fun i => d.2.2.1.2.1.getD (args.getD (i % (cd.1 + 1)) 0) 0)
      ops = some trips' ∧ EOInv d Q' trips' := by
  induction ops generalizing Q trips with
  | nil => simp only [List.map_nil] at hm; cases hm; exact ⟨trips, rfl, hMatch⟩
  | cons op rest ih =>
    let O := d.2.2.1.2.1; have h0 := hOp0 op List.mem_cons_self
    have hopDec : (decOp d.1 cd.1 op).map (eoXf O args cd.1) = .enter (Fin.ofNat (d.1 + 1) op.2.1)
        (O.getD (args.getD (op.2.2.1 % (cd.1 + 1)) 0) 0) (O.getD (args.getD (op.2.2.2 % (cd.1 + 1)) 0) 0) := by
      simp [OperationDescription.decode, h0, PrimOp.map, eoXf]
    rw [List.map_cons, hopDec] at hm; cases hm with | stepL hopY hmRest =>
    obtain ⟨hs, ho, hQeq⟩ := pyEnter.mp hopY; subst hQeq
    have hs1 : O.getD (args.getD (op.2.2.1 % (cd.1 + 1)) 0) 0 ∈ d.2.2.1.1 ∧
        O.getD (args.getD (op.2.2.1 % (cd.1 + 1)) 0) 0 ∈ O := by simpa [hMatch.1] using hs
    have ho1 : O.getD (args.getD (op.2.2.2 % (cd.1 + 1)) 0) 0 ∈ O := by simpa [hMatch.2.1] using ho
    obtain ⟨tr', hrun, hM'⟩ := ih (eoMTrEnt hMatch hs ho) (fun x hx => hOp0 x (List.mem_cons_of_mem _ hx)) hmRest
    refine ⟨tr', ?_, hM'⟩; dsimp only [runEnterOps]; split_ifs with hCond; exact hrun
    exact absurd ⟨h0, hs1.1, hs1.2, ho1⟩ hCond
private theorem eoRun_bwd {d : SafetyInput} {Q : EoCfg d.1} {trips : List (ℕ × ℕ × Fin (d.1 + 1))}
    {cd : CommandDescription} {args : List ℕ} {ops : List OperationDescription} (hMatch : EOInv d Q trips)
    (hOp0 : ∀ op ∈ ops, op.1.val = 0) : ∀ trips', runEnterOps d.1 d.2.2.1.1 d.2.2.1.2.1 trips
      (fun i => d.2.2.1.2.1.getD (args.getD (i % (cd.1 + 1)) 0) 0) ops = some trips' → ∃ Q₁, EoMTr d.1 Q
      (ops.map fun op => (decOp d.1 cd.1 op).map (eoXf d.2.2.1.2.1 args cd.1)) Q₁ ∧ EOInv d Q₁ trips' := by
  induction ops generalizing Q trips with
  | nil => intro _ h; simp only [runEnterOps, Option.some.injEq] at h; subst h; exact ⟨Q, .refl, hMatch⟩
  | cons op rest ih =>
    intro trips' hrun; let O := d.2.2.1.2.1; have h0 := hOp0 op List.mem_cons_self
    have hopDec : (decOp d.1 cd.1 op).map (eoXf O args cd.1) = .enter (Fin.ofNat (d.1 + 1) op.2.1)
        (O.getD (args.getD (op.2.2.1 % (cd.1 + 1)) 0) 0) (O.getD (args.getD (op.2.2.2 % (cd.1 + 1)) 0) 0) := by
      simp [OperationDescription.decode, h0, PrimOp.map, eoXf]
    dsimp only [runEnterOps] at hrun; split_ifs at hrun with hc
    have hs : O.getD (args.getD (op.2.2.1 % (cd.1 + 1)) 0) 0 ∈ Q.subjects := hMatch.1 ▸ ⟨hc.2.1, hc.2.2.1⟩
    have ho : O.getD (args.getD (op.2.2.2 % (cd.1 + 1)) 0) 0 ∈ Q.objects := hMatch.2.1 ▸ hc.2.2.2
    obtain ⟨Q₁, hmRest, hM'⟩ := ih (eoMTrEnt hMatch hs ho)
      (fun x hx => hOp0 x (List.mem_cons_of_mem _ hx)) trips' hrun
    exact ⟨Q₁, by rw [List.map_cons, hopDec]; exact .stepL (pyEnter.mpr ⟨hs, ho, rfl⟩) hmRest, hM'⟩
private theorem eoHolds_iff {d : SafetyInput} {Q : EoCfg d.1} {trips : List (ℕ × ℕ × Fin (d.1 + 1))}
    {cd : CommandDescription} {args : List ℕ} (hM : EOInv d Q trips) : (decCmd d.1 cd).Holds
      (eoXf d.2.2.1.2.1 args cd.1) Q ↔ eoHolds d.1 d.2.2.1.1 d.2.2.1.2.1 trips cd args = true := by
  rw [decHolds]; simp only [eoHolds, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h t ht => have hm := (hM.2.2 _ _ _).mp (h t ht)
      ⟨(hM.1 ▸ hm.1).1, (hM.1 ▸ hm.1).2, by simpa [eoXf, hM.2.1] using hm.2.1, by simpa [eoXf] using hm.2.2⟩,
    fun h t ht => let ⟨h1, h2, h3, h4⟩ := h t ht; (hM.2.2 _ _ _).mpr
      ⟨by simpa [eoXf, hM.1] using ⟨h1, h2⟩, by simpa [eoXf, hM.2.1] using h3, by simpa [eoXf] using h4⟩⟩
private theorem nX_mtr {k a : ℕ} {objs : List ℕ} {v₀ : ℕ} {ops : List OperationDescription}
    (hOp0 : ∀ op ∈ ops, op.1.val = 0) (xf : Fin (a + 1) → ℕ) : ∀ {Q Q' : EoCfg k}, Q.objects = {o | o ∈ objs} →
    EoMTr k Q (ops.map fun op => (decOp k a op).map xf) Q' →
    EoMTr k Q (ops.map fun op => (decOp k a op).map fun i => if xf i ∈ objs then xf i else v₀) Q' := by
  induction ops with | nil => intro _ _ _ hm; exact hm | cons op _ ih =>
    intro Q Q' hO hm; have h0 := hOp0 op List.mem_cons_self; simp only [List.map_cons] at hm ⊢
    cases hm with | @stepL _ _ Qm _ _ hopY hmRest =>
    have hopY' : (PrimOp.enter (Fin.ofNat (k + 1) op.2.1) (xf (Fin.ofNat (a + 1) op.2.2.1))
        (xf (Fin.ofNat (a + 1) op.2.2.2))).Yields Q Qm := by
          simpa [PrimOp.lts, OperationDescription.decode, h0, PrimOp.map] using hopY
    obtain ⟨hs, ho, hQeq⟩ := pyEnter.mp hopY'; subst hQeq
    have h1 : xf (Fin.ofNat (a + 1) op.2.2.1) ∈ objs := by simpa [hO] using Q.sso hs
    have h2 : xf (Fin.ofNat (a + 1) op.2.2.2) ∈ objs := by simpa [hO] using ho
    have hMEq : (decOp k a op).map (fun i => if xf i ∈ objs then xf i else v₀) =
        (decOp k a op).map xf := by simp only [OperationDescription.decode, h0, PrimOp.map, h1, h2, ↓reduceIte]
    rw [hMEq]; exact .stepL hopY (ih (fun x hx => hOp0 x (List.mem_cons_of_mem _ hx)) hO hmRest)
private theorem eoExecS {d : SafetyInput} (hE : d.isEnterOnly = true) :
    ∀ steps trips Q tripsE, EOInv d Q trips → eoExec d trips steps = some tripsE →
      ∃ Q', (d.system.lts (N := ℕ)).CanReach Q Q' ∧ EOInv d Q' tripsE := by
  intro steps; induction steps with
  | nil => intro _ Q _ hM heq; simp only [eoExec, Option.some.injEq] at heq; subst heq; exact ⟨Q, .refl _ _, hM⟩
  | cons st _ ih =>
    intro trips Q tripsE hM heq; rcases st with ⟨ci, args⟩; dsimp only [eoExec] at heq
    cases hci : d.2.1[ci]? with | none => rw [hci] at heq; cases heq | some cd =>
    rw [hci] at heq; dsimp only at heq; split_ifs at heq with hOk hHd
    · cases hrun : runEnterOps d.1 d.2.2.1.1 d.2.2.1.2.1 trips
        (fun i => d.2.2.1.2.1.getD (args.getD (i % (cd.1 + 1)) 0) 0) cd.2.2 with
      | none => rw [hrun] at heq; cases heq
      | some trips' =>
        rw [hrun] at heq; dsimp only at heq; have hOp0 : ∀ op ∈ cd.2.2, op.1.val = 0 := fun op hop => by
          simpa using List.all_eq_true.mp (List.all_eq_true.mp hE cd (List.mem_of_getElem? hci)) op hop
        obtain ⟨Q₁, hMtr1, hM1⟩ := eoRun_bwd hM hOp0 trips' hrun
        have hStep : (d.system.lts (N := ℕ)).Tr Q ⟨decCmd d.1 cd, eoXf d.2.2.1.2.1 args cd.1⟩ Q₁ :=
          ⟨lmtf.mpr (List.mem_map.mpr ⟨cd, List.mem_of_getElem? hci, rfl⟩),
            Or.inr ⟨(eoHolds_iff hM).mpr hHd, by simpa [CommandDescription.decode, Function.comp_def] using hMtr1⟩⟩
        obtain ⟨Q', hR, hME⟩ := ih trips' Q₁ tripsE hM1 heq
        exact ⟨Q', LTS.CanReach.trans ⟨[⟨_, _⟩], .stepL hStep .refl⟩ hR, hME⟩
    · exact ih trips Q tripsE hM heq
private theorem cfgInitM (d : SafetyInput) : EOInv d (decCfg d.1 d.2.2.1)
    (d.2.2.1.2.2.map fun t => (t.1, t.2.1, Fin.ofNat (d.1 + 1) t.2.2)) := by
  refine ⟨rfl, rfl, fun s o r => ?_⟩
  simp only [ConfigurationDescription.decode, Set.mem_ofPred_eq, List.mem_map, Prod.exists]
  exact ⟨fun ⟨h1, h2, a, b, c, ht, he1, he2, he3⟩ => by subst he1 he2 he3; exact ⟨h1, h2, a, b, c, ht, rfl⟩,
    fun ⟨h1, h2, a, b, c, ht, heq⟩ => ⟨h1, h2, a, b, c, ht,
        by rcases Prod.mk.inj heq with ⟨rfl, heq'⟩; rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩⟩
private noncomputable def nArgs (objs : List ℕ) (v₀ a : ℕ) (xf : Fin (a + 1) → ℕ) : List ℕ :=
  (List.finRange (a + 1)).map fun i => idxS objs (if xf i ∈ objs then xf i else v₀)
private theorem nArgs_spec {objs : List ℕ} {v₀ : ℕ} (hv₀ : v₀ ∈ objs) (a : ℕ) (xf : Fin (a + 1) → ℕ) :
    (nArgs objs v₀ a xf).length = a + 1 ∧ (∀ m ∈ nArgs objs v₀ a xf, m < objs.length) ∧
      ∀ i : Fin (a + 1), eoXf objs (nArgs objs v₀ a xf) a i = if xf i ∈ objs then xf i else v₀ := by
  refine ⟨by dsimp [nArgs]; simp,
    fun m hm => by dsimp [nArgs] at hm; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm; exact idxSLt (by
        split_ifs <;> assumption),
    fun i => by
      dsimp only [eoXf]; rw [show (nArgs objs v₀ a xf).getD i.val 0 = idxS objs (if xf i ∈ objs then xf i else v₀) by
        rw [gdEq (by dsimp [nArgs]; simp [i.isLt])]; dsimp [nArgs]; simp, gdEq (idxSLt (by split_ifs <;> assumption))]
      exact get_idxS (by split_ifs <;> assumption)⟩
private theorem eoExecC {d : SafetyInput} (hE : d.isEnterOnly = true) (hne : d.2.2.1.2.1 ≠ []) :
    ∀ μs Q trips, EOInv d Q trips → ∀ Q', (d.system.lts (N :=
        ℕ)).MTr Q μs Q' → ∃ steps tripsE, steps.length ≤ μs.length ∧
      (∀ p ∈ steps, p.1 < d.2.1.length ∧ ∃ cd, d.2.1[p.1]? = some cd ∧ eoOkArgs d.2.2.1.2.1 cd p.2 = true) ∧
      eoExec d trips steps = some tripsE ∧ EOInv d Q' tripsE := by
  let O := d.2.2.1.2.1; let v₀ := O.head hne; have hv₀ := List.head_mem hne; intro μs; induction μs with
  | nil => intro Q trips hM Q' hm; cases hm; refine ⟨[], trips, le_refl _, ?_, rfl, hM⟩; intro _ h; cases h
  | cons a _ ih =>
    intro Q trips hM Q' hm; cases hm with
    | stepL htr hmRest =>
      rename_i Qm; rcases htr with ⟨ha, ⟨_, hQeq⟩ | ⟨hHolds, hBodyMtr⟩⟩
      · subst hQeq; obtain ⟨steps, tripsE, hLen, hBnd, hExec, hME⟩ := ih Qm trips hM Q' hmRest
        exact ⟨steps, tripsE, Nat.le_succ_of_le hLen, hBnd, hExec, hME⟩
      · obtain ⟨cd, hcdMem, hdec⟩ := List.mem_map.mp (lmtf.mp ha); let ci := idxS d.2.1 cd
        have hci : d.2.1[ci]? = some cd := get?_idxS hcdMem
        obtain ⟨xf, hHolds, hBodyMtr⟩ := cmdCastMtr hdec a.2 hHolds hBodyMtr
        let args := nArgs O v₀ cd.1 xf; obtain ⟨hALen, hABnd, hAXf⟩ := nArgs_spec hv₀ cd.1 xf
        have hOk : eoOkArgs O cd args = true := by simp only [eoOkArgs, decide_eq_true_eq]; exact ⟨hALen, hABnd⟩
        have hEqf : (fun i => if xf i ∈ O then xf i else v₀) = eoXf O args cd.1 := funext fun i => (hAXf i).symm
        have hHoldsG : (decCmd d.1 cd).Holds (eoXf O args cd.1) Q := hEqf ▸ decHolds.mpr fun t ht => by
          have ht1 := decCond ht hHolds; have hmQ := Q.mem_of_mem_matrix ht1
          have hs1 : xf (Fin.ofNat (cd.1 + 1) t.2.1) ∈ O := by simpa [hM.2.1] using Q.sso hmQ.1
          have ho1 : xf (Fin.ofNat (cd.1 + 1) t.2.2) ∈ O := by simpa [hM.2.1] using hmQ.2
          simp only [hs1, ho1, ↓reduceIte]; exact ht1
        have hOp0 : ∀ op ∈ cd.2.2, op.1.val = 0 := fun op hop => by
          simpa using List.all_eq_true.mp (List.all_eq_true.mp hE cd hcdMem) op hop
        have hBodyG : EoMTr d.1 Q (cd.2.2.map fun op => (decOp d.1 cd.1 op).map (eoXf O args cd.1)) Qm := hEqf ▸
          nX_mtr (v₀ := v₀) hOp0 xf hM.2.1 (by
              simpa [CommandDescription.decode, List.map_map, Function.comp_def] using hBodyMtr)
        obtain ⟨trips', hrun, hM'⟩ := eoRun_fwd hM hOp0 hBodyG
        obtain ⟨steps, tripsE, hLen, hBnd, hExec, hME⟩ := ih Qm trips' hM' Q' hmRest
        refine ⟨(ci, args) :: steps, tripsE, Nat.succ_le_succ hLen, fun p hp => ?_, ?_, hME⟩
        · rcases List.mem_cons.mp hp with rfl | hps; exact ⟨idxSLt hcdMem, cd, hci, hOk⟩; exact hBnd p hps
        · dsimp only [O] at hOk; simp only [eoExec, hci, hOk, ↓reduceIte, (eoHolds_iff hM).mp hHoldsG, hrun, hExec]
private theorem eo_cert_len_le {L a m b1 b2 c1 c2 : ℕ} (ha : a ≤ (L + 1) ^ 3) (_hm : m ≤ L)
    (hb1 : b1 ≤ (a + 1) + a * (3 * (L + 1) ^ 2)) (hb2 : b2 ≤ 3 * (L + 1) ^ 2) (hc1 : c1 ≤ L) (hc2 : c2 ≤ L) :
    b1 + (c1 + 1) + b2 + (c2 + 1) ≤ 12 * (L + 1) ^ 5 := by
  have h1 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
  have h2 : (L + 1) ^ 2 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
  have h3 : (L + 1) ^ 3 ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos L) (by decide)
  have ha1 : a * (3 * (L + 1) ^ 2) ≤ 3 * (L + 1) ^ 5 := by
    calc a * (3 * (L + 1) ^ 2) ≤ (L + 1) ^ 3 * (3 * (L + 1) ^ 2) := Nat.mul_le_mul_right _ ha
      _ = 3 * (L + 1) ^ 5 := by ring
  omega
private theorem decCast {k : ℕ} {cd : CommandDescription} {Q Q₁ Q₂ : EoCfg k}
    {α : Command (Fin (k + 1))} (hdec : decCmd k cd = α) (xf : Fin α.arity → ℕ) (hHolds : α.Holds xf Q)
    {pre post : List (PrimOp (Fin (k + 1)) (Fin α.arity))} {op : PrimOp (Fin (k + 1)) (Fin α.arity)}
    (hBody : α.body = pre ++ op :: post) (hPre : EoMTr k Q (pre.map (PrimOp.map xf)) Q₁)
    (hOp : (op.map xf).Yields Q₁ Q₂) : ∃ xf' : Fin (cd.1 + 1) → ℕ, (decCmd k cd).Holds xf' Q ∧
      ∃ pre' post' : List (PrimOp (Fin (k + 1)) (Fin (cd.1 + 1))), ∃ op' : PrimOp (Fin (k + 1)) (Fin (cd.1 + 1)),
        cd.2.2.map (decOp k cd.1) = pre' ++ op' :: post' ∧ EoMTr k Q (pre'.map (PrimOp.map xf')) Q₁ ∧
        (op'.map xf').Yields Q₁ Q₂ := by
  subst hdec; exact ⟨xf, hHolds, pre, post, op, hBody, hPre, hOp⟩
private theorem eoCertLen {d : SafetyInput} {L : ℕ} (hx : d.1 + 1 ≤ L ∧ d.2.1.length + 1 ≤ L ∧
    d.2.2.1.2.1.length + 1 ≤ L ∧ ∀ cd ∈ d.2.1, cd.1 + 1 ≤ L ∧ cd.2.2.length + 1 ≤ L)
    {steps : List (ℕ × List ℕ)} {lci : ℕ} {largs : List ℕ} {oi : ℕ} {cdL : CommandDescription}
    (hStLen : steps.length ≤ d.2.2.1.2.1.length * d.2.2.1.2.1.length * (d.1 + 1))
    (hStBnd : ∀ p ∈ steps, p.1 < d.2.1.length ∧ ∃ cd, d.2.1[p.1]? = some cd ∧ eoOkArgs d.2.2.1.2.1 cd p.2 = true)
    (hlciLt : lci < d.2.1.length) (hlci : d.2.1[lci]? = some cdL) (hOkL : eoOkArgs d.2.2.1.2.1 cdL largs = true)
    (hoi : oi ≤ L) : (encTC steps lci largs oi).length ≤ 12 * (L + 1) ^ 5 := by
  have hStB : ∀ ci args, ci < d.2.1.length → (∃ cd, d.2.1[ci]? = some cd ∧ eoOkArgs d.2.2.1.2.1 cd args = true) →
      (encNat ci ++ encList encNat args).length ≤ 3 * (L + 1) ^ 2 := fun ci args hci ⟨cd, hcd, hok⟩ => by
    simp only [eoOkArgs, decide_eq_true_eq] at hok; obtain ⟨_, _⟩ := hx.2.2.2 cd (List.mem_of_getElem? hcd)
    have hle := encFlatLe encNat args (L + 1) fun a ha => by rw [encNat_length]; have := hok.2 a ha; omega
    simp only [List.length_append, encNat_length]; nlinarith
  have h1 := encFlatLe (fun p : ℕ × List ℕ => encNat p.1 ++ encList encNat p.2) steps
    (3 * (L + 1) ^ 2) fun p hp => hStB p.1 p.2 (hStBnd p hp).1 (hStBnd p hp).2
  have hStepsLen : steps.length ≤ (L + 1) ^ 3 := by
    have h3 : d.2.2.1.2.1.length * d.2.2.1.2.1.length * (d.1 + 1) ≤ (L + 1) * (L + 1) * (L + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    exact hStLen.trans (h3.trans (le_of_eq (by ring)))
  have h2 := hStB lci largs hlciLt ⟨cdL, hlci, hOkL⟩
  have h2' : (encList encNat largs).length ≤ 3 * (L + 1) ^ 2 := by rw [List.length_append] at h2; omega
  simp only [encTC, List.length_append, encNat_length]
  exact eo_cert_len_le hStepsLen (by omega) h1 h2' ((Nat.le_of_lt hlciLt).trans (by omega)) hoi
/-- Polynomial-time `NPVerifier` for finite-domain `EnterOnly` safety (`enterOnlyUnsafeLang`). -/
def enterOnly_npVerifier : NPVerifier enterOnlyUnsafeLang where
  verify x w := match decSafetyInputEnterOnly x, decTC w with
    | some d, some (steps, lci, largs, oi) =>
        let S := d.2.2.1.1; let O := d.2.2.1.2.1
        let trips0 := d.2.2.1.2.2.map fun t => (t.1, t.2.1, Fin.ofNat (d.1 + 1) t.2.2)
        match eoExec d trips0 steps, d.2.1[lci]? with
        | some tripsE, some cdL =>
            if eoOkArgs O cdL largs && eoHolds d.1 S O tripsE cdL largs then
              match cdL.2.2.take oi, cdL.2.2[oi]? with
              | pre, some op =>
                  let xf := fun i => O.getD (largs.getD (i % (cdL.1 + 1)) 0) 0
                  match runEnterOps d.1 S O tripsE xf pre with
                  | some trips1 => let s := xf op.2.2.1; let o := xf op.2.2.2; let r := Fin.ofNat (d.1 + 1) op.2.1
                      decide (op.1.val = 0 ∧ r = Fin.ofNat (d.1 + 1) d.2.2.2 ∧ s ∈ S ∧ s ∈ O ∧ o ∈ O ∧
                        (s, o, r) ∉ trips1)
                  | none => false
              | _, _ => false
            else false
        | _, _ => false
    | _, _ => false
  certLen := ⟨12, 5⟩; timeBound := ⟨20, 6⟩
  correct x := by
    classical
    cases hx : decSafetyInputEnterOnly x with | none => simp [enterOnlyUnsafeLang, hx] | some d =>
    let S := d.2.2.1.1; let O := d.2.2.1.2.1; have hEnt := decEO_isE hx; have hEntP := d.isEnterOnly_iff.mp hEnt
    have hlang : enterOnlyUnsafeLang x = true ↔ ¬ d.Safe := by
      simp only [enterOnlyUnsafeLang, hx]; exact (@decide_eq_true_eq _ (Classical.propDecidable _)).to_iff
    rw [hlang]; constructor
    · intro hUns; simp only [SafetyInput.Safe, not_not] at hUns; by_cases hObj : O = []
      · exfalso; rcases hUns with ⟨Q, ⟨μs, hMtr⟩, α, hα, xf, _, pre, op, _, hBody, Q₁, _, hPreMtr, hOpY,
          s, o, hNot, hMem⟩
        have hOeq : Q.objects = ∅ := by rw [eoObjEq hEntP hMtr]; simp [ConfigurationDescription.decode, O, hObj]
        have hPreO := (eoOpsInv (fun z hz => by
          obtain ⟨o₀, ho₀, rfl⟩ := List.mem_map.mp hz
          obtain ⟨r, i, j, rfl⟩ := hEntP α hα o₀ (by rw [hBody]; simp [ho₀]); exact ⟨r, xf i, xf j, rfl⟩) hPreMtr).2.1
        have hEq := PrimOp.Yields.eq_enter_of_notMem_of_mem hOpY hNot hMem; cases op with
        | enter r' i' j' => exact (hOeq ▸ hPreO ▸ (pyEnter.mp (by simpa [PrimOp.map] using hOpY)).2.1).elim
        | _ => simp [PrimOp.map] at hEq
      · obtain ⟨Q, hReach, α, hα, xf0, hHolds0, pre0, op0, post0, hBody0, Q₁, Q₂,
          hPreMtr0, hOpY0, s, o, hNot, hMem⟩ := hUns
        obtain ⟨μs, hMtr, hμsLen⟩ := enterOnly_bounded_reach hEntP hReach
        obtain ⟨steps, tripsE, hStLen, hStBnd, hExec, hME⟩ := eoExecC hEnt hObj μs _ _ (cfgInitM d) Q hMtr
        obtain ⟨cdL, hcdLMem, hdec⟩ := List.mem_map.mp (lmtf.mp hα); clear hα
        obtain ⟨xf, hHolds, pre, post, op, hBody, hPreMtr, hOpY⟩ := decCast hdec xf0 hHolds0 hBody0 hPreMtr0 hOpY0
        let lci := idxS d.2.1 cdL; have hlci : d.2.1[lci]? = some cdL := get?_idxS hcdLMem
        have hBodyLen : pre.length < cdL.2.2.length := by have hbl := congrArg List.length hBody; simp at hbl; omega
        let oi := pre.length; let opD := cdL.2.2[oi]
        have hoiD : cdL.2.2[oi]? = some opD := List.getElem?_eq_getElem hBodyLen
        have hPreMap : (cdL.2.2.take oi).map (decOp d.1 cdL.1) = pre := by
          have h1 := congrArg (List.take oi) hBody; rw [← List.map_take] at h1; simpa [oi] using h1.trans List.take_left
        have hOpDec : decOp d.1 cdL.1 opD = op := by
          have h1 := congrArg (fun l => GetElem?.getElem? l oi) hBody
          simp only [List.getElem?_map, hoiD, Option.map_some, oi, List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at h1; exact Option.some.inj h1
        let v₀L := O.head hObj; let largs := nArgs O v₀L cdL.1 xf
        obtain ⟨hALen, hABnd, hAXf⟩ := nArgs_spec (List.head_mem hObj) cdL.1 xf
        have hOkL : eoOkArgs O cdL largs = true := by simp only [eoOkArgs, decide_eq_true_eq]; exact ⟨hALen, hABnd⟩
        let xfN := eoXf O largs cdL.1
        have hEqfL : (fun i => if xf i ∈ O then xf i else v₀L) = xfN := funext fun i => (hAXf i).symm
        have hHoldsN : (decCmd d.1 cdL).Holds xfN Q := hEqfL ▸ decHolds.mpr fun t ht => by
          have ht1 := decCond ht hHolds; have hmQ := Q.mem_of_mem_matrix ht1
          have hs1 : xf (Fin.ofNat (cdL.1 + 1) t.2.1) ∈ O := by simpa [hME.2.1] using Q.sso hmQ.1
          have ho1 : xf (Fin.ofNat (cdL.1 + 1) t.2.2) ∈ O := by simpa [hME.2.1] using hmQ.2
          simp only [hs1, ho1, ↓reduceIte]; exact ht1
        have hOp0Pre : ∀ op' ∈ cdL.2.2.take oi, op'.1.val = 0 := fun op' hop' => by
          simpa using List.all_eq_true.mp (List.all_eq_true.mp hEnt cdL hcdLMem) op' (List.mem_of_mem_take hop')
        have hPreMtrG : EoMTr d.1 Q ((cdL.2.2.take oi).map fun op' => (decOp d.1 cdL.1 op').map xfN) Q₁ := hEqfL ▸
          nX_mtr (v₀ := v₀L) hOp0Pre xf hME.2.1 (by simpa [List.map_map, Function.comp_def] using
            (show EoMTr d.1 Q (List.map (PrimOp.map xf) (List.map (decOp d.1 cdL.1)
              (cdL.2.2.take oi))) Q₁ by rw [hPreMap]; exact hPreMtr))
        obtain ⟨trips1, hrun1, hM1⟩ := eoRun_fwd hME hOp0Pre hPreMtrG
        have hEq := PrimOp.Yields.eq_enter_of_notMem_of_mem hOpY hNot hMem; have hopD0 : opD.1.val = 0 := by
          simpa using List.all_eq_true.mp (List.all_eq_true.mp hEnt cdL hcdLMem) opD (List.getElem_mem hBodyLen)
        have hOpEq : (decOp d.1 cdL.1 opD).map xf = .enter (Fin.ofNat (d.1 + 1) d.2.2.2) s o := hOpDec.symm ▸ hEq
        dsimp only [OperationDescription.decode] at hOpEq; simp only [hopD0, PrimOp.map, PrimOp.enter.injEq] at hOpEq
        obtain ⟨hrEq, hsEq, hoEq⟩ := hOpEq
        obtain ⟨hs1, ho1, _⟩ := pyEnter.mp (hEq ▸ hOpY : (PrimOp.enter (Fin.ofNat (d.1 + 1) d.2.2.2) s o).Yields Q₁ Q₂)
        have hsMem : s ∈ S ∧ s ∈ O := (by simpa [hM1.1] using hs1); have hoMem : o ∈ O := by simpa [hM1.2.1] using ho1
        have hsXf : xfN (Fin.ofNat (cdL.1 + 1) opD.2.2.1) = s := by
          dsimp only [xfN]; rw [hAXf]; simp only [hsEq, hsMem.2, ↓reduceIte]
        have hoXf : xfN (Fin.ofNat (cdL.1 + 1) opD.2.2.2) = o := by
          dsimp only [xfN]; rw [hAXf]; simp only [hoEq, hoMem, ↓reduceIte]
        refine ⟨encTC steps lci largs oi, ?_, ?_⟩
        · have hO0 : (decCfg d.1 d.2.2.1).objects_finite.toFinset.card ≤ O.length :=
            (Finset.card_le_card fun z hz => by
                simpa [ConfigurationDescription.decode] using hz).trans (List.toFinset_card_le _)
          have hBnds := decEO_bnds hx; have hCd := hBnds.2.2.2 cdL hcdLMem
          exact eoCertLen hBnds (hStLen.trans (hμsLen.trans (Nat.mul_le_mul (Nat.mul_le_mul hO0 hO0)
            (le_of_eq (Fintype.card_fin (d.1 + 1)))))) hStBnd (idxSLt hcdLMem) hlci hOkL (by omega)
        · simp only [decTC_enc, O, hlci, hOkL, (eoHolds_iff hME).mp hHoldsN, hExec, hoiD, hrun1,
            show O.getD (largs.getD (opD.2.2.1 % (cdL.1 + 1)) 0) 0 = s from hsXf,
            show O.getD (largs.getD (opD.2.2.2 % (cdL.1 + 1)) 0) 0 = o from hoXf, Bool.true_and, ↓reduceIte]
          rw [decide_eq_true_eq]
          exact ⟨hopD0, hrEq, hsMem.1, hsMem.2, hoMem, fun h => hNot ((hM1.2.2 s o _).mpr ⟨hs1, ho1, hrEq ▸ h⟩)⟩
    · rintro ⟨w, _, hVer⟩; cases hw : decTC w with | none => simp [hw] at hVer | some cert =>
      rcases cert with ⟨steps, lci, largs, oi⟩; simp only [hw] at hVer
      let trips0 := d.2.2.1.2.2.map fun t => (t.1, t.2.1, Fin.ofNat (d.1 + 1) t.2.2)
      cases hex : eoExec d trips0 steps with | none => rw [hex] at hVer; simp at hVer | some tripsE =>
      cases hlci : d.2.1[lci]? with | none => rw [hex, hlci] at hVer; simp at hVer | some cdL =>
      rw [hex, hlci] at hVer; dsimp only at hVer; split_ifs at hVer with hk
      obtain ⟨_, hHd⟩ := Bool.and_eq_true_iff.mp hk
      cases hopi : cdL.2.2[oi]? with | none => rw [hopi] at hVer; simp at hVer | some opD =>
      rw [hopi] at hVer; dsimp only at hVer; cases hrun1 : runEnterOps d.1 S O tripsE
          (fun i => O.getD (largs.getD (i % (cdL.1 + 1)) 0) 0) (cdL.2.2.take oi) with
      | none => rw [hrun1] at hVer; simp at hVer
      | some trips1 =>
        rw [hrun1] at hVer; dsimp only at hVer; rw [decide_eq_true_eq] at hVer
        obtain ⟨hop0, hrEq, hsS, hsO, hoO, hNot1⟩ := hVer
        obtain ⟨Q, hReach, hME⟩ := eoExecS hEnt steps trips0 _ tripsE (cfgInitM d) hex
        have hOp0Pre : ∀ op' ∈ cdL.2.2.take oi, op'.1.val = 0 := fun op' hop' => by
          simpa using List.all_eq_true.mp (List.all_eq_true.mp hEnt cdL (List.mem_of_getElem? hlci)) op'
            (List.mem_of_mem_take hop')
        obtain ⟨Q₁, hPreMtr, hM1⟩ := eoRun_bwd hME hOp0Pre trips1 hrun1; let xfL := eoXf O largs cdL.1
        have hs1 : xfL (Fin.ofNat (cdL.1 + 1) opD.2.2.1) ∈ Q₁.subjects := by simpa [xfL, hM1.1] using ⟨hsS, hsO⟩
        have ho1 : xfL (Fin.ofNat (cdL.1 + 1) opD.2.2.2) ∈ Q₁.objects := by simpa [xfL, hM1.2.1] using hoO
        have hOpMap : (decOp d.1 cdL.1 opD).map xfL = .enter (Fin.ofNat (d.1 + 1) d.2.2.2)
            (xfL (Fin.ofNat (cdL.1 + 1) opD.2.2.1)) (xfL (Fin.ofNat (cdL.1 + 1) opD.2.2.2)) := by
              simp only [OperationDescription.decode, hop0, PrimOp.map]; rw [hrEq]
        have hBody : (decCmd d.1 cdL).body = ((cdL.2.2.take oi).map (decOp d.1 cdL.1)) ++
            (decOp d.1 cdL.1 opD) :: ((cdL.2.2.drop (oi + 1)).map (decOp d.1 cdL.1)) := by
          have hi := (List.getElem?_eq_some_iff.mp hopi).1
          have hSp : cdL.2.2.take oi ++ opD :: cdL.2.2.drop (oi + 1) = cdL.2.2 := by
            rw [← Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hopi), ← List.drop_eq_getElem_cons hi,
                List.take_append_drop]
          conv_lhs => simp only [CommandDescription.decode]; rw [← hSp, List.map_append, List.map_cons]
        have hPreMtr' : EoMTr d.1 Q (List.map (PrimOp.map xfL) (List.map (decOp d.1 cdL.1) (cdL.2.2.take oi))) Q₁ := by
          rw [List.map_map]; exact hPreMtr
        exact fun hSafe => hSafe ⟨Q, hReach, decCmd d.1 cdL,
          lmtf.mpr (List.mem_map.mpr ⟨cdL, List.mem_of_getElem? hlci, rfl⟩),
          xfL, (eoHolds_iff hME).mpr hHd, _, _, _, hBody, Q₁, cfgEnter _ (xfL _) (xfL _) Q₁ hs1 ho1, hPreMtr',
          hOpMap ▸ pyEnter.mpr ⟨hs1, ho1, rfl⟩, xfL _, xfL _, fun h => hNot1 (by
            have ht := ((hM1.2.2 _ _ _).mp h).2.2; dsimp only [xfL, eoXf] at ht ⊢; change (O.getD (largs.getD
              (opD.2.2.1 % (cdL.1 + 1)) 0) 0, O.getD (largs.getD (opD.2.2.2 % (cdL.1 + 1)) 0) 0,
              Fin.ofNat (d.1 + 1) d.2.2.2) ∈ trips1 at ht; rw [← hrEq] at ht; exact ht),
          mCfgEnt.mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
private def satCOk {n : ℕ} (c : GJS3Clause n) (t8 : Fin 8) : Bool :=
  (if c.1.neg then !decide (t8.val % 2 = 1) else decide (t8.val % 2 = 1)) ||
  (if c.2.1.neg then !decide ((t8.val / 2) % 2 = 1) else decide ((t8.val / 2) % 2 = 1)) ||
  (if c.2.2.neg then !decide ((t8.val / 4) % 2 = 1) else decide ((t8.val / 4) % 2 = 1))
/-- Compact 10-vertex reduction instance mapping `3-SAT` (`n, φ`) into an `EnterOnly` `SafetyInput`. -/
def satToEnterOnly (n : ℕ) (φ : GJS3SAT n) : SafetyInput := let m := φ.length
  let cond := (List.finRange m).flatMap fun j => let c := φ[j]
    [(3 + j.val, n + j.val, n + j.val), (0, n + j.val, c.1.var.val),
     (1, n + j.val, c.2.1.var.val), (2, n + j.val, c.2.2.var.val)]
  let baseTrips := (List.finRange 8).flatMap fun t =>
    [(2 + t.val, bif decide (t.val % 2 = 1) then 1 else 0, 0),
     (2 + t.val, bif decide ((t.val / 2) % 2 = 1) then 1 else 0, 1),
     (2 + t.val, bif decide ((t.val / 4) % 2 = 1) then 1 else 0, 2)]
  let clTrips := (List.finRange m).flatMap fun j =>
    (List.finRange 8).flatMap fun t =>
      if satCOk φ[j] t then [(2 + t.val, 2 + t.val, 3 + j.val)] else []
  (m + 3, [(n + m, cond, [(⟨0, by decide⟩, m + 3, 0, 0)])], (List.range 10, List.range 10, baseTrips ++ clTrips), m + 3)
private theorem satSafeIff {n : ℕ} (φ : GJS3SAT n) : IsSat3SAT φ ↔ ¬ (satToEnterOnly n φ).Safe := by
  let m := φ.length; let d := satToEnterOnly n φ; let Q₀ := decCfg d.1 d.2.2.1
  let rd : ℕ → Fin (d.1 + 1) := Fin.ofNat (d.1 + 1); let nv : ℕ → Fin (n + m + 1) := Fin.ofNat (n + m + 1)
  have hfo : ∀ (n' a' : ℕ), (Fin.ofNat (n' + 1) a').val = a' % (n' + 1) := fun _ _ => rfl
  have hMlt : ∀ {n' a' : ℕ}, a' < n' + 1 → (Fin.ofNat (n' + 1) a').val = a' := fun h => Nat.mod_eq_of_lt h
  have hTripMem : ∀ {t s o r}, t ∈ d.2.2.1.2.2 → t = (s, o, r) → r < m + 3 ∧ ∃ t8 : Fin 8, s = 2 + t8.val ∧
      ((o = (bif decide (t8.val % 2 = 1) then 1 else 0) ∧ r = 0) ∨ (o = (bif decide ((t8.val / 2) % 2 =
          1) then 1 else 0) ∧ r = 1) ∨
       (o = (bif decide ((t8.val / 4) % 2 = 1) then 1 else 0) ∧ r = 2) ∨ (∃ j : Fin m, o = s ∧ r = 3 + j.val ∧
           satCOk φ[j] t8 = true)) := by
    intro t s o r ht heq
    simp only [d, satToEnterOnly, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at ht
    subst heq; rcases ht with ⟨t8, ht8⟩ | ⟨j, t8, ht8⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht8
      rcases ht8 with h1 | h1 | h1 <;> cases h1 <;> exact ⟨by omega, t8, rfl, by simp⟩
    · split_ifs at ht8 with hev; simp only [List.mem_singleton] at ht8; cases ht8
      exact ⟨by omega, t8, rfl, Or.inr (Or.inr (Or.inr ⟨j, rfl, rfl, hev⟩))⟩; cases ht8
  constructor
  · rintro ⟨a, ha⟩ hSafe; apply hSafe
    let xf : Fin (n + m + 1) → ℕ := fun i => if h : i.val < n then bif a ⟨i.val,
        h⟩ then 1 else 0 else if h2 : i.val - n < m then
      let c := φ[i.val - n]'h2; 2 + ((if a c.1.var then 1 else 0) + 2 * (if a c.2.1.var then 1 else 0) + 4 *
          (if a c.2.2.var then 1 else 0)) else 0
    let cmd := decCmd d.1 (n + m, (List.finRange m).flatMap fun j => let c := φ[j]
      [(3 + j.val, n + j.val, n + j.val), (0, n + j.val, c.1.var.val), (1, n + j.val, c.2.1.var.val), (2, n + j.val,
          c.2.2.var.val)], [(⟨0, by decide⟩, m + 3, 0, 0)])
    have hHolds : cmd.Holds xf Q₀ := decHolds.mpr fun t ht => by
      simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ⟨j, hjt⟩; let c := φ[j]; let b0 := a c.1.var; let b1 := a c.2.1.var; let b2 := a c.2.2.var
      have hBits : ∀ x0 x1 x2 : Bool, let k :=
        (if x0 then 1 else 0) + 2 * (if x1 then 1 else 0) + 4 * (if x2 then 1 else 0)
          decide (k % 2 = 1) = x0 ∧ decide ((k / 2) % 2 = 1) = x1 ∧ decide ((k / 4) % 2 = 1) = x2 := fun x0 x1 x2 => by
            cases x0 <;> cases x1 <;> cases x2 <;> decide
      let t8 : Fin 8 := ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0),
          by cases b0 <;> cases b1 <;> cases b2 <;> simp⟩
      obtain ⟨hb0, hb1, hb2⟩ := hBits b0 b1 b2; have hxfJ : xf (nv (n + j.val)) = 2 + t8.val := by
        simp [xf, nv, Nat.mod_eq_of_lt (show n + j.val < n + m + 1 by omega), t8, c, b0, b1, b2]
      have hJ : xf (nv (n + j.val)) ∈ List.range 10 := hxfJ ▸ List.mem_range.mpr (by omega)
      have hxfV : ∀ v : Fin n, xf (nv v.val) = bif a v then 1 else 0 := fun v => by
        simp [xf, nv, Nat.mod_eq_of_lt (show v.val < n + m + 1 by omega)]
      have hVMem : ∀ b : Bool, (bif b then 1 else 0) ∈ List.range 10 := fun b => by cases b <;> decide
      have hev : satCOk c t8 = true := by
        dsimp only [satCOk]; rw [hb0, hb1, hb2]
        simpa [evalGJS3Clause, evalGJS2Lit, b0, b1, b2] using ha c (List.getElem_mem j.isLt)
      rcases hjt with rfl | rfl | rfl | rfl
      · exact ⟨⟨hJ, hJ⟩, hJ, (2 + t8.val, 2 + t8.val, 3 + j.val), List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,
          List.mem_finRange _, List.mem_flatMap.mpr
          ⟨t8, List.mem_finRange _,
              by simp only [c] at hev; simp only [hev, ↓reduceIte, List.mem_singleton]⟩⟩), hxfJ.symm, hxfJ.symm, rfl⟩
      · exact ⟨⟨hJ, hJ⟩, (hxfV c.1.var).symm ▸ hVMem b0, (2 + t8.val, bif b0 then 1 else 0, 0), List.mem_append_left _
          (List.mem_flatMap.mpr ⟨t8, List.mem_finRange _, by rw [hb0]; exact .head _⟩), hxfJ.symm, (hxfV _).symm, rfl⟩
      · exact ⟨⟨hJ, hJ⟩, (hxfV c.2.1.var).symm ▸ hVMem b1, (2 + t8.val, bif b1 then 1 else 0, 1),
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨t8, List.mem_finRange _,
              by rw [hb1]; exact .tail _ (.head _)⟩), hxfJ.symm, (hxfV _).symm, rfl⟩
      · exact ⟨⟨hJ, hJ⟩, (hxfV c.2.2.var).symm ▸ hVMem b2, (2 + t8.val, bif b2 then 1 else 0, 2),
          List.mem_append_left _ (List.mem_flatMap.mpr ⟨t8, List.mem_finRange _,
              by rw [hb2]; exact .tail _ (.tail _ (.head _))⟩), hxfJ.symm, (hxfV _).symm, rfl⟩
    have h0S : xf 0 ∈ Q₀.subjects := by
      have hlt : xf 0 < 10 := by dsimp only [xf]; split_ifs; exact (by cases a _ <;> decide); all_goals omega
      exact ⟨List.mem_range.mpr hlt, List.mem_range.mpr hlt⟩
    have hNot0 : rd d.2.2.2 ∉ Q₀.matrix (xf 0) (xf 0) := by
      rintro ⟨_, _, ⟨_, _, r'⟩, ht, _, _, hr⟩; have hrlt := (hTripMem ht rfl).1; have hv := congrArg Fin.val hr
      dsimp only [rd, d, satToEnterOnly] at hv; rw [hMlt (by omega), hMlt (by omega)] at hv; omega
    exact ⟨Q₀, .refl _ _, cmd, lmtf.mpr (by dsimp only [cmd, d, satToEnterOnly, m]; exact List.mem_singleton.mpr rfl),
      xf, hHolds, [], .enter (rd d.2.2.2) (nv 0) (nv 0), [], rfl, Q₀, cfgEnter _ (xf 0) (xf 0) Q₀ h0S
          (Q₀.sso h0S), .refl,
      pyEnter.mpr ⟨h0S, Q₀.sso h0S, rfl⟩, xf 0, xf 0, hNot0, mCfgEnt.mpr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  · intro hUns; simp only [SafetyInput.Safe, not_not] at hUns
    obtain ⟨Q, ⟨μs, hMtr⟩, α, hα, xf, hHolds, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hUns
    have hReachLt : ∀ μs Q₁ Q₂, (d.system.lts (N := ℕ)).MTr Q₁ μs Q₂ → (∀ s o (r : Fin (d.1 + 1)), r.val < m + 3 →
        (r ∈ Q₁.matrix s o ↔ r ∈ Q₀.matrix s o)) →
        ∀ s o (r : Fin (d.1 + 1)), r.val < m + 3 → (r ∈ Q₂.matrix s o ↔ r ∈ Q₀.matrix s o) := by
      intro μs'; induction μs' with
      | nil => intro _ _ hm h; cases hm; exact h
      | cons a _ ih =>
        intro Q₁ Q₂ hm h1; cases hm with
        | stepL htr hmRest =>
          apply ih _ Q₂ hmRest; rcases htr with ⟨ha, ⟨_, rfl⟩ | ⟨_, hBM⟩⟩; exact h1
          rcases a with ⟨α', xf'⟩; dsimp only at ha hBM; obtain ⟨cd, hcd, hdec⟩ := List.mem_map.mp (lmtf.mp ha)
          simp only [d, satToEnterOnly, List.mem_singleton] at hcd; subst cd; subst hdec
          have hB := eoOpsInv (ops := (decCmd d.1 _).body.map (PrimOp.map xf')) (fun op hop => by
            dsimp only [CommandDescription.decode] at hop
            simp only [OperationDescription.decode, List.map_cons, List.map_nil, List.mem_singleton] at hop; rw [hop]
            exact ⟨_, _, _, rfl⟩) hBM
          intro s o r hrlt; rw [← h1 s o r hrlt]
          refine ⟨fun hr => (hB.2.2.2 s o r hr).elim id fun hm => ?_, fun hr => hB.2.2.1 s o hr⟩
          exfalso; dsimp only [CommandDescription.decode] at hm
          simp only [OperationDescription.decode, List.map_cons, List.map_nil, List.mem_singleton] at hm
          obtain ⟨hre, _, _⟩ := PrimOp.enter.inj hm; have hv := congrArg Fin.val hre
          dsimp only [d, satToEnterOnly] at hv; rw [hMlt (by omega)] at hv; omega
    have hQlt := hReachLt μs Q₀ Q hMtr (fun _ _ _ _ => Iff.rfl); obtain ⟨cd, hcd, hdec⟩ := List.mem_map.mp (lmtf.mp hα)
    simp only [satToEnterOnly, List.mem_singleton] at hcd; subst cd; subst hdec
    refine ⟨fun i => decide (xf (nv i.val) = 1), fun c hc => ?_⟩
    obtain ⟨jIdx, hjLt, rfl⟩ := List.mem_iff_getElem.mp hc; let j : Fin m := ⟨jIdx, hjLt⟩
    have hC := fun t' (ht' : t' ∈ _) => decCond ht' hHolds
    have hc1 := hC (3 + j.val, n + j.val, n + j.val) (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩)
    have hc2 := hC (0, n + j.val, φ[j].1.var.val) (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩)
    have hc3 := hC (1, n + j.val, φ[j].2.1.var.val) (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩)
    have hc4 := hC (2, n + j.val, φ[j].2.2.var.val) (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, by simp⟩)
    have hModK : ∀ {k}, k < m + 3 → (rd k).val < m + 3 := fun {k} hk => by
      dsimp only [rd, d, satToEnterOnly]; rw [hMlt (by omega)]; exact hk
    rw [hQlt _ _ _ (hModK (by have := j.isLt; omega))] at hc1; rw [hQlt _ _ _ (hModK (by omega))] at hc2 hc3 hc4
    obtain ⟨_, _, ⟨s', o', r'⟩, ht1, hs1, _, hr1⟩ := hc1; obtain ⟨_, t8, hsJ, hc1'⟩ := hTripMem ht1 rfl
    have hLt : ∀ {u}, u < 3 + j.val → rd (3 + j.val) ≠ rd u := fun {u} hu heq => by
      have hv := congrArg Fin.val heq; dsimp only [rd, d, satToEnterOnly] at hv
      rw [hMlt (show 3 + j.val < m + 4 by have := j.isLt; omega), hMlt (by omega)] at hv; omega
    rcases hc1' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨j', _, rfl, hev⟩
    · dsimp only at hr1; exact absurd hr1.symm (hLt (by omega))
    · dsimp only at hr1; exact absurd hr1.symm (hLt (by omega))
    · dsimp only at hr1; exact absurd hr1.symm (hLt (by omega))
    · have hjEq : j' = j := Fin.ext (by
        have hv := congrArg Fin.val hr1; dsimp only [rd, d, satToEnterOnly] at hv
        rw [hMlt (show 3 + j'.val < m + 4 by have := j'.isLt; omega), hMlt (show 3 + j.val < m +
            4 by have := j.isLt; omega)] at hv; omega)
      subst j'; rw [← hs1, hsJ] at hc2 hc3 hc4
      have hFin : ∀ b : Bool, decide ((bif b then 1 else 0) = 1) = b := fun b => by cases b <;> rfl
      have hV : ∀ (k : ℕ) (v : Fin n), k < 3 → rd k ∈ Q₀.matrix (2 + t8.val) (xf (nv v.val)) →
          decide (xf (nv v.val) = 1) = (if k = 0 then decide (t8.val % 2 = 1) else if k = 1 then
              decide ((t8.val / 2) % 2 = 1) else decide ((t8.val / 4) % 2 = 1)) := by
        intro k v hk hCk; obtain ⟨_, _, ⟨s'', o'', r''⟩, ht', hs', ho', hr'⟩ := hCk
        obtain ⟨_, t8', hsJ', hc'⟩ := hTripMem ht' rfl
        have ht8eq : t8' = t8 := Fin.ext (by have := hsJ'.symm.trans hs'; omega); subst ht8eq
        have hkMod : (rd k).val = k := by dsimp only [rd, d, satToEnterOnly]; exact hMlt (by omega)
        have hrv : (rd r'').val = r'' % (m + 4) := by dsimp only [rd, d, satToEnterOnly]; rw [hfo]
        have hkr : r'' % (m + 4) = k := hrv.symm.trans ((congrArg Fin.val hr').trans hkMod)
        rcases hc' with ⟨hO, rfl⟩ | ⟨hO, rfl⟩ | ⟨hO, rfl⟩ | ⟨j'', _, rfl, _⟩
        · obtain rfl : k = 0 := (Nat.mod_eq_of_lt (by omega) ▸ hkr).symm; simp [← ho', hO]
        · obtain rfl : k = 1 := (Nat.mod_eq_of_lt (by omega) ▸ hkr).symm; simp [← ho', hO]
        · obtain rfl : k = 2 := (Nat.mod_eq_of_lt (by omega) ▸ hkr).symm; simp [← ho', hO]
        · rw [Nat.mod_eq_of_lt (by have := j''.isLt; omega)] at hkr; omega
      have h0 := hV 0 φ[j].1.var (by decide) hc2; have h1 := hV 1 φ[j].2.1.var (by decide) hc3
      have h2 := hV 2 φ[j].2.2.var (by decide) hc4
      change evalGJS3Clause (fun i => decide (xf (nv i.val) = 1)) φ[j] = true
      dsimp only [evalGJS3Clause, evalGJS2Lit, satCOk] at hev ⊢; rw [h0, h1, h2]; simp only [↓reduceIte]; exact hev
private theorem dec3Bnds {w : Word} {n : ℕ} {φ : GJS3SAT n} (h : dec3SAT w = some ⟨n, φ⟩) :
    n + 1 ≤ w.length ∧ φ.length + 1 ≤ w.length := by
  have hLit : ∀ x r1 r2, decRawLit r1 = some (x, r2) → r2.length + 1 ≤ r1.length := fun _ r1 r2 hl => by
    cases r1 with | nil => cases hl | cons _ bs =>
      simp only [decRawLit] at hl; cases hd : decNat bs with | none => simp [hd] at hl | some p =>
      rcases p with ⟨_, _⟩; simp only [hd, Option.some.injEq, Prod.mk.injEq] at hl
      have := decNatLen hd; cases hl.2; simp; omega
  have hCl : ∀ c r1 r2, decRaw3Clause r1 = some (c, r2) → r2.length + 1 ≤ r1.length := fun _ r1 r2 hc => by
    unfold decRaw3Clause at hc; cases h1 : decRawLit r1 with | none => simp [h1] at hc | some p1 =>
    cases h2 : decRawLit p1.2 with | none => simp [h1, h2] at hc | some p2 =>
    cases h3 : decRawLit p2.2 with | none => simp [h1, h2, h3] at hc | some p3 =>
    simp only [h1, h2, h3, Option.some.injEq, Prod.mk.injEq] at hc
    have := hLit _ _ _ h1; have := hLit _ _ _ h2; have := hLit _ _ _ h3; cases hc.2; omega
  unfold dec3SAT at h; cases h1 : decNat w with | none => simp [h1] at h | some p =>
  rcases p with ⟨n', r1⟩; simp only [h1] at h; cases h2 : decList decRaw3Clause r1 with
  | none => simp [h2] at h
  | some q =>
    rcases q with ⟨cs, r2⟩; cases r2 with | cons _ _ => simp [h2] at h | nil =>
    simp only [h2] at h; split_ifs at h; simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, hφ⟩ := h; have hlen := congrArg List.length (eq_of_heq hφ); simp only [List.length_pmap] at hlen
    have := decNatLen h1; have := decListLen hCl h2; exact ⟨by omega, by omega⟩
private theorem satRedLe {L m : ℕ} (hm : m + 1 ≤ L) (n1 n2 n3 n4 n5 n6 l1 l2 : ℕ)
    (hn1 : n1 ≤ m + 4) (hn2 : n2 ≤ L + m + 1) (hn3 : n3 ≤ 130) (hn4 : n4 ≤ 130)
    (hn5 : n5 ≤ l1 + 1 + l1 * (3 * (2 * L + 10) + 3)) (hn6 : n6 ≤ m + 4)
    (hl1 : l1 ≤ 24 + 8 * m) (hl2 : l2 ≤ (4 * m + 1) + 4 * m * (3 * (2 * L + 10) + 3)) :
    n1 + (n2 + 1 + (l2 + (m + 7 + 1) + 1) + 1 + (n3 + (n4 + (n5 + n6)))) ≤ 2000 * (L + 1) ^ 2 := by
  have h1 : l1 * (3 * (2 * L + 10) + 3) ≤ (24 + 8 * L) * (6 * L + 33) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 4 * m * (3 * (2 * L + 10) + 3) ≤ 4 * L * (6 * L + 33) := Nat.mul_le_mul (by omega) (by omega)
  have h3 : (24 + 8 * L) * (6 * L + 33) + 4 * L * (6 * L + 33) + 20 * L + 340 ≤ 2000 * (L + 1) ^ 2 :=
    by rw [Nat.pow_two]; nlinarith
  omega
/-- **HRU '76 Theorem 2 (`NP`-Completeness of Finite-Domain `EnterOnly` Safety):**
Polynomial-time many-one reduction `3-SAT ≤_m^p EnterOnlyUnsafe`, paired with `enterOnly_npVerifier`. -/
def threeSAT_to_enterOnly_red : PolyManyOneRed threeSATLang enterOnlyUnsafeLang where
  map w := match dec3SAT w with | some ⟨n, φ⟩ => encSafetyInput (satToEnterOnly n φ) | none => []
  lenBound := ⟨2000, 2⟩
  timeBound := ⟨3000, 2⟩
  map_len_le x := by
    cases hx : dec3SAT x with
    | none => simp [PolyBound.eval]
    | some s =>
    rcases s with ⟨n, φ⟩; obtain ⟨hn, hm⟩ := dec3Bnds hx; let L := x.length; let m := φ.length
    let d := satToEnterOnly n φ; let B := 2 * L + 10
    have hmL : ∀ {u}, u < m → u ≤ B := fun hu => Nat.le_trans (Nat.le_of_lt hu) (by dsimp only [B, L, m]; omega)
    have hBif : ∀ b : Bool, (bif b then 1 else 0) ≤ 1 := fun b => by cases b <;> decide
    have hEnc3 : ∀ (xs : List (ℕ × ℕ × ℕ)) B, (∀ t ∈ xs, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B) →
        (encList encNat3 xs).length ≤ (xs.length + 1) + xs.length * (3 * B + 3) := fun xs B hB =>
      encFlatLe _ xs (3 * B + 3) fun t ht => by
        obtain ⟨h1, h2, h3⟩ := hB t ht; simp only [encNat3, List.length_append, encNat_length]; omega
    have hCondB : ∀ t ∈ d.2.1.head!.2.1, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B := fun t ht => by
      simp only [d, satToEnterOnly, List.head!_cons, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      have hmLen : m ≤ L := Nat.le_of_lt hm; have hnLen : n ≤ L := Nat.le_of_lt hn; dsimp only [B, L, m] at hmLen ⊢
      rcases ht with ⟨j, rfl | rfl | rfl | rfl⟩ <;> dsimp only
      exacts [⟨by have := j.isLt; omega, by have := j.isLt; omega, by have := j.isLt; omega⟩,
        ⟨Nat.zero_le _, by have := j.isLt; omega, by have := φ[j].1.var.isLt; omega⟩,
        ⟨by omega, by have := j.isLt; omega, by have := φ[j].2.1.var.isLt; omega⟩,
        ⟨by omega, by have := j.isLt; omega, by have := φ[j].2.2.var.isLt; omega⟩]
    have hTripsB : ∀ t ∈ d.2.2.1.2.2, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B := fun t ht => by
      simp only [d, satToEnterOnly, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      dsimp only [B, L]; rcases ht with ⟨t8, rfl | rfl | rfl⟩ | ⟨j, t8, ht8⟩ <;> (try dsimp only)
      exacts [⟨by have := t8.isLt; omega, by have := hBif (decide (t8.val % 2 = 1)); omega, by omega⟩,
        ⟨by have := t8.isLt; omega, by have := hBif (decide ((t8.val / 2) % 2 = 1)); omega, by omega⟩,
        ⟨by have := t8.isLt; omega, by have := hBif (decide ((t8.val / 4) % 2 = 1)); omega, by omega⟩,
        by split_ifs at ht8; swap; cases ht8
           simp only [List.mem_singleton] at ht8; subst ht8; dsimp only
           exact ⟨by have := t8.isLt; omega, by have := t8.isLt; omega, by have := hmL j.isLt; omega⟩]
    have hF : ∀ {α} (l : List α) (f : α → List (ℕ × ℕ × ℕ)) c,
        (∀ a, (f a).length ≤ c) → (l.flatMap f).length ≤ l.length * c := by
      intro α l f c hc; induction l with | nil => simp | cons a _ ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; have := hc a; omega
    have hTripsLen : d.2.2.1.2.2.length ≤ 24 + 8 * m := by
      have hB : ((List.finRange 8).flatMap fun t : Fin 8 =>
          [(2 + t.val, bif decide (t.val % 2 = 1) then 1 else 0, 0),
           (2 + t.val, bif decide ((t.val / 2) % 2 = 1) then 1 else 0, 1),
           (2 + t.val, bif decide ((t.val / 4) % 2 = 1) then 1 else 0, 2)]).length = 24 := by decide
      have hC := hF (List.finRange m) (fun j => (List.finRange 8).flatMap fun t : Fin 8 =>
          if satCOk φ[j] t then [(2 + t.val, 2 + t.val, 3 + j.val)] else []) 8 fun j => by
        simpa [List.length_finRange] using hF (List.finRange 8)
          (fun t : Fin 8 => if satCOk φ[j] t then [(2 + t.val, 2 + t.val, 3 + j.val)] else []) 1
          fun t => by split_ifs <;> simp
      dsimp only [d, satToEnterOnly, m] at *; rw [List.length_append, hB]; rw [List.length_finRange] at hC; omega
    have hF4 : ∀ {α} (l : List α) (f : α → List (ℕ × ℕ × ℕ)),
        (∀ a, (f a).length = 4) → (l.flatMap f).length = 4 * l.length := by
      intro α l f hf; induction l with | nil => simp | cons a _ ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, hf a, ih]; omega
    have hCondLen : d.2.1.head!.2.1.length = 4 * m := by
      dsimp only [d, satToEnterOnly]; rw [List.head!_cons]; dsimp only
      exact (hF4 (List.finRange m) _ (fun _ => rfl)).trans (by rw [List.length_finRange])
    have hEnc10 : (encList encNat (List.range 10)).length ≤ 130 := by decide
    have h1 := hEnc3 _ B hCondB; rw [hCondLen] at h1; have h2 := hEnc3 _ B hTripsB
    let op0 : OperationDescription := (⟨0, by decide⟩, m + 3, 0, 0); have hLcmd : (encList encCmdDesc d.2.1).length =
        (encNat d.2.1.head!.1).length + 1 + ((encList encNat3 d.2.1.head!.2.1).length + (m + 7 + 1) + 1) + 1 := by
      have hOpL : (encOpDesc op0).length = m + 7 := by
        simp only [op0, encOpDesc, encNat3, List.length_append, encNat_length]; omega
      have hOpList : (encList encOpDesc [op0]).length = m + 9 := by
        change (encNat 1 ++ encOpDesc op0 ++ []).length = _
        simp only [List.append_nil, List.length_append, encNat_length, hOpL]; omega
      have h1c : (encList encCmdDesc d.2.1).length =
          2 + ((encNat (n + m)).length + ((encList encNat3 d.2.1.head!.2.1).length + (m + 9))) := by
        change (encNat 1 ++ (encNat (n + m) ++ (encList encNat3 d.2.1.head!.2.1 ++ encList encOpDesc [op0])) ++
            []).length = _
        simp only [List.append_nil, List.length_append, encNat_length, hOpList]
      rw [h1c, show d.2.1.head!.1 = n + m from rfl, encNat_length]; omega
    simp only [encSafetyInput, List.length_append] at *; rw [hLcmd]
    exact satRedLe hm _ _ _ _ _ _ _ _ (by change (encNat (φ.length + 3)).length ≤ _; rw [encNat_length])
      (by change (encNat (n + φ.length)).length ≤ _; rw [encNat_length]; omega) hEnc10 hEnc10 h2 (by
          change (encNat (φ.length + 3)).length ≤ _; rw [encNat_length]) hTripsLen h1
  correct x := by
    classical
    cases hx : dec3SAT x with
    | none => simp [threeSATLang, enterOnlyUnsafeLang, hx, decSafetyInputEnterOnly, decNat]
    | some s =>
      rcases s with ⟨n, φ⟩
      have hIsE : (satToEnterOnly n φ).isEnterOnly = true := by simp [satToEnterOnly, SafetyInput.isEnterOnly]
      simp only [threeSATLang, enterOnlyUnsafeLang, hx, decEO_enc hIsE]; by_cases hs : IsSat3SAT φ
      · rw [@decide_eq_true _ _ hs, @decide_eq_true _ (Classical.propDecidable _) ((satSafeIff φ).mp hs)]
      · rw [@decide_eq_false _ _ hs, @decide_eq_false _ (Classical.propDecidable _) fun h => hs ((satSafeIff φ).mpr h)]
end HRUVariants

/-! ## Section 4: Take–Grant Linear Island–Bridge Theorem, Bishop '95/'96, & Access Models -/
section TakeGrantLinear
/-- Fundamental rights in the Lipton–Snyder '77 Take–Grant protection model. -/
inductive BasicRight where | take | grant | read | write | call deriving DecidableEq, Repr
/-- Finite Take–Grant protection graph with explicit subject subset `S ⊆ V` and cell rights. -/
@[ext] structure ProtectionGraph (V right : Type*) where
  subjects : Finset V
  vertices : Finset V
  subjects_subset : subjects ⊆ vertices
  edges : V → V → Finset (BasicRight ⊕ right)
  edges_mem_vertices : ∀ {u v r}, r ∈ edges u v → u ∈ vertices ∧ v ∈ vertices
/-- Take–Grant de jure rewriting rules (`take`, `grant`, `create`, `remove`). -/
inductive Rule (V right : Type*) where
  | take (s x y : V) (r : BasicRight ⊕ right) | grant (s x y : V) (r : BasicRight ⊕ right)
  | create (s z : V) (isSubj : Bool) (α : Finset (BasicRight ⊕ right)) | remove (s x : V) (r : BasicRight ⊕ right)
namespace ProtectionGraph
variable {V right : Type*} [DecidableEq V] [DecidableEq right]
private abbrev TakeStep (G : ProtectionGraph V right) (u v : V) : Prop := Sum.inl .take ∈ G.edges u v
private abbrev TakeReach (G : ProtectionGraph V right) : V → V → Prop := Relation.ReflTransGen (TakeStep G)
private theorem emv {G : ProtectionGraph V right} {u v : V} {r : BasicRight ⊕ right} (h : r ∈ G.edges u v) :
    u ∈ G.vertices ∧ v ∈ G.vertices := G.edges_mem_vertices h
private theorem sRfl {α : Type*} {s : Finset α} : s ⊆ s := Finset.Subset.rfl
/-- Deterministic graph update for `take` or `grant` inserting right `r` into `(tgt, obj)`. -/
def addEdge (G : ProtectionGraph V right) (tgt obj : V) (r : BasicRight ⊕ right)
    (ht : tgt ∈ G.vertices) (ho : obj ∈ G.vertices) : ProtectionGraph V right where
  subjects := G.subjects; vertices := G.vertices; subjects_subset := G.subjects_subset
  edges u v := if u = tgt ∧ v = obj then insert r (G.edges tgt obj) else G.edges u v
  edges_mem_vertices {u v _} hr := by
    split_ifs at hr with h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ht, ho⟩; exact G.edges_mem_vertices hr
/-- Deterministic graph update for `create (s, z, isSubj, α)`. -/
def createVertex (G : ProtectionGraph V right) (s z : V) (isSubj : Bool)
    (α : Finset (BasicRight ⊕ right)) (hs : s ∈ G.subjects) : ProtectionGraph V right where
  subjects := if isSubj then insert z G.subjects else G.subjects; vertices := insert z G.vertices
  subjects_subset v hv := by
    split_ifs at hv
    · exact (fmIns.mp hv).elim (· ▸ Finset.mem_insert_self _ _)
        fun h => Finset.mem_insert_of_mem (G.subjects_subset h)
    · exact Finset.mem_insert_of_mem (G.subjects_subset hv)
  edges u v := if u = s ∧ v = z then α else G.edges u v
  edges_mem_vertices {u v _} hr := by
    split_ifs at hr with h
    · obtain ⟨rfl, rfl⟩ := h; exact ⟨Finset.mem_insert_of_mem (G.subjects_subset hs), Finset.mem_insert_self _ _⟩
    · have hm := G.edges_mem_vertices hr; exact ⟨Finset.mem_insert_of_mem hm.1, Finset.mem_insert_of_mem hm.2⟩
/-- Deterministic graph update for `remove (s, x, r)`. -/
def removeEdge (G : ProtectionGraph V right) (s x : V) (r : BasicRight ⊕ right) : ProtectionGraph V right where
  subjects := G.subjects; vertices := G.vertices; subjects_subset := G.subjects_subset
  edges u v := if u = s ∧ v = x then G.edges s x \ {r} else G.edges u v
  edges_mem_vertices {u v _} hr := by
    split_ifs at hr with h; obtain ⟨rfl, rfl⟩ := h; exact G.edges_mem_vertices (fmsd.mp hr).1
    exact G.edges_mem_vertices hr
/-- Single-step de jure Take–Grant transition relation `G ⊢_rule G'`. -/
def Yields (G : ProtectionGraph V right) : Rule V right → ProtectionGraph V right → Prop
  | .take s x y r, G' => ∃ (hs : s ∈ G.subjects) (hy : y ∈ G.vertices),
      Sum.inl .take ∈ G.edges s x ∧ r ∈ G.edges x y ∧ G' = G.addEdge s y r (G.subjects_subset hs) hy
  | .grant s x y r, G' => s ∈ G.subjects ∧ ∃ (hx : x ∈ G.vertices) (hy : y ∈ G.vertices),
      Sum.inl .grant ∈ G.edges s x ∧ r ∈ G.edges s y ∧ G' = G.addEdge x y r hx hy
  | .create s z isSubj α, G' => ∃ (hs : s ∈ G.subjects), z ∉ G.vertices ∧ G' = G.createVertex s z isSubj α hs
  | .remove s x r, G' => G' = G.removeEdge s x r
/-- Labelled transition system of Take–Grant de jure rules. -/
def deJureLTS : LTS (ProtectionGraph V right) (Rule V right) where Tr G rule G' := G.Yields rule G'
/-- Reflexive-transitive de jure derivability `G₀ ⊢* G`. -/
def deJure (G₀ G : ProtectionGraph V right) : Prop := (deJureLTS (V := V) (right := right)).CanReach G₀ G
/-- **Take–Grant `can-share` predicate (`TakeGrant.lean#L33`):** right `r` can be shared at
`(x, y)` from `G₀` via `take`, `grant`, `create`, and `remove`. -/
def CanShare (r : BasicRight ⊕ right) (x y : V) (G₀ : ProtectionGraph V right) : Prop :=
  ∃ G, deJure G₀ G ∧ r ∈ G.edges x y
private theorem step_rule {G₀ G G' : ProtectionGraph V right} {rule : Rule V right}
    (h1 : deJure G₀ G) (h2 : G.Yields rule G') : deJure G₀ G' := h1.trans ⟨[rule], .stepL h2 .refl⟩
/-- Direct `.take` transfer step between `s ∈ G.subjects` and `x`. -/
theorem take_transfer {G₀ : ProtectionGraph V right} {s x y : V} {r : BasicRight ⊕ right}
    (hs : s ∈ G₀.subjects) (ht : Sum.inl .take ∈ G₀.edges s x) (hr : r ∈ G₀.edges x y) : CanShare r s y G₀ :=
  ⟨_, step_rule (rule := .take s x y r) (.refl _ _) ⟨hs, (G₀.edges_mem_vertices hr).2, ht, hr, rfl⟩, by simp [addEdge]⟩
/-- Direct `.grant` transfer step from `s ∈ G.subjects` to `x`. -/
theorem grant_transfer {G₀ : ProtectionGraph V right} {s x y : V} {r : BasicRight ⊕ right}
    (hs : s ∈ G₀.subjects) (hg : Sum.inl .grant ∈ G₀.edges s x) (hr : r ∈ G₀.edges s y) : CanShare r x y G₀ :=
  ⟨_, step_rule (rule := .grant s x y r) (.refl _ _)
    ⟨hs, (G₀.edges_mem_vertices hg).2, (G₀.edges_mem_vertices hr).2, hg, hr, rfl⟩, by simp [addEdge]⟩
private theorem addEdge_mono {G : ProtectionGraph V right} {a b u v : V} {c r : BasicRight ⊕ right}
    {ha : a ∈ G.vertices} {hb : b ∈ G.vertices} (h : r ∈ G.edges u v) : r ∈ (G.addEdge a b c ha hb).edges u v := by
  dsimp only [addEdge]; split_ifs with he; obtain ⟨rfl, rfl⟩ := he; exact Finset.mem_insert_of_mem h; exact h
private theorem create_grant_bridge {G₀ : ProtectionGraph V right} {s x y z : V} {r : BasicRight ⊕ right}
    (hs : s ∈ G₀.subjects) (hx : x ∈ G₀.subjects) (hz : z ∉ G₀.vertices) (hr : r ∈ G₀.edges x y)
    (h12 : let G1 := G₀.createVertex s z true {Sum.inl .take, Sum.inl .grant} hs
           deJure G1 (G1.addEdge x z (Sum.inl .grant)
             (G1.subjects_subset (Finset.mem_insert_of_mem hx)) (Finset.mem_insert_self _ _))) :
    CanShare r s y G₀ := by
  let G1 := G₀.createVertex s z true {Sum.inl .take, Sum.inl .grant} hs
  have hx1 : x ∈ G1.subjects := Finset.mem_insert_of_mem hx; have hs1 : s ∈ G1.subjects := Finset.mem_insert_of_mem hs
  have hz1 : z ∈ G1.vertices := Finset.mem_insert_self _ _
  let G2 := G1.addEdge x z (Sum.inl .grant) (G1.subjects_subset hx1) hz1
  have hy2 : y ∈ G2.vertices := Finset.mem_insert_of_mem (G₀.edges_mem_vertices hr).2
  let G3 := G2.addEdge z y r hz1 hy2; let G4 := G3.addEdge s y r (G3.subjects_subset hs1) hy2
  have hsz : s ≠ z := fun h => hz (h ▸ G₀.subjects_subset hs)
  have hyz : y ≠ z := fun h => hz (h ▸ (G₀.edges_mem_vertices hr).2)
  have h1 := step_rule (rule := .create s z true {Sum.inl .take, Sum.inl .grant}) (.refl _ G₀) ⟨hs, hz, rfl⟩
  have h3 := step_rule (rule := .grant x z y r) (h1.trans h12)
    ⟨hx1, hz1, hy2, by dsimp only [G2, addEdge]; simp,
     by dsimp only [G2, G1, addEdge, createVertex]; simp [hyz, hr], rfl⟩
  exact ⟨G4, step_rule (rule := .take s z y r) h3
    ⟨hs1, hy2, addEdge_mono (addEdge_mono (by simp [G1, createVertex] : Sum.inl .take ∈ G1.edges s z)),
      by dsimp only [G3, addEdge]; simp, rfl⟩, by dsimp only [G4, addEdge]; simp⟩
/-- **Lipton–Snyder '77 `.create` Reversal of `take`:** `s` creates fresh bridge `z` (`{take, grant}`),
`x` takes `(grant, z)` and grants `(r, y)` to `z`, and `s` takes `(r, y)` from `z`. -/
theorem take_reverse_via_create [Infinite V] {G₀ : ProtectionGraph V right} {s x y : V}
    {r : BasicRight ⊕ right} (hs : s ∈ G₀.subjects) (hx : x ∈ G₀.subjects)
    (ht : Sum.inl .take ∈ G₀.edges x s) (hr : r ∈ G₀.edges x y) : CanShare r s y G₀ := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset G₀.vertices
  have hsz : s ≠ z := fun h => hz (h ▸ G₀.subjects_subset hs)
  refine create_grant_bridge hs hx hz hr (step_rule (rule := .take x s z (Sum.inl .grant)) (.refl _ _)
    ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_self _ _,
      by dsimp only [createVertex]; simp [hsz, ht], by dsimp only [createVertex]; simp, rfl⟩)
/-- **Lipton–Snyder '77 `.create` Reversal of `grant`:** `s` creates fresh bridge `z`, grants
`(grant, z)` to `x`, `x` grants `(r, y)` to `z`, and `s` takes `(r, y)` from `z`. -/
theorem grant_reverse_via_create [Infinite V] {G₀ : ProtectionGraph V right} {s x y : V}
    {r : BasicRight ⊕ right} (hs : s ∈ G₀.subjects) (hx : x ∈ G₀.subjects)
    (hg : Sum.inl .grant ∈ G₀.edges s x) (hr : r ∈ G₀.edges x y) : CanShare r s y G₀ := by
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset G₀.vertices
  have hxz : x ≠ z := fun h => hz (h ▸ G₀.subjects_subset hx)
  refine create_grant_bridge hs hx hz hr (step_rule (rule := .grant s x z (Sum.inl .grant)) (.refl _ _)
    ⟨Finset.mem_insert_of_mem hs,
      (createVertex G₀ s z true {Sum.inl .take, Sum.inl .grant} hs).subjects_subset (Finset.mem_insert_of_mem hx),
      Finset.mem_insert_self _ _, by dsimp only [createVertex]; simp [hxz, hg],
      by dsimp only [createVertex]; simp, rfl⟩)
/-- Initial take-span: subject `s ∈ G₀.subjects` can take rights originating at `w`. -/
def Initially (G₀ : ProtectionGraph V right) (w s : V) : Prop := s ∈ G₀.subjects ∧ TakeReach G₀ s w
/-- Terminal span: subject `s ∈ G₀.subjects` can grant a right to target `x` via a take-path. -/
def Terminally (G₀ : ProtectionGraph V right) (s x : V) : Prop :=
  s ∈ G₀.subjects ∧ (x = s ∨ ∃ w, Initially G₀ w s ∧ Sum.inl .grant ∈ G₀.edges w x)
/-- Undirected subject-bridge step via an intermediate vertex `w` (`Terminally s₁ w ∧ Initially w s₂`). -/
def BridgeAdj (G₀ : ProtectionGraph V right) (s₁ s₂ : V) : Prop :=
  s₁ ∈ G₀.subjects ∧ s₂ ∈ G₀.subjects ∧ ∃ w ∈ G₀.vertices, Terminally G₀ s₁ w ∧ Initially G₀ w s₂
/-- Symmetric-transitive super-island equivalence on `G₀.subjects`. -/
def SameSuperIsland (G₀ : ProtectionGraph V right) (s₁ s₂ : V) : Prop :=
  s₁ ∈ G₀.subjects ∧ s₂ ∈ G₀.subjects ∧ Relation.EqvGen (BridgeAdj G₀) s₁ s₂
/-- Exact Island–Bridge characterization of Take–Grant `CanShare` (`TakeGrant.lean#L33`). -/
def CanShareIslandBridge (r : BasicRight ⊕ right) (x y : V) (G₀ : ProtectionGraph V right) : Prop := r ∈ G₀.edges x y ∨
    ∃ w₀ s₀ s₁, r ∈ G₀.edges w₀ y ∧ Initially G₀ w₀ s₀ ∧ SameSuperIsland G₀ s₀ s₁ ∧ Terminally G₀ s₁ x
private theorem ssiR {G₀ : ProtectionGraph V right} {s : V} (hs : s ∈ G₀.subjects) :
    SameSuperIsland G₀ s s := ⟨hs, hs, .refl _⟩
private theorem ssiS {G₀ : ProtectionGraph V right} {a b : V} (h : SameSuperIsland G₀ a b) :
    SameSuperIsland G₀ b a := ⟨h.2.1, h.1, h.2.2.symm _ _⟩
private theorem ssiT {G₀ : ProtectionGraph V right} {a b c : V}
    (h1 : SameSuperIsland G₀ a b) (h2 : SameSuperIsland G₀ b c) : SameSuperIsland G₀ a c :=
  ⟨h1.1, h2.2.1, h1.2.2.trans _ _ _ h2.2.2⟩
private def RSink (G₀ : ProtectionGraph V right) (π : V → V) (s p : V) : Prop :=
  if p ∈ G₀.vertices then Terminally G₀ s p else s = π p
private def TGInv (G₀ G : ProtectionGraph V right) (π : V → V) : Prop :=
  G₀.vertices ⊆ G.vertices ∧ (∀ v ∈ G₀.vertices, π v = v) ∧
  (∀ v ∈ G.subjects, π v ∈ G₀.subjects) ∧ (∀ v ∈ G.vertices, v ∉ G₀.vertices → π v ∈ G₀.subjects) ∧
  (∀ p q r', r' ∈ G.edges p q →
    if q ∈ G₀.vertices then r' ∈ G₀.edges p q ∨ ∃ w₀ s₀ s₁, r' ∈ G₀.edges w₀ q ∧ Initially G₀ w₀ s₀ ∧
        SameSuperIsland G₀ s₀ s₁ ∧ RSink G₀ π s₁ p
    else ∃ s₁, SameSuperIsland G₀ (π q) s₁ ∧ RSink G₀ π s₁ p)
private theorem rSinkIs {G₀ G : ProtectionGraph V right} {π : V → V} (hInv : TGInv G₀ G π)
    {s₁ s : V} (hs : s ∈ G.subjects) (hRS : RSink G₀ π s₁ s) : SameSuperIsland G₀ s₁ (π s) := by
  dsimp only [RSink] at hRS; split_ifs at hRS with hs₀
  · rw [hInv.2.1 s hs₀]; have hs0S := hInv.2.1 s hs₀ ▸ hInv.2.2.1 s hs
    rcases hRS with ⟨hs1, rfl | ⟨w, hIw, hGw⟩⟩; exact ssiR hs1
    exact ⟨hs1, hs0S, .rel _ _ ⟨hs1, hs0S, s, G₀.subjects_subset hs0S, ⟨hs1, Or.inr ⟨w, hIw, hGw⟩⟩, hs0S, .refl⟩⟩
  · subst hRS; exact ssiR (hInv.2.2.1 s hs)
private theorem brTake {G₀ G : ProtectionGraph V right} {π : V → V} (hInv : TGInv G₀ G π)
    {s x s' s₁ : V} (hs : s ∈ G.subjects) (ht : Sum.inl .take ∈ G.edges s x)
    (hSI : SameSuperIsland G₀ s' s₁) (hRS : RSink G₀ π s₁ x) : SameSuperIsland G₀ s' (π s) := by
  have hE := hInv.2.2.2.2 s x (Sum.inl .take) ht; split_ifs at hE with hx₀
  · have hTx : Terminally G₀ s₁ x := by simpa [RSink, hx₀] using hRS
    rcases hE with ht₀ | ⟨_, t₀, _, ht₀, hIt, hSIt, hRSt⟩
    · have hs₀ := hInv.2.1 s (G₀.edges_mem_vertices ht₀).1 ▸ hInv.2.2.1 s hs; rw [hInv.2.1 s (G₀.subjects_subset hs₀)]
      exact ssiT hSI ⟨hTx.1, hs₀, .rel _ _ ⟨hTx.1, hs₀, x, hx₀, hTx, hs₀, .single ht₀⟩⟩
    · have hB : SameSuperIsland G₀ s₁ t₀ := ⟨hTx.1, hIt.1, .rel _ _ ⟨hTx.1, hIt.1, x, hx₀, hTx, hIt.1, hIt.2.tail ht₀⟩⟩
      exact ssiT hSI (ssiT hB (ssiT hSIt (rSinkIs hInv hs hRSt)))
  · have hxPi : s₁ = π x := by simpa [RSink, hx₀] using hRS
    obtain ⟨s₂, hSI2, hRS2⟩ := hE; rw [hxPi] at hSI; exact ssiT hSI (ssiT hSI2 (rSinkIs hInv hs hRS2))
private theorem rchGrant {G₀ G : ProtectionGraph V right} {π : V → V} (hInv : TGInv G₀ G π)
    {s x : V} (hs : s ∈ G.subjects) (hg : Sum.inl .grant ∈ G.edges s x) :
    ∃ s₂, SameSuperIsland G₀ (π s) s₂ ∧ RSink G₀ π s₂ x := by
  have hE := hInv.2.2.2.2 s x (Sum.inl .grant) hg; split_ifs at hE with hx₀
  · rcases hE with hg₀ | ⟨w₀, s₀, _, hg₀, hI₀, hSI₀, hRS₀⟩
    · have hs₀ := hInv.2.1 s (G₀.edges_mem_vertices hg₀).1 ▸ hInv.2.2.1 s hs; rw [hInv.2.1 s (G₀.subjects_subset hs₀)]
      exact ⟨s, ssiR hs₀, by
        simpa [RSink, hx₀] using show Terminally G₀ s x from ⟨hs₀, Or.inr ⟨s, ⟨hs₀, .refl⟩, hg₀⟩⟩⟩
    · exact ⟨s₀, ssiS (ssiT hSI₀ (rSinkIs hInv hs hRS₀)),
        by simpa [RSink, hx₀] using show Terminally G₀ s₀ x from ⟨hI₀.1, Or.inr ⟨w₀, hI₀, hg₀⟩⟩⟩
  · obtain ⟨s₁, hSI1, hRS1⟩ := hE; exact ⟨π x, ssiS (ssiT hSI1 (rSinkIs hInv hs hRS1)), by simp [RSink, hx₀]⟩
private theorem tginv_step {G₀ G G' : ProtectionGraph V right} {π : V → V} {rule : Rule V right}
    (hInv : TGInv G₀ G π) (hY : G.Yields rule G') : ∃ π', TGInv G₀ G' π' := by
  have hSelfRS : ∀ {p}, p ∈ G.subjects → RSink G₀ π (π p) p := fun {p} hp => by
    unfold RSink; split_ifs with hp₀
    · rw [hInv.2.1 p hp₀]; exact ⟨hInv.2.1 p hp₀ ▸ hInv.2.2.1 p hp, Or.inl rfl⟩
    · rfl
  cases rule with
  | take s x y r' =>
    obtain ⟨hs, _, ht, hr, rfl⟩ := hY; refine ⟨π, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, fun p q r1 hr1 => ?_⟩
    by_cases hpq : p = s ∧ q = y; swap; simp only [addEdge, hpq, ↓reduceIte] at hr1; exact hInv.2.2.2.2 p q r1 hr1
    obtain ⟨rfl, rfl⟩ := hpq; simp only [addEdge, and_self, ↓reduceIte, fmIns] at hr1
    rcases hr1 with rfl | hOld; swap; exact hInv.2.2.2.2 p q r1 hOld
    have hEx := hInv.2.2.2.2 x q r1 hr; split_ifs at hEx ⊢ with hy₀
    · rcases hEx with hr₀ | ⟨w₀, s₀, _, hr₀, hI₀, hSI₀, hRS₀⟩
      · have htE := hInv.2.2.2.2 p x (Sum.inl .take) ht; simp only [(G₀.emv hr₀).1, ↓reduceIte] at htE
        rcases htE with ht₀ | ⟨_, s₀, s₁, ht₀, hI₁, hSI₁, hRS₁⟩
        · have hp₀ := hInv.2.1 p (G₀.emv ht₀).1 ▸ hInv.2.2.1 p hs
          exact Or.inr ⟨x, p, p, hr₀, ⟨hp₀, .single ht₀⟩, ssiR hp₀,
              by simpa [RSink, G₀.subjects_subset hp₀] using show Terminally G₀ p p from ⟨hp₀, Or.inl rfl⟩⟩
        · exact Or.inr ⟨x, s₀, s₁, hr₀, ⟨hI₁.1, hI₁.2.tail ht₀⟩, hSI₁, hRS₁⟩
      · exact Or.inr ⟨w₀, s₀, π p, hr₀, hI₀, brTake hInv hs ht hSI₀ hRS₀, hSelfRS hs⟩
    · obtain ⟨_, hSI₁, hRS₁⟩ := hEx; exact ⟨π p, brTake hInv hs ht hSI₁ hRS₁, hSelfRS hs⟩
  | grant s x y r' =>
    obtain ⟨hs, _, _, hg, hr, rfl⟩ := hY; refine ⟨π, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, fun p q r1 hr1 => ?_⟩
    by_cases hpq : p = x ∧ q = y; swap; simp only [addEdge, hpq, ↓reduceIte] at hr1; exact hInv.2.2.2.2 p q r1 hr1
    obtain ⟨rfl, rfl⟩ := hpq; simp only [addEdge, and_self, ↓reduceIte, fmIns] at hr1
    rcases hr1 with rfl | hOld; swap; exact hInv.2.2.2.2 p q r1 hOld
    obtain ⟨s₂, hSI2, hRS2⟩ := rchGrant hInv hs hg; have hEx := hInv.2.2.2.2 s q r1 hr; split_ifs at hEx ⊢ with hy₀
    · rcases hEx with hr₀ | ⟨w₀, s₀, _, hr₀, hI₀, hSI₀, hRS₀⟩
      · have hs₀ := hInv.2.1 s (G₀.emv hr₀).1 ▸ hInv.2.2.1 s hs
        rw [hInv.2.1 s (G₀.subjects_subset hs₀)] at hSI2; exact Or.inr ⟨s, s, s₂, hr₀, ⟨hs₀, .refl⟩, hSI2, hRS2⟩
      · exact Or.inr ⟨w₀, s₀, s₂, hr₀, hI₀, ssiT (ssiT hSI₀ (rSinkIs hInv hs hRS₀)) hSI2, hRS2⟩
    · obtain ⟨_, hSI1, hRS1⟩ := hEx; exact ⟨s₂, ssiT (ssiT hSI1 (rSinkIs hInv hs hRS1)) hSI2, hRS2⟩
  | create s z _ α =>
    obtain ⟨hs, hz, rfl⟩ := hY; let π' := Function.update π z (π s); have hπs := hInv.2.2.1 s hs
    have hEqV : ∀ v ∈ G.vertices, π' v = π v := fun v hv => Function.update_of_ne (fun h : v = z => hz (h ▸ hv)) _ _
    refine ⟨π', fun _ h => Finset.mem_insert_of_mem (hInv.1 h), fun v hv => by rw [hEqV v (hInv.1 hv), hInv.2.1 v hv],
      fun v hv => by
        dsimp only [createVertex] at hv; split_ifs at hv
        · rcases fmIns.mp hv with rfl | h; simp [π', hπs]; rw [hEqV v (G.subjects_subset h)]; exact hInv.2.2.1 v h
        · rw [hEqV v (G.subjects_subset hv)]; exact hInv.2.2.1 v hv,
      fun v hv hv0 => by
        dsimp only [createVertex] at hv; rcases fmIns.mp hv with rfl | h; simp [π', hπs]; rw [hEqV v h]
        exact hInv.2.2.2.1 v h hv0, fun p q r1 hr1 => ?_⟩
    dsimp only [createVertex] at hr1; split_ifs at hr1 with hpq
    · obtain ⟨hpEq, hqEq⟩ := hpq; subst p q; have hqn : z ∉ G₀.vertices := fun h => hz (hInv.1 h)
      have hRS : RSink G₀ π' (π s) s := by
        unfold RSink; split_ifs with hp₀
        · have hpS := hInv.2.1 s hp₀ ▸ hInv.2.2.1 s hs; rw [hInv.2.1 s hp₀]; exact ⟨hpS, Or.inl rfl⟩
        · exact (hEqV s (G.subjects_subset hs)).symm
      simpa [hqn, show π' z = π s by simp [π']] using ⟨π s, ssiR hπs, hRS⟩
    · have hm := G.emv hr1; have hRSrw : ∀ s1, RSink G₀ π s1 p → RSink G₀ π' s1 p := fun s1 h => by
        unfold RSink at h ⊢; split_ifs at h ⊢; exact h; rw [hEqV p hm.1]; exact h
      have hOld := hInv.2.2.2.2 p q r1 hr1; split_ifs at hOld ⊢ with hq₀
      · rcases hOld with h | ⟨w₀, s₀, s₁, hr₀, hI₀, hSI₀, hRS₀⟩; exact Or.inl h
        exact Or.inr ⟨w₀, s₀, s₁, hr₀, hI₀, hSI₀, hRSrw s₁ hRS₀⟩
      · obtain ⟨s₁, hSI1, hRS1⟩ := hOld; rw [hEqV q hm.2]; exact ⟨s₁, hSI1, hRSrw s₁ hRS1⟩
  | remove s x _ =>
    subst hY; refine ⟨π, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1, fun p q r h => hInv.2.2.2.2 p q r ?_⟩
    dsimp [removeEdge] at h; split_ifs at h with h1; obtain ⟨rfl, rfl⟩ := h1; exact (fmsd.mp h).1; exact h
private def CanLift (G : ProtectionGraph V right) (P : ProtectionGraph V right → Prop) : Prop :=
  ∃ G', deJure G G' ∧ G.subjects ⊆ G'.subjects ∧ G.vertices ⊆ G'.vertices ∧ (∀ u v, G.edges u v ⊆ G'.edges u v) ∧ P G'
private theorem CanLift_noop {G : ProtectionGraph V right} {P : ProtectionGraph V right → Prop} (h : P G) :
    CanLift G P := ⟨G, .refl _ _, sRfl, sRfl, fun _ _ => sRfl, h⟩
private theorem lift_trans {G : ProtectionGraph V right} {P Q : ProtectionGraph V right → Prop} (h1 : CanLift G P)
    (h2 : ∀ G', P G' → G.subjects ⊆ G'.subjects → G.vertices ⊆ G'.vertices →
      (∀ u v, G.edges u v ⊆ G'.edges u v) → CanLift G' Q) : CanLift G Q := by
  obtain ⟨G1, hD1, hS1, hV1, hE1, hP⟩ := h1; obtain ⟨G2, hD2, hS2, hV2, hE2, hQ⟩ := h2 G1 hP hS1 hV1 hE1
  exact ⟨G2, hD1.trans hD2, hS1.trans hS2, hV1.trans hV2, fun u v => (hE1 u v).trans (hE2 u v), hQ⟩
private theorem edge_lift {G : ProtectionGraph V right} {tgt obj : V} {r : BasicRight ⊕ right}
    (ht : tgt ∈ G.vertices) (ho : obj ∈ G.vertices) (hStep : ∃ rule, G.Yields rule (G.addEdge tgt obj r ht ho)) :
    CanLift G fun G' => r ∈ G'.edges tgt obj :=
  ⟨G.addEdge tgt obj r ht ho, step_rule (.refl _ _) hStep.choose_spec, sRfl, sRfl,
    fun u v r1 hr1 => by dsimp only [addEdge]; split_ifs with h; obtain ⟨rfl, rfl⟩ := h
                         exact Finset.mem_insert_of_mem hr1; exact hr1, by dsimp only [addEdge]; simp⟩
private theorem init_lift {G₀ G : ProtectionGraph V right} {w s y : V} {r : BasicRight ⊕ right} (hI : Initially G₀ w s)
    (hS : G₀.subjects ⊆ G.subjects) (hE : ∀ u v, G₀.edges u v ⊆ G.edges u v) (hr : r ∈ G.edges w y) :
    CanLift G fun G' => r ∈ G'.edges s y := by
  have hChain : ∀ u, TakeReach G₀ s u → CanLift G fun G' => u = s ∨ Sum.inl .take ∈ G'.edges s u := fun u hu => by
    induction hu with
    | refl => exact CanLift_noop (Or.inl rfl)
    | @tail v z _ hvz ih =>
      refine lift_trans ih ?_
      intro G1 h1 hS1 _ hE1; rcases h1 with rfl | hsv
      · exact CanLift_noop (Or.inr (hE1 v z (hE v z hvz)))
      · have hzV := (G1.emv (hE1 v z (hE v z hvz))).2; refine lift_trans
          (edge_lift (G1.subjects_subset (hS1 (hS hI.1))) hzV ⟨.take s v z (Sum.inl .take), hS1 (hS hI.1), hzV, hsv,
            hE1 v z (hE v z hvz), rfl⟩) fun G2 h2 _ _ _ => CanLift_noop (Or.inr h2)
  refine lift_trans (hChain w hI.2) ?_
  intro G1 h1 hS1 _ hE1; rcases h1 with rfl | hsw
  · exact CanLift_noop (hE1 _ _ hr)
  · exact edge_lift (G1.subjects_subset (hS1 (hS hI.1))) (G1.emv (hE1 w y hr)).2
      ⟨.take s w y r, hS1 (hS hI.1), (G1.emv (hE1 w y hr)).2, hsw, hE1 w y hr, rfl⟩
private theorem term_lift {G₀ G : ProtectionGraph V right} {s x y : V} {r : BasicRight ⊕ right} (hT : Terminally G₀ s x)
    (hS : G₀.subjects ⊆ G.subjects) (hE : ∀ u v, G₀.edges u v ⊆ G.edges u v) (hr : r ∈ G.edges s y) :
    CanLift G fun G' => r ∈ G'.edges x y := by
  rcases hT with ⟨hs₀, rfl | ⟨w, hIw, hGwx⟩⟩; exact CanLift_noop hr
  refine lift_trans (init_lift hIw hS hE (hE w x hGwx)) fun G1 hgx hS1 _ hE1 => ?_
  exact edge_lift (G1.emv hgx).2 (G1.emv (hE1 s y hr)).2
    ⟨.grant s x y r, hS1 (hS hs₀), (G1.emv hgx).2, (G1.emv (hE1 s y hr)).2, hgx, hE1 s y hr, rfl⟩
private theorem bridge_bwd [Infinite V] {G₀ G : ProtectionGraph V right} {s₁ s₂ y : V} {r : BasicRight ⊕ right}
    (hB : BridgeAdj G₀ s₁ s₂) (hS : G₀.subjects ⊆ G.subjects) (hE : ∀ u v, G₀.edges u v ⊆ G.edges u v)
    (hr : r ∈ G.edges s₂ y) : CanLift G fun G' => r ∈ G'.edges s₁ y := by
  obtain ⟨hs₁, hs₂, w, _, hT, hI⟩ := hB; obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset G.vertices
  let G1 := G.createVertex s₁ z true {Sum.inl .take, Sum.inl .grant} (hS hs₁)
  have hL1 : CanLift G fun G' => Sum.inl .grant ∈ G'.edges s₁ z ∧ Sum.inl .take ∈ G'.edges s₁ z :=
    ⟨G1, step_rule (rule := .create s₁ z true {Sum.inl .take, Sum.inl .grant}) (.refl _ _) ⟨hS hs₁, hz, rfl⟩,
      fun _ => Finset.mem_insert_of_mem, Finset.subset_insert _ _, fun u v r1 hr1 => by
        dsimp only [G1, createVertex]; split_ifs with h; obtain ⟨rfl, rfl⟩ := h
        exact absurd (G.emv hr1).2 hz; exact hr1,
      ⟨by dsimp only [G1, createVertex]; simp, by dsimp only [G1, createVertex]; simp⟩⟩
  refine lift_trans hL1 fun _ ⟨hg1, ht1⟩ hS' _ hE' => ?_
  have hS1 := hS.trans hS'; have hE1 := fun u v => (hE u v).trans (hE' u v)
  refine lift_trans (term_lift hT hS1 hE1 hg1) fun _ hgw hS2 _ hE2 => ?_
  have hS2' := hS1.trans hS2; have hE2' := fun u v => (hE1 u v).trans (hE2 u v)
  refine lift_trans (init_lift hI hS2' hE2' hgw) fun G3 hgs2 hS3 _ hE3 => ?_
  have hz3 := (G3.emv hgs2).2; have hry3 := hE3 s₂ y (hE2 s₂ y (hE' s₂ y hr))
  refine lift_trans (edge_lift hz3 (G3.emv hry3).2 ⟨.grant s₂ z y r, hS3 (hS2' hs₂), hz3,
    (G3.emv hry3).2, hgs2, hry3, rfl⟩) fun G4 hry hS4 _ hE4 => ?_
  have hs₁4 := hS4 (hS3 (hS2' hs₁)); exact edge_lift (G4.subjects_subset hs₁4) (G4.emv hry).2
    ⟨.take s₁ z y r, hs₁4, (G4.emv hry).2, hE4 s₁ z (hE3 s₁ z (hE2 s₁ z ht1)), hry, rfl⟩
private theorem ssiLift [Infinite V] {G₀ : ProtectionGraph V right} {s₀ s₁ : V}
    (hEqv : Relation.EqvGen (BridgeAdj G₀) s₀ s₁) :
    (∀ {G : ProtectionGraph V right} {y : V} {r : BasicRight ⊕ right}, G₀.subjects ⊆ G.subjects →
      (∀ u v, G₀.edges u v ⊆ G.edges u v) → r ∈ G.edges s₀ y → CanLift G fun G' => r ∈ G'.edges s₁ y) ∧
    (∀ {G : ProtectionGraph V right} {y : V} {r : BasicRight ⊕ right}, G₀.subjects ⊆ G.subjects →
      (∀ u v, G₀.edges u v ⊆ G.edges u v) → r ∈ G.edges s₁ y → CanLift G fun G' => r ∈ G'.edges s₀ y) := by
  induction hEqv with
  | refl _ => exact ⟨fun _ _ hr => CanLift_noop hr, fun _ _ hr => CanLift_noop hr⟩
  | rel _ _ hB => exact ⟨fun hS hE hr => lift_trans (term_lift hB.2.2.choose_spec.2.1 hS hE hr) fun _ hr1 hS1 _ hE1 =>
      init_lift hB.2.2.choose_spec.2.2 (hS.trans hS1) (fun u v => (hE u v).trans (hE1 u v)) hr1,
    fun hS hE hr => bridge_bwd hB hS hE hr⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨fun hS hE hr => lift_trans (ih1.1 hS hE hr) fun _ hr1 hS1 _ hE1 =>
      ih2.1 (hS.trans hS1) (fun u v => (hE u v).trans (hE1 u v)) hr1,
    fun hS hE hr => lift_trans (ih2.2 hS hE hr) fun _ hr1 hS1 _ hE1 =>
      ih1.2 (hS.trans hS1) (fun u v => (hE u v).trans (hE1 u v)) hr1⟩
/-- **Take–Grant Linear Island–Bridge Theorem (`TakeGrant.lean#L33`):** Under an infinite vertex supply
(modeling arbitrary `.create` allocation alongside `.take`, `.grant`, and `.remove`), for any
`x, y ∈ G₀.vertices`, `CanShare r x y G₀` holds iff `CanShareIslandBridge r x y G₀`. -/
theorem canShare_iff_islandBridge [Infinite V] {G₀ : ProtectionGraph V right} {r : BasicRight ⊕ right} {x y : V}
    (hx : x ∈ G₀.vertices) (hy : y ∈ G₀.vertices) : CanShare r x y G₀ ↔ CanShareIslandBridge r x y G₀ := by
  constructor
  · rintro ⟨G, ⟨μs, hMtr⟩, hr⟩
    have hGen : ∀ μs G₁ G₂, deJureLTS.MTr G₁ μs G₂ → (∃ π, TGInv G₀ G₁ π) → ∃ π', TGInv G₀ G₂ π' := by
      intro μs'; induction μs' with
      | nil => intro _ _ hm h; cases hm; exact h
      | cons _ _ ih => intro _ _ hm ⟨_, hπ⟩; cases hm with | stepL hY hmR => exact ih _ _ hmR (tginv_step hπ hY)
    obtain ⟨π, hInv⟩ := hGen μs G₀ G hMtr ⟨id, sRfl, fun _ _ => rfl, fun _ h => h, fun _ h1 h2 => absurd h1 h2,
        fun p q r1 hr1 => by split_ifs; exact Or.inl hr1; exact absurd (G₀.emv hr1).2 ‹_›⟩
    have hE := hInv.2.2.2.2 x y r hr; simp only [hy, ↓reduceIte] at hE
    rcases hE with hr₀ | ⟨w₀, s₀, s₁, hr₀, hI₀, hSI₀, hRS₀⟩; exact Or.inl hr₀
    exact Or.inr ⟨w₀, s₀, s₁, hr₀, hI₀, hSI₀, by simpa [RSink, hx] using hRS₀⟩
  · rintro (hr₀ | ⟨w₀, s₀, s₁, hr₀, hI₀, hSI₀, hTx⟩); exact ⟨G₀, .refl _ _, hr₀⟩
    obtain ⟨G', hD', _, _, _, hr'⟩ := lift_trans (init_lift hI₀ sRfl (fun _ _ => sRfl) hr₀)
      fun _ hr1 hS1 _ hE1 => lift_trans ((ssiLift hSI₀.2.2).1 hS1 hE1 hr1) fun _ hr2 hS2 _ hE2 => term_lift hTx
          (hS1.trans hS2) (fun u v => (hE1 u v).trans (hE2 u v)) hr2
    exact ⟨G', hD', hr'⟩
/-! ### `O(|V| + |E|)` Linear-Time BFS Decision Procedure (`Snyder '81`) -/
private def tgW {α : Type*} [DecidableEq α] (adj : α → List α) : ℕ → List α → Finset α → Finset α × ℕ
  | 0, _, vis | _ + 1, [], vis => (vis, 0)
  | fuel + 1, u :: q, vis =>
      let nbrs := ((adj u).filter (· ∉ vis)).dedup; let res := tgW adj fuel (q ++ nbrs) (vis ∪ nbrs.toFinset)
      (res.1, 1 + (adj u).length + res.2)
private theorem tgW_spec {α : Type*} [DecidableEq α] (nodes : List α) (adj : α → List α) (starts : List α)
    (hCl : ∀ u, ∀ v ∈ adj u, v ∈ nodes) (hSt : ∀ s ∈ starts, s ∈ nodes) :
    let res := tgW adj nodes.length starts.dedup starts.toFinset
    (∀ v, v ∈ res.1 ↔ ∃ s ∈ starts, Relation.ReflTransGen (fun a b =>
        b ∈ adj a) s v) ∧ res.2 ≤ ∑ u ∈ nodes.toFinset, (1 + (adj u).length) := by
  let R := Relation.ReflTransGen (fun a b => b ∈ adj a); let V := nodes.toFinset
  have hMain : ∀ (fuel : ℕ) (q : List α) (vis : Finset α), q.Nodup → (∀ u ∈ q, u ∈ vis) → (∀ u ∈ vis, u ∈ nodes) →
      (∀ u ∈ vis, u ∉ q → ∀ v ∈ adj u, v ∈ vis) → V.card - vis.card + q.length ≤ fuel → let res := tgW adj fuel q vis
      vis ⊆ res.1 ∧ (∀ v ∈ res.1, ∃ u ∈ vis, R u v) ∧ (∀ u ∈ res.1, ∀ v ∈ adj u,
          v ∈ res.1) ∧ res.2 ≤ ∑ u ∈ V \ (vis \ q.toFinset), (1 + (adj u).length) := by
    intro fuel; induction fuel with
    | zero => intro q vis _ _ _ hD hF; cases q with
      | nil => exact ⟨sRfl, fun v hv => ⟨v, hv, .refl⟩, fun u hu => hD u hu (by simp), by simp [tgW]⟩
      | cons _ _ => simp only [List.length_cons] at hF; omega
    | succ k ih =>
      intro q vis hNd hQV hVN hD hF; cases q with
      | nil => exact ⟨sRfl, fun v hv => ⟨v, hv, .refl⟩, fun u hu => hD u hu (by simp), by simp [tgW]⟩
      | cons u rest =>
        let nbrs := ((adj u).filter (· ∉ vis)).dedup; let vis' := vis ∪ nbrs.toFinset; let q' := rest ++ nbrs
        have hU := hQV u List.mem_cons_self
        have hNI : ∀ z ∈ nbrs, z ∉ vis := fun z hz => by simpa using (List.mem_filter.mp (List.mem_dedup.mp hz)).2
        have hNd' : q'.Nodup := List.nodup_append.mpr ⟨(List.nodup_cons.mp hNd).2, List.nodup_dedup _,
            fun a ha b hb heq => by subst heq; exact hNI a hb (hQV a (List.mem_cons_of_mem _ ha))⟩
        have hQV' : ∀ z ∈ q', z ∈ vis' := fun z hz => (List.mem_append.mp hz).elim (fun hr =>
            Finset.mem_union_left _ (hQV z (List.mem_cons_of_mem _ hr))) (fun hn => fmuR (lmtf.mpr hn))
        have hVN' : ∀ z ∈ vis', z ∈ nodes := fun z hz => (Finset.mem_union.mp hz).elim (hVN z) fun hn => hCl u z
            (List.mem_filter.mp (List.mem_dedup.mp (lmtf.mp hn))).1
        have hD' : ∀ w ∈ vis', w ∉ q' → ∀ v ∈ adj w, v ∈ vis' := fun w hw hnq v hv => (Finset.mem_union.mp hw).elim
          (fun hwv => if hwu : w = u then by
              subst hwu; by_cases hvv : v ∈ vis; exact Finset.mem_union_left _ hvv
              exact fmuR (lmtf.mpr (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hv, by simpa using hvv⟩)))
            else Finset.mem_union_left _ (hD w hwv (fun h => (List.mem_cons.mp h).elim hwu (fun hr =>
                hnq (List.mem_append_left _ hr))) v hv))
          fun hwn => absurd (List.mem_append_right _ (lmtf.mp hwn)) hnq
        have hCV : vis'.card = vis.card + nbrs.length := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 => hNI z (lmtf.mp h2) h1),
              List.toFinset_card_of_nodup (List.nodup_dedup _)]
        have hCN : vis'.card ≤ nodes.toFinset.card := Finset.card_le_card fun z hz => lmtf.mpr (hVN' z hz)
        obtain ⟨hSub, hReach, hCl', hWork⟩ := ih q' vis' hNd' hQV' hVN' hD' (by
          dsimp only [V] at hF ⊢; simp only [q', List.length_append, List.length_cons] at hF ⊢; omega)
        refine ⟨Finset.subset_union_left.trans hSub, fun v hv => ?_, hCl', ?_⟩
        · obtain ⟨w, hw, hR⟩ := hReach v hv; rcases Finset.mem_union.mp hw with hwv | hwn
          exacts [⟨w, hwv, hR⟩, ⟨u, hU,
              (Relation.ReflTransGen.single (List.mem_filter.mp (List.mem_dedup.mp (lmtf.mp hwn))).1).trans hR⟩]
        · have hSEq : insert u (V \ (vis' \ q'.toFinset)) = V \ (vis \ (u :: rest).toFinset) := by
            have huN := hVN u hU; have hUr := (List.nodup_cons.mp hNd).1; have hUn : u ∉ nbrs := fun h => hNI u h hU
            dsimp only [vis', q', V]; ext z
            simp only [fmIns, fmsd, lmtf, List.mem_cons, Finset.mem_union, List.mem_append]
            by_cases hzu : z = u; subst hzu; simp [huN, hU, hUr, hUn]; by_cases hzv : z ∈ vis
            have hzn : z ∉ nbrs := fun h => hNI z h hzv; by_cases hzr : z ∈ rest <;> simp [hzu, hzv, hzn, hzr]
            by_cases hzr : z ∈ rest; exact absurd (hQV z (List.mem_cons_of_mem _ hzr)) hzv
            by_cases hzn : z ∈ nbrs <;> simp [hzu, hzv, hzn, hzr]
          have hNM : u ∉ V \ (vis' \ q'.toFinset) := fun hm => by
            rw [fmsd, fmsd] at hm; exact hm.2 ⟨Finset.mem_union_left _ hU, fun h =>
                (List.mem_append.mp (lmtf.mp h)).elim (List.nodup_cons.mp hNd).1 fun hn => hNI u hn hU⟩
          dsimp only [tgW] at hWork ⊢; rw [← hSEq, Finset.sum_insert hNM]
          change 1 + (adj u).length + (tgW adj k q' vis').2 ≤ _; omega
  have hQVN : ∀ u ∈ starts.dedup, u ∈ starts.toFinset := fun _ hu => lmtf.mpr (List.mem_dedup.mp hu)
  have hVN : ∀ u ∈ starts.toFinset, u ∈ nodes := fun u hu => hSt u (lmtf.mp hu)
  have hCS : starts.dedup.length ≤ starts.toFinset.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_dedup starts)]; exact le_of_eq (congrArg Finset.card (by ext z; simp))
  have hCN : starts.toFinset.card ≤ nodes.toFinset.card := Finset.card_le_card fun z hz => lmtf.mpr (hVN z hz)
  have := List.toFinset_card_le nodes; dsimp only [V] at hMain ⊢
  obtain ⟨hSub, hReach, hCl', hWork⟩ := hMain nodes.length starts.dedup starts.toFinset (List.nodup_dedup _) hQVN hVN
    (fun u hu hnu => absurd (List.mem_dedup.mpr (lmtf.mp hu)) hnu) (by omega)
  have hMem : ∀ s ∈ starts, ∀ v, R s v → v ∈ (tgW adj nodes.length starts.dedup starts.toFinset).1 := by
    intro s hs v hR
    induction hR with | refl => exact hSub (lmtf.mpr hs) | tail _ hab ih => exact hCl' _ ih _ hab
  exact ⟨fun v => ⟨fun hv => by
      obtain ⟨u, hu, hR⟩ := hReach v hv; exact ⟨u, lmtf.mp hu, hR⟩, fun ⟨s, hs,
          hR⟩ => hMem s hs v hR⟩, hWork.trans (Finset.sum_le_sum_of_subset Finset.sdiff_subset)⟩
/-- Number of active vertex-pair edges in `G₀`. -/
noncomputable def tgEdgeCount (G₀ : ProtectionGraph ℕ right) : ℕ :=
  G₀.vertices.sum fun u => G₀.vertices.sum fun v => if (G₀.edges u v).Nonempty then 1 else 0
private noncomputable def tgA2 (G₀ : ProtectionGraph ℕ right) (p : ℕ × Fin 4) : List (ℕ × Fin 4) :=
  if p.1 ∈ G₀.vertices then
    let V := G₀.vertices.toList
    match p.2 with
    | ⟨0, _⟩ => if p.1 ∈ G₀.subjects then [(p.1, 1), (p.1, 2)] else []
    | ⟨1, _⟩ => (V.filter fun w => Sum.inl .take ∈ G₀.edges p.1 w).map (·, 1) ++
        (V.filter fun w => Sum.inl .grant ∈ G₀.edges p.1 w).map (·, 2) ++
        (V.filter fun u => Sum.inl .grant ∈ G₀.edges u p.1).map (·, 3) ++ (if p.1 ∈ G₀.subjects then [(p.1, 0)] else [])
    | ⟨2, _⟩ => [(p.1, 3)]
    | ⟨3, _⟩ => (V.filter fun u => Sum.inl .take ∈ G₀.edges u p.1).map (·, 3) ++
        (if p.1 ∈ G₀.subjects then [(p.1, 0)] else [])
  else []
/-- Two-phase `O(|V| + |E|)` BFS decision procedure for `CanShareIslandBridge r x y G₀` with exact work counter. -/
noncomputable def tgBFSWithWork (G₀ : ProtectionGraph ℕ right) (r : BasicRight ⊕ right) (x y : ℕ) : Bool × ℕ :=
  if r ∈ G₀.edges x y then (true, 1)
  else if ¬ (x ∈ G₀.vertices ∧ y ∈ G₀.vertices) then (false, 1)
  else
    let V := G₀.vertices.toList; let r0 := V.filter fun w₀ => r ∈ G₀.edges w₀ y
    let res1 := tgW (fun u => V.filter fun v => Sum.inl .take ∈ G₀.edges v u) V.length r0.dedup r0.toFinset
    let s0 := (V.filter fun s => s ∈ G₀.subjects ∧ s ∈ res1.1).map (·, (0 : Fin 4))
    let nodes2 := V.flatMap fun v => ([(0 : Fin 4), 1, 2, 3]).map (v, ·)
    let res2 := tgW (tgA2 G₀) nodes2.length s0.dedup s0.toFinset
    (decide ((x, (2 : Fin 4)) ∈ res2.1), 1 + res1.2 + res2.2)
/-- Boolean decision result of the `O(|V| + |E|)` Take–Grant island–bridge BFS. -/
noncomputable def tgBFS (G₀ : ProtectionGraph ℕ right) (r : BasicRight ⊕ right) (x y : ℕ) : Bool :=
  (tgBFSWithWork G₀ r x y).1
private theorem tgA2Mem (G₀ : ProtectionGraph ℕ right) : ∀ p q, q ∈ tgA2 G₀ p →
    q ∈ G₀.vertices.toList.flatMap fun v => [(v, (0 : Fin 4)), (v, 1), (v, 2), (v, 3)] := by
  intro ⟨v, ⟨t, ht⟩⟩ q hq; dsimp only [tgA2] at hq; let mf (z : ℕ) (hz : z ∈ G₀.vertices) (k : Fin 4) :
      (z, k) ∈ G₀.vertices.toList.flatMap fun v => [(v, (0 : Fin 4)), (v, 1), (v, 2), (v, 3)] :=
    List.mem_flatMap.mpr ⟨z, mtl.mpr hz, by fin_cases k <;> simp⟩
  by_cases hv : v ∈ G₀.vertices; swap; simp only [hv, ↓reduceIte] at hq; cases hq
  simp only [hv, ↓reduceIte] at hq
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl <;> dsimp only at hq
  · split_ifs at hq; swap; cases hq
    simp only [mem2] at hq; rcases hq with rfl | rfl; exact mf v hv 1; exact mf v hv 2
  · simp only [Fin.isValue, List.mem_append, List.mem_map, List.mem_filter, mtl] at hq
    rcases hq with ((⟨w, ⟨hw, _⟩, rfl⟩ | ⟨w, ⟨hw, _⟩, rfl⟩) | ⟨u, ⟨hu, _⟩, rfl⟩) | hS
    exacts [mf w hw 1, mf w hw 2, mf u hu 3,
        by split_ifs at hS; swap; cases hS; simp only [List.mem_singleton] at hS; subst hS; exact mf v hv 0]
  · simp only [List.mem_singleton] at hq; subst hq; exact mf v hv 3
  · simp only [List.mem_append, List.mem_map, List.mem_filter, mtl] at hq; rcases hq with ⟨u, ⟨hu, _⟩, rfl⟩ | hS
    exact mf u hu 3; split_ifs at hS; swap; cases hS; simp only [List.mem_singleton] at hS; subst hS; exact mf v hv 0
omit [DecidableEq right] in
private theorem fltEdgeLen {G₀ : ProtectionGraph ℕ right} (P : ℕ → ℕ → Prop)
    [DecidableRel P] (hP : ∀ u v, P u v → (G₀.edges u v).Nonempty)
    (u : ℕ) (flip : Bool) : ((G₀.vertices.toList.filter fun v => decide (if flip then P u v else P v u))).length ≤
      G₀.vertices.sum fun v => if (if flip then G₀.edges u v else G₀.edges v u).Nonempty then 1 else 0 := by
  classical
  have hNd : (G₀.vertices.toList.filter fun v => decide (if flip then P u v else P v u)).Nodup :=
    (Finset.nodup_toList G₀.vertices).filter _
  rw [← List.toFinset_card_of_nodup hNd]
  calc (G₀.vertices.toList.filter fun v => decide (if flip then P u v else P v u)).toFinset.card
      ≤ (G₀.vertices.filter fun v => (if flip then G₀.edges u v else G₀.edges v u).Nonempty).card :=
        Finset.card_le_card fun v hv => by
          simp only [lmtf, List.mem_filter, mtl, decide_eq_true_eq, Finset.mem_filter] at hv ⊢
          exact ⟨hv.1, by cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> exact hP _ _ hv.2⟩
    _ = G₀.vertices.sum fun v => if (if flip then G₀.edges u v else G₀.edges v u).Nonempty then 1 else 0 := by
        rw [Finset.card_filter]
private noncomputable abbrev Adj2Reach (G₀ : ProtectionGraph ℕ right) := Relation.ReflTransGen fun a b => b ∈ tgA2 G₀ a
private theorem tgSpecs (G₀ : ProtectionGraph ℕ right) (r : BasicRight ⊕ right) (y : ℕ) :
    let V := G₀.vertices.toList; let r0 := V.filter fun w₀ => r ∈ G₀.edges w₀ y
    let adj1 (u : ℕ) := V.filter fun v => Sum.inl .take ∈ G₀.edges v u
    let res1 := tgW adj1 V.length r0.dedup r0.toFinset
    let s0 := (V.filter fun s => s ∈ G₀.subjects ∧ s ∈ res1.1).map (·, (0 : Fin 4))
    let nodes2 := V.flatMap fun v => ([(0 : Fin 4), 1, 2, 3]).map (v, ·)
    let res2 := tgW (tgA2 G₀) nodes2.length s0.dedup s0.toFinset
    ((∀ v, v ∈ res1.1 ↔ ∃ s ∈ r0, Relation.ReflTransGen (fun a b => b ∈ adj1 a) s v) ∧
      res1.2 ≤ ∑ u ∈ V.toFinset, (1 + (adj1 u).length)) ∧
    ((∀ p, p ∈ res2.1 ↔ ∃ s ∈ s0, Adj2Reach G₀ s p) ∧ res2.2 ≤ ∑ u ∈ nodes2.toFinset, (1 + (tgA2 G₀ u).length)) :=
  ⟨tgW_spec _ _ _ (fun _ _ hv => (List.mem_filter.mp hv).1) (fun _ hs => (List.mem_filter.mp hs).1),
   tgW_spec _ (tgA2 G₀) _ (fun p q hq => by simpa using tgA2Mem G₀ p q hq)
     (fun _ hp => by obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
                     exact List.mem_flatMap.mpr ⟨s, (List.mem_filter.mp hs).1, by simp⟩)⟩
/-- **`O(|V| + |E|)` Linear Work Bound (`Snyder '81`):** `tgBFSWithWork` performs at most
`10 * |V₀| + 5 * |E₀| + 1` vertex/edge inspections. -/
theorem tgBFS_work_le (G₀ : ProtectionGraph ℕ right) (r : BasicRight ⊕ right) (x y : ℕ) :
    (tgBFSWithWork G₀ r x y).2 ≤ 10 * G₀.vertices.card + 5 * tgEdgeCount G₀ + 1 := by
  classical
  dsimp only [tgBFSWithWork]; split_ifs with h1 h2 <;> try omega
  let V := G₀.vertices.toList; let r0 := V.filter fun w₀ => r ∈ G₀.edges w₀ y
  let adj1 (u : ℕ) := V.filter fun v => Sum.inl .take ∈ G₀.edges v u; let res1 := tgW adj1 V.length r0.dedup r0.toFinset
  let s0 := (V.filter fun s => s ∈ G₀.subjects ∧ s ∈ res1.1).map (·, (0 : Fin 4))
  let nodes2 := V.flatMap fun v => ([(0 : Fin 4), 1, 2, 3]).map (v, ·)
  let res2 := tgW (tgA2 G₀) nodes2.length s0.dedup s0.toFinset; obtain ⟨hSpec1, hSpec2⟩ := tgSpecs G₀ r y
  have hW1 : res1.2 ≤ G₀.vertices.card + tgEdgeCount G₀ := by
    have hV : V.toFinset = G₀.vertices := by ext z; simp [V]
    have hA := calc ∑ u ∈ G₀.vertices, (adj1 u).length
      _ ≤ ∑ u ∈ G₀.vertices, ∑ v ∈ G₀.vertices, if (G₀.edges v u).Nonempty then 1 else 0 :=
        Finset.sum_le_sum fun u _ => by
          simpa [adj1, V] using fltEdgeLen (G₀ := G₀) (fun a b => Sum.inl .take ∈ G₀.edges a b) (fun _ _ h => ⟨_,
              h⟩) u false
      _ = tgEdgeCount G₀ := Finset.sum_comm
    have hs := hSpec1.2; rw [hV, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hs
    exact (hs : res1.2 ≤ _).trans (Nat.add_le_add_left hA _)
  have hN2Sub : nodes2.toFinset ⊆ G₀.vertices ×ˢ (Finset.univ : Finset (Fin 4)) := fun ⟨v, _⟩ hp => by
    simp only [nodes2, lmtf, List.mem_flatMap, List.mem_map] at hp; obtain ⟨_, hv', _, _, hEq⟩ := hp
    exact Finset.mem_product.mpr ⟨(Prod.mk.inj hEq).1 ▸ mtl.mp hv', Finset.mem_univ _⟩
  let ic a b := if (G₀.edges a b).Nonempty then 1 else 0
  have hW2Adj := calc ∑ p ∈ nodes2.toFinset, (1 + (tgA2 G₀ p).length)
    _ ≤ ∑ p ∈ G₀.vertices ×ˢ Finset.univ, (1 + (tgA2 G₀ p).length) := Finset.sum_le_sum_of_subset hN2Sub
    _ = ∑ v ∈ G₀.vertices, ∑ t : Fin 4, (1 + (tgA2 G₀ (v, t)).length) := by rw [Finset.sum_product]
    _ ≤ ∑ v ∈ G₀.vertices, (9 + (G₀.vertices.sum fun w => ic v w) + (G₀.vertices.sum fun w => ic v w) +
          (G₀.vertices.sum fun u => ic u v) + (G₀.vertices.sum fun u => ic u v)) := Finset.sum_le_sum fun v hv => by
        simp only [Fin.sum_univ_four, Fin.isValue, tgA2, hv, ↓reduceIte, List.length_append, List.length_map]
        have ha := fltEdgeLen (fun a b => Sum.inl .take ∈ G₀.edges a b) (fun _ _ h => ⟨_, h⟩) v true
        have hb := fltEdgeLen (fun a b => Sum.inl .grant ∈ G₀.edges a b) (fun _ _ h => ⟨_, h⟩) v true
        have hc := fltEdgeLen (fun a b => Sum.inl .grant ∈ G₀.edges a b) (fun _ _ h => ⟨_, h⟩) v false
        have hd := fltEdgeLen (fun a b => Sum.inl .take ∈ G₀.edges a b) (fun _ _ h => ⟨_, h⟩) v false
        have h0 : (if v ∈ G₀.subjects then [(v, (1 : Fin 4)), (v, 2)] else []).length ≤ 2 := by split_ifs <;> simp
        have h1' : (if v ∈ G₀.subjects then [(v, (0 : Fin 4))] else []).length ≤ 1 := by split_ifs <;> simp
        simp only [↓reduceIte] at ha hb; simp only [Bool.false_eq_true, ↓reduceIte] at hc hd
        simp only [List.length_cons, List.length_nil] at h0 h1' ⊢; dsimp only [ic]; omega
    _ = 9 * G₀.vertices.card + 4 * tgEdgeCount G₀ := by
        have hSwap : (∑ v ∈ G₀.vertices, ∑ u ∈ G₀.vertices,
            ic u v) = ∑ v ∈ G₀.vertices, ∑ w ∈ G₀.vertices, ic v w := Finset.sum_comm
        dsimp only [tgEdgeCount, ic] at *; simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hSwap]
        ring
  have hW2 : res2.2 ≤ 9 * G₀.vertices.card + 4 * tgEdgeCount G₀ := hSpec2.2.trans hW2Adj; change 1 + res1.2 + res2.2 ≤ _
  omega
/-- Exact equivalence between `tgBFS G₀ r x y = true` and `CanShareIslandBridge r x y G₀`. -/
theorem tgBFS_iff (G₀ : ProtectionGraph ℕ right) (r : BasicRight ⊕ right) (x y : ℕ) :
    tgBFS G₀ r x y = true ↔ CanShareIslandBridge r x y G₀ := by
  classical
  dsimp only [tgBFS, tgBFSWithWork]; by_cases hr : r ∈ G₀.edges x y; simp [hr, CanShareIslandBridge]
  simp only [hr, ↓reduceIte]; by_cases hxy : x ∈ G₀.vertices ∧ y ∈ G₀.vertices
  · split_ifs; dsimp only; rw [decide_eq_true_eq]; let V := G₀.vertices.toList
    let r0 := V.filter fun w₀ => r ∈ G₀.edges w₀ y; let adj1 (u : ℕ) := V.filter fun v => Sum.inl .take ∈ G₀.edges v u
    let res1 := tgW adj1 V.length r0.dedup r0.toFinset
    let s0 := (V.filter fun s => s ∈ G₀.subjects ∧ s ∈ res1.1).map (·, (0 : Fin 4))
    obtain ⟨hSp1, hSp2⟩ := tgSpecs G₀ r y
    have hAdj1Iff : ∀ {u v}, Relation.ReflTransGen (fun a b => b ∈ adj1 a) u v ↔ TakeReach G₀ v u := fun {u v} =>
      ⟨fun h => by induction h with | refl => exact .refl | @tail a b _ hab ih =>
          exact (Relation.ReflTransGen.single (of_decide_eq_true (List.mem_filter.mp hab).2)).trans ih,
       fun h => by induction h with | refl => exact .refl | @tail a b _ hab ih =>
          exact .head (List.mem_filter.mpr ⟨mtl.mpr (G₀.emv hab).1, decide_eq_true hab⟩) ih⟩
    have hS0Iff : ∀ s, (s, (0 : Fin 4)) ∈ s0 ↔ s ∈ G₀.subjects ∧ ∃ w₀, r ∈ G₀.edges w₀ y ∧ Initially G₀ w₀ s :=
      fun s => by simp only [s0, List.mem_map, List.mem_filter]; exact ⟨fun ⟨s', ⟨_, hs'P⟩, hEq⟩ => by
          obtain ⟨rfl, _⟩ := Prod.mk.inj hEq; have hs1 := of_decide_eq_true hs'P
          obtain ⟨w₀, hw₀, hR⟩ := (hSp1.1 s').mp hs1.2
          exact ⟨hs1.1, w₀, of_decide_eq_true (List.mem_filter.mp hw₀).2, hs1.1, hAdj1Iff.mp hR⟩,
        fun ⟨hsS, w₀, hrw, _, hRw⟩ => ⟨s, ⟨mtl.mpr (G₀.subjects_subset hsS), decide_eq_true ⟨hsS, (hSp1.1 s).mpr
          ⟨w₀, List.mem_filter.mpr ⟨mtl.mpr (G₀.emv hrw).1, decide_eq_true hrw⟩, hAdj1Iff.mpr hRw⟩⟩⟩, rfl⟩⟩
    have hSound2Aux : ∀ s₀ ∈ G₀.subjects, ∀ p, Adj2Reach G₀ (s₀, (0 : Fin 4)) p → match p.2 with
        | ⟨0, _⟩ => p.1 ∈ G₀.subjects ∧ SameSuperIsland G₀ s₀ p.1
        | ⟨1, _⟩ => ∃ s₁, SameSuperIsland G₀ s₀ s₁ ∧ Initially G₀ p.1 s₁
        | ⟨2, _⟩ => ∃ s₁, SameSuperIsland G₀ s₀ s₁ ∧ Terminally G₀ s₁ p.1
        | ⟨3, _⟩ => ∃ s₁, SameSuperIsland G₀ s₀ s₁ ∧ ((∃ w ∈ G₀.vertices, Terminally G₀ s₁ w ∧ TakeReach G₀ p.1 w) ∨
            (∃ w ∈ G₀.vertices, Initially G₀ w s₁ ∧ ∃ u, Sum.inl .grant ∈ G₀.edges u w ∧ TakeReach G₀ p.1 u)) := by
      intro s₀ hs₀ p hR; induction hR with | refl => exact ⟨hs₀, ssiR hs₀⟩ | @tail a b _ hab ih =>
      rcases a with ⟨av, ⟨atag, htag⟩⟩; dsimp only [tgA2] at hab; by_cases hav : av ∈ G₀.vertices; swap
      simp only [hav, ↓reduceIte] at hab; cases hab
      simp only [hav, ↓reduceIte] at hab
      rcases (show atag = 0 ∨ atag = 1 ∨ atag = 2 ∨ atag = 3 by omega) with rfl | rfl | rfl | rfl <;> dsimp only at hab
      · split_ifs at hab with hsub; swap; cases hab
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab; rcases hab with rfl | rfl
        exact ⟨av, ih.2, hsub, .refl⟩; exact ⟨av, ih.2, hsub, Or.inl rfl⟩
      · simp only [Fin.isValue, List.mem_append, List.mem_map, List.mem_filter, mtl, decide_eq_true_eq] at hab
        obtain ⟨s₁, hSI, hI⟩ := ih
        rcases hab with ((⟨_, ⟨_, htk⟩, rfl⟩ | ⟨_, ⟨_, hgr⟩, rfl⟩) | ⟨_, ⟨_, hgr⟩, rfl⟩) | hsub
        exacts [⟨s₁, hSI, hI.1, hI.2.tail htk⟩, ⟨s₁, hSI, hI.1, Or.inr ⟨av, hI, hgr⟩⟩,
          ⟨s₁, hSI, Or.inr ⟨av, hav, hI, _, hgr, .refl⟩⟩,
          by split_ifs at hsub with hs'; swap; cases hsub
             simp only [List.mem_singleton] at hsub; subst hsub
             exact ⟨hs', ssiT hSI (ssiS ⟨hs', hI.1, .rel _ _ ⟨hs', hI.1, av, hav, ⟨hs', Or.inl rfl⟩, hI⟩⟩)⟩]
      · simp only [List.mem_singleton] at hab; subst hab
        exact ⟨ih.choose, ih.choose_spec.1, Or.inl ⟨av, hav, ih.choose_spec.2, .refl⟩⟩
      · simp only [Fin.isValue, List.mem_append, List.mem_map, List.mem_filter, mtl, decide_eq_true_eq] at hab
        obtain ⟨s₁, hSI, h3⟩ := ih; rcases hab with ⟨_, ⟨_, htk⟩, rfl⟩ | hsub
        · rcases h3 with ⟨w, hw, hT, hP⟩ | ⟨w, hw, hI, v0, hgr, hP⟩
          exacts [⟨s₁, hSI, Or.inl ⟨w, hw, hT, .head htk hP⟩⟩, ⟨s₁, hSI, Or.inr ⟨w, hw, hI, v0, hgr, .head htk hP⟩⟩]
        · split_ifs at hsub with hs'; swap; cases hsub
          simp only [List.mem_singleton] at hsub; subst hsub; rcases h3 with ⟨w, hw, hT, hP⟩ | ⟨w, hw, hI, v0, hgr, hP⟩
          · exact ⟨hs', ssiT hSI ⟨hT.1, hs', .rel _ _ ⟨hT.1, hs', w, hw, hT, hs', hP⟩⟩⟩
          · exact ⟨hs', ssiT hSI (ssiS ⟨hs', hI.1, .rel _ _ ⟨hs', hI.1, w, hw, ⟨hs', Or.inr ⟨v0, ⟨hs', hP⟩, hgr⟩⟩,
              hI⟩⟩)⟩
    have hCompInit : ∀ {s w}, Initially G₀ w s → Adj2Reach G₀ (s, (0 : Fin 4)) (w, 1) := by
      intro s w ⟨hsS, hP⟩
      refine .head (by simp [tgA2, G₀.subjects_subset hsS, hsS] : (s, (1 : Fin 4)) ∈ tgA2 G₀ (s, 0)) ?_
      induction hP with | refl => exact .refl | @tail a b _ hab ih =>
        exact ih.tail (by simp [tgA2, (G₀.emv hab).1, (G₀.emv hab).2, hab])
    have hCompTerm : ∀ {s w}, Terminally G₀ s w → Adj2Reach G₀ (s, (0 : Fin 4)) (w, 2) := by
      intro s w ⟨hsS, hOr⟩; rcases hOr with rfl | ⟨_, hI, hgr⟩
      · exact Relation.ReflTransGen.single (by simp [tgA2, G₀.subjects_subset hsS, hsS])
      · exact (hCompInit hI).tail (by simp [tgA2, (G₀.emv hgr).1, (G₀.emv hgr).2, hgr])
    have hCompRev : ∀ {u w}, u ∈ G₀.vertices → w ∈ G₀.vertices → TakeReach G₀ u w →
        Adj2Reach G₀ (w, (3 : Fin 4)) (u, 3) := fun _ _ hP => by
      induction hP with | refl => exact .refl | @tail a b _ hab ih =>
        exact .head (by simp [tgA2, (G₀.emv hab).1, (G₀.emv hab).2, hab]) (ih (G₀.emv hab).1)
    have hCompBridge : ∀ {s₁ s₂}, SameSuperIsland G₀ s₁ s₂ → Adj2Reach G₀ (s₁, (0 : Fin 4)) (s₂, 0) := by
      intro s₁ s₂ ⟨haS, hbS, hEqv⟩; clear haS hbS
      suffices hBoth : Adj2Reach G₀ (s₁, (0 : Fin 4)) (s₂, 0) ∧ Adj2Reach G₀ (s₂, (0 : Fin 4)) (s₁, 0) from hBoth.1
      induction hEqv with
      | refl _ => exact ⟨.refl, .refl⟩ | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
      | trans _ _ _ _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, ih2.2.trans ih1.2⟩
      | rel a b hB =>
        obtain ⟨ha, hb, w, hw, hT, hI⟩ := hB; refine ⟨((hCompTerm hT).tail (by simp [tgA2, hw])).trans
          ((hCompRev (G₀.subjects_subset hb) hw hI.2).tail (by simp [tgA2, G₀.subjects_subset hb, hb])), ?_⟩
        rcases hT with ⟨_, rfl | ⟨_, hIu, hgr⟩⟩; exact (hCompInit hI).tail (by simp [tgA2, G₀.subjects_subset ha, ha])
        exact ((hCompInit hI).tail (by simp [tgA2, hw, (G₀.emv hgr).1, hgr])).trans
          ((hCompRev (G₀.subjects_subset ha) (G₀.emv hgr).1 hIu.2).tail (by simp [tgA2, G₀.subjects_subset ha, ha]))
    constructor
    · intro hv; obtain ⟨⟨s₀, t⟩, hs₀, hR⟩ := (hSp2.1 (x, 2)).mp hv
      have ht : t = 0 := by obtain ⟨_, _, hEq⟩ := List.mem_map.mp hs₀; exact (Prod.mk.inj hEq).2.symm
      subst ht; obtain ⟨hs₀S, w₀, hrw, hIw₀⟩ := (hS0Iff s₀).mp hs₀
      obtain ⟨s₁, hSI, hTx⟩ := hSound2Aux s₀ hs₀S (x, 2) hR; exact Or.inr ⟨w₀, s₀, s₁, hrw, hIw₀, hSI, hTx⟩
    · rintro (h | ⟨w₀, s₀, s₁, hrw, hIw₀, hSI, hTx⟩); exact absurd h hr; exact (hSp2.1 (x, 2)).mpr ⟨(s₀, 0),
        (hS0Iff s₀).mpr ⟨hIw₀.1, w₀, hrw, hIw₀⟩, (hCompBridge hSI).trans (hCompTerm hTx)⟩
  · split_ifs; refine ⟨False.elim, ?_⟩; rintro (h | ⟨w₀, _, _, hrw, _, _, hTx⟩); exact hr h
    exact hTx.2.elim (fun e => hxy ⟨e ▸ G₀.subjects_subset hTx.1, (G₀.emv hrw).2⟩) fun ⟨_, _, hg⟩ => hxy ⟨(G₀.emv hg).2,
        (G₀.emv hrw).2⟩
/-- **Complete Closed Form for `TakeGrant.lean#L33`:** Over `ProtectionGraph ℕ right`, `CanShare`
matches the `O(|V| + |E|)` BFS decision procedure `tgBFS`. -/
theorem subjectGraph_canShare_iff_tgBFS (G₀ : ProtectionGraph ℕ right) (r : BasicRight ⊕ right)
    {x y : ℕ} (hx : x ∈ G₀.vertices) (hy : y ∈ G₀.vertices) :
    CanShare r x y G₀ ↔ tgBFS G₀ r x y = true := (canShare_iff_islandBridge hx hy).trans (tgBFS_iff G₀ r x y).symm
end ProtectionGraph

/-! ### Bishop '95/'96 De Facto Transfers, Conspiracy Separations (`decide`), & Access Models -/
section Bishop95AndAccessModels
open ProtectionGraph
variable {V right : Type*} [DecidableEq V] [DecidableEq right]
/-- **Bishop '95/'96 De Facto Reachability (`CanKnow` / Information-Flow Channel):** Direct or indirect
flow of read/write information across Take–Grant graphs via `.read` / `.write` channels alongside
`.take` / `.grant` de jure transfers. -/
inductive DeFactoKnow (G₀ : ProtectionGraph V right) : V → V → Prop where
  | readEdge {s o} : s ∈ G₀.subjects → Sum.inl .read ∈ G₀.edges s o → DeFactoKnow G₀ s o
  | writeEdge {s o} : s ∈ G₀.subjects → Sum.inl .write ∈ G₀.edges s o → DeFactoKnow G₀ o s
  | deJureRead {s o} : CanShare (Sum.inl .read) s o G₀ → DeFactoKnow G₀ s o
  | trans {u v w} : DeFactoKnow G₀ u v → DeFactoKnow G₀ v w → DeFactoKnow G₀ u w
/-- Every de jure `CanShare (.read)` transfer induces a `DeFactoKnow` channel (`Bishop '95/'96`). -/
theorem deFacto_sound_of_deJure {G₀ : ProtectionGraph V right} {s o : V}
    (h : CanShare (Sum.inl .read) s o G₀) : DeFactoKnow G₀ s o := DeFactoKnow.deJureRead h
private def bConspG : ProtectionGraph ℕ Unit where
  subjects := {0, 1}; vertices := {0, 1, 2}; subjects_subset := by decide
  edges u v := if u = 1 ∧ v = 0 then {Sum.inl .take} else if u = 1 ∧ v = 2 then {Sum.inl .read} else ∅
  edges_mem_vertices {u v _} hr := by split_ifs at hr <;> simp_all
/-- **Lipton–Snyder '77 / Bishop '95 `.create`-Reversal Conspiracy Witness (`decide`):**
With `.create`, subjects `0` and `1` conspire (`CanShare (.read) 0 2`), confirmed by `tgBFS = true`. -/
theorem take_grant_conspiracy_create_witness :
    CanShare (Sum.inl .read) 0 2 bConspG ∧ tgBFS bConspG (Sum.inl .read) 0 2 = true := by
  have hShare := take_reverse_via_create (by decide : (0 : ℕ) ∈ bConspG.subjects)
    (by decide : (1 : ℕ) ∈ bConspG.subjects) (by decide : Sum.inl .take ∈ bConspG.edges 1 0)
    (by decide : Sum.inl .read ∈ bConspG.edges 1 2)
  exact ⟨hShare, (subjectGraph_canShare_iff_tgBFS bConspG (Sum.inl .read) (by decide) (by decide)).mp hShare⟩
private def bSplitG : ProtectionGraph ℕ Unit where
  subjects := {0, 2}; vertices := {0, 1, 2, 3}; subjects_subset := by decide
  edges u v := if u = 0 ∧ v = 1 then {Sum.inl .take} else if u = 2 ∧ v = 1 then {Sum.inl .take}
    else if u = 0 ∧ v = 3 then {Sum.inl .read} else ∅
  edges_mem_vertices {u v _} hr := by split_ifs at hr <;> simp_all
/-- **Take–Grant Non-Transitivity Separation Witness (`decide`):**
A `take–take` sink on a non-subject `1` cannot bridge (`¬ CanShare (.read) 2 3` and `tgBFS = false`). -/
theorem take_take_nonsubject_not_share_witness :
    ¬ CanShare (Sum.inl .read) 2 3 bSplitG ∧ tgBFS bSplitG (Sum.inl .read) 2 3 = false := by
  have hEdge : ∀ u v r', r' ∈ bSplitG.edges u v ↔ (u = 0 ∧ v = 1 ∧ r' = Sum.inl .take) ∨ (u = 2 ∧ v = 1 ∧ r' =
      Sum.inl .take) ∨ (u = 0 ∧ v = 3 ∧ r' = Sum.inl .read) := by
    intro u v r'; dsimp only [bSplitG]; split_ifs with h1 h2 h3
    · simp only [fms, h1, true_and]; exact ⟨Or.inl, by rintro (hr | ⟨h, _⟩ | ⟨h, _⟩) <;> [exact hr; omega; omega]⟩
    · simp only [fms, h2, true_and]
      exact ⟨fun hr => Or.inr (Or.inl hr), by rintro (⟨h, _⟩ | hr | ⟨_, h, _⟩) <;> [omega; exact hr; omega]⟩
    · simp only [fms, h3, true_and]
      exact ⟨fun hr => Or.inr (Or.inr hr), by rintro (⟨_, h, _⟩ | ⟨_, h, _⟩ | hr) <;> [omega; omega; exact hr]⟩
    · simp only [Finset.notMem_empty, false_iff, not_or]
      exact ⟨fun ⟨a, b, _⟩ => h1 ⟨a, b⟩, fun ⟨a, b, _⟩ => h2 ⟨a, b⟩, fun ⟨a, b, _⟩ => h3 ⟨a, b⟩⟩
  have hTEq : ∀ {s x}, Terminally bSplitG s x → x = s := fun ⟨_, hx⟩ => hx.elim id fun ⟨_, _, hg⟩ => by
    rw [hEdge] at hg; rcases hg with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  have hBEq : ∀ {a b}, BridgeAdj bSplitG a b → a = b := by
    rintro a b ⟨_, _, w, _, hT, _, hP⟩; have hwa := hTEq hT; subst w
    have ha02 : a = 0 ∨ a = 2 := by simpa [bSplitG] using hT.1
    cases hP with | refl => rfl | tail _ hba =>
      dsimp only [TakeStep] at hba; rw [hEdge] at hba; rcases hba with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _,
          h⟩ <;> [rcases ha02 with h | h <;> omega; rcases ha02 with h | h <;> omega; cases h]
  have hSSI : ∀ {a b}, SameSuperIsland bSplitG a b → a = b := by
    intro a b hSI; obtain ⟨haS, hbS, hEqv⟩ := hSI; clear haS hbS; induction hEqv with
    | refl _ => rfl | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2 | rel _ _ hB => exact hBEq hB
  have hI02 : ∀ {w s}, s = 0 ∨ s = 2 → Initially bSplitG w s → w = s ∨ w = 1 := by
    intro w s hs hI; obtain ⟨_, hP⟩ := hI
    induction hP with | refl => exact Or.inl rfl | tail _ hab ih =>
      dsimp only [TakeStep] at hab; rw [hEdge] at hab; rcases ih with rfl | rfl <;>
        [rcases hab with ⟨_, rfl,
            _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, h⟩ <;> [exact Or.inr rfl; exact Or.inr rfl; cases h]; rcases hab with ⟨h1,
                _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega]
  have hNIB : ¬ CanShareIslandBridge (Sum.inl .read) 2 3 bSplitG := by
    rintro (h | ⟨w₀, s₀, s₁, hr₀, hI₀, hSI, hTx⟩); rw [hEdge] at h
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> [cases h; cases h; omega]
    rw [hEdge] at hr₀
    have hw : w₀ = 0 := by rcases hr₀ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨rfl, _⟩ <;> [cases h; cases h; rfl]
    subst hw; have := hI02 (Or.inr rfl) ((hSSI hSI).trans (hTEq hTx).symm ▸ hI₀); rcases this with h | h <;> omega
  exact ⟨fun h => hNIB ((canShare_iff_islandBridge (by decide) (by decide)).mp h), Bool.eq_false_iff.mpr fun h =>
      hNIB ((tgBFS_iff bSplitG (Sum.inl .read) 2 3).mp h)⟩
/-- Security clearance/classification lattice (`LatticeBased`) and Bell–LaPadula BLP state model. -/
structure SecurityLatticeModel (L : Type*) [PartialOrder L] where
  level : ℕ → L
  clearance : ℕ → L
/-- **Bell–LaPadula '73 `ss`-property ("no read up") & `*-Property` ("no write down").** -/
def BellLaPadulaSecure {L : Type*} [PartialOrder L] (blp : SecurityLatticeModel L)
    (Q : Configuration BasicRight ℕ) : Prop :=
  (∀ s o, .read ∈ Q.matrix s o → blp.level o ≤ blp.clearance s) ∧
  (∀ s o, .write ∈ Q.matrix s o → blp.clearance s ≤ blp.level o)
/-- **Bell–LaPadula Tranquility Preservation (`BLP '73` / `BellLaPadula.lean`):** If every transition
preserves `BellLaPadulaSecure`, no unauthorized read right can ever leak along any reachable trace. -/
theorem blp_tranquility_safety {L : Type*} [PartialOrder L] (blp : SecurityLatticeModel L)
    (ps : ProtectionSystem BasicRight) (Q₀ : Configuration BasicRight ℕ) (hInit : BellLaPadulaSecure blp Q₀)
    (hPres : ∀ Q a Q', (ps.lts (N := ℕ)).Tr Q a Q' → BellLaPadulaSecure blp Q → BellLaPadulaSecure blp Q')
    (s o : ℕ) (hNotFlow : ¬ blp.level o ≤ blp.clearance s) :
    ∀ Q, (ps.lts (N := ℕ)).CanReach Q₀ Q → .read ∉ Q.matrix s o := by
  intro Q ⟨μs, hMtr⟩ hRead; have hPresGen : ∀ {Q₁ Q₂ μs'}, (ps.lts (N := ℕ)).MTr Q₁ μs' Q₂ → BellLaPadulaSecure blp Q₁ →
      BellLaPadulaSecure blp Q₂ := fun hm => by
    induction hm with | refl => exact id | stepL htr _ ih => exact fun h1 => ih (hPres _ _ _ htr h1)
  exact hNotFlow ((hPresGen hMtr hInit).1 s o hRead)
/-- **Denning '76 Lattice-Based Specialization:** `BellLaPadulaSecure` directly embeds lattice flow. -/
theorem latticeBased_specializes_blp {L : Type*} [PartialOrder L] (blp : SecurityLatticeModel L)
    (Q : Configuration BasicRight ℕ) (hSec : BellLaPadulaSecure blp Q) :
    ∀ s o, (.read ∈ Q.matrix s o → blp.level o ≤ blp.clearance s) ∧
      (.write ∈ Q.matrix s o → blp.clearance s ≤ blp.level o) := fun s o => ⟨hSec.1 s o, hSec.2 s o⟩
/-- Core `RBAC0` state (`Sandhu et al. '96`): user-role `ua`, permission-role `pa`, and active sessions. -/
structure RBAC0State (User Role Obj Op : Type*) where
  ua : User → Role → Prop
  pa : Role → (Op × Obj) → Prop
  sessionRoles : ℕ → User → Role → Prop
  session_valid : ∀ sess u r, sessionRoles sess u r → ua u r
/-- Authorized access `(u, op, obj)` under `RBAC0` via an active session role. -/
def RBAC0State.CanAccess {User Role Obj Op : Type*} (st : RBAC0State User Role Obj Op)
    (u : User) (op : Op) (obj : Obj) : Prop := ∃ sess r, st.sessionRoles sess u r ∧ st.pa r (op, obj)
/-- **Sandhu '96 / Osborn '00 `RBAC0`-to-HRU Matrix Soundness:** Projection over-approximates all sessions. -/
theorem rbac0_session_access_sound {User Role Obj Op : Type*} (st : RBAC0State User Role Obj Op)
    (u : User) (op : Op) (obj : Obj) (h : st.CanAccess u op obj) : ∃ r, st.ua u r ∧ st.pa r (op, obj) := by
  obtain ⟨sess, r, hSess, hPA⟩ := h; exact ⟨r, st.session_valid sess u r hSess, hPA⟩
end Bishop95AndAccessModels
end TakeGrantLinear
end PNP.HRU76SafetyAndTakeGrantLinearCore
