/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.Language
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import PNP.AlgebrizationBarrier
import PNP.GrandBarrierSynthesis
import PNP.Knuth65LRkDPDAEquivalenceTheorem
import PNP.LinWonhamObservabilityNormalityCore
import PNP.Minsky61PostTagUndecidabilityTheorem
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.Rabin63ProbAutomataCore
import PNP.RamadgeWonhamControllabilityCore
import PNP.RudieWonhamTripakisDecentralizedControl

/-!
# Komenda–Masopust (2023) Observation-Consistency Undecidability & Supervisory DES Atlas

This module completes the supervisory control of discrete-event systems stack with the
Komenda–Masopust (2023) undecidability theorem for observation consistency of prefix-closed
one-turn deterministic pushdown automata (`doi:10.1109/TAC.2023.3257232`, Theorem 19), explicit
separations between observation consistency (`OC`) and modified observation consistency (`MOC`),
cross-domain bridges to deterministic pushdown automata (`Knuth65LRkDPDAEquivalenceTheorem`),
counter/tag undecidability (`Minsky61PostTagUndecidabilityTheorem`), and probabilistic automata
(`Rabin63ProbAutomataCore`), and an honest complexity-barrier synthesis.

## Main Results

1. **Multi-Stack Turing Machine Decidability Bridge (`TM2Decidable`,
   `computable_of_tm2Computable`, `computablePred_of_tm2Decidable`):**
   Self-contained primitive-recursive step simulation proving that every predicate decidable by a
   Mathlib bundled multi-stack Turing machine (`Turing.TM2Computable encodeNat encodeNat`) is a
   Mathlib `ComputablePred`.
2. **Pushdown Automata, One-Turn DPDAs, & `(M)OC` Theory (`PDA`, `IsOneTurn`,
   `EncodedInstance`, `ObservationConsistent`, `ModifiedObservationConsistent`):**
   - `modifiedObservationConsistent_imp_observationConsistent` (Komenda–Masopust 2023, Lemma 11):
     `MOC → OC`.
   - `modifiedObservationConsistent_of_obs_subset_high` and
     `modifiedObservationConsistent_of_high_subset_obs` (Komenda–Masopust 2023, Theorem 17):
     sufficient subalphabet inclusions `Σ_o ⊆ Σ_hi` and `Σ_hi ⊆ Σ_o` imply `MOC`.
   - `km23_example1_oc_not_moc_and_supN_gap` (Komenda–Masopust 2023, Example 1): prefix-closed
     regular plant `L = {ε, a, b, c, ba, ac, bac}` satisfying `OC` but violating `MOC`, together
     with the strict `supN` preservation failure for `K = {ε, b, c}`.
3. **Undecidability of Observation Consistency for One-Turn DPDAs
   (`not_tm2Decidable_observationConsistent`, Komenda–Masopust 2023, Theorem 19):**
   Explicit zero-`ε`, finitely supported, deterministic, one-turn pushdown automaton
   `km23EncodeInstance : PCPInstance Bool → EncodedInstance` whose accepted language is the
   prefix closure of the mirrored-tile language over `Σ ∪ E ∪ {$, $', @, #}`, satisfying
   `ObservationConsistent ↔ ¬ PCPHasSolution P` for every nonempty all-nonempty binary PCP
   instance `P`, yielding promise-problem undecidability against `TM2Decidable`.
4. **Strict `OC` vs. `MOC` Separations on Prefix-Closed One-Turn Languages:**
   - `oc_not_moc_solvable_pcp_witness`: on the solvable PCP instance `[(0, 01), (10, 0)]` with
     `Σ_hi = {a, b}` and `Σ_o = {i1, i2, #, 0, 1}`, the prefix-closed one-turn language satisfies
     `OC` yet fails `MOC` at the concrete witness `s = [a, i2, i1, #]` and `t' = []`.
   - `km23_appendixE_oc_not_moc_unsolvable_pcp`: on the unsolvable PCP instance
     `[(0, 01), (1, 01)]`, the Komenda–Masopust Appendix E one-turn DPDA language itself satisfies
     `OC` (because the PCP has no solution) yet violates `MOC` at `s = [i2, $', 1]` and
     `t' = [i2, 1, @]`, rigorously isolating why Theorem 19 proves undecidability of `OC` rather
     than `MOC` on the prefix-closed reduction language.
5. **Supervisory DES Master Atlas & Isolated Peano Grand Barrier Capstone:**
   - `supervisory_des_observation_consistency_master_atlas` (Peano-free, unconditional):
     synthesizes Ramadge–Wonham (1987), Lin–Wonham (1988), Tsitsiklis (1989), Rudie–Wonham (1992),
     Tripakis (2004), and Komenda–Masopust (2023) alongside live bridges to Knuth (1965),
     Minsky (1961), Rabin (1963), and all four unconditional classical/proof-complexity barriers.
   - `supervisory_des_grand_barrier_peano_capstone` (isolated `[FFL.Entailment.Consistent Peano]`):
     appends the Peano-consistency non-extensional barrier synthesis while honestly recording that
     supervisory DES undecidability/PSPACE-hardness is orthogonal to `P vs. NP`.

## References

- P. J. Ramadge and W. M. Wonham, *Supervisory Control of a Class of Discrete Event Processes*,
  SIAM J. Control Optim. 25(1):206–230 (1987), `doi:10.1137/0325013`.
- F. Lin and W. M. Wonham, *On observability of discrete-event systems*,
  Information Sciences 44(3):173–198 (1988), `doi:10.1016/0020-0255(88)90001-1`.
- J. N. Tsitsiklis, *On the control of discrete-event dynamical systems*,
  Math. Control Signals Systems 2(2):95–107 (1989), `doi:10.1007/BF02551817`.
- K. Rudie and W. M. Wonham, *Think globally, act locally: decentralized supervisory control*,
  IEEE Trans. Automat. Control 37(11):1692–1708 (1992), `doi:10.1109/9.173140`.
- S. Tripakis, *Undecidable problems of decentralized observation and control on regular
  languages*, Inform. Process. Lett. 90(1):21–28 (2004), `doi:10.1016/j.ipl.2004.01.004`.
- J. Komenda and T. Masopust, *Hierarchical Supervisory Control Under Partial Observation:
  Normality*, IEEE Trans. Automat. Control 68(12):7286–7298 (2023),
  `doi:10.1109/TAC.2023.3257232`.
-/

namespace PNP.KomendaMasopustObservationConsistencyAtlas

open Computability Encodable
open Turing hiding proj
open PNP.RamadgeWonhamControllabilityCore
open PNP.LinWonhamObservabilityNormalityCore
open PNP.RudieWonhamTripakisDecentralizedControl

/-! ## Section 1: Multi-Stack Turing Machine Decidability (`TM2Decidable`) Bridge -/

section TM2DecidableBridge

/-- **Decidability by Multi-Stack Turing Machines (`TM2Decidable`):**
a predicate `p` on a `Primcodable` type `α` is decidable by a multi-stack machine when some total
function `f : ℕ → ℕ` is `TM2Computable encodeNat encodeNat` and satisfies
`f (Encodable.encode a) = 1 ↔ p a` for every `a : α`. -/
def TM2Decidable {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ f : ℕ → ℕ,
    Nonempty (TM2Computable encodeNat encodeNat f) ∧
    ∀ a, f (Encodable.encode a) = 1 ↔ p a

private theorem encodeNum_bit1_eq (n : Num) : encodeNum n.bit1 = true :: encodeNum n := by
  cases n <;> rfl

private theorem encodeNum_bit0_eq {n : Num} (hn : n ≠ 0) :
    encodeNum n.bit0 = false :: encodeNum n := by
  cases n with
  | zero => exact absurd rfl hn
  | pos _ => rfl

private theorem encodeNat_cons_eq {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = decide (n % 2 = 1) :: encodeNat (n / 2) := by
  have hbitAux : ∀ b m,
      encodeNat (Nat.bit b m) = if b = false ∧ m = 0 then [] else b :: encodeNat m := by
    intro b m
    unfold encodeNat
    rw [← Num.ofNat'_eq, ← Num.ofNat'_eq, Num.ofNat'_bit]
    cases b with
    | true => simp [encodeNum_bit1_eq]
    | false =>
      by_cases hm : m = 0
      · subst hm; simp [Num.ofNat'_zero]; rfl
      · have hnz : ((m : ℕ) : Num) ≠ 0 :=
          fun h => hm (by simpa using congrArg ((↑) : Num → ℕ) h)
        simp only [Bool.cond_false, hm, and_false, ↓reduceIte]
        rw [Num.ofNat'_eq, encodeNum_bit0_eq hnz]
  have hbit : Nat.bit (decide (n % 2 = 1)) (n / 2) = n := by
    rw [Nat.bit_val]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega
  conv_lhs => rw [← hbit]
  rw [hbitAux]
  have hne : ¬ (decide (n % 2 = 1) = false ∧ n / 2 = 0) := by
    rintro ⟨h1, h2⟩; simp at h1; omega
  simp only [hne, ↓reduceIte]

/-- Mathlib binary encoding `Computability.encodeNat : ℕ → List Bool` is primitive recursive. -/
theorem primrec_encodeNat : Primrec Computability.encodeNat := by
  let g : Unit → List (List Bool) → Option (List Bool) := fun _ hist =>
    let n := hist.length
    if n = 0 then some []
    else (hist[n / 2]?).map fun prev => decide (n % 2 = 1) :: prev
  have hg : Primrec₂ g := by
    have hn : Primrec (fun p : Unit × List (List Bool) => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hbit : Primrec (fun p : Unit × List (List Bool) => decide (p.2.length % 2 = 1)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp hn (Primrec.const 2)) (Primrec.const 1)).decide
    have hget : Primrec (fun p : Unit × List (List Bool) => p.2[p.2.length / 2]?) :=
      Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div.comp hn (Primrec.const 2))
    exact Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const (some ([] : List Bool)))
      (Primrec.option_map hget (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd))
  have hrec : Primrec₂ (fun (_ : Unit) n => encodeNat n) :=
    Primrec.nat_strong_rec (fun (_ : Unit) n => encodeNat n) hg fun _ n => by
      simp only [g, List.length_map, List.length_range]
      by_cases hn0 : n = 0
      · subst hn0; rfl
      · have hdiv : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide)
        simp only [hn0, ↓reduceIte, List.getElem?_map, List.getElem?_range hdiv, Option.map_some]
        exact congrArg some (encodeNat_cons_eq hn0).symm
  exact hrec.comp (Primrec.const ()) Primrec.id

private def decodePosVal : List Bool → ℕ
  | [] => 1
  | b :: rest =>
    if b then (if rest = [] then 1 else 2 * decodePosVal rest + 1) else 2 * decodePosVal rest

private theorem decodePosVal_eq (l : List Bool) (hl : l ≠ []) :
    decodePosVal l = (decodePosNum l : ℕ) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b rest ih =>
    cases b <;> by_cases hr : rest = [] <;>
      first
      | (subst hr; rfl)
      | simp [decodePosVal, decodePosNum, hr, PosNum.cast_bit0, PosNum.cast_bit1, ih hr,
          Nat.two_mul]

/-- Mathlib binary decoding `Computability.decodeNat : List Bool → ℕ` is primitive recursive. -/
theorem primrec_decodeNat : Primrec Computability.decodeNat := by
  let step : List Bool × Bool × List Bool × ℕ → ℕ := fun p =>
    if p.2.1 then (if p.2.2.1 = [] then 1 else 2 * p.2.2.2 + 1) else 2 * p.2.2.2
  have hstep : Primrec step := by
    have hb : Primrec (fun p : List Bool × Bool × List Bool × ℕ => p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hrest : Primrec (fun p : List Bool × Bool × List Bool × ℕ => p.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have htwo : Primrec (fun p : List Bool × Bool × List Bool × ℕ => 2 * p.2.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
      (Primrec.ite (Primrec.eq.comp hrest (Primrec.const []))
        (Primrec.const 1) (Primrec.succ.comp htwo))
      htwo
  have hpos : Primrec decodePosVal := by
    refine (Primrec.list_rec Primrec.id (Primrec.const 1)
      ((hstep.comp ((Primrec.const ([] : List Bool)).pair Primrec.snd)).to₂)).of_eq fun l => ?_
    induction l with
    | nil => rfl
    | cons b rest ih =>
      exact (congrArg (fun n => step ([], b, rest, n)) ih).trans
        (by cases b <;> simp [decodePosVal, step])
  refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const []))
    (Primrec.const 0) hpos).of_eq fun l => ?_
  by_cases hl : l = []
  · subst hl; rfl
  · simp [decodeNat, decodeNum, hl, decodePosVal_eq l hl]

private def tblLookup {B : Type*} (tbl : List B) (dflt : B) (i : ℕ) : B :=
  (tbl[i]?).getD dflt

private theorem primrec_tblLookup {B : Type*} [Primcodable B] (tbl : List B) (dflt : B) :
    Primrec (tblLookup tbl dflt) :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp (Primrec.const tbl) Primrec.id)
    (Primrec.const dflt)

private theorem tblLookup_map {B : Type*} {n : ℕ} (f : Fin n → B) (dflt : B) (i : Fin n) :
    tblLookup ((List.finRange n).map f) dflt i.val = f i := by
  simp [tblLookup]

private noncomputable def symIndex {α : Type*} (xs : List α) (x : α) : ℕ := by
  classical
  exact match xs with
    | [] => 0
    | y :: ys => if y = x then 0 else symIndex ys x + 1

private theorem symIndex_lt {α : Type*} {xs : List α} {x : α} (hx : x ∈ xs) :
    symIndex xs x < xs.length := by
  classical
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [symIndex, List.length_cons]
    by_cases hy : y = x
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      exact Nat.succ_lt_succ (ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hy)))

private theorem getElem?_symIndex {α : Type*} {xs : List α} {x : α} (hx : x ∈ xs) :
    xs[symIndex xs x]? = some x := by
  classical
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [symIndex]
    by_cases hy : y = x
    · subst hy; simp
    · simp only [hy, ↓reduceIte, List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hy))

private theorem get_symIndex {α : Type*} {xs : List α} {x : α} (hx : x ∈ xs) :
    xs.get ⟨symIndex xs x, symIndex_lt hx⟩ = x := by
  have h := getElem?_symIndex hx
  rw [List.getElem?_eq_getElem (symIndex_lt hx), Option.some.injEq] at h
  exact h

private noncomputable def stmtSyms {K : Type} {Γ : K → Type} {Λ σ : Type}
    [DecidableEq K] [Fintype σ] (eσ : σ ≃ Fin (Fintype.card σ)) (k : K) :
    TM2.Stmt Γ Λ σ → List (Γ k)
  | .push k' f q =>
    if h : k' = k then
      (List.finRange (Fintype.card σ)).map (fun i => h ▸ f (eσ.symm i)) ++ stmtSyms eσ k q
    else stmtSyms eσ k q
  | .peek _ _ q | .pop _ _ q | .load _ q => stmtSyms eσ k q
  | .branch _ q₁ q₂ => stmtSyms eσ k q₁ ++ stmtSyms eσ k q₂
  | .goto _ | .halt => []

private def StmtSymsCovered {K : Type} {Γ : K → Type} {Λ σ : Type}
    (syms : ∀ k : K, List (Γ k)) : TM2.Stmt Γ Λ σ → Prop
  | .push k f q => (∀ v : σ, f v ∈ syms k) ∧ StmtSymsCovered syms q
  | .peek _ _ q | .pop _ _ q | .load _ q => StmtSymsCovered syms q
  | .branch _ q₁ q₂ => StmtSymsCovered syms q₁ ∧ StmtSymsCovered syms q₂
  | .goto _ | .halt => True

private theorem stmtSymsCovered_of_subset {K : Type} {Γ : K → Type} {Λ σ : Type}
    [DecidableEq K] [Fintype σ] (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k))
    (st : TM2.Stmt Γ Λ σ) (hsub : ∀ k x, x ∈ stmtSyms eσ k st → x ∈ syms k) :
    StmtSymsCovered syms st := by
  induction st with
  | push k' f q ih =>
    refine ⟨fun v => hsub k' (f v) ?_, ih fun k x hx => hsub k x ?_⟩
    · simp only [stmtSyms, ↓reduceDIte, List.mem_append, List.mem_map]
      exact Or.inl ⟨eσ v, List.mem_finRange _, by simp⟩
    · simp only [stmtSyms]; split_ifs <;> simp [hx]
  | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih fun k' x hx => hsub k' x hx
  | branch _ _ _ ih₁ ih₂ =>
    refine ⟨ih₁ fun k x hx => hsub k x ?_, ih₂ fun k x hx => hsub k x ?_⟩ <;>
      simp [stmtSyms, hx]
  | goto _ | halt => trivial

private noncomputable def tmSyms (tm : FinTM2)
    (eσ : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin))
    (eΛ : tm.Λ ≃ Fin (@Fintype.card tm.Λ tm.ΛFin))
    (eΓ₀ : tm.Γ tm.k₀ ≃ Fin (@Fintype.card (tm.Γ tm.k₀) tm.Γk₀Fin)) (k : tm.K) : List (tm.Γ k) :=
  letI : DecidableEq tm.K := tm.kDecidableEq
  letI : Fintype tm.σ := tm.σFin
  letI : Fintype tm.Λ := tm.ΛFin
  letI : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  (if h : k = tm.k₀ then
    (List.finRange (Fintype.card (tm.Γ tm.k₀))).map (fun i => h ▸ eΓ₀.symm i) else []) ++
    (List.finRange (Fintype.card tm.Λ)).flatMap (fun i => stmtSyms eσ k (tm.m (eΛ.symm i)))

private theorem mem_tmSyms_k₀ (tm : FinTM2)
    (eσ : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin))
    (eΛ : tm.Λ ≃ Fin (@Fintype.card tm.Λ tm.ΛFin))
    (eΓ₀ : tm.Γ tm.k₀ ≃ Fin (@Fintype.card (tm.Γ tm.k₀) tm.Γk₀Fin))
    (x : tm.Γ tm.k₀) : x ∈ tmSyms tm eσ eΛ eΓ₀ tm.k₀ := by
  let _ : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  simp only [tmSyms, ↓reduceDIte, List.mem_append, List.mem_map]
  exact Or.inl ⟨eΓ₀ x, List.mem_finRange _, by simp⟩

private theorem stmtSymsCovered_tmSyms (tm : FinTM2)
    (eσ : tm.σ ≃ Fin (@Fintype.card tm.σ tm.σFin))
    (eΛ : tm.Λ ≃ Fin (@Fintype.card tm.Λ tm.ΛFin))
    (eΓ₀ : tm.Γ tm.k₀ ≃ Fin (@Fintype.card (tm.Γ tm.k₀) tm.Γk₀Fin))
    (l : tm.Λ) : StmtSymsCovered (tmSyms tm eσ eΛ eΓ₀) (tm.m l) := by
  let _ : DecidableEq tm.K := tm.kDecidableEq
  let _ : Fintype tm.σ := tm.σFin
  let _ : Fintype tm.Λ := tm.ΛFin
  refine stmtSymsCovered_of_subset eσ (tmSyms tm eσ eΛ eΓ₀) (tm.m l) fun k x hx => ?_
  simp only [tmSyms, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨eΛ l, List.mem_finRange _, by simpa using hx⟩

private noncomputable def peekVar {K σ : Type} {Γ : K → Type} [Fintype σ]
    (eσ : σ ≃ Fin (Fintype.card σ)) {k : K} (symsk : List (Γ k))
    (f : σ → Option (Γ k) → σ) (v : ℕ) (hd : Option ℕ) : ℕ :=
  match hd with
  | none => tblLookup ((List.finRange (Fintype.card σ)).map
      fun i => (eσ (f (eσ.symm i) none)).val) 0 v
  | some j => tblLookup ((List.finRange (Fintype.card σ)).map fun i =>
      tblLookup ((List.finRange symsk.length).map
        fun j' => (eσ (f (eσ.symm i) (some (symsk.get j')))).val) 0 j) 0 v

private theorem primrec_peekVar {K σ : Type} {Γ : K → Type} [Fintype σ]
    (eσ : σ ≃ Fin (Fintype.card σ)) {k : K} (symsk : List (Γ k)) (f : σ → Option (Γ k) → σ) :
    Primrec₂ (peekVar eσ symsk f) := by
  have hnone : Primrec (fun p : ℕ × Option ℕ =>
      tblLookup ((List.finRange (Fintype.card σ)).map
        fun i => (eσ (f (eσ.symm i) none)).val) 0 p.1) :=
    (primrec_tblLookup _ 0).comp Primrec.fst
  let tblF : List (List ℕ) := (List.finRange (Fintype.card σ)).map fun i =>
    (List.finRange symsk.length).map fun j' => (eσ (f (eσ.symm i) (some (symsk.get j')))).val
  have hsome : Primrec₂ (fun (p : ℕ × Option ℕ) (j : ℕ) =>
      tblLookup ((List.finRange (Fintype.card σ)).map fun i =>
        tblLookup ((List.finRange symsk.length).map
          fun j' => (eσ (f (eσ.symm i) (some (symsk.get j')))).val) 0 j) 0 p.1) := by
    refine (Primrec.option_getD.comp (Primrec.list_getElem?.comp
      ((primrec_tblLookup tblF []).comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 0)).of_eq fun ⟨p, j⟩ => ?_
    simp only [tblF, tblLookup, List.getElem?_map]
    cases GetElem?.getElem? (List.finRange (Fintype.card σ)) p.1 <;> simp
  exact (Primrec.option_casesOn Primrec.snd hnone hsome).of_eq fun ⟨v, hd⟩ => by cases hd <;> rfl

private theorem peekVar_spec {K σ : Type} {Γ : K → Type} [Fintype σ]
    (eσ : σ ≃ Fin (Fintype.card σ)) {k : K} (symsk : List (Γ k))
    (f : σ → Option (Γ k) → σ) (v : σ) (stk : List (Γ k)) (hmem : ∀ x ∈ stk, x ∈ symsk) :
    peekVar eσ symsk f (eσ v).val ((stk.map (symIndex symsk)).head?) = (eσ (f v stk.head?)).val := by
  cases stk with
  | nil => simp [peekVar, tblLookup_map]
  | cons x _ =>
    have hx := hmem x (by simp)
    simp only [List.map_cons, List.head?_cons, peekVar]
    rw [tblLookup_map _ 0 (eσ v), Equiv.symm_apply_apply]
    let jFin : Fin symsk.length := ⟨symIndex symsk x, symIndex_lt hx⟩
    change tblLookup ((List.finRange symsk.length).map fun j' =>
      (eσ (f v (some (symsk.get j')))).val) 0 jFin.val = _
    rw [tblLookup_map _ 0 jFin, get_symIndex hx]

private noncomputable def evalStmtCode {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k)) :
    TM2.Stmt Γ Λ σ → (ℕ × List (List ℕ)) → (Option ℕ × ℕ × List (List ℕ))
  | .halt, p => (none, p)
  | .goto f, (v, S) =>
    (some (tblLookup ((List.finRange (Fintype.card σ)).map
      fun i => (eΛ (f (eσ.symm i))).val) 0 v), v, S)
  | .load a q, (v, S) => evalStmtCode eK eΛ eσ syms q
    (tblLookup ((List.finRange (Fintype.card σ)).map
      fun i => (eσ (a (eσ.symm i))).val) 0 v, S)
  | .branch p q₁ q₂, (v, S) =>
    if tblLookup ((List.finRange (Fintype.card σ)).map fun i => p (eσ.symm i)) false v
    then evalStmtCode eK eΛ eσ syms q₁ (v, S) else evalStmtCode eK eΛ eσ syms q₂ (v, S)
  | .push k f q, (v, S) =>
    let ki := (eK k).val
    let sIdx := tblLookup
      ((List.finRange (Fintype.card σ)).map fun i => symIndex (syms k) (f (eσ.symm i))) 0 v
    evalStmtCode eK eΛ eσ syms q (v, S.set ki (sIdx :: S[ki]?.getD []))
  | .peek k f q, (v, S) =>
    evalStmtCode eK eΛ eσ syms q (peekVar eσ (syms k) f v (S[(eK k).val]?.getD []).head?, S)
  | .pop k f q, (v, S) =>
    let ki := (eK k).val
    let stk := S[ki]?.getD []
    evalStmtCode eK eΛ eσ syms q (peekVar eσ (syms k) f v stk.head?, S.set ki stk.tail)

private theorem primrec_evalStmtCode {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k)) (stmt : TM2.Stmt Γ Λ σ) :
    Primrec (evalStmtCode eK eΛ eσ syms stmt) := by
  induction stmt with
  | halt => exact (Primrec.const none).pair (Primrec.fst.pair Primrec.snd)
  | goto f =>
    exact (Primrec.option_some.comp ((primrec_tblLookup _ 0).comp Primrec.fst)).pair
      (Primrec.fst.pair Primrec.snd)
  | load a q ih => exact ih.comp (((primrec_tblLookup _ 0).comp Primrec.fst).pair Primrec.snd)
  | branch p q₁ q₂ ih₁ ih₂ =>
    have hb : Primrec (fun x : ℕ × List (List ℕ) =>
        tblLookup ((List.finRange (Fintype.card σ)).map fun i => p (eσ.symm i)) false x.1) :=
      (primrec_tblLookup _ false).comp Primrec.fst
    refine (Primrec.cond hb ih₁ ih₂).of_eq fun ⟨v, S⟩ => ?_
    simp only [evalStmtCode]
    cases tblLookup ((List.finRange (Fintype.card σ)).map fun i => p (eσ.symm i)) false v <;> rfl
  | push k f q ih =>
    have hsIdx : Primrec (fun p : ℕ × List (List ℕ) => tblLookup ((List.finRange (Fintype.card σ)).map
        fun i => symIndex (syms k) (f (eσ.symm i))) 0 p.1) :=
      (primrec_tblLookup _ 0).comp Primrec.fst
    have hstk : Primrec (fun p : ℕ × List (List ℕ) => p.2[(eK k).val]?.getD []) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const (eK k).val))
        (Primrec.const [])
    exact ih.comp (Primrec.fst.pair (Primrec.list_set.comp Primrec.snd
      ((Primrec.const (eK k).val).pair (Primrec.list_cons.comp hsIdx hstk))))
  | peek k f q ih =>
    have hhd : Primrec (fun p : ℕ × List (List ℕ) => (p.2[(eK k).val]?.getD []).head?) :=
      Primrec.list_head?.comp (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.const (eK k).val)) (Primrec.const []))
    exact ih.comp (((primrec_peekVar eσ (syms k) f).comp Primrec.fst hhd).pair Primrec.snd)
  | pop k f q ih =>
    have hstk : Primrec (fun p : ℕ × List (List ℕ) => p.2[(eK k).val]?.getD []) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const (eK k).val))
        (Primrec.const [])
    exact ih.comp (((primrec_peekVar eσ (syms k) f).comp Primrec.fst
      (Primrec.list_head?.comp hstk)).pair
      (Primrec.list_set.comp Primrec.snd ((Primrec.const (eK k).val).pair
        (Primrec.list_tail.comp hstk))))

private noncomputable def evalByIdx {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k)) :
    List (TM2.Stmt Γ Λ σ) → ℕ → ℕ × List (List ℕ) → Option ℕ × ℕ × List (List ℕ)
  | [], _, p => (none, p)
  | st :: rest, l, p =>
    if l = 0 then evalStmtCode eK eΛ eσ syms st p else evalByIdx eK eΛ eσ syms rest (l - 1) p

private theorem primrec_evalByIdx {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k))
    (stmts : List (TM2.Stmt Γ Λ σ)) :
    Primrec (fun q : ℕ × ℕ × List (List ℕ) => evalByIdx eK eΛ eσ syms stmts q.1 q.2) := by
  induction stmts with
  | nil => exact (Primrec.const none).pair Primrec.snd
  | cons st _ ih =>
    exact (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0))
      ((primrec_evalStmtCode eK eΛ eσ syms st).comp Primrec.snd)
      (ih.comp ((Primrec.pred.comp Primrec.fst).pair Primrec.snd))).of_eq fun ⟨_, _⟩ => rfl

private theorem evalByIdx_get {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k))
    (stmts : List (TM2.Stmt Γ Λ σ)) {l : ℕ} (hl : l < stmts.length) (p : ℕ × List (List ℕ)) :
    evalByIdx eK eΛ eσ syms stmts l p = evalStmtCode eK eΛ eσ syms (stmts.get ⟨l, hl⟩) p := by
  induction stmts generalizing l with
  | nil => cases hl
  | cons _ _ ih =>
    cases l with
    | zero => simp [evalByIdx]
    | succ _ => simp [evalByIdx, ih (Nat.lt_of_succ_lt_succ hl)]

private noncomputable def stepTMCode {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k)) (m : Λ → TM2.Stmt Γ Λ σ)
    (cc : Option ℕ × ℕ × List (List ℕ)) : Option ℕ × ℕ × List (List ℕ) :=
  Option.casesOn cc.1 cc fun l =>
    evalByIdx eK eΛ eσ syms ((List.finRange (Fintype.card Λ)).map (m ∘ eΛ.symm)) l cc.2

private theorem primrec_stepTMCode {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k)) (m : Λ → TM2.Stmt Γ Λ σ) :
    Primrec (stepTMCode eK eΛ eσ syms m) := by
  let stmts := (List.finRange (Fintype.card Λ)).map (m ∘ eΛ.symm)
  have hg : Primrec₂ (fun (cc : Option ℕ × ℕ × List (List ℕ)) (l : ℕ) =>
      evalByIdx eK eΛ eσ syms stmts l cc.2) :=
    (primrec_evalByIdx eK eΛ eσ syms stmts).comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))
  refine (Primrec.option_casesOn Primrec.fst Primrec.id hg).of_eq fun cc => ?_
  cases h : cc.1 <;> simp [stepTMCode, h]; rfl

private theorem stepTMCode_none_iter {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (eK : K ≃ Fin (Fintype.card K)) (eΛ : Λ ≃ Fin (Fintype.card Λ))
    (eσ : σ ≃ Fin (Fintype.card σ)) (syms : ∀ k : K, List (Γ k)) (m : Λ → TM2.Stmt Γ Λ σ)
    (k : ℕ) (cc : Option ℕ × ℕ × List (List ℕ)) (h : cc.1 = none) :
    (stepTMCode eK eΛ eσ syms m)^[k] cc = cc := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, stepTMCode, h]; exact ih

private def TMStacksMatch {K : Type} {Γ : K → Type} [Fintype K]
    (syms : ∀ k : K, List (Γ k)) (eK : K ≃ Fin (Fintype.card K))
    (S : ∀ k : K, List (Γ k)) (sCoded : List (List ℕ)) : Prop :=
  sCoded.length = Fintype.card K ∧
    ∀ k : K, (∀ x ∈ S k, x ∈ syms k) ∧ sCoded[(eK k).val]?.getD [] = (S k).map (symIndex (syms k))

private def TMCfgMatch {K : Type} {Γ : K → Type} {Λ σ : Type}
    [Fintype K] [Fintype Λ] [Fintype σ]
    (syms : ∀ k : K, List (Γ k)) (eK : K ≃ Fin (Fintype.card K))
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (eσ : σ ≃ Fin (Fintype.card σ))
    (c : TM2.Cfg Γ Λ σ) (cc : Option ℕ × ℕ × List (List ℕ)) : Prop :=
  cc.1 = c.l.map (fun l => (eΛ l).val) ∧ cc.2.1 = (eσ c.var).val ∧
    TMStacksMatch syms eK c.stk cc.2.2

private theorem tmCfgMatch_stepAux {K : Type} {Γ : K → Type} {Λ σ : Type}
    [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
    (syms : ∀ k : K, List (Γ k)) (eK : K ≃ Fin (Fintype.card K))
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (eσ : σ ≃ Fin (Fintype.card σ))
    (st : TM2.Stmt Γ Λ σ) (hst : StmtSymsCovered syms st) (v : σ) (vCoded : ℕ)
    (hv : vCoded = (eσ v).val) (S : ∀ k : K, List (Γ k)) (sCoded : List (List ℕ))
    (hS : TMStacksMatch syms eK S sCoded) :
    TMCfgMatch syms eK eΛ eσ (TM2.stepAux st v S)
      (evalStmtCode eK eΛ eσ syms st (vCoded, sCoded)) := by
  induction st generalizing v vCoded S sCoded with
  | halt => exact ⟨rfl, hv, hS⟩
  | goto f =>
    subst hv; refine ⟨?_, rfl, hS⟩
    simp only [TM2.stepAux, evalStmtCode, Option.map_some]
    rw [tblLookup_map _ 0 (eσ v), Equiv.symm_apply_apply]
  | load a q ih =>
    subst hv
    exact ih hst (a v) _ (by rw [tblLookup_map _ 0 (eσ v), Equiv.symm_apply_apply]) S sCoded hS
  | branch p q₁ q₂ ih₁ ih₂ =>
    subst hv; simp only [TM2.stepAux, evalStmtCode]
    rw [tblLookup_map _ false (eσ v), Equiv.symm_apply_apply]
    cases p v <;> [exact ih₂ hst.2 v _ rfl S sCoded hS; exact ih₁ hst.1 v _ rfl S sCoded hS]
  | push k f q ih =>
    subst hv
    refine ih hst.2 v _ rfl (Function.update S k (f v :: S k)) _
      ⟨by simpa [List.length_set] using hS.1, fun k' => ?_⟩
    by_cases hk : k' = k
    · subst hk
      have hlen : (eK k').val < sCoded.length := by rw [hS.1]; exact (eK k').isLt
      have hsIdx : tblLookup ((List.finRange (Fintype.card σ)).map
          fun i => symIndex (syms k') (f (eσ.symm i))) 0 (eσ v).val =
          symIndex (syms k') (f v) := by
        rw [tblLookup_map _ 0 (eσ v), Equiv.symm_apply_apply]
      exact ⟨fun x hx => by
        rw [Function.update_self, List.mem_cons] at hx
        exact hx.elim (· ▸ hst.1 v) ((hS.2 k').1 x),
        by simp only [hsIdx, List.getElem?_set_self hlen, Option.getD_some, Function.update_self,
          List.map_cons, (hS.2 k').2]⟩
    · have hne : (eK k').val ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext h))
      exact ⟨fun x hx => by rw [Function.update_of_ne hk] at hx; exact (hS.2 k').1 x hx,
        by rw [List.getElem?_set_ne hne.symm, Function.update_of_ne hk]; exact (hS.2 k').2⟩
  | peek k f q ih =>
    subst hv
    have hv' := peekVar_spec eσ (syms k) f v (S k) (hS.2 k).1
    rw [← (hS.2 k).2] at hv'
    exact ih hst (f v (S k).head?) _ hv' S sCoded hS
  | pop k f q ih =>
    subst hv
    have hv' := peekVar_spec eσ (syms k) f v (S k) (hS.2 k).1
    rw [← (hS.2 k).2] at hv'
    refine ih hst (f v (S k).head?) _ hv' (Function.update S k (S k).tail) _
      ⟨by simpa [List.length_set] using hS.1, fun k' => ?_⟩
    by_cases hk : k' = k
    · subst hk
      have hlen : (eK k').val < sCoded.length := by rw [hS.1]; exact (eK k').isLt
      exact ⟨fun x hx => by
        rw [Function.update_self] at hx; exact (hS.2 k').1 x (List.mem_of_mem_tail hx),
        by simp only [List.getElem?_set_self hlen, Option.getD_some, Function.update_self,
          (hS.2 k').2, List.map_tail]⟩
    · have hne : (eK k').val ≠ (eK k).val := fun h => hk (eK.injective (Fin.ext h))
      exact ⟨fun x hx => by rw [Function.update_of_ne hk] at hx; exact (hS.2 k').1 x hx,
        by rw [List.getElem?_set_ne hne.symm, Function.update_of_ne hk]; exact (hS.2 k').2⟩

private theorem iter_flip_bind_none {α : Type*} (f : α → Option α) (k : ℕ) :
    (flip bind f)^[k] none = none := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [Function.iterate_succ_apply]; exact ih

private theorem tmCfgMatch_iter {K : Type} {Γ : K → Type} {Λ σ : Type}
    [DecidableEq K] [Fintype K] [Fintype Λ] [Fintype σ]
    (syms : ∀ k : K, List (Γ k)) (eK : K ≃ Fin (Fintype.card K))
    (eΛ : Λ ≃ Fin (Fintype.card Λ)) (eσ : σ ≃ Fin (Fintype.card σ))
    (m : Λ → TM2.Stmt Γ Λ σ) (hm : ∀ l, StmtSymsCovered syms (m l)) :
    ∀ k c c' cc, TMCfgMatch syms eK eΛ eσ c cc →
      (flip bind (TM2.step m))^[k] (some c) = some c' →
      TMCfgMatch syms eK eΛ eσ c' ((stepTMCode eK eΛ eσ syms m)^[k] cc) := by
  intro k
  induction k with
  | zero => intro _ _ _ hcc heq; cases heq; exact hcc
  | succ k ih =>
    intro c c' cc hcc heq
    rw [Function.iterate_succ_apply] at heq ⊢
    rcases c with ⟨lopt, var, stk⟩
    cases lopt with
    | none =>
      change (flip bind (TM2.step m))^[k] none = some c' at heq
      rw [iter_flip_bind_none] at heq; cases heq
    | some l₀ =>
      change (flip bind (TM2.step m))^[k] (some (TM2.stepAux (m l₀) var stk)) = some c' at heq
      have hstepCC : stepTMCode eK eΛ eσ syms m cc = evalStmtCode eK eΛ eσ syms (m l₀) cc.2 := by
        have hcc1 : cc.1 = some (eΛ l₀).val := hcc.1
        simp only [stepTMCode, hcc1]
        rw [evalByIdx_get _ _ _ _ _ (by simp : (eΛ l₀).val < _)]
        simp
      rw [hstepCC]
      exact ih _ c' _ (tmCfgMatch_stepAux syms eK eΛ eσ (m l₀) (hm l₀) var cc.2.1 hcc.2.1
        stk cc.2.2 hcc.2.2) heq

/-- **Multi-Stack TM to `Computable` Bridge (`computable_of_tm2Computable`):**
every total function `f : ℕ → ℕ` computed by a bundled Mathlib multi-stack Turing machine
(`TM2Computable encodeNat encodeNat`) is `Computable`. -/
theorem computable_of_tm2Computable {f : ℕ → ℕ}
    (h : Nonempty (TM2Computable encodeNat encodeNat f)) : Computable f := by
  rcases h with ⟨tm2c⟩
  let tm := tm2c.tm
  let _ : DecidableEq tm.K := tm.kDecidableEq
  let _ : Fintype tm.K := tm.kFin
  let _ : Fintype tm.Λ := tm.ΛFin
  let _ : Fintype tm.σ := tm.σFin
  let _ : Fintype (tm.Γ tm.k₀) := tm.Γk₀Fin
  let eK := Fintype.equivFin tm.K
  let eΛ := Fintype.equivFin tm.Λ
  let eσ := Fintype.equivFin tm.σ
  let eΓ₀ := Fintype.equivFin (tm.Γ tm.k₀)
  let syms := tmSyms tm eσ eΛ eΓ₀
  let idxF := symIndex (syms tm.k₀) (tm2c.inputAlphabet.symm false)
  let idxT := symIndex (syms tm.k₀) (tm2c.inputAlphabet.symm true)
  let outTbl : List Bool := (syms tm.k₁).map tm2c.outputAlphabet
  let initC : ℕ → Option ℕ × ℕ × List (List ℕ) := fun n =>
    (some (eΛ tm.main).val, (eσ tm.initialState).val,
      (List.replicate (Fintype.card tm.K) []).set (eK tm.k₀).val
        ((encodeNat n).map fun b => bif b then idxT else idxF))
  have hInitPrim : Primrec initC := by
    have hinp : Primrec (fun n : ℕ => (encodeNat n).map fun b => bif b then idxT else idxF) :=
      Primrec.list_map primrec_encodeNat
        (Primrec.cond Primrec.snd (Primrec.const idxT) (Primrec.const idxF))
    exact (Primrec.const (some (eΛ tm.main).val)).pair
      ((Primrec.const (eσ tm.initialState).val).pair
        (Primrec.list_set.comp (Primrec.const _) ((Primrec.const (eK tm.k₀).val).pair hinp)))
  let runC : ℕ → ℕ → Option ℕ × ℕ × List (List ℕ) :=
    fun n s => (stepTMCode eK eΛ eσ syms tm.m)^[s] (initC n)
  have hRunPrim : Primrec₂ runC := (Primrec.nat_iterate Primrec.snd (hInitPrim.comp Primrec.fst)
    ((primrec_stepTMCode eK eΛ eσ syms tm.m).comp Primrec.snd).to₂).of_eq fun _ => rfl
  let probe : ℕ → ℕ → Option ℕ := fun n s => Option.casesOn (runC n s).1
    (some (decodeNat (((runC n s).2.2[(eK tm.k₁).val]?.getD []).map
      fun idx => tblLookup outTbl false idx)))
    fun _ => none
  have hProbePrim : Primrec₂ probe := by
    let ccRun : ℕ × ℕ → Option ℕ × ℕ × List (List ℕ) := fun p => runC p.1 p.2
    have hcc : Primrec ccRun := hRunPrim
    have houtIdx : Primrec (fun p : ℕ × ℕ => (ccRun p).2.2[(eK tm.k₁).val]?.getD []) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp hcc))
          (Primrec.const (eK tm.k₁).val))
        (Primrec.const [])
    have hval : Primrec (fun p : ℕ × ℕ =>
        some (decodeNat (((ccRun p).2.2[(eK tm.k₁).val]?.getD []).map
          fun idx => tblLookup outTbl false idx))) :=
      Primrec.option_some.comp (primrec_decodeNat.comp
        (Primrec.list_map houtIdx ((primrec_tblLookup outTbl false).comp Primrec.snd)))
    exact (Primrec.option_casesOn (Primrec.fst.comp hcc) hval (Primrec.const none).to₂).of_eq
      fun _ => rfl
  refine (Partrec.rfindOpt hProbePrim.to_comp).of_eq fun n => ?_
  have hmono : ∀ {y m s : ℕ}, m ≤ s → y ∈ probe n m → y ∈ probe n s := fun {y m s} hms hy => by
    simp only [probe, Option.mem_def] at hy ⊢
    cases hnone : (runC n m).1 with
    | some _ => simp [hnone] at hy
    | none =>
      have hs : runC n s = runC n m := by
        dsimp only [runC]
        rw [← Nat.sub_add_cancel hms, Function.iterate_add_apply,
          stepTMCode_none_iter eK eΛ eσ syms tm.m (s - m) _ hnone]
      simpa [hs, hnone] using hy
  have hInitMatch : TMCfgMatch syms eK eΛ eσ
      (initList tm ((encodeNat n).map tm2c.inputAlphabet.invFun)) (initC n) := by
    refine ⟨rfl, rfl, by simp [initC, List.length_set, List.length_replicate], fun k => ?_⟩
    by_cases hk : k = tm.k₀
    · subst hk
      have hlen : (eK tm.k₀).val < (List.replicate (Fintype.card tm.K) ([] : List ℕ)).length := by
        simp [List.length_replicate]
      have hstkInit : (initList tm ((encodeNat n).map tm2c.inputAlphabet.invFun)).stk tm.k₀ =
          (encodeNat n).map tm2c.inputAlphabet.invFun := by simp [initList]
      refine ⟨by rw [hstkInit]; exact fun x _ => mem_tmSyms_k₀ tm eσ eΛ eΓ₀ x, ?_⟩
      simp only [initC, hstkInit, List.getElem?_set_self hlen, Option.getD_some, List.map_map]
      exact List.map_congr_left fun b _ => by cases b <;> rfl
    · have hne : (eK k).val ≠ (eK tm.k₀).val := fun h => hk (eK.injective (Fin.ext h))
      have hstkInit : (initList tm ((encodeNat n).map tm2c.inputAlphabet.invFun)).stk k = [] :=
        dite_eq_right_iff.mpr fun h => absurd h hk
      rw [hstkInit]
      simp only [initC, List.getElem?_set_ne hne.symm, List.map_nil]
      exact ⟨fun _ hx => by simp at hx, by simp [(eK k).isLt]⟩
  obtain ⟨steps, hsteps⟩ := tm2c.outputsFun n
  have hMatchOut := tmCfgMatch_iter syms eK eΛ eσ tm.m (stmtSymsCovered_tmSyms tm eσ eΛ eΓ₀)
    steps _ _ _ hInitMatch hsteps
  have hProbeSteps : f n ∈ probe n steps := by
    simp only [probe, runC, Option.mem_def, hMatchOut.1]
    have hk₁ := hMatchOut.2.2.2 tm.k₁
    have hstk : (haltList tm ((encodeNat (f n)).map tm2c.outputAlphabet.invFun)).stk tm.k₁ =
        (encodeNat (f n)).map tm2c.outputAlphabet.invFun := by simp [haltList]
    have hmem₁ : ∀ x ∈ (encodeNat (f n)).map tm2c.outputAlphabet.invFun, x ∈ syms tm.k₁ :=
      hstk ▸ hk₁.1
    rw [show ((stepTMCode eK eΛ eσ syms tm.m)^[steps] (initC n)).2.2[(eK tm.k₁).val]?.getD [] =
      ((encodeNat (f n)).map tm2c.outputAlphabet.invFun).map (symIndex (syms tm.k₁))
      from hstk ▸ hk₁.2]
    have hid : List.map (fun b => tblLookup outTbl false
        (symIndex (syms tm.k₁) (tm2c.outputAlphabet.invFun b))) (encodeNat (f n)) =
        (encodeNat (f n)).map id := List.map_congr_left fun b hb => by
      have hmemx : tm2c.outputAlphabet.symm b ∈ syms tm.k₁ :=
        hmem₁ _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      simp only [outTbl, tblLookup, List.getElem?_map, getElem?_symIndex hmemx,
        Equiv.invFun_as_coe, Option.map_some, Option.getD_some, Equiv.apply_symm_apply, id_eq]
    rw [List.map_map, List.map_map]
    exact congrArg some (by simpa [Function.comp_def, decode_encodeNat] using congrArg decodeNat hid)
  change Nat.rfindOpt (probe n) = Part.some (f n)
  exact Part.ext fun y => by
    rw [Part.mem_some_iff, Nat.rfindOpt_mono hmono]
    exact ⟨fun ⟨m, hm⟩ => Option.some.inj ((hmono (le_max_left m steps) hm).symm.trans
      (hmono (le_max_right m steps) hProbeSteps)), fun h => h ▸ ⟨steps, hProbeSteps⟩⟩

/-- **Multi-Stack TM Predicate Bridge (`computablePred_of_tm2Decidable`):**
every `TM2Decidable` predicate on a `Primcodable` type is a Mathlib `ComputablePred`. -/
theorem computablePred_of_tm2Decidable {α : Type*} [Primcodable α] {p : α → Prop}
    (h : TM2Decidable p) : ComputablePred p := by
  rcases h with ⟨f, hf, hiff⟩
  have hfComp : Computable f := computable_of_tm2Computable hf
  refine ComputablePred.computable_iff.mpr ⟨fun a => f (Encodable.encode a) == 1, ?_, ?_⟩
  · exact Primrec.beq.to_comp.comp (hfComp.comp Computable.encode) (Computable.const 1)
  · funext a
    simp only [beq_iff_eq, eq_iff_iff]
    exact (hiff a).symm

end TM2DecidableBridge

/-! ## Section 2: Pushdown Automata, One-Turn DPDAs, `OC`, `MOC`, & KM23 Structural Results -/

section PDAAndObservationConsistency

/-- **Pushdown Automaton (`PDA`):** finitely branching transition relation `step q a γ` popping the
top stack symbol `γ`, optionally consuming one input letter `a : Option T`, and pushing a list of
stack symbols onto the stack. -/
structure PDA (T : Type*) (σ : Type*) (Γ : Type*) where
  -- Finitely branching transition function `(q, opt, γ) ↦ Finset (q', pushed)`.
  step : σ → Option T → Γ → Finset (σ × List Γ)
  -- Initial control state.
  start : σ
  -- Initial stack symbol.
  startStack : Γ

namespace PDA

variable {T σ Γ : Type*}

/-- **PDA Configuration:** current control state, remaining unread input word, and stack contents
listed from top to bottom. -/
structure Config (T : Type*) (σ : Type*) (Γ : Type*) where
  -- Current control state.
  state : σ
  -- Remaining unread input word.
  input : List T
  -- Current stack contents (head = stack top).
  stack : List Γ
  deriving DecidableEq

/-- **One-Step PDA Transition Relation (`PDA.Step`):** either an `ε`-move consuming no input or a
consuming move reading the head of the input word. -/
inductive Step (M : PDA T σ Γ) : Config T σ Γ → Config T σ Γ → Prop
  | epsilon {q q' : σ} {w : List T} {γ : Γ} {s pushed : List Γ}
      (h : (q', pushed) ∈ M.step q none γ) :
      Step M ⟨q, w, γ :: s⟩ ⟨q', w, pushed ++ s⟩
  | consume {q q' : σ} {a : T} {w : List T} {γ : Γ} {s pushed : List Γ}
      (h : (q', pushed) ∈ M.step q (some a) γ) :
      Step M ⟨q, a :: w, γ :: s⟩ ⟨q', w, pushed ++ s⟩

/-- **Multi-Step PDA Derivation (`PDA.Derives`):** reflexive-transitive closure of `PDA.Step`. -/
abbrev Derives (M : PDA T σ Γ) (c c' : Config T σ Γ) : Prop :=
  Relation.ReflTransGen (Step M) c c'

/-- **Initial PDA Configuration:** start state, full input word `w`, singleton stack `[startStack]`. -/
def initConfig (M : PDA T σ Γ) (w : List T) : Config T σ Γ :=
  ⟨M.start, w, [M.startStack]⟩

/-- **Finitely Supported PDA (`PDA.FinitelySupported`):** finite closed sets of reachable states
`σ₀`, stack symbols `Γ₀`, and active input letters `T₀`. -/
def FinitelySupported (M : PDA T σ Γ) : Prop :=
  ∃ (σ₀ : Finset σ) (Γ₀ : Finset Γ) (T₀ : Finset T),
    M.start ∈ σ₀ ∧ M.startStack ∈ Γ₀ ∧
    (∀ q ∈ σ₀, ∀ (opt : Option T) {γ : Γ}, γ ∈ Γ₀ →
      ∀ y ∈ M.step q opt γ, y.1 ∈ σ₀ ∧ ∀ γ' ∈ y.2, γ' ∈ Γ₀) ∧
    ∀ q ∈ σ₀, ∀ {a : T}, a ∉ T₀ → ∀ {γ : Γ}, γ ∈ Γ₀ →
      M.step q (some a) γ = ∅

/-- **Deterministic PDA (`PDA.IsDeterministic`):** every transition set has cardinality `≤ 1`, and
whenever an `ε`-transition is enabled from `(q, γ)`, no consuming transition is enabled. -/
def IsDeterministic (M : PDA T σ Γ) : Prop :=
  (∀ (q : σ) (γ : Γ), (M.step q none γ).card ≤ 1) ∧
    (∀ (q : σ) (a : T) (γ : Γ), (M.step q (some a) γ).card ≤ 1) ∧
    ∀ (q : σ) (γ : Γ), (M.step q none γ).Nonempty →
      ∀ (a : T), M.step q (some a) γ = ∅

end PDA

/-- **Language Accepted by Final State (`acceptsByFinalState`):** words `w` deriving a configuration
with empty remaining input and state in `F`. -/
def acceptsByFinalState {T σ Γ : Type*} (M : PDA T σ Γ) (F : Set σ) : Language T :=
  { w | ∃ c : PDA.Config T σ Γ, M.Derives (M.initConfig w) c ∧ c.input = [] ∧ c.state ∈ F }

/-- **One-Turn Pushdown Automaton (`IsOneTurn`):** along every computation from an initial
configuration, once a step strictly decreases the stack height, no later step strictly increases
the stack height. -/
def IsOneTurn {T σ Γ : Type*} (M : PDA T σ Γ) : Prop :=
  ∀ (w : List T) (c₁ c₂ c₃ c₄ : PDA.Config T σ Γ),
    M.Derives (M.initConfig w) c₁ → PDA.Step M c₁ c₂ → M.Derives c₂ c₃ → PDA.Step M c₃ c₄ →
      c₂.stack.length < c₁.stack.length → c₄.stack.length ≤ c₃.stack.length

/-- **Observation Consistency (`ObservationConsistent`):**
for all high-level projections `t, t' ∈ proj hi '' L` agreeing on `hi ∩ o`, there exist low-level
strings `s, s' ∈ L` with `proj hi s = t`, `proj hi s' = t'`, and `proj o s = proj o s'`
(Komenda & Masopust 2023, Definition 2, `doi:10.1109/TAC.2023.3257232`). -/
def ObservationConsistent {α : Type*} [DecidableEq α]
    (hi o : Finset α) (L : Language α) : Prop :=
  ∀ t t' : List α, (∃ u ∈ L, proj hi u = t) → (∃ u' ∈ L, proj hi u' = t') →
    proj (hi ∩ o) t = proj (hi ∩ o) t' →
      ∃ s ∈ L, ∃ s' ∈ L, proj hi s = t ∧ proj hi s' = t' ∧ proj o s = proj o s'

/-- **Modified Observation Consistency (`ModifiedObservationConsistent`):**
stronger hierarchical condition fixing `s ∈ L` first: for every `s ∈ L` and `t' ∈ proj hi '' L`
with `proj (hi ∩ o) (proj hi s) = proj (hi ∩ o) t'`, there exists `s' ∈ L` with `proj hi s' = t'`
and `proj o s = proj o s'` (Komenda & Masopust 2023, Definition 10). -/
def ModifiedObservationConsistent {α : Type*} [DecidableEq α]
    (hi o : Finset α) (L : Language α) : Prop :=
  ∀ s ∈ L, ∀ t' : List α, (∃ u' ∈ L, proj hi u' = t') →
    proj (hi ∩ o) (proj hi s) = proj (hi ∩ o) t' →
      ∃ s' ∈ L, proj hi s' = t' ∧ proj o s = proj o s'

/-- **Encoded Observation-Consistency Instance (`EncodedInstance`):**
concrete `Primcodable` encoding of a PDA over `ℕ` (transitions, start state, initial stack symbol,
accepting states, input alphabet `Σ`, high-level events `Σ_hi`, and observable events `Σ_o`). -/
structure EncodedInstance where
  -- Transitions `((q, a, γ), (q', u))`.
  trans : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ))
  -- Initial state.
  start : ℕ
  -- Initial stack symbol.
  startStack : ℕ
  -- List of accepting states.
  accept : List ℕ
  -- Input alphabet `Σ`.
  alphabet : List ℕ
  -- High-level events `Σ_hi`.
  high : List ℕ
  -- Observable events `Σ_o`.
  observable : List ℕ

namespace EncodedInstance

/-- Equivalence between `EncodedInstance` and its nested product of components. -/
def equivProd : EncodedInstance ≃
    List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ where
  toFun I := (I.trans, I.start, I.startStack, I.accept, I.alphabet, I.high, I.observable)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance on `EncodedInstance` via `equivProd`. -/
instance instPrimcodable : Primcodable EncodedInstance :=
  Primcodable.ofEquiv _ equivProd

/-- Pushdown automaton decoded from an `EncodedInstance`. -/
def toPDA (I : EncodedInstance) : PDA ℕ ℕ ℕ where
  step q a γ := ((I.trans.filter fun e => e.1 = ((q, a), γ)).map Prod.snd).toFinset
  start := I.start
  startStack := I.startStack

/-- Language accepted by final state by the PDA of `I`. -/
def language (I : EncodedInstance) : Language ℕ :=
  acceptsByFinalState I.toPDA { q | q ∈ I.accept }

/-- Validity promise for `EncodedInstance`: finitely supported, deterministic, one-turn PDA
accepting a prefix-closed language over `I.alphabet`, with `I.high, I.observable ⊆ I.alphabet`. -/
def IsValid (I : EncodedInstance) : Prop :=
  I.toPDA.FinitelySupported ∧ I.toPDA.IsDeterministic ∧ IsOneTurn I.toPDA ∧
    IsPrefixClosed I.language ∧ (∀ w ∈ I.language, ∀ a ∈ w, a ∈ I.alphabet) ∧
    (∀ a ∈ I.high, a ∈ I.alphabet) ∧ ∀ a ∈ I.observable, a ∈ I.alphabet

end EncodedInstance

/-- **Komenda–Masopust (2023), Lemma 11 (`MOC → OC`):**
every modified observation-consistent language is observation consistent. -/
theorem modifiedObservationConsistent_imp_observationConsistent {α : Type*} [DecidableEq α]
    {hi o : Finset α} {L : Language α} (hMOC : ModifiedObservationConsistent hi o L) :
    ObservationConsistent hi o L := by
  rintro t t' ⟨u, huL, rfl⟩ ht' heq
  rcases hMOC u huL t' ht' heq with ⟨s', hs'L, hs'hi, hs'o⟩
  exact ⟨u, huL, s', hs'L, rfl, hs'hi, hs'o⟩

private theorem proj_inter_eq_proj_proj {α : Type*} [DecidableEq α]
    (A B : Finset α) (w : List α) :
    proj (A ∩ B) w = proj B (proj A w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [proj_cons, proj_cons]
    by_cases ha : a ∈ A
    · by_cases hb : a ∈ B
      · have hab : a ∈ A ∩ B := Finset.mem_inter.mpr ⟨ha, hb⟩
        simp only [ha, hab, ↓reduceIte, proj_cons, hb, ih]
      · have hab : a ∉ A ∩ B := fun h => hb (Finset.mem_inter.mp h).2
        simp only [ha, hab, ↓reduceIte, proj_cons, hb, ih]
    · have hab : a ∉ A ∩ B := fun h => ha (Finset.mem_inter.mp h).1
      simp only [ha, hab, ↓reduceIte, ih]

private theorem proj_subset_proj {α : Type*} [DecidableEq α]
    {A B : Finset α} (hsub : A ⊆ B) (w : List α) :
    proj A (proj B w) = proj A w := by
  have h : B ∩ A = A := Finset.inter_eq_right.mpr hsub
  rw [← proj_inter_eq_proj_proj B A w, h]

/-- **Komenda–Masopust (2023), Theorem 17(1):**
if every observable event is a high-level event (`o ⊆ hi`), then every language `L` is modified
observation consistent (hence observation consistent). -/
theorem modifiedObservationConsistent_of_obs_subset_high {α : Type*} [DecidableEq α]
    {hi o : Finset α} {L : Language α} (hsub : o ⊆ hi) :
    ModifiedObservationConsistent hi o L := by
  rintro s _ t' ⟨u', hu'L, rfl⟩ heq
  refine ⟨u', hu'L, rfl, ?_⟩
  have hinter : hi ∩ o = o := Finset.inter_eq_right.mpr hsub
  rw [hinter, proj_subset_proj hsub, proj_subset_proj hsub] at heq
  exact heq

/-- **Komenda–Masopust (2023), Theorem 17(2):**
if every high-level event is observable (`hi ⊆ o`), then every language `L` is modified observation
consistent (hence observation consistent). -/
theorem modifiedObservationConsistent_of_high_subset_obs {α : Type*} [DecidableEq α]
    {hi o : Finset α} {L : Language α} (hsub : hi ⊆ o) :
    ModifiedObservationConsistent hi o L := by
  rintro s hsL t' ⟨u', _, rfl⟩ heq
  have hinter : hi ∩ o = hi := Finset.inter_eq_left.mpr hsub
  rw [hinter, proj_idem, proj_idem] at heq
  exact ⟨s, hsL, heq, rfl⟩

/-- Three-event alphabet for Komenda–Masopust (2023), Example 1. -/
inductive KM23Ex1Event : Type
  | a
  | b
  | c
  deriving DecidableEq, Repr

/-- Observable events `Σ_o = {a, c}` in Komenda–Masopust (2023), Example 1. -/
def km23Ex1Obs : Finset KM23Ex1Event := { .a, .c }

/-- High-level events `Σ_hi = {b, c}` in Komenda–Masopust (2023), Example 1. -/
def km23Ex1High : Finset KM23Ex1Event := { .b, .c }

/-- Prefix-closed plant `L = {ε, a, b, c, ba, ac, bac}` of Komenda–Masopust (2023), Example 1. -/
def km23Ex1Plant : Language KM23Ex1Event :=
  { w | w = [] ∨ w = [.a] ∨ w = [.b] ∨ w = [.c] ∨
        w = [.b, .a] ∨ w = [.a, .c] ∨ w = [.b, .a, .c] }

/-- High-level specification `K = {ε, b, c} ⊆ Q(L)` of Komenda–Masopust (2023), Example 1. -/
def km23Ex1HighSpec : DESLang KM23Ex1Event :=
  { t | t = [] ∨ t = [.b] ∨ t = [.c] }

/-- Low-level specification lift `K ∥ L = Q⁻¹(K) ∩ L` for a high-level specification `K`. -/
def liftHighSpec {α : Type*} [DecidableEq α] (hi : Finset α) (L K : DESLang α) : DESLang α :=
  { w ∈ L | proj hi w ∈ K }

/-- **Komenda–Masopust (2023), Example 1 (`km23_example1_oc_not_moc_and_supN_gap`):**
`km23Ex1Plant` is prefix-closed and observation consistent (`OC`), yet fails modified observation
consistency (`MOC`) at `s = [c]`, `t' = [b, c]`, and fails hierarchical preservation of `supN`:
`[c] ∈ supN L Σ_o (K ∥ L)` whereas `[c] ∉ (supN (Q(L)) (Σ_hi ∩ Σ_o) K) ∥ L`. -/
theorem km23_example1_oc_not_moc_and_supN_gap :
    IsPrefixClosed km23Ex1Plant ∧
    ObservationConsistent km23Ex1High km23Ex1Obs km23Ex1Plant ∧
    ¬ ModifiedObservationConsistent km23Ex1High km23Ex1Obs km23Ex1Plant ∧
    ([KM23Ex1Event.c] ∈
      supN km23Ex1Plant km23Ex1Obs (liftHighSpec km23Ex1High km23Ex1Plant km23Ex1HighSpec) ∧
     [KM23Ex1Event.c] ∉
      liftHighSpec km23Ex1High km23Ex1Plant
        (supN (proj km23Ex1High '' km23Ex1Plant) (km23Ex1High ∩ km23Ex1Obs)
          km23Ex1HighSpec)) := by
  have hpc : IsPrefixClosed km23Ex1Plant := by
    intro w hw u ⟨v, hv⟩
    have hmem : u ∈ ([([]: List KM23Ex1Event), [.a], [.b], [.c],
        [.b, .a], [.a, .c], [.b, .a, .c]]) := by
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (cases u with
       | nil => decide
       | cons x u1 => cases u1 with
         | nil => cases x <;> simp at hv <;> decide
         | cons y u2 => cases u2 with
           | nil => cases x <;> cases y <;> simp at hv <;> decide
           | cons z u3 => cases u3 <;> cases x <;> cases y <;> cases z <;> simp at hv <;> decide)
    simpa [km23Ex1Plant] using hmem
  have hQ : ∀ t, (∃ u ∈ km23Ex1Plant, proj km23Ex1High u = t) →
      t = [] ∨ t = [.b] ∨ t = [.c] ∨ t = [.b, .c] := by
    rintro t ⟨u, hu, rfl⟩
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hOC : ObservationConsistent km23Ex1High km23Ex1Obs km23Ex1Plant := by
    intro t t' ht ht' heq
    rcases hQ t ht with rfl | rfl | rfl | rfl <;> rcases hQ t' ht' with rfl | rfl | rfl | rfl
    · exact ⟨[], Or.inl rfl, [], Or.inl rfl, rfl, rfl, rfl⟩
    · exact ⟨[], Or.inl rfl, [.b], Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, rfl⟩
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) [.c]) heq)
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) [.b, .c]) heq)
    · exact ⟨[.b], Or.inr (Or.inr (Or.inl rfl)), [], Or.inl rfl, rfl, rfl, rfl⟩
    · exact ⟨[.b], Or.inr (Or.inr (Or.inl rfl)), [.b], Or.inr (Or.inr (Or.inl rfl)), rfl, rfl, rfl⟩
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [.b] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) [.c]) heq)
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [.b] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) [.b, .c]) heq)
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [.c] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) []) heq)
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [.c] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) [.b]) heq)
    · exact ⟨[.c], Or.inr (Or.inr (Or.inr (Or.inl rfl))),
        [.c], Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl, rfl, rfl⟩
    · exact ⟨[.a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        [.b, .a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
        rfl, rfl, rfl⟩
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [.b, .c] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) []) heq)
    · exact False.elim ((by decide : proj (km23Ex1High ∩ km23Ex1Obs) [.b, .c] ≠
        proj (km23Ex1High ∩ km23Ex1Obs) [.b]) heq)
    · exact ⟨[.b, .a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
        [.a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
        rfl, rfl, rfl⟩
    · exact ⟨[.b, .a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
        [.b, .a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
        rfl, rfl, rfl⟩
  have hNotMOC : ¬ ModifiedObservationConsistent km23Ex1High km23Ex1Obs km23Ex1Plant := by
    intro hMOC
    rcases hMOC [.c] (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) [.b, .c]
      ⟨[.b, .a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩ rfl with
      ⟨s', hs'L, hs'hi, hs'o⟩
    rcases hs'L with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact (by decide : proj km23Ex1High _ ≠ [.b, .c]) hs'hi
            | exact (by decide : proj km23Ex1Obs [.c] ≠ proj km23Ex1Obs [.b, .a, .c]) hs'o
  have hLow : [KM23Ex1Event.c] ∈
      supN km23Ex1Plant km23Ex1Obs
        (liftHighSpec km23Ex1High km23Ex1Plant km23Ex1HighSpec) := by
    let N : DESLang KM23Ex1Event := { w | w = [] ∨ w = [.a] ∨ w = [.b] ∨ w = [.c] ∨ w = [.b, .a] }
    have hNsub : N ⊆ liftHighSpec km23Ex1High km23Ex1Plant km23Ex1HighSpec := by
      intro w hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact ⟨Or.inl rfl, Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl)⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (Or.inr rfl)⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr (Or.inl rfl)⟩
    have hNpc : IsPrefixClosed N := by
      intro w hw u ⟨v, hv⟩
      have hmem : u ∈ ([([]: List KM23Ex1Event), [.a], [.b], [.c], [.b, .a]]) := by
        rcases hw with rfl | rfl | rfl | rfl | rfl <;>
        (cases u with
         | nil => decide
         | cons x u1 => cases u1 with
           | nil => cases x <;> simp at hv <;> decide
           | cons y u2 => cases u2 <;> cases x <;> cases y <;> simp at hv <;> decide)
      simpa [N] using hmem
    have hNnorm : IsNormal km23Ex1Plant km23Ex1Obs N := by
      have hNsubL : N ⊆ km23Ex1Plant := fun w hw => (hNsub hw).1
      rw [isNormal_iff_of_subset hpc hNsubL]
      intro t htL s hs hproj
      rw [hNpc.prefixClosure_eq] at hs ⊢
      rcases htL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          exact False.elim ((by decide : proj km23Ex1Obs [.a, .c] ≠ proj km23Ex1Obs _) hproj)
      · rcases hs with rfl | rfl | rfl | rfl | rfl <;>
          exact False.elim ((by decide : proj km23Ex1Obs [.b, .a, .c] ≠ proj km23Ex1Obs _) hproj)
    exact subset_supN hNsub hNnorm (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hHighNot : [KM23Ex1Event.c] ∉
      liftHighSpec km23Ex1High km23Ex1Plant
        (supN (proj km23Ex1High '' km23Ex1Plant) (km23Ex1High ∩ km23Ex1Obs)
          km23Ex1HighSpec) := by
    intro hmem
    have hcMem : [KM23Ex1Event.c] ∈
        supN (proj km23Ex1High '' km23Ex1Plant) (km23Ex1High ∩ km23Ex1Obs) km23Ex1HighSpec :=
      hmem.2
    have hNorm := supN_normal (proj km23Ex1High '' km23Ex1Plant) (km23Ex1High ∩ km23Ex1Obs)
      km23Ex1HighSpec
    have hKpc : IsPrefixClosed km23Ex1HighSpec := by
      intro w hw u ⟨v, hv⟩
      have hmem' : u ∈ ([([]: List KM23Ex1Event), [.b], [.c]]) := by
        rcases hw with rfl | rfl | rfl <;>
        (cases u with
         | nil => decide
         | cons x u1 => cases u1 <;> cases x <;> simp at hv <;> decide)
      simpa [km23Ex1HighSpec] using hmem'
    have hPc := isPrefixClosed_supN (L := proj km23Ex1High '' km23Ex1Plant)
      (Eo := km23Ex1High ∩ km23Ex1Obs) hKpc
    have hSub := supN_subset (proj km23Ex1High '' km23Ex1Plant) (km23Ex1High ∩ km23Ex1Obs)
      km23Ex1HighSpec
    have hbcL : [KM23Ex1Event.b, .c] ∈ proj km23Ex1High '' km23Ex1Plant :=
      ⟨[.b, .a, .c], Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), rfl⟩
    have hbcSup : [KM23Ex1Event.b, .c] ∈
        supN (proj km23Ex1High '' km23Ex1Plant) (km23Ex1High ∩ km23Ex1Obs) km23Ex1HighSpec := by
      rw [← hPc.prefixClosure_eq, hNorm]
      exact ⟨⟨[.c], subset_prefixClosure _ hcMem, rfl⟩, hbcL⟩
    have hbcK := hSub hbcSup
    rcases hbcK with h | h | h <;> cases h
  exact ⟨hpc, hOC, hNotMOC, hLow, hHighNot⟩

end PDAAndObservationConsistency

/-! ## Section 3: Komenda–Masopust (2023) Theorem 19 — 1-Turn DPDA Undecidability of `OC` -/

section KM23Undecidability

local notation "kmDollarA" => (2 : ℕ)
local notation "kmDollarB" => (3 : ℕ)
local notation "kmAtA" => (4 : ℕ)
local notation "kmHashB" => (5 : ℕ)
local notation "kmQStart" => (0 : ℕ)
local notation "kmQPush" => (1 : ℕ)
local notation "kmQPopA" => (2 : ℕ)
local notation "kmQPopB" => (3 : ℕ)
local notation "kmQDone" => (4 : ℕ)

/-- Input symbol encoding for binary letters (`false ↦ 0`, `true ↦ 1`). -/
def kmBit (b : Bool) : ℕ := if b then 1 else 0

/-- Input symbol encoding for PCP tile index `i` (`i ↦ 6 + i`). -/
def kmIdx (i : ℕ) : ℕ := 6 + i

/-- Stack symbol encoding for PCP tile index `i` (`i ↦ 1 + i`; bottom marker is `0`). -/
def kmStk (i : ℕ) : ℕ := 1 + i

/-- Control state for matching position `k ≥ 1` of the reversed top word of tile `i` (`≥ 5`, odd). -/
def kmQMatchA (i k : ℕ) : ℕ := 5 + 2 * Nat.pair i k

/-- Control state for matching position `k ≥ 1` of the reversed bottom word of tile `i`
(`≥ 6`, even). -/
def kmQMatchB (i k : ℕ) : ℕ := 6 + 2 * Nat.pair i k

/-- Finite list of stack symbols `[0, 1, ..., n]` for a `PCPInstance` of length `n`. -/
def km23Stacks (n : ℕ) : List ℕ :=
  0 :: (List.range n).map (· + 1)

/-- Pop-and-match transitions for a single tile `i` and reversed word `revW` on branch `isB`
(`false` for `$`/`@` top words, `true` for `$'`/`#` bottom words). -/
def km23TileMatchTrans (isB : Bool) (n i : ℕ) (revW : List Bool) :
    List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :=
  let qPop := if isB then kmQPopB else kmQPopA
  let qMatch : ℕ → ℕ := fun k => if isB then kmQMatchB i k else kmQMatchA i k
  let headTrans := match revW[0]? with
    | none => []
    | some b =>
      [(((qPop, some (kmBit b)), kmStk i), (if revW.length ≤ 1 then qPop else qMatch 1, []))]
  let tailTrans := (List.range (revW.length - 1)).flatMap fun k =>
    match revW[k + 1]? with
    | none => []
    | some b => (km23Stacks n).map fun γ =>
        (((qMatch (k + 1), some (kmBit b)), γ),
          (if k + 2 = revW.length then qPop else qMatch (k + 2), [γ]))
  headTrans ++ tailTrans

/-- Complete zero-`ε` transition list for Komenda–Masopust (2023), Theorem 19 on binary PCP `P`. -/
def km23Trans (P : PCPInstance Bool) : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :=
  let n := P.length
  let stkList := km23Stacks n
  let startPush := (List.range n).map fun i =>
    (((kmQStart, some (kmIdx i)), 0), (kmQPush, [kmStk i, 0]))
  let contPush := (List.range n).flatMap fun i =>
    stkList.map fun γ => (((kmQPush, some (kmIdx i)), γ), (kmQPush, [kmStk i, γ]))
  let turnA := stkList.map fun γ => (((kmQPush, some kmDollarA), γ), (kmQPopA, [γ]))
  let turnB := stkList.map fun γ => (((kmQPush, some kmDollarB), γ), (kmQPopB, [γ]))
  let matchA := (List.range n).flatMap fun i =>
    match P[i]? with
    | none => []
    | some p => km23TileMatchTrans false n i p.1.reverse
  let matchB := (List.range n).flatMap fun i =>
    match P[i]? with
    | none => []
    | some p => km23TileMatchTrans true n i p.2.reverse
  let endTrans : List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :=
    [(((kmQPopA, some kmAtA), 0), (kmQDone, [0])),
     (((kmQPopB, some kmHashB), 0), (kmQDone, [0]))]
  startPush ++ contPush ++ turnA ++ turnB ++ matchA ++ matchB ++ endTrans

/-- Finite list of all control states (every state is accepting, enforcing prefix-closedness). -/
def km23States (P : PCPInstance Bool) : List ℕ :=
  let n := P.length
  [kmQStart, kmQPush, kmQPopA, kmQPopB, kmQDone] ++
    (List.range n).flatMap fun i =>
      match P[i]? with
      | none => []
      | some p =>
        ((List.range (p.1.length - 1)).map fun k => kmQMatchA i (k + 1)) ++
        ((List.range (p.2.length - 1)).map fun k => kmQMatchB i (k + 1))

/-- Full input alphabet `Σ(P) = {0, 1, $, $', @, #} ∪ {6 + i | i < |P|}`. -/
def km23Alphabet (P : PCPInstance Bool) : List ℕ :=
  [0, 1, kmDollarA, kmDollarB, kmAtA, kmHashB] ++ (List.range P.length).map kmIdx

/-- High-level alphabet `Σ_hi(P) = {0, 1, @, #} ∪ {6 + i | i < |P|}`. -/
def km23High (P : PCPInstance Bool) : List ℕ :=
  [0, 1, kmAtA, kmHashB] ++ (List.range P.length).map kmIdx

/-- Observable alphabet `Σ_o(P) = {0, 1, $, $'} ∪ {6 + i | i < |P|}`. -/
def km23Obs (P : PCPInstance Bool) : List ℕ :=
  [0, 1, kmDollarA, kmDollarB] ++ (List.range P.length).map kmIdx

/-- Concrete `EncodedInstance` compiling binary PCP `P` into a zero-`ε` 1-turn DPDA for
Komenda–Masopust (2023), Theorem 19. -/
def km23EncodeInstance (P : PCPInstance Bool) : EncodedInstance where
  trans := km23Trans P
  start := kmQStart
  startStack := 0
  accept := km23States P
  alphabet := km23Alphabet P
  high := km23High P
  observable := km23Obs P

/-- Branch-`$` full word `i₁ ... i_m $ w_{i_m}^R ... w_{i₁}^R @` for index sequence `idxs`. -/
def km23WordA (P : PCPInstance Bool) (idxs : List ℕ) : List ℕ :=
  idxs.map kmIdx ++ [kmDollarA] ++
    (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++ [kmAtA]

/-- Branch-`$'` full word `i₁ ... i_m $' u_{i_m}^R ... u_{i₁}^R #` for index sequence `idxs`. -/
def km23WordB (P : PCPInstance Bool) (idxs : List ℕ) : List ℕ :=
  idxs.map kmIdx ++ [kmDollarB] ++
    (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ++ [kmHashB]

/-- Core (un-closed) Komenda–Masopust (2023) Theorem 19 language `L_core(P)`. -/
def km23CoreLang (P : PCPInstance Bool) : DESLang ℕ :=
  { w | ∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧
        (w = km23WordA P idxs ∨ w = km23WordB P idxs) }

private theorem kmBit_lt_two (b : Bool) : kmBit b < 2 := by
  cases b <;> decide

private theorem kmBit_injective : Function.Injective kmBit := by
  intro a b h
  cases a <;> cases b <;> simp [kmBit] at h ⊢

private theorem kmQMatchA_inj {i₁ k₁ i₂ k₂ : ℕ}
    (h : kmQMatchA i₁ k₁ = kmQMatchA i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hp : Nat.pair i₁ k₁ = Nat.pair i₂ k₂ := by unfold kmQMatchA at h; omega
  have h1 := congrArg (fun x => (Nat.unpair x).1) hp
  have h2 := congrArg (fun x => (Nat.unpair x).2) hp
  simp only [Nat.unpair_pair] at h1 h2
  exact ⟨h1, h2⟩

private theorem kmQMatchB_inj {i₁ k₁ i₂ k₂ : ℕ}
    (h : kmQMatchB i₁ k₁ = kmQMatchB i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hp : Nat.pair i₁ k₁ = Nat.pair i₂ k₂ := by unfold kmQMatchB at h; omega
  have h1 := congrArg (fun x => (Nat.unpair x).1) hp
  have h2 := congrArg (fun x => (Nat.unpair x).2) hp
  simp only [Nat.unpair_pair] at h1 h2
  exact ⟨h1, h2⟩

private theorem kmQMatchA_ne_kmQMatchB (i₁ k₁ i₂ k₂ : ℕ) :
    kmQMatchA i₁ k₁ ≠ kmQMatchB i₂ k₂ := by
  simp [kmQMatchA, kmQMatchB]; omega

private theorem mem_km23Stacks_iff (n γ : ℕ) :
    γ ∈ km23Stacks n ↔ γ = 0 ∨ ∃ i < n, γ = kmStk i := by
  simp only [km23Stacks, kmStk, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, by omega⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, by omega⟩

private theorem mem_km23Trans_iff (P : PCPInstance Bool)
    (e : ((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)) :
    e ∈ km23Trans P ↔
      (∃ i < P.length, e = (((kmQStart, some (kmIdx i)), 0), (kmQPush, [kmStk i, 0]))) ∨
      (∃ i < P.length, ∃ γ ∈ km23Stacks P.length,
        e = (((kmQPush, some (kmIdx i)), γ), (kmQPush, [kmStk i, γ]))) ∨
      (∃ γ ∈ km23Stacks P.length, e = (((kmQPush, some kmDollarA), γ), (kmQPopA, [γ]))) ∨
      (∃ γ ∈ km23Stacks P.length, e = (((kmQPush, some kmDollarB), γ), (kmQPopB, [γ]))) ∨
      (∃ (i : ℕ) (p : List Bool × List Bool), i < P.length ∧ P[i]? = some p ∧
        ((∃ b : Bool, p.1.reverse[0]? = some b ∧
            e = (((kmQPopA, some (kmBit b)), kmStk i),
              (if p.1.reverse.length ≤ 1 then kmQPopA else kmQMatchA i 1, []))) ∨
         (∃ (k : ℕ) (b : Bool) (γ : ℕ), k < p.1.reverse.length - 1 ∧
            p.1.reverse[k + 1]? = some b ∧ γ ∈ km23Stacks P.length ∧
            e = (((kmQMatchA i (k + 1), some (kmBit b)), γ),
              (if k + 2 = p.1.reverse.length then kmQPopA else kmQMatchA i (k + 2), [γ]))))) ∨
      (∃ (i : ℕ) (p : List Bool × List Bool), i < P.length ∧ P[i]? = some p ∧
        ((∃ b : Bool, p.2.reverse[0]? = some b ∧
            e = (((kmQPopB, some (kmBit b)), kmStk i),
              (if p.2.reverse.length ≤ 1 then kmQPopB else kmQMatchB i 1, []))) ∨
         (∃ (k : ℕ) (b : Bool) (γ : ℕ), k < p.2.reverse.length - 1 ∧
            p.2.reverse[k + 1]? = some b ∧ γ ∈ km23Stacks P.length ∧
            e = (((kmQMatchB i (k + 1), some (kmBit b)), γ),
              (if k + 2 = p.2.reverse.length then kmQPopB else kmQMatchB i (k + 2), [γ]))))) ∨
      e = (((kmQPopA, some kmAtA), 0), (kmQDone, [0])) ∨
      e = (((kmQPopB, some kmHashB), 0), (kmQDone, [0])) := by
  have htile : ∀ (isB : Bool) (n i : ℕ) (revW : List Bool),
      e ∈ km23TileMatchTrans isB n i revW ↔
        (∃ b : Bool, revW[0]? = some b ∧
          e = ((((if isB then kmQPopB else kmQPopA), some (kmBit b)), kmStk i),
            (if revW.length ≤ 1 then (if isB then kmQPopB else kmQPopA)
             else (if isB then kmQMatchB i 1 else kmQMatchA i 1), []))) ∨
        (∃ (k : ℕ) (b : Bool) (γ : ℕ), k < revW.length - 1 ∧
          revW[k + 1]? = some b ∧ γ ∈ km23Stacks n ∧
          e = ((((if isB then kmQMatchB i (k + 1) else kmQMatchA i (k + 1)), some (kmBit b)), γ),
            (if k + 2 = revW.length then (if isB then kmQPopB else kmQPopA)
             else (if isB then kmQMatchB i (k + 2) else kmQMatchA i (k + 2)), [γ]))) := by
    intro isB n i revW
    simp only [km23TileMatchTrans, List.mem_append]
    constructor
    · rintro (hh | ht)
      · cases h0 : revW[0]? with
        | none => simp [h0] at hh
        | some b =>
          simp only [h0, List.mem_singleton] at hh
          exact Or.inl ⟨b, rfl, hh⟩
      · simp only [List.mem_flatMap, List.mem_range] at ht
        rcases ht with ⟨k, hk, hmem⟩
        cases hk1 : revW[k + 1]? with
        | none => simp [hk1] at hmem
        | some b =>
          simp only [hk1, List.mem_map] at hmem
          rcases hmem with ⟨γ, hγ, rfl⟩
          exact Or.inr ⟨k, b, γ, hk, hk1, hγ, rfl⟩
    · rintro (⟨b, h0, rfl⟩ | ⟨k, b, γ, hk, hk1, hγ, rfl⟩)
      · left; simp [h0]
      · right
        simp only [List.mem_flatMap, List.mem_range]
        refine ⟨k, hk, ?_⟩
        simp only [hk1, List.mem_map]
        exact ⟨γ, hγ, rfl⟩
  simp only [km23Trans, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with ((((((⟨i, hi, rfl⟩ | ⟨i, hi, γ, hγ, rfl⟩) | ⟨γ, hγ, rfl⟩) | ⟨γ, hγ, rfl⟩) |
        ⟨i, hi, hA⟩) | ⟨i, hi, hB⟩) | (rfl | rfl))
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr (Or.inl ⟨i, hi, γ, hγ, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨γ, hγ, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, hγ, rfl⟩)))
    · cases hp : P[i]? with
      | none => simp [hp] at hA
      | some p =>
        simp only [hp] at hA
        have hA' := (htile false P.length i p.1.reverse).mp hA
        simp only [Bool.false_eq_true, ↓reduceIte] at hA'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, hi, hp, hA'⟩))))
    · cases hp : P[i]? with
      | none => simp [hp] at hB
      | some p =>
        simp only [hp] at hB
        have hB' := (htile true P.length i p.2.reverse).mp hB
        simp only [↓reduceIte] at hB'
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, hi, hp, hB'⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · intro h
    rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩ | ⟨γ, hγ, rfl⟩ |
      ⟨i, p, hi, hp, hA⟩ | ⟨i, p, hi, hp, hB⟩ | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, hi, γ, hγ, rfl⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨γ, hγ, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨γ, hγ, rfl⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨i, hi, ?_⟩))
      simp only [hp]
      exact (htile false P.length i p.1.reverse).mpr (by simpa using hA)
    · refine Or.inl (Or.inr ⟨i, hi, ?_⟩)
      simp only [hp]
      exact (htile true P.length i p.2.reverse).mpr (by simpa using hB)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem mem_km23Step_iff (P : PCPInstance Bool)
    (q : ℕ) (a : Option ℕ) (γ q' : ℕ) (u : List ℕ) :
    (q', u) ∈ (km23EncodeInstance P).toPDA.step q a γ ↔
      (((q, a), γ), (q', u)) ∈ km23Trans P := by
  simp only [EncodedInstance.toPDA, km23EncodeInstance, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨k, v⟩, ⟨hmem, hk⟩, hv⟩
    subst hk hv
    exact hmem
  · intro hmem
    exact ⟨(((q, a), γ), (q', u)), ⟨hmem, rfl⟩, rfl⟩

private theorem km23Trans_no_epsilon (P : PCPInstance Bool) (q γ : ℕ) :
    (km23EncodeInstance P).toPDA.step q none γ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨q', u⟩ hmem
  rw [mem_km23Step_iff, mem_km23Trans_iff] at hmem
  rcases hmem with ⟨_, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩⟩ |
    ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, h⟩⟩ | h | h <;> cases h

private theorem km23Trans_functional (P : PCPInstance Bool)
    {e₁ e₂ : ((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)}
    (h₁ : e₁ ∈ km23Trans P) (h₂ : e₂ ∈ km23Trans P) (hk : e₁.1 = e₂.1) :
    e₁.2 = e₂.2 := by
  rw [mem_km23Trans_iff] at h₁ h₂
  rcases h₁ with ⟨i₁, hi₁, rfl⟩ | ⟨i₁, hi₁, γ₁, hγ₁, rfl⟩ | ⟨γ₁, hγ₁, rfl⟩ | ⟨γ₁, hγ₁, rfl⟩ |
    ⟨i₁, p₁, hi₁, hp₁, ⟨b₁, hb₁, rfl⟩ | ⟨k₁, b₁, γ₁, hk₁, hkb₁, hγ₁, rfl⟩⟩ |
    ⟨i₁, p₁, hi₁, hp₁, ⟨b₁, hb₁, rfl⟩ | ⟨k₁, b₁, γ₁, hk₁, hkb₁, hγ₁, rfl⟩⟩ | rfl | rfl <;>
  rcases h₂ with ⟨i₂, hi₂, rfl⟩ | ⟨i₂, hi₂, γ₂, hγ₂, rfl⟩ | ⟨γ₂, hγ₂, rfl⟩ | ⟨γ₂, hγ₂, rfl⟩ |
    ⟨i₂, p₂, hi₂, hp₂, ⟨b₂, hb₂, rfl⟩ | ⟨k₂, b₂, γ₂, hk₂, hkb₂, hγ₂, rfl⟩⟩ |
    ⟨i₂, p₂, hi₂, hp₂, ⟨b₂, hb₂, rfl⟩ | ⟨k₂, b₂, γ₂, hk₂, hkb₂, hγ₂, rfl⟩⟩ | rfl | rfl <;>
  simp only [Prod.mk.injEq, Option.some.injEq, kmIdx, kmStk, kmQMatchA, kmQMatchB] at hk <;>
  first
  | (rcases hk with ⟨⟨h1, h2⟩, h3⟩; omega)
  | (rcases hk with ⟨⟨_, h2⟩, h3⟩
     have hi : i₁ = i₂ := by omega
     subst hi; try subst h3
     try (rw [hp₁, Option.some.injEq] at hp₂; subst hp₂)
     rfl)
  | (rcases hk with ⟨_, h3⟩; subst h3; rfl)
  | (rcases hk with ⟨⟨h1, _⟩, h3⟩
     have hpair : i₁ = i₂ ∧ k₁ + 1 = k₂ + 1 := kmQMatchA_inj (by unfold kmQMatchA; exact h1)
     have hkEq : k₁ = k₂ := by omega
     subst hkEq h3
     rcases hpair with ⟨rfl, _⟩
     rw [hp₁, Option.some.injEq] at hp₂; subst hp₂; rfl)
  | (rcases hk with ⟨⟨h1, _⟩, h3⟩
     have hpair : i₁ = i₂ ∧ k₁ + 1 = k₂ + 1 := kmQMatchB_inj (by unfold kmQMatchB; exact h1)
     have hkEq : k₁ = k₂ := by omega
     subst hkEq h3
     rcases hpair with ⟨rfl, _⟩
     rw [hp₁, Option.some.injEq] at hp₂; subst hp₂; rfl)
  | rfl

private theorem km23Step_closed_and_bounds (P : PCPInstance Bool)
    {q a γ q' : ℕ} {u : List ℕ}
    (hstep : (q', u) ∈ (km23EncodeInstance P).toPDA.step q (some a) γ) :
    q' ∈ km23States P ∧ (∀ γ' ∈ u, γ' ∈ km23Stacks P.length) ∧ a ∈ km23Alphabet P ∧
    (q ≥ 2 → q' ≥ 2 ∧ u.length ≤ 1) ∧ (u.length = 0 → q' ≥ 2) := by
  rw [mem_km23Step_iff, mem_km23Trans_iff] at hstep
  have hmemStates : ∀ q₀, q₀ ∈ [0, 1, 2, 3, 4] → q₀ ∈ km23States P := fun _ hq₀ =>
    List.mem_append_left _ hq₀
  have hmemMatchA : ∀ i p k, i < P.length → P[i]? = some p → k < p.1.length - 1 →
      kmQMatchA i (k + 1) ∈ km23States P := by
    intro i p k hi hp hk
    simp only [km23States, List.mem_append, List.mem_flatMap, List.mem_range]
    right; refine ⟨i, hi, ?_⟩
    simp only [hp, List.mem_append, List.mem_map, List.mem_range]
    left; exact ⟨k, hk, rfl⟩
  have hmemMatchB : ∀ i p k, i < P.length → P[i]? = some p → k < p.2.length - 1 →
      kmQMatchB i (k + 1) ∈ km23States P := by
    intro i p k hi hp hk
    simp only [km23States, List.mem_append, List.mem_flatMap, List.mem_range]
    right; refine ⟨i, hi, ?_⟩
    simp only [hp, List.mem_append, List.mem_map, List.mem_range]
    right; exact ⟨k, hk, rfl⟩
  have hmemBit : ∀ b : Bool, kmBit b ∈ km23Alphabet P := by
    intro b; cases b <;> simp [kmBit, km23Alphabet]
  have hmemIdx : ∀ i < P.length, kmIdx i ∈ km23Alphabet P := by
    intro i hi; simp only [km23Alphabet, List.mem_append, List.mem_map, List.mem_range]
    right; exact ⟨i, hi, rfl⟩
  have hmemStk : ∀ i < P.length, kmStk i ∈ km23Stacks P.length := by
    intro i hi; exact (mem_km23Stacks_iff P.length (kmStk i)).mpr (Or.inr ⟨i, hi, rfl⟩)
  have hmemZ0 : (0 : ℕ) ∈ km23Stacks P.length := (mem_km23Stacks_iff P.length 0).mpr (Or.inl rfl)
  rcases hstep with ⟨i, hi, h⟩ | ⟨i, hi, γ₀, hγ₀, h⟩ | ⟨γ₀, hγ₀, h⟩ | ⟨γ₀, hγ₀, h⟩ |
    ⟨i, p, hi, hp, ⟨b, _, h⟩ | ⟨k, b, γ₀, hk, _, hγ₀, h⟩⟩ |
    ⟨i, p, hi, hp, ⟨b, _, h⟩ | ⟨k, b, γ₀, hk, _, hγ₀, h⟩⟩ | h | h <;>
  simp only [Prod.mk.injEq, Option.some.injEq] at h
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    refine ⟨hmemStates 1 (by simp), ?_, hmemIdx i hi, by omega, by simp⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact hmemStk i hi; exact hmemZ0
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    refine ⟨hmemStates 1 (by simp), ?_, hmemIdx i hi, by omega, by simp⟩
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exact hmemStk i hi; exact hγ₀
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨hmemStates 2 (by simp), fun x hx => by simpa [List.mem_singleton.mp hx] using hγ₀,
      by simp [km23Alphabet], by omega, by simp⟩
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨hmemStates 3 (by simp), fun x hx => by simpa [List.mem_singleton.mp hx] using hγ₀,
      by simp [km23Alphabet], by omega, by simp⟩
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    refine ⟨?_, (fun _ hx => nomatch hx), hmemBit b, ?_, ?_⟩
    · split_ifs with hlen
      · exact hmemStates 2 (by simp)
      · exact hmemMatchA i p 0 hi hp (by simp only [List.length_reverse] at hlen; omega)
    · intro _; constructor
      · split_ifs <;> ((try unfold kmQMatchA); omega)
      · simp
    · intro _; split_ifs <;> ((try unfold kmQMatchA); omega)
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    refine ⟨?_, fun x hx => by simpa [List.mem_singleton.mp hx] using hγ₀, hmemBit b, ?_, by simp⟩
    · split_ifs with hlen
      · exact hmemStates 2 (by simp)
      · exact hmemMatchA i p (k + 1) hi hp
          (by simp only [List.length_reverse] at hk hlen; omega)
    · intro _; constructor
      · split_ifs <;> ((try unfold kmQMatchA); omega)
      · simp
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    refine ⟨?_, (fun _ hx => nomatch hx), hmemBit b, ?_, ?_⟩
    · split_ifs with hlen
      · exact hmemStates 3 (by simp)
      · exact hmemMatchB i p 0 hi hp (by simp only [List.length_reverse] at hlen; omega)
    · intro _; constructor
      · split_ifs <;> ((try unfold kmQMatchB); omega)
      · simp
    · intro _; split_ifs <;> ((try unfold kmQMatchB); omega)
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    refine ⟨?_, fun x hx => by simpa [List.mem_singleton.mp hx] using hγ₀, hmemBit b, ?_, by simp⟩
    · split_ifs with hlen
      · exact hmemStates 3 (by simp)
      · exact hmemMatchB i p (k + 1) hi hp
          (by simp only [List.length_reverse] at hk hlen; omega)
    · intro _; constructor
      · split_ifs <;> ((try unfold kmQMatchB); omega)
      · simp
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨hmemStates 4 (by simp), fun x hx => by simpa [List.mem_singleton.mp hx] using hmemZ0,
      by simp [km23Alphabet], fun _ => ⟨by omega, by simp⟩, by simp⟩
  · rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
    exact ⟨hmemStates 4 (by simp), fun x hx => by simpa [List.mem_singleton.mp hx] using hmemZ0,
      by simp [km23Alphabet], fun _ => ⟨by omega, by simp⟩, by simp⟩

/-- Every `km23EncodeInstance P` is a valid (`FinitelySupported`, `IsDeterministic`, `IsOneTurn`,
prefix-closed, alphabet-closed) observation-consistency instance. -/
theorem km23EncodeInstance_isValid (P : PCPInstance Bool) :
    (km23EncodeInstance P).IsValid := by
  let M := (km23EncodeInstance P).toPDA
  have hfs : M.FinitelySupported := by
    refine ⟨(km23States P).toFinset, (km23Stacks P.length).toFinset, (km23Alphabet P).toFinset,
      by simp [M, EncodedInstance.toPDA, km23EncodeInstance, km23States],
      by simp [M, EncodedInstance.toPDA, km23EncodeInstance, km23Stacks], ?_, ?_⟩
    · intro q _ opt γ _ y hy
      cases opt with
      | none => exact False.elim (by simp [M, km23Trans_no_epsilon] at hy)
      | some a =>
        have hb := km23Step_closed_and_bounds P hy
        exact ⟨List.mem_toFinset.mpr hb.1, fun γ' hγ' => List.mem_toFinset.mpr (hb.2.1 γ' hγ')⟩
    · intro q _ a ha γ _
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨q', u⟩ hy
      exact ha (List.mem_toFinset.mpr (km23Step_closed_and_bounds P hy).2.2.1)
  have hdet : M.IsDeterministic := by
    refine ⟨fun q γ => by simp [M, km23Trans_no_epsilon], ?_,
      fun q γ hne => by simp [M, km23Trans_no_epsilon] at hne⟩
    intro q a γ
    apply Finset.card_le_one.mpr
    intro y₁ hy₁ y₂ hy₂
    rw [mem_km23Step_iff] at hy₁ hy₂
    exact km23Trans_functional P hy₁ hy₂ rfl
  have honeTurn : IsOneTurn M := by
    intro w c₁ c₂ c₃ c₄ _ h12 h23 h34 hdec
    have hge2_c2 : c₂.state ≥ 2 := by
      cases h12 with
      | epsilon h => exact False.elim (by simp [M, km23Trans_no_epsilon] at h)
      | @consume q q' a w' γ s pushed h =>
        simp only [List.length_append, List.length_cons] at hdec
        have hlen0 : pushed.length = 0 := by omega
        exact (km23Step_closed_and_bounds P h).2.2.2.2 hlen0
    have hpres : ∀ {c c' : PDA.Config ℕ ℕ ℕ}, M.Derives c c' → c.state ≥ 2 → c'.state ≥ 2 := by
      intro c c' hd hc
      induction hd with
      | refl => exact hc
      | tail _ hst ih =>
        cases hst with
        | epsilon h => exact False.elim (by simp [M, km23Trans_no_epsilon] at h)
        | consume h => exact ((km23Step_closed_and_bounds P h).2.2.2.1 ih).1
    have hge2_c3 : c₃.state ≥ 2 := hpres h23 hge2_c2
    cases h34 with
    | epsilon h => exact False.elim (by simp [M, km23Trans_no_epsilon] at h)
    | consume h =>
      have hle1 := ((km23Step_closed_and_bounds P h).2.2.2.1 hge2_c3).2
      simp only [List.length_append, List.length_cons]
      omega
  have hder_props : ∀ {c c' : PDA.Config ℕ ℕ ℕ}, M.Derives c c' →
      c.state ∈ km23States P →
      c'.state ∈ km23States P ∧
      (∃ u : List ℕ, c.input = u ++ c'.input ∧ (∀ a ∈ u, a ∈ km23Alphabet P)) ∧
      (∀ (u v : List ℕ), c.input = u ++ v → c'.input = [] →
        ∃ cMid : PDA.Config ℕ ℕ ℕ, M.Derives ⟨c.state, u, c.stack⟩ cMid ∧
          cMid.input = [] ∧ cMid.state ∈ km23States P) := by
    intro c c' hd
    induction hd with
    | refl =>
      intro hc
      refine ⟨hc, ⟨[], rfl, (fun _ h => nomatch h)⟩, ?_⟩
      intro u v huv hnil
      rw [hnil] at huv
      have hu : u = [] := (List.append_eq_nil_iff.mp huv.symm).1
      subst hu
      rcases c with ⟨st, inp, stk⟩
      simp only at hnil
      subst hnil
      exact ⟨⟨st, [], stk⟩, Relation.ReflTransGen.refl, rfl, hc⟩
    | tail hpre hst ih =>
      intro hc
      rcases ih hc with ⟨hmidSt, ⟨u₁, hu₁, ha₁⟩, _⟩
      cases hst with
      | epsilon h => exact False.elim (by simp [M, km23Trans_no_epsilon] at h)
      | @consume q q' a w' γ s pushed h =>
        have hb := km23Step_closed_and_bounds P h
        refine ⟨hb.1, ⟨u₁ ++ [a], by simpa [List.append_assoc] using hu₁, fun x hx => ?_⟩, ?_⟩
        · rcases List.mem_append.mp hx with h1 | h2
          · exact ha₁ x h1
          · simpa [List.mem_singleton.mp h2] using hb.2.2.1
        · intro u v huv hnil
          subst hnil
          have hSplit : ∀ {c0 c1 : PDA.Config ℕ ℕ ℕ}, M.Derives c0 c1 →
              c0.state ∈ km23States P →
              ∀ (u0 v0 : List ℕ), c0.input = u0 ++ v0 → c1.input = [] →
                ∃ cMid : PDA.Config ℕ ℕ ℕ, M.Derives ⟨c0.state, u0, c0.stack⟩ cMid ∧
                  cMid.input = [] ∧ cMid.state ∈ km23States P := by
            intro c0 c1 hd0
            induction hd0 using Relation.ReflTransGen.head_induction_on with
            | refl =>
              intro hc0 u0 v0 huv0 hnil0
              rw [hnil0] at huv0
              have hu0 : u0 = [] := (List.append_eq_nil_iff.mp huv0.symm).1
              subst hu0
              rcases c1 with ⟨st1, inp1, stk1⟩
              simp only at hnil0
              subst hnil0
              exact ⟨⟨st1, [], stk1⟩, Relation.ReflTransGen.refl, rfl, hc0⟩
            | head hstep0 hrest0 ih0 =>
              intro hc0 u0 v0 huv0 hnil0
              cases hstep0 with
              | epsilon h0 => exact False.elim (by simp [M, km23Trans_no_epsilon] at h0)
              | @consume q0 q1 a0 w0 γ0 s0 pushed0 h0 =>
                have hq1 : q1 ∈ km23States P := (km23Step_closed_and_bounds P h0).1
                cases u0 with
                | nil =>
                  exact ⟨⟨q0, [], γ0 :: s0⟩, Relation.ReflTransGen.refl, rfl, hc0⟩
                | cons x u0' =>
                  simp only [List.cons_append, List.cons.injEq] at huv0
                  rcases huv0 with ⟨rfl, hw0⟩
                  rcases ih0 hq1 u0' v0 hw0 hnil0 with ⟨cMid, hMidDer, hMidInp, hMidSt⟩
                  exact ⟨cMid, Relation.ReflTransGen.head (PDA.Step.consume h0) hMidDer,
                    hMidInp, hMidSt⟩
          exact hSplit (hpre.tail (PDA.Step.consume h)) hc u v huv rfl
  have hstartSt : (km23EncodeInstance P).toPDA.start ∈ km23States P := by
    simp [EncodedInstance.toPDA, km23EncodeInstance, km23States]
  have hpc : IsPrefixClosed (km23EncodeInstance P).language := by
    intro w hw u ⟨v, hv⟩
    rcases hw with ⟨c, hder, hnil, _⟩
    rcases (hder_props hder hstartSt).2.2 u v hv.symm hnil with ⟨cMid, hMidDer, hMidInp, hMidSt⟩
    exact ⟨cMid, hMidDer, hMidInp, hMidSt⟩
  have halpha : ∀ w ∈ (km23EncodeInstance P).language, ∀ a ∈ w, a ∈ (km23EncodeInstance P).alphabet := by
    intro w ⟨c, hder, hnil, _⟩ a ha
    rcases (hder_props hder hstartSt).2.1 with ⟨u, hu, hua⟩
    rw [hnil, List.append_nil] at hu
    change w = u at hu
    subst hu
    exact hua a ha
  have hhigh : ∀ a ∈ (km23EncodeInstance P).high, a ∈ (km23EncodeInstance P).alphabet := by
    intro a ha
    simp only [km23EncodeInstance, km23High, km23Alphabet, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha ⊢
    rcases ha with (rfl | rfl | rfl | rfl) | h
    · simp
    · simp
    · simp
    · simp
    · exact Or.inr h
  have hobs : ∀ a ∈ (km23EncodeInstance P).observable, a ∈ (km23EncodeInstance P).alphabet := by
    intro a ha
    simp only [km23EncodeInstance, km23Obs, km23Alphabet, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ha ⊢
    rcases ha with (rfl | rfl | rfl | rfl) | h
    · simp
    · simp
    · simp
    · simp
    · exact Or.inr h
  exact ⟨hfs, hdet, honeTurn, hpc, halpha, hhigh, hobs⟩

private theorem pda_derives_append_input {T σ Γ : Type*} {M : PDA T σ Γ}
    {c c' : PDA.Config T σ Γ} (h : M.Derives c c') (v : List T) :
    M.Derives ⟨c.state, c.input ++ v, c.stack⟩ ⟨c'.state, c'.input ++ v, c'.stack⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    refine ih.tail ?_
    cases hst with
    | epsilon hm => exact PDA.Step.epsilon hm
    | consume hm => exact PDA.Step.consume hm

private theorem km23_matchWord_derives (P : PCPInstance Bool) (isB : Bool)
    {i : ℕ} {p : List Bool × List Bool} (hi : i < P.length) (hp : P[i]? = some p)
    (hne : (if isB then p.2 else p.1) ≠ [])
    {γ : ℕ} (hγ : γ ∈ km23Stacks P.length) (stkRest : List ℕ) :
    let revW := (if isB then p.2 else p.1).reverse
    let qPop := if isB then kmQPopB else kmQPopA
    (km23EncodeInstance P).toPDA.Derives
      ⟨qPop, revW.map kmBit, kmStk i :: γ :: stkRest⟩
      ⟨qPop, [], γ :: stkRest⟩ := by
  intro revW qPop
  have hrevNe : revW ≠ [] := by simp [revW, hne]
  have hlenPos : 0 < revW.length := List.length_pos_of_ne_nil hrevNe
  rcases List.exists_cons_of_ne_nil hrevNe with ⟨b0, tailW, hrevEq⟩
  have hb0 : revW[0]? = some b0 := by simp [hrevEq]
  have hstep0 : ((if revW.length ≤ 1 then qPop else
      (if isB then kmQMatchB i 1 else kmQMatchA i 1)), []) ∈
      (km23EncodeInstance P).toPDA.step qPop (some (kmBit b0)) (kmStk i) := by
    rw [mem_km23Step_iff, mem_km23Trans_iff]
    cases isB with
    | false =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, hi, hp, Or.inl ⟨b0, hb0, rfl⟩⟩))))
    | true =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, hi, hp, Or.inl ⟨b0, hb0, rfl⟩⟩)))))
  have hfirst : (km23EncodeInstance P).toPDA.Step
      ⟨qPop, (b0 :: tailW).map kmBit, kmStk i :: γ :: stkRest⟩
      ⟨if revW.length ≤ 1 then qPop else (if isB then kmQMatchB i 1 else kmQMatchA i 1),
        tailW.map kmBit, γ :: stkRest⟩ := by
    simpa [List.nil_append] using PDA.Step.consume hstep0
  rw [hrevEq]
  by_cases h1 : revW.length ≤ 1
  · have htailNil : tailW = [] := by
      have := congrArg List.length hrevEq
      simp only [List.length_cons] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst htailNil
    simp only [h1, ↓reduceIte, List.map_nil] at hfirst ⊢
    exact Relation.ReflTransGen.single hfirst
  · simp only [h1, ↓reduceIte] at hfirst
    have htailDer : ∀ (d : ℕ) (k : ℕ), k ≥ 1 → k < revW.length → revW.length - k = d →
        (km23EncodeInstance P).toPDA.Derives
          ⟨if isB then kmQMatchB i k else kmQMatchA i k, (revW.drop k).map kmBit, γ :: stkRest⟩
          ⟨qPop, [], γ :: stkRest⟩ := by
      intro d
      induction d with
      | zero => intro k _ hk hsub; omega
      | succ d ih =>
        intro k hk1 hklt hsub
        have hdrop : revW.drop k = revW[k] :: revW.drop (k + 1) := List.drop_eq_getElem_cons hklt
        rw [hdrop, List.map_cons]
        have hkPred : k - 1 < revW.length - 1 := by omega
        have hkEq : k - 1 + 1 = k := by omega
        have hget : revW[k - 1 + 1]? = some revW[k] := by
          rw [hkEq, List.getElem?_eq_getElem hklt]
        have hstepK : ((if k + 1 = revW.length then qPop
            else (if isB then kmQMatchB i (k + 1) else kmQMatchA i (k + 1))), [γ]) ∈
            (km23EncodeInstance P).toPDA.step
              (if isB then kmQMatchB i k else kmQMatchA i k) (some (kmBit revW[k])) γ := by
          rw [mem_km23Step_iff, mem_km23Trans_iff]
          have hk2 : k - 1 + 2 = k + 1 := by omega
          cases isB with
          | false =>
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, hi, hp,
              Or.inr ⟨k - 1, revW[k], γ, hkPred, hget, hγ, ?_⟩⟩))))
            simp only [hkEq, hk2, revW, qPop, Bool.false_eq_true, ↓reduceIte]
          | true =>
            refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, p, hi, hp,
              Or.inr ⟨k - 1, revW[k], γ, hkPred, hget, hγ, ?_⟩⟩)))))
            simp only [hkEq, hk2, revW, qPop, ↓reduceIte]
        have hst : (km23EncodeInstance P).toPDA.Step
            ⟨if isB then kmQMatchB i k else kmQMatchA i k,
              kmBit revW[k] :: (revW.drop (k + 1)).map kmBit, γ :: stkRest⟩
            ⟨if k + 1 = revW.length then qPop
              else (if isB then kmQMatchB i (k + 1) else kmQMatchA i (k + 1)),
              (revW.drop (k + 1)).map kmBit, γ :: stkRest⟩ := by
          simpa using PDA.Step.consume hstepK
        by_cases hlast : k + 1 = revW.length
        · have hdropNil : revW.drop (k + 1) = [] := List.drop_eq_nil_of_le (by omega)
          rw [hdropNil] at hst
          simp only [hlast, ↓reduceIte, List.map_nil] at hst
          rw [hdropNil, List.map_nil]
          exact Relation.ReflTransGen.single hst
        · simp only [hlast, ↓reduceIte] at hst
          exact Relation.ReflTransGen.head hst
            (ih (k + 1) (by omega) (by omega) (by omega))
    have hdrop1 : revW.drop 1 = tailW := by simp [hrevEq]
    have hrest := htailDer (revW.length - 1) 1 (le_refl 1) (by omega) rfl
    rw [hdrop1] at hrest
    exact Relation.ReflTransGen.head hfirst hrest

/-- **Exact Language Characterization of `km23EncodeInstance P`:**
for every nonempty, all-nonempty binary PCP instance `P`, the language accepted by the 1-turn DPDA
`km23EncodeInstance P` equals `prefixClosure (km23CoreLang P)`. -/
theorem km23EncodeInstance_language_eq {P : PCPInstance Bool}
    (hneP : P ≠ []) (hallP : P.AllNonempty) :
    (km23EncodeInstance P).language = prefixClosure (km23CoreLang P) := by
  let M := (km23EncodeInstance P).toPDA
  have hpcL : IsPrefixClosed (km23EncodeInstance P).language := (km23EncodeInstance_isValid P).2.2.2.1
  have hcore_sub : km23CoreLang P ⊆ (km23EncodeInstance P).language := by
    rintro w ⟨idxs, hne, hlt, hw⟩
    have hpush : ∀ (l : List ℕ), l ≠ [] → (∀ i ∈ l, i < P.length) →
        M.Derives (M.initConfig (l.map kmIdx))
          ⟨kmQPush, [], l.reverse.map kmStk ++ [0]⟩ := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro h; exact False.elim (h rfl)
      | append_singleton l a ih =>
        intro _ hl
        have ha : a < P.length := hl a (by simp)
        cases l with
        | nil =>
          have hst0 : (kmQPush, [kmStk a, 0]) ∈ M.step kmQStart (some (kmIdx a)) 0 := by
            rw [mem_km23Step_iff, mem_km23Trans_iff]
            exact Or.inl ⟨a, ha, rfl⟩
          exact Relation.ReflTransGen.single (by simpa [PDA.initConfig, M, EncodedInstance.toPDA,
            km23EncodeInstance] using PDA.Step.consume hst0)
        | cons b l' =>
          have hpre := ih (by simp) (fun i hi => hl i (List.mem_append_left _ hi))
          have hpreExt := pda_derives_append_input hpre [kmIdx a]
          have hhdMem : ∃ γ₀ stk', (b :: l').reverse.map kmStk ++ [0] = γ₀ :: stk' ∧
              γ₀ ∈ km23Stacks P.length := by
            cases hr : (b :: l').reverse with
            | nil => simp at hr
            | cons last rest =>
              have hlastLt : last < P.length := hl last (by
                have : last ∈ (b :: l').reverse := by simp [hr]
                exact List.mem_append_left _ (List.mem_reverse.mp this))
              refine ⟨kmStk last, rest.map kmStk ++ [0], rfl,
                (mem_km23Stacks_iff P.length (kmStk last)).mpr (Or.inr ⟨last, hlastLt, rfl⟩)⟩
          rcases hhdMem with ⟨γ₀, stk', hstkEq, hγ₀⟩
          have hst : (kmQPush, [kmStk a, γ₀]) ∈ M.step kmQPush (some (kmIdx a)) γ₀ := by
            rw [mem_km23Step_iff, mem_km23Trans_iff]
            exact Or.inr (Or.inl ⟨a, ha, γ₀, hγ₀, rfl⟩)
          have hlastStep : M.Step ⟨kmQPush, [kmIdx a], γ₀ :: stk'⟩
              ⟨kmQPush, [], kmStk a :: γ₀ :: stk'⟩ := PDA.Step.consume hst
          have hres : M.Derives (M.initConfig (((b :: l') ++ [a]).map kmIdx))
              ⟨kmQPush, [], kmStk a :: ((b :: l').reverse.map kmStk ++ [0])⟩ := by
            rw [List.map_append, List.map_singleton]
            refine hpreExt.tail ?_
            rw [hstkEq]
            exact hlastStep
          simpa [List.reverse_append] using hres
    have hpopAll : ∀ (isB : Bool) (l : List ℕ), (∀ i ∈ l, i < P.length) →
        M.Derives ⟨if isB then kmQPopB else kmQPopA,
            l.flatMap (fun i =>
              ((P[i]?.map (if isB then Prod.snd else Prod.fst)).getD []).reverse.map kmBit),
            l.map kmStk ++ [0]⟩
          ⟨if isB then kmQPopB else kmQPopA, [], [0]⟩ := by
      intro isB l
      induction l with
      | nil => intro _; exact Relation.ReflTransGen.refl
      | cons i tl ih =>
        intro hl
        have hi : i < P.length := hl i List.mem_cons_self
        have htl : ∀ j ∈ tl, j < P.length := fun j hj => hl j (List.mem_cons_of_mem i hj)
        have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hi
        have hneSide : (if isB then P[i].2 else P[i].1) ≠ [] := by
          have hp := hallP P[i] (List.getElem_mem hi)
          cases isB <;> [exact hp.1; exact hp.2]
        have hnextTop : ∃ γ₀ stk', tl.map kmStk ++ [0] = γ₀ :: stk' ∧
            γ₀ ∈ km23Stacks P.length := by
          cases tl with
          | nil => exact ⟨0, [], rfl, (mem_km23Stacks_iff P.length 0).mpr (Or.inl rfl)⟩
          | cons j tl' =>
            exact ⟨kmStk j, tl'.map kmStk ++ [0], rfl,
              (mem_km23Stacks_iff P.length (kmStk j)).mpr
                (Or.inr ⟨j, htl j List.mem_cons_self, rfl⟩)⟩
        rcases hnextTop with ⟨γ₀, stk', hstkEq, hγ₀⟩
        have hmatch := km23_matchWord_derives P isB hi hget hneSide hγ₀ stk'
        have hmatchExt := pda_derives_append_input hmatch
          (tl.flatMap fun j =>
            ((P[j]?.map (if isB then Prod.snd else Prod.fst)).getD []).reverse.map kmBit)
        have hheadEq : ((P[i]?.map (if isB then Prod.snd else Prod.fst)).getD []) =
            if isB then P[i].2 else P[i].1 := by
          rw [hget]; cases isB <;> rfl
        simp only [List.flatMap_cons, List.map_cons, List.cons_append, hheadEq]
        rw [hstkEq]
        exact hmatchExt.trans (by simpa [hstkEq] using ih htl)
    have hstkTop : ∃ γ₀ stk', idxs.reverse.map kmStk ++ [0] = γ₀ :: stk' ∧
        γ₀ ∈ km23Stacks P.length := by
      cases hr : idxs.reverse with
      | nil => exact False.elim (hne (by simpa using congrArg List.reverse hr))
      | cons j rest =>
        have hj : j < P.length := hlt j (List.mem_reverse.mp (by simp [hr]))
        exact ⟨kmStk j, rest.map kmStk ++ [0], rfl,
          (mem_km23Stacks_iff P.length (kmStk j)).mpr (Or.inr ⟨j, hj, rfl⟩)⟩
    rcases hstkTop with ⟨γ₀, stk', hstkEq, hγ₀⟩
    have hrevLt : ∀ i ∈ idxs.reverse, i < P.length := fun i hi => hlt i (List.mem_reverse.mp hi)
    rcases hw with rfl | rfl
    · -- Branch A (`$`, `@`)
      have hd1 := pda_derives_append_input (hpush idxs hne hlt)
        ([kmDollarA] ++
          (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++
          [kmAtA])
      have hturn : (kmQPopA, [γ₀]) ∈ M.step kmQPush (some kmDollarA) γ₀ := by
        rw [mem_km23Step_iff, mem_km23Trans_iff]
        exact Or.inr (Or.inr (Or.inl ⟨γ₀, hγ₀, rfl⟩))
      have hd2 := pda_derives_append_input (hpopAll false idxs.reverse hrevLt) [kmAtA]
      have hend : (kmQDone, [0]) ∈ M.step kmQPopA (some kmAtA) 0 := by
        rw [mem_km23Step_iff, mem_km23Trans_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      refine ⟨⟨kmQDone, [], [0]⟩, ?_, rfl, by simp [km23EncodeInstance, km23States]⟩
      have hd1' : M.Derives (M.initConfig (km23WordA P idxs))
          ⟨kmQPush, [kmDollarA] ++ (idxs.reverse.flatMap fun i =>
              ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++ [kmAtA],
            idxs.reverse.map kmStk ++ [0]⟩ := by
        simpa [km23WordA, PDA.initConfig, List.append_assoc] using hd1
      have hmid : M.Derives (M.initConfig (km23WordA P idxs))
          ⟨kmQPopA, (idxs.reverse.flatMap fun i =>
              ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++ [kmAtA],
            idxs.reverse.map kmStk ++ [0]⟩ := by
        refine hd1'.tail ?_
        rw [hstkEq]
        exact PDA.Step.consume hturn
      exact (hmid.trans (by simpa using hd2)).tail (PDA.Step.consume hend)
    · -- Branch B (`$'`, `#`)
      have hd1 := pda_derives_append_input (hpush idxs hne hlt)
        ([kmDollarB] ++
          (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ++
          [kmHashB])
      have hturn : (kmQPopB, [γ₀]) ∈ M.step kmQPush (some kmDollarB) γ₀ := by
        rw [mem_km23Step_iff, mem_km23Trans_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨γ₀, hγ₀, rfl⟩)))
      have hd2 := pda_derives_append_input (hpopAll true idxs.reverse hrevLt) [kmHashB]
      have hend : (kmQDone, [0]) ∈ M.step kmQPopB (some kmHashB) 0 := by
        rw [mem_km23Step_iff, mem_km23Trans_iff]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
      refine ⟨⟨kmQDone, [], [0]⟩, ?_, rfl, by simp [km23EncodeInstance, km23States]⟩
      have hd1' : M.Derives (M.initConfig (km23WordB P idxs))
          ⟨kmQPush, [kmDollarB] ++ (idxs.reverse.flatMap fun i =>
              ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ++ [kmHashB],
            idxs.reverse.map kmStk ++ [0]⟩ := by
        simpa [km23WordB, PDA.initConfig, List.append_assoc] using hd1
      have hmid : M.Derives (M.initConfig (km23WordB P idxs))
          ⟨kmQPopB, (idxs.reverse.flatMap fun i =>
              ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ++ [kmHashB],
            idxs.reverse.map kmStk ++ [0]⟩ := by
        refine hd1'.tail ?_
        rw [hstkEq]
        exact PDA.Step.consume hturn
      exact (hmid.trans (by simpa using hd2)).tail (PDA.Step.consume hend)
  apply Set.Subset.antisymm
  · -- Soundness: every accepted word is a prefix of some `km23WordA` or `km23WordB`
    intro w ⟨c, hder, hnil, _⟩
    have hinv : ∀ {c' : PDA.Config ℕ ℕ ℕ}, M.Derives (M.initConfig w) c' →
        ∃ (read : List ℕ), w = read ++ c'.input ∧
          ((c'.state = kmQStart ∧ read = [] ∧ c'.stack = [0]) ∨
           (∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧
              c'.state = kmQPush ∧ read = idxs.map kmIdx ∧
              c'.stack = idxs.reverse.map kmStk ++ [0]) ∨
           (∃ (idxs rem : List ℕ), idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧
              c'.state = kmQPopA ∧ c'.stack = rem.map kmStk ++ [0] ∧
              read ++ (rem.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++
                [kmAtA] = km23WordA P idxs) ∨
           (∃ (idxs rem : List ℕ) (i k : ℕ) (p : List Bool × List Bool),
              idxs ≠ [] ∧ (∀ j ∈ idxs, j < P.length) ∧ i < P.length ∧ P[i]? = some p ∧
              1 ≤ k ∧ k < p.1.reverse.length ∧
              c'.state = kmQMatchA i k ∧ c'.stack = rem.map kmStk ++ [0] ∧
              read ++ (p.1.reverse.drop k).map kmBit ++
                (rem.flatMap fun j => ((P[j]?.map Prod.fst).getD []).reverse.map kmBit) ++
                [kmAtA] = km23WordA P idxs) ∨
           (∃ (idxs rem : List ℕ), idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧
              c'.state = kmQPopB ∧ c'.stack = rem.map kmStk ++ [0] ∧
              read ++ (rem.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ++
                [kmHashB] = km23WordB P idxs) ∨
           (∃ (idxs rem : List ℕ) (i k : ℕ) (p : List Bool × List Bool),
              idxs ≠ [] ∧ (∀ j ∈ idxs, j < P.length) ∧ i < P.length ∧ P[i]? = some p ∧
              1 ≤ k ∧ k < p.2.reverse.length ∧
              c'.state = kmQMatchB i k ∧ c'.stack = rem.map kmStk ++ [0] ∧
              read ++ (p.2.reverse.drop k).map kmBit ++
                (rem.flatMap fun j => ((P[j]?.map Prod.snd).getD []).reverse.map kmBit) ++
                [kmHashB] = km23WordB P idxs) ∨
           (c'.state = kmQDone ∧ read ∈ km23CoreLang P)) := by
      intro c' hd
      induction hd with
      | refl => exact ⟨[], rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | tail _ hst ih =>
        rcases ih with ⟨read, hread, hcase⟩
        cases hst with
        | epsilon hm => exact False.elim (by simp [M, km23Trans_no_epsilon] at hm)
        | @consume q q' a inp' γ stk' pushed hm =>
          dsimp only at hread hcase
          rw [mem_km23Step_iff, mem_km23Trans_iff] at hm
          have hread' : w = (read ++ [a]) ++ inp' := by simpa [List.append_assoc] using hread
          refine ⟨read ++ [a], hread', ?_⟩
          rcases hm with ⟨i, hi, heq⟩ | ⟨i, hi, γ₀, hγ₀, heq⟩ | ⟨γ₀, hγ₀, heq⟩ | ⟨γ₀, hγ₀, heq⟩ |
            ⟨i, p, hi, hp, ⟨b, hb, heq⟩ | ⟨k, b, γ₀, hk, hkb, hγ₀, heq⟩⟩ |
            ⟨i, p, hi, hp, ⟨b, hb, heq⟩ | ⟨k, b, γ₀, hk, hkb, hγ₀, heq⟩⟩ | heq | heq <;>
          simp only [Prod.mk.injEq, Option.some.injEq] at heq
          · -- startPush (`q = 0`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨_, rfl, hstk⟩ | ⟨_, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · simp only [List.cons.injEq] at hstk
              rcases hstk with ⟨_, rfl⟩
              exact Or.inr (Or.inl ⟨[i], by simp,
                fun j hj => by simpa [List.mem_singleton.mp hj] using hi,
                rfl, rfl, rfl⟩)
            all_goals ((try unfold kmQMatchA at hq); (try unfold kmQMatchB at hq); omega)
          · -- contPush (`q = 1`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨idxs, hne, hlt, _, rfl, hstk⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · refine Or.inr (Or.inl ⟨idxs ++ [i], by simp, fun j hj => ?_, rfl, by simp, ?_⟩)
              · rcases List.mem_append.mp hj with h1 | h2
                · exact hlt j h1
                · simpa [List.mem_singleton.mp h2] using hi
              · simp [List.reverse_append, hstk]
            all_goals ((try unfold kmQMatchA at hq); (try unfold kmQMatchB at hq); omega)
          · -- turnA (`q = 1`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨idxs, hne, hlt, _, rfl, hstk⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · exact Or.inr (Or.inr (Or.inl ⟨idxs, idxs.reverse, hne, hlt, rfl,
                by simpa using hstk, rfl⟩))
            all_goals ((try unfold kmQMatchA at hq); (try unfold kmQMatchB at hq); omega)
          · -- turnB (`q = 1`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨idxs, hne, hlt, _, rfl, hstk⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨idxs, idxs.reverse, hne, hlt, rfl,
                by simpa using hstk, rfl⟩))))
            all_goals ((try unfold kmQMatchA at hq); (try unfold kmQMatchB at hq); omega)
          · -- matchA head (`q = 2`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨_, _, _, hq, _, _⟩ |
              ⟨idxs, rem, hne, hlt, _, hstk, hword⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · omega
            · cases rem with
              | nil => simp [kmStk] at hstk
              | cons j rem' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq, kmStk] at hstk
                have hij : j = i := by omega
                subst j
                rcases hstk with ⟨_, hstk'⟩
                have hget : ((P[i]?.map Prod.fst).getD []) = p.1 := by simp [hp]
                have hrevCons : p.1.reverse = b :: p.1.reverse.drop 1 := by
                  have hpos : 0 < p.1.reverse.length := by
                    by_contra h0; simp [List.getElem?_eq_none (by omega : p.1.reverse.length ≤ 0)] at hb
                  have := List.drop_eq_getElem_cons (l := p.1.reverse) (i := 0) hpos
                  rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at hb
                  simpa [hb] using this
                rw [List.flatMap_cons, hget, hrevCons, List.map_cons] at hword
                by_cases hlen1 : p.1.reverse.length ≤ 1
                · have hdropNil : p.1.reverse.drop 1 = [] := List.drop_eq_nil_of_le hlen1
                  simp only [hlen1, ↓reduceIte, List.nil_append]
                  refine Or.inr (Or.inr (Or.inl ⟨idxs, rem', hne, hlt, trivial, hstk', ?_⟩))
                  simpa [hdropNil, List.append_assoc] using hword
                · simp only [hlen1, ↓reduceIte, List.nil_append]
                  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨idxs, rem', i, 1, p, hne, hlt, hi, hp,
                    le_refl 1, by omega, rfl, hstk', ?_⟩)))
                  simpa [List.append_assoc] using hword
            all_goals ((try unfold kmQMatchA at hq); (try unfold kmQMatchB at hq); omega)
          · -- matchA tail (`q = kmQMatchA i (k + 1)`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨_, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨idxs, rem, i', k', p', hne, hlt, hi', hp', hk1, hklt, hq, hstk, hword⟩ |
              ⟨_, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · unfold kmQMatchA at hq; omega
            · unfold kmQMatchA at hq; omega
            · unfold kmQMatchA at hq; omega
            · rcases kmQMatchA_inj hq with ⟨hieq, hkeq⟩
              subst i'; subst k'
              rw [hp, Option.some.injEq] at hp'; subst p'
              have hdrop : p.1.reverse.drop (k + 1) = b :: p.1.reverse.drop (k + 2) := by
                have := List.drop_eq_getElem_cons hklt
                rw [List.getElem?_eq_getElem hklt, Option.some.injEq] at hkb
                simpa [hkb] using this
              rw [hdrop, List.map_cons] at hword
              by_cases hlast : k + 2 = p.1.reverse.length
              · have hdropNil : p.1.reverse.drop (k + 2) = [] := List.drop_eq_nil_of_le (by omega)
                refine Or.inr (Or.inr (Or.inl ⟨idxs, rem, hne, hlt, by simp [hlast],
                  by simpa using hstk, ?_⟩))
                simpa [hdropNil, List.append_assoc] using hword
              · simp only [List.length_reverse] at hlast hklt
                refine Or.inr (Or.inr (Or.inr (Or.inl ⟨idxs, rem, i, k + 2, p, hne, hlt, hi, hp,
                  by omega, by simp only [List.length_reverse]; omega, by simp [hlast],
                  by simpa using hstk, ?_⟩)))
                simpa [List.append_assoc] using hword
            · unfold kmQMatchA at hq; omega
            · exact False.elim (kmQMatchA_ne_kmQMatchB _ _ _ _ hq)
            · unfold kmQMatchA at hq; omega
          · -- matchB head (`q = 3`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨_, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ |
              ⟨idxs, rem, hne, hlt, _, hstk, hword⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · omega
            · omega
            · unfold kmQMatchA at hq; omega
            · cases rem with
              | nil => simp [kmStk] at hstk
              | cons j rem' =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq, kmStk] at hstk
                have hij : j = i := by omega
                subst j
                rcases hstk with ⟨_, hstk'⟩
                have hget : ((P[i]?.map Prod.snd).getD []) = p.2 := by simp [hp]
                have hrevCons : p.2.reverse = b :: p.2.reverse.drop 1 := by
                  have hpos : 0 < p.2.reverse.length := by
                    by_contra h0; simp [List.getElem?_eq_none (by omega : p.2.reverse.length ≤ 0)] at hb
                  have := List.drop_eq_getElem_cons (l := p.2.reverse) (i := 0) hpos
                  rw [List.getElem?_eq_getElem hpos, Option.some.injEq] at hb
                  simpa [hb] using this
                rw [List.flatMap_cons, hget, hrevCons, List.map_cons] at hword
                by_cases hlen1 : p.2.reverse.length ≤ 1
                · have hdropNil : p.2.reverse.drop 1 = [] := List.drop_eq_nil_of_le hlen1
                  simp only [hlen1, ↓reduceIte, List.nil_append]
                  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨idxs, rem', hne, hlt, trivial,
                    hstk', ?_⟩))))
                  simpa [hdropNil, List.append_assoc] using hword
                · simp only [hlen1, ↓reduceIte, List.nil_append]
                  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨idxs, rem', i, 1, p, hne, hlt, hi, hp, le_refl 1, by omega, rfl,
                      hstk', ?_⟩)))))
                  simpa [List.append_assoc] using hword
            · unfold kmQMatchB at hq; omega
            · omega
          · -- matchB tail (`q = kmQMatchB i (k + 1)`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨_, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨idxs, rem, i', k', p', hne, hlt, hi', hp', hk1, hklt, hq, hstk, hword⟩ | ⟨hq, _⟩
            · unfold kmQMatchB at hq; omega
            · unfold kmQMatchB at hq; omega
            · unfold kmQMatchB at hq; omega
            · exact False.elim (kmQMatchA_ne_kmQMatchB _ _ _ _ hq.symm)
            · unfold kmQMatchB at hq; omega
            · rcases kmQMatchB_inj hq with ⟨hieq, hkeq⟩
              subst i'; subst k'
              rw [hp, Option.some.injEq] at hp'; subst p'
              have hdrop : p.2.reverse.drop (k + 1) = b :: p.2.reverse.drop (k + 2) := by
                have := List.drop_eq_getElem_cons hklt
                rw [List.getElem?_eq_getElem hklt, Option.some.injEq] at hkb
                simpa [hkb] using this
              rw [hdrop, List.map_cons] at hword
              by_cases hlast : k + 2 = p.2.reverse.length
              · have hdropNil : p.2.reverse.drop (k + 2) = [] := List.drop_eq_nil_of_le (by omega)
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨idxs, rem, hne, hlt, by simp [hlast],
                  by simpa using hstk, ?_⟩))))
                simpa [hdropNil, List.append_assoc] using hword
              · simp only [List.length_reverse] at hlast hklt
                refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                  ⟨idxs, rem, i, k + 2, p, hne, hlt, hi, hp, by omega,
                    by simp only [List.length_reverse]; omega, by simp [hlast],
                    by simpa using hstk, ?_⟩)))))
                simpa [List.append_assoc] using hword
            · unfold kmQMatchB at hq; omega
          · -- endA (`q = 2, γ = 0`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨_, _, _, hq, _, _⟩ |
              ⟨idxs, rem, hne, hlt, _, hstk, hword⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · omega
            · cases rem with
              | nil =>
                simp only [List.flatMap_nil, List.append_nil] at hword
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨rfl, idxs, hne, hlt, Or.inl hword⟩)))))
              | cons j rem' => simp [kmStk] at hstk; omega
            all_goals ((try unfold kmQMatchA at hq); (try unfold kmQMatchB at hq); omega)
          · -- endB (`q = 3, γ = 0`)
            rcases heq with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
            rcases hcase with ⟨hq, _, _⟩ | ⟨_, _, _, hq, _, _⟩ | ⟨_, _, _, _, hq, _, _⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ |
              ⟨idxs, rem, hne, hlt, _, hstk, hword⟩ |
              ⟨_, _, _, _, _, _, _, _, _, _, _, hq, _, _⟩ | ⟨hq, _⟩
            · omega
            · omega
            · omega
            · unfold kmQMatchA at hq; omega
            · cases rem with
              | nil =>
                simp only [List.flatMap_nil, List.append_nil] at hword
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  ⟨rfl, idxs, hne, hlt, Or.inr hword⟩)))))
              | cons j rem' => simp [kmStk] at hstk; omega
            · unfold kmQMatchB at hq; omega
            · omega
    rcases hinv hder with ⟨read, hread, hcase⟩
    rw [hnil, List.append_nil] at hread
    subst hread
    rcases hcase with ⟨_, rfl, _⟩ | ⟨idxs, hne, hlt, _, rfl, _⟩ |
      ⟨idxs, rem, hne, hlt, _, _, hword⟩ | ⟨idxs, rem, i, k, p, hne, hlt, _, _, _, _, _, _, hword⟩ |
      ⟨idxs, rem, hne, hlt, _, _, hword⟩ | ⟨idxs, rem, i, k, p, hne, hlt, _, _, _, _, _, _, hword⟩ |
      ⟨_, hcore⟩
    · have h0lt : 0 < P.length := List.length_pos_of_ne_nil hneP
      exact ⟨km23WordA P [0], ⟨[0], by simp, fun j hj => by simpa [List.mem_singleton.mp hj] using h0lt,
        Or.inl rfl⟩⟩
    · exact ⟨[kmDollarA] ++
          (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++
          [kmAtA],
        ⟨idxs, hne, hlt, Or.inl (by simp [km23WordA, List.append_assoc])⟩⟩
    · exact ⟨(rem.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ++ [kmAtA],
        ⟨idxs, hne, hlt, Or.inl (by simpa [List.append_assoc] using hword)⟩⟩
    · exact ⟨(p.1.reverse.drop k).map kmBit ++
          (rem.flatMap fun j => ((P[j]?.map Prod.fst).getD []).reverse.map kmBit) ++ [kmAtA],
        ⟨idxs, hne, hlt, Or.inl (by simpa [List.append_assoc] using hword)⟩⟩
    · exact ⟨(rem.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ++ [kmHashB],
        ⟨idxs, hne, hlt, Or.inr (by simpa [List.append_assoc] using hword)⟩⟩
    · exact ⟨(p.2.reverse.drop k).map kmBit ++
          (rem.flatMap fun j => ((P[j]?.map Prod.snd).getD []).reverse.map kmBit) ++ [kmHashB],
        ⟨idxs, hne, hlt, Or.inr (by simpa [List.append_assoc] using hword)⟩⟩
    · exact subset_prefixClosure _ hcore
  · -- Completeness: `prefixClosure (km23CoreLang P) ⊆ language`
    rintro u ⟨v, hv⟩
    exact hpcL (u ++ v) (hcore_sub hv) u ⟨v, rfl⟩

private theorem flatMap_reverse_eq_reverse_flatMap {α β : Type*} (f : α → List β) (l : List α) :
    l.reverse.flatMap (fun x => (f x).reverse) = (l.flatMap f).reverse := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [List.flatMap_append, List.reverse_append, ih]

private theorem km23_proj_core (P : PCPInstance Bool) (idxs : List ℕ)
    (hlt : ∀ i ∈ idxs, i < P.length) :
    let hi := (km23High P).toFinset
    let o := (km23Obs P).toFinset
    let bitsA := (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit)
    let bitsB := (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit)
    proj hi (km23WordA P idxs) = idxs.map kmIdx ++ bitsA ++ [kmAtA] ∧
    proj hi (km23WordB P idxs) = idxs.map kmIdx ++ bitsB ++ [kmHashB] ∧
    proj o (km23WordA P idxs) = idxs.map kmIdx ++ [kmDollarA] ++ bitsA ∧
    proj o (km23WordB P idxs) = idxs.map kmIdx ++ [kmDollarB] ++ bitsB := by
  intro hi o bitsA bitsB
  have hIdxHi : proj hi (idxs.map kmIdx) = idxs.map kmIdx := by
    apply proj_eq_self; intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi', rfl⟩
    simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i, hlt i hi', rfl⟩
  have hIdxO : proj o (idxs.map kmIdx) = idxs.map kmIdx := by
    apply proj_eq_self; intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi', rfl⟩
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inr ⟨i, hlt i hi', rfl⟩
  have hBitsHi : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → proj hi l = l := by
    intro l hl; apply proj_eq_self; intro x hx
    have hlt2 := hl x hx
    simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_cons]
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hBitsO : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → proj o l = l := by
    intro l hl; apply proj_eq_self; intro x hx
    have hlt2 := hl x hx
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons]
    have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> simp
  have hbitsA_lt : ∀ x ∈ bitsA, x < 2 := by
    intro x hx
    simp only [bitsA, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, _, b, _, rfl⟩; exact kmBit_lt_two b
  have hbitsB_lt : ∀ x ∈ bitsB, x < 2 := by
    intro x hx
    simp only [bitsB, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨_, _, b, _, rfl⟩; exact kmBit_lt_two b
  have hdA_hi : kmDollarA ∉ hi := by
    simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, kmIdx]
    rintro ((h | h | h | h) | ⟨_, _, h⟩) <;> omega
  have hdB_hi : kmDollarB ∉ hi := by
    simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, kmIdx]
    rintro ((h | h | h | h) | ⟨_, _, h⟩) <;> omega
  have hat_hi : kmAtA ∈ hi := by simp [hi, km23High]
  have hhash_hi : kmHashB ∈ hi := by simp [hi, km23High]
  have hdA_o : kmDollarA ∈ o := by simp [o, km23Obs]
  have hdB_o : kmDollarB ∈ o := by simp [o, km23Obs]
  have hat_o : kmAtA ∉ o := by
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, kmIdx]
    rintro ((h | h | h | h) | ⟨_, _, h⟩) <;> omega
  have hhash_o : kmHashB ∉ o := by
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, kmIdx]
    rintro ((h | h | h | h) | ⟨_, _, h⟩) <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [km23WordA, proj_append, proj_append, proj_append, hIdxHi, hBitsHi bitsA hbitsA_lt]
    simp [proj, hdA_hi, hat_hi]
  · rw [km23WordB, proj_append, proj_append, proj_append, hIdxHi, hBitsHi bitsB hbitsB_lt]
    simp [proj, hdB_hi, hhash_hi]
  · rw [km23WordA, proj_append, proj_append, proj_append, hIdxO, hBitsO bitsA hbitsA_lt]
    simp [proj, hdA_o, hat_o]
  · rw [km23WordB, proj_append, proj_append, proj_append, hIdxO, hBitsO bitsB hbitsB_lt]
    simp [proj, hdB_o, hhash_o]

private theorem km23_word_no_at_hash_before_end (P : PCPInstance Bool) (idxs : List ℕ) :
    let bodyA := idxs.map kmIdx ++ [kmDollarA] ++
      (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit)
    let bodyB := idxs.map kmIdx ++ [kmDollarB] ++
      (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit)
    (∀ x ∈ bodyA, x ≠ kmAtA ∧ x ≠ kmHashB ∧ x ≠ kmDollarB) ∧
    (∀ x ∈ bodyB, x ≠ kmAtA ∧ x ≠ kmHashB ∧ x ≠ kmDollarA) := by
  constructor <;> intro x hx
  · simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap] at hx
    rcases hx with (⟨i, _, rfl⟩ | rfl) | ⟨_, _, b, _, rfl⟩
    · simp [kmIdx]; omega
    · omega
    · have := kmBit_lt_two b; omega
  · simp only [List.mem_append, List.mem_map, List.mem_singleton, List.mem_flatMap] at hx
    rcases hx with (⟨i, _, rfl⟩ | rfl) | ⟨_, _, b, _, rfl⟩
    · simp [kmIdx]; omega
    · omega
    · have := kmBit_lt_two b; omega

private theorem km23_prefix_at_or_hash (P : PCPInstance Bool) {s : List ℕ}
    (hs : s ∈ prefixClosure (km23CoreLang P)) :
    (kmAtA ∈ s → ∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧ s = km23WordA P idxs) ∧
    (kmHashB ∈ s → ∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧ s = km23WordB P idxs) := by
  rcases hs with ⟨v, idxs, hne, hlt, hcore⟩
  have hno := km23_word_no_at_hash_before_end P idxs
  constructor
  · intro hat
    rcases hcore with hA | hB
    · have hvNil : v = [] := by
        cases v with
        | nil => rfl
        | cons a v' =>
          exfalso
          have hpre : s <+: idxs.map kmIdx ++ [kmDollarA] ++
              (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) := by
            have hlen : s.length ≤ (idxs.map kmIdx ++ [kmDollarA] ++
                (idxs.reverse.flatMap fun i =>
                  ((P[i]?.map Prod.fst).getD []).reverse.map kmBit)).length := by
              have := congrArg List.length hA
              simp only [km23WordA, List.length_append, List.length_cons, List.length_nil] at this ⊢
              omega
            have htake : (km23WordA P idxs).take s.length = s := by rw [← hA, List.take_left]
            rw [km23WordA, List.take_append_of_le_length hlen] at htake
            exact htake ▸ List.take_prefix s.length _
          exact (hno.1 kmAtA (hpre.subset hat)).1 rfl
      subst hvNil
      exact ⟨idxs, hne, hlt, by simpa using hA⟩
    · exfalso
      have hmem : kmAtA ∈ km23WordB P idxs := by rw [← hB]; exact List.mem_append_left v hat
      rw [km23WordB, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact (hno.2 kmAtA h1).1 rfl
      · simp at h2
  · intro hhash
    rcases hcore with hA | hB
    · exfalso
      have hmem : kmHashB ∈ km23WordA P idxs := by rw [← hA]; exact List.mem_append_left v hhash
      rw [km23WordA, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · exact (hno.1 kmHashB h1).2.1 rfl
      · simp at h2
    · have hvNil : v = [] := by
        cases v with
        | nil => rfl
        | cons a v' =>
          exfalso
          have hpre : s <+: idxs.map kmIdx ++ [kmDollarB] ++
              (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) := by
            have hlen : s.length ≤ (idxs.map kmIdx ++ [kmDollarB] ++
                (idxs.reverse.flatMap fun i =>
                  ((P[i]?.map Prod.snd).getD []).reverse.map kmBit)).length := by
              have := congrArg List.length hB
              simp only [km23WordB, List.length_append, List.length_cons, List.length_nil] at this ⊢
              omega
            have htake : (km23WordB P idxs).take s.length = s := by rw [← hB, List.take_left]
            rw [km23WordB, List.take_append_of_le_length hlen] at htake
            exact htake ▸ List.take_prefix s.length _
          exact (hno.2 kmHashB (hpre.subset hhash)).2.1 rfl
      subst hvNil
      exact ⟨idxs, hne, hlt, by simpa using hB⟩

/-- **Exact PCP Equivalence for Komenda–Masopust (2023), Theorem 19:**
for every nonempty, all-nonempty binary PCP instance `P`, the prefix-closed 1-turn DPDA language
`(km23EncodeInstance P).language` is `ObservationConsistent` iff `P` has NO PCP solution. -/
theorem km23_observationConsistent_iff_not_pcp {P : PCPInstance Bool}
    (hneP : P ≠ []) (hallP : P.AllNonempty) :
    ObservationConsistent (km23EncodeInstance P).high.toFinset
      (km23EncodeInstance P).observable.toFinset (km23EncodeInstance P).language ↔
      ¬ PCPHasSolution P := by
  rw [km23EncodeInstance_language_eq hneP hallP]
  let hi := (km23High P).toFinset
  let o := (km23Obs P).toFinset
  change ObservationConsistent hi o (prefixClosure (km23CoreLang P)) ↔ ¬ PCPHasSolution P
  have hHiO_notAt : kmAtA ∉ hi ∩ o := by
    intro h
    have ho : kmAtA ∈ o := (Finset.mem_inter.mp h).2
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, kmIdx] at ho
    rcases ho with (h | h | h | h) | ⟨_, _, h⟩ <;> omega
  have hHiO_notHash : kmHashB ∉ hi ∩ o := by
    intro h
    have ho : kmHashB ∈ o := (Finset.mem_inter.mp h).2
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, kmIdx] at ho
    rcases ho with (h | h | h | h) | ⟨_, _, h⟩ <;> omega
  have hHiO_eq_self : ∀ w : List ℕ, (∀ x ∈ w, x ∈ hi ∧ x ≠ kmAtA ∧ x ≠ kmHashB) →
      proj (hi ∩ o) w = w := by
    intro w hw
    apply proj_eq_self
    intro x hx
    rcases hw x hx with ⟨hxHi, hneAt, hneHash⟩
    refine Finset.mem_inter.mpr ⟨hxHi, ?_⟩
    simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_range] at hxHi
    simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_range]
    rcases hxHi with (rfl | rfl | rfl | rfl) | ⟨i, hi', rfl⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact False.elim (hneAt rfl)
    · exact False.elim (hneHash rfl)
    · exact Or.inr ⟨i, hi', rfl⟩
  have hbits_rev : ∀ (idxs : List ℕ),
      (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) =
      ((idxs.flatMap fun i => (P[i]?.map Prod.fst).getD []).reverse).map kmBit ∧
      (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) =
      ((idxs.flatMap fun i => (P[i]?.map Prod.snd).getD []).reverse).map kmBit := by
    intro idxs
    constructor
    · rw [← flatMap_reverse_eq_reverse_flatMap, List.map_flatMap]
    · rw [← flatMap_reverse_eq_reverse_flatMap, List.map_flatMap]
  constructor
  · -- `OC → ¬ PCPHasSolution P`
    intro hOC hsol
    rcases hsol with ⟨idxs, hne, heq⟩
    let idxsNat := idxs.map Fin.val
    have hneNat : idxsNat ≠ [] := by simp [idxsNat, hne]
    have hltNat : ∀ i ∈ idxsNat, i < P.length := by
      intro i hi'; rcases List.mem_map.mp hi' with ⟨j, _, rfl⟩; exact j.isLt
    have hflat1 : ∀ l : List (Fin P.length),
        ((l.map Fin.val).flatMap fun i => (P[i]?.map Prod.fst).getD []) =
        (l.map fun i => (P.get i).1).flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons j tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.flatten_cons,
          List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some, ih,
          List.get_eq_getElem]
    have hflat2 : ∀ l : List (Fin P.length),
        ((l.map Fin.val).flatMap fun i => (P[i]?.map Prod.snd).getD []) =
        (l.map fun i => (P.get i).2).flatten := by
      intro l
      induction l with
      | nil => rfl
      | cons j tl ih =>
        simp only [List.map_cons, List.flatMap_cons, List.flatten_cons,
          List.getElem?_eq_getElem j.isLt, Option.map_some, Option.getD_some, ih,
          List.get_eq_getElem]
    have hbitsEq :
        (idxsNat.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) =
        (idxsNat.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) := by
      unfold pcpTop pcpBot at heq
      rw [(hbits_rev idxsNat).1, (hbits_rev idxsNat).2, hflat1 idxs, hflat2 idxs, heq]
    have hwA : km23WordA P idxsNat ∈ prefixClosure (km23CoreLang P) :=
      subset_prefixClosure _ ⟨idxsNat, hneNat, hltNat, Or.inl rfl⟩
    have hwB : km23WordB P idxsNat ∈ prefixClosure (km23CoreLang P) :=
      subset_prefixClosure _ ⟨idxsNat, hneNat, hltNat, Or.inr rfl⟩
    have hproj := km23_proj_core P idxsNat hltNat
    have hagree : proj (hi ∩ o) (proj hi (km23WordA P idxsNat)) =
        proj (hi ∩ o) (proj hi (km23WordB P idxsNat)) := by
      have hAt0 : proj (hi ∩ o) [kmAtA] = [] := by
        rw [proj_cons]; simp only [hHiO_notAt, ↓reduceIte]; rfl
      have hHash0 : proj (hi ∩ o) [kmHashB] = [] := by
        rw [proj_cons]; simp only [hHiO_notHash, ↓reduceIte]; rfl
      rw [hproj.1, hproj.2.1]
      simp only [proj_append, hAt0, hHash0, hbitsEq]
    rcases hOC _ _ ⟨km23WordA P idxsNat, hwA, rfl⟩ ⟨km23WordB P idxsNat, hwB, rfl⟩ hagree with
      ⟨s, hsL, s', hs'L, hsHi, hs'Hi, hObsEq⟩
    have hatS : kmAtA ∈ s := by
      have hmem : kmAtA ∈ proj hi s := by rw [hsHi, hproj.1]; simp
      exact (List.mem_filter.mp hmem).1
    have hhashS' : kmHashB ∈ s' := by
      have hmem : kmHashB ∈ proj hi s' := by rw [hs'Hi, hproj.2.1]; simp
      exact (List.mem_filter.mp hmem).1
    rcases (km23_prefix_at_or_hash P hsL).1 hatS with ⟨idxs1, _, hlt1, rfl⟩
    rcases (km23_prefix_at_or_hash P hs'L).2 hhashS' with ⟨idxs2, _, hlt2, rfl⟩
    have hdA_in : kmDollarA ∈ proj o (km23WordA P idxs1) := by
      rw [(km23_proj_core P idxs1 hlt1).2.2.1]; simp
    rw [hObsEq, (km23_proj_core P idxs2 hlt2).2.2.2] at hdA_in
    have hno := (km23_word_no_at_hash_before_end P idxs2).2
    exact (hno kmDollarA hdA_in).2.2 rfl
  · -- `¬ PCPHasSolution P → OC`
    rintro hNoSol t t' ⟨u, huL, rfl⟩ ⟨u', hu'L, rfl⟩ hagree
    by_cases hteq : proj hi u = proj hi u'
    · exact ⟨u, huL, u, huL, rfl, hteq, rfl⟩
    · have hclass : ∀ {x : List ℕ}, x ∈ prefixClosure (km23CoreLang P) →
          (kmAtA ∉ proj hi x ∧ kmHashB ∉ proj hi x) ∨
          (∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧ x = km23WordA P idxs) ∨
          (∃ idxs : List ℕ, idxs ≠ [] ∧ (∀ i ∈ idxs, i < P.length) ∧ x = km23WordB P idxs) := by
        intro x hx
        by_cases h1 : kmAtA ∈ proj hi x
        · exact Or.inr (Or.inl ((km23_prefix_at_or_hash P hx).1 (List.mem_filter.mp h1).1))
        · by_cases h2 : kmHashB ∈ proj hi x
          · exact Or.inr (Or.inr ((km23_prefix_at_or_hash P hx).2 (List.mem_filter.mp h2).1))
          · exact Or.inl ⟨h1, h2⟩
      have hproj_plain : ∀ x : List ℕ, kmAtA ∉ proj hi x → kmHashB ∉ proj hi x →
          proj (hi ∩ o) (proj hi x) = proj hi x := by
        intro x h1 h2
        exact hHiO_eq_self (proj hi x) fun a ha =>
          ⟨by simpa [proj] using (List.mem_filter.mp ha).2,
           fun h => h1 (h ▸ ha), fun h => h2 (h ▸ ha)⟩
      have hproj_wordA : ∀ idxs, (∀ i ∈ idxs, i < P.length) →
          proj (hi ∩ o) (proj hi (km23WordA P idxs)) =
          idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) := by
        intro idxs hlt
        rw [(km23_proj_core P idxs hlt).1, proj_append]
        have hbody : proj (hi ∩ o) (idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit)) =
            idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) := by
          apply hHiO_eq_self
          intro a ha
          simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha
          rcases ha with ⟨i, hi', rfl⟩ | ⟨_, _, b, _, rfl⟩
          · refine ⟨?_, by unfold kmIdx; omega, by unfold kmIdx; omega⟩
            simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_map,
              List.mem_range]
            exact Or.inr ⟨i, hlt i hi', rfl⟩
          · have hlt2 := kmBit_lt_two b
            refine ⟨?_, by omega, by omega⟩
            cases b <;> simp [kmBit, hi, km23High]
        have hAt0 : proj (hi ∩ o) [kmAtA] = [] := by
          rw [proj_cons]; simp only [hHiO_notAt, ↓reduceIte]; rfl
        rw [hbody, hAt0, List.append_nil]
      have hproj_wordB : ∀ idxs, (∀ i ∈ idxs, i < P.length) →
          proj (hi ∩ o) (proj hi (km23WordB P idxs)) =
          idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) := by
        intro idxs hlt
        rw [(km23_proj_core P idxs hlt).2.1, proj_append]
        have hbody : proj (hi ∩ o) (idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit)) =
            idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) := by
          apply hHiO_eq_self
          intro a ha
          simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha
          rcases ha with ⟨i, hi', rfl⟩ | ⟨_, _, b, _, rfl⟩
          · refine ⟨?_, by unfold kmIdx; omega, by unfold kmIdx; omega⟩
            simp only [hi, List.mem_toFinset, km23High, List.mem_append, List.mem_map,
              List.mem_range]
            exact Or.inr ⟨i, hlt i hi', rfl⟩
          · have hlt2 := kmBit_lt_two b
            refine ⟨?_, by omega, by omega⟩
            cases b <;> simp [kmBit, hi, km23High]
        have hHash0 : proj (hi ∩ o) [kmHashB] = [] := by
          rw [proj_cons]; simp only [hHiO_notHash, ↓reduceIte]; rfl
        rw [hbody, hHash0, List.append_nil]
      have hAB_contra : ∀ (idxs1 idxs2 : List ℕ), idxs1 ≠ [] →
          (∀ i ∈ idxs1, i < P.length) → (∀ i ∈ idxs2, i < P.length) →
          idxs1.map kmIdx ++
            (idxs1.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) =
          idxs2.map kmIdx ++
            (idxs2.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) →
          False := by
        intro idxs1 idxs2 hne1 hlt1 hlt2 hEq
        have hsplitIdx : ∀ (a c : List ℕ) (b d : List ℕ),
            (∀ x ∈ b, x < 2) → (∀ x ∈ d, x < 2) →
            a.map kmIdx ++ b = c.map kmIdx ++ d → a = c ∧ b = d := by
          intro a
          induction a with
          | nil =>
            intro c b d hb hd he
            cases c with
            | nil => exact ⟨rfl, by simpa using he⟩
            | cons x c' =>
              exfalso
              simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at he
              have hmem : kmIdx x ∈ b := by rw [he]; exact List.mem_cons_self
              have := hb _ hmem; unfold kmIdx at this; omega
          | cons x a' ih =>
            intro c b d hb hd he
            cases c with
            | nil =>
              exfalso
              simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append] at he
              have hmem : kmIdx x ∈ d := by rw [← he]; exact List.mem_cons_self
              have := hd _ hmem; unfold kmIdx at this; omega
            | cons y c' =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq, kmIdx] at he
              have hxy : x = y := by omega
              subst hxy
              rcases ih c' b d hb hd he.2 with ⟨rfl, rfl⟩
              exact ⟨rfl, rfl⟩
        have hb1 : ∀ x ∈ idxs1.reverse.flatMap (fun i =>
            ((P[i]?.map Prod.fst).getD []).reverse.map kmBit), x < 2 := by
          intro x hx; simp only [List.mem_flatMap, List.mem_map] at hx
          rcases hx with ⟨_, _, b, _, rfl⟩; exact kmBit_lt_two b
        have hb2 : ∀ x ∈ idxs2.reverse.flatMap (fun i =>
            ((P[i]?.map Prod.snd).getD []).reverse.map kmBit), x < 2 := by
          intro x hx; simp only [List.mem_flatMap, List.mem_map] at hx
          rcases hx with ⟨_, _, b, _, rfl⟩; exact kmBit_lt_two b
        rcases hsplitIdx idxs1 idxs2 _ _ hb1 hb2 hEq with ⟨rfl, hbitsEq⟩
        rw [(hbits_rev idxs1).1, (hbits_rev idxs1).2] at hbitsEq
        have hrevEq := List.map_injective_iff.mpr kmBit_injective hbitsEq
        have hflatEq : (idxs1.flatMap fun i => (P[i]?.map Prod.fst).getD []) =
            (idxs1.flatMap fun i => (P[i]?.map Prod.snd).getD []) :=
          List.reverse_injective hrevEq
        let finIdxs : List (Fin P.length) := idxs1.attach.map fun ⟨i, hi'⟩ => ⟨i, hlt1 i hi'⟩
        have hfinEq : ∀ (l : List ℕ) (hl : ∀ i ∈ l, i < P.length),
            pcpTop P (l.attach.map fun ⟨i, hi'⟩ => (⟨i, hl i hi'⟩ : Fin P.length)) =
            (l.flatMap fun i => (P[i]?.map Prod.fst).getD []) ∧
            pcpBot P (l.attach.map fun ⟨i, hi'⟩ => (⟨i, hl i hi'⟩ : Fin P.length)) =
            (l.flatMap fun i => (P[i]?.map Prod.snd).getD []) := by
          intro l
          induction l with
          | nil => intro _; exact ⟨rfl, rfl⟩
          | cons i tl ih =>
            intro hl
            have hi' : i < P.length := hl i List.mem_cons_self
            have htl := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
            have hget : P[i]? = some P[i] := List.getElem?_eq_getElem hi'
            have htl1 : pcpTop P (tl.attach.map fun x => (⟨x.1, hl x.1 (List.mem_cons_of_mem i x.2)⟩ : Fin P.length)) =
                (tl.flatMap fun j => (P[j]?.map Prod.fst).getD []) := htl.1
            have htl2 : pcpBot P (tl.attach.map fun x => (⟨x.1, hl x.1 (List.mem_cons_of_mem i x.2)⟩ : Fin P.length)) =
                (tl.flatMap fun j => (P[j]?.map Prod.snd).getD []) := htl.2
            constructor
            · unfold pcpTop at htl1 ⊢
              simp only [List.attach_cons, List.map_cons, List.flatten_cons, List.flatMap_cons,
                hget, Option.map_some, Option.getD_some, List.map_map] at htl1 ⊢
              exact congrArg (P[i].1 ++ ·) htl1
            · unfold pcpBot at htl2 ⊢
              simp only [List.attach_cons, List.map_cons, List.flatten_cons, List.flatMap_cons,
                hget, Option.map_some, Option.getD_some, List.map_map] at htl2 ⊢
              exact congrArg (P[i].2 ++ ·) htl2
        apply hNoSol
        refine ⟨finIdxs, ?_, ?_⟩
        · intro hnil; exact hne1 (by
            have := congrArg List.length hnil
            simp only [finIdxs, List.length_map, List.length_attach, List.length_nil] at this
            exact List.eq_nil_of_length_eq_zero this)
        · rw [(hfinEq idxs1 hlt1).1, (hfinEq idxs1 hlt1).2, hflatEq]
      have hdropAt : ∀ idxs, idxs ≠ [] → (∀ i ∈ idxs, i < P.length) →
          let s0 := idxs.map kmIdx ++ [kmDollarA] ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit)
          s0 ∈ prefixClosure (km23CoreLang P) ∧
          proj hi s0 = idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit) ∧
          proj o s0 = proj o (km23WordA P idxs) := by
        intro idxs hne hlt s0
        have hs0L : s0 ∈ prefixClosure (km23CoreLang P) :=
          ⟨[kmAtA], ⟨idxs, hne, hlt, Or.inl rfl⟩⟩
        have hproj := km23_proj_core P idxs hlt
        have hat_hi : kmAtA ∈ hi := by simp [hi, km23High]
        have hat_o : kmAtA ∉ o := by
          intro h; simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map, kmIdx] at h
          rcases h with (h | h | h | h) | ⟨_, _, h⟩ <;> omega
        have hAtHi : proj hi [kmAtA] = [kmAtA] := by
          rw [proj_cons]; simp only [hat_hi, ↓reduceIte]; rfl
        have hAtO : proj o [kmAtA] = [] := by
          rw [proj_cons]; simp only [hat_o, ↓reduceIte]; rfl
        have hhiEq : proj hi s0 ++ [kmAtA] =
            (idxs.map kmIdx ++
              (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.fst).getD []).reverse.map kmBit)) ++
              [kmAtA] := by
          have h1 : proj hi (km23WordA P idxs) = _ := hproj.1
          rw [km23WordA, proj_append, hAtHi] at h1
          exact h1
        have hoEq : proj o (km23WordA P idxs) = proj o s0 := by
          rw [km23WordA, proj_append, hAtO, List.append_nil]
        exact ⟨hs0L, List.append_inj_left' hhiEq rfl, hoEq.symm⟩
      have hdropHash : ∀ idxs, idxs ≠ [] → (∀ i ∈ idxs, i < P.length) →
          let s0 := idxs.map kmIdx ++ [kmDollarB] ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit)
          s0 ∈ prefixClosure (km23CoreLang P) ∧
          proj hi s0 = idxs.map kmIdx ++
            (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit) ∧
          proj o s0 = proj o (km23WordB P idxs) := by
        intro idxs hne hlt s0
        have hs0L : s0 ∈ prefixClosure (km23CoreLang P) :=
          ⟨[kmHashB], ⟨idxs, hne, hlt, Or.inr rfl⟩⟩
        have hproj := km23_proj_core P idxs hlt
        have hhash_hi : kmHashB ∈ hi := by simp [hi, km23High]
        have hhash_o : kmHashB ∉ o := by
          intro h; simp only [o, List.mem_toFinset, km23Obs, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false, List.mem_map, kmIdx] at h
          rcases h with (h | h | h | h) | ⟨_, _, h⟩ <;> omega
        have hHashHi : proj hi [kmHashB] = [kmHashB] := by
          rw [proj_cons]; simp only [hhash_hi, ↓reduceIte]; rfl
        have hHashO : proj o [kmHashB] = [] := by
          rw [proj_cons]; simp only [hhash_o, ↓reduceIte]; rfl
        have hhiEq : proj hi s0 ++ [kmHashB] =
            (idxs.map kmIdx ++
              (idxs.reverse.flatMap fun i => ((P[i]?.map Prod.snd).getD []).reverse.map kmBit)) ++
              [kmHashB] := by
          have h1 : proj hi (km23WordB P idxs) = _ := hproj.2.1
          rw [km23WordB, proj_append, hHashHi] at h1
          exact h1
        have hoEq : proj o (km23WordB P idxs) = proj o s0 := by
          rw [km23WordB, proj_append, hHashO, List.append_nil]
        exact ⟨hs0L, List.append_inj_left' hhiEq rfl, hoEq.symm⟩
      rcases hclass huL with ⟨h1, h2⟩ | ⟨idxs1, hne1, hlt1, rfl⟩ | ⟨idxs1, hne1, hlt1, rfl⟩ <;>
      rcases hclass hu'L with ⟨h1', h2'⟩ | ⟨idxs2, hne2, hlt2, rfl⟩ | ⟨idxs2, hne2, hlt2, rfl⟩
      · -- plain vs plain: `proj hi u = proj hi u'`, contradicts `hteq`
        rw [hproj_plain u h1 h2, hproj_plain u' h1' h2'] at hagree
        exact False.elim (hteq hagree)
      · -- plain vs wordA: choose `s = s0` (drop `@`), `s' = km23WordA`
        rw [hproj_plain u h1 h2, hproj_wordA idxs2 hlt2] at hagree
        rcases hdropAt idxs2 hne2 hlt2 with ⟨hs0L, hs0Hi, hs0O⟩
        exact ⟨_, hs0L, km23WordA P idxs2, hu'L, hs0Hi.trans hagree.symm, rfl, hs0O⟩
      · -- plain vs wordB: choose `s = s0` (drop `#`), `s' = km23WordB`
        rw [hproj_plain u h1 h2, hproj_wordB idxs2 hlt2] at hagree
        rcases hdropHash idxs2 hne2 hlt2 with ⟨hs0L, hs0Hi, hs0O⟩
        exact ⟨_, hs0L, km23WordB P idxs2, hu'L, hs0Hi.trans hagree.symm, rfl, hs0O⟩
      · -- wordA vs plain: choose `s = km23WordA`, `s' = s0` (drop `@`)
        rw [hproj_wordA idxs1 hlt1, hproj_plain u' h1' h2'] at hagree
        rcases hdropAt idxs1 hne1 hlt1 with ⟨hs0L, hs0Hi, hs0O⟩
        exact ⟨km23WordA P idxs1, huL, _, hs0L, rfl, hs0Hi.trans hagree, hs0O.symm⟩
      · -- wordA vs wordA: bodies equal ⇒ `proj hi` equal, contradicts `hteq`
        rw [hproj_wordA idxs1 hlt1, hproj_wordA idxs2 hlt2] at hagree
        exfalso; apply hteq
        rw [(km23_proj_core P idxs1 hlt1).1, (km23_proj_core P idxs2 hlt2).1, hagree]
      · -- wordA vs wordB: impossible since `¬ PCPHasSolution P`
        rw [hproj_wordA idxs1 hlt1, hproj_wordB idxs2 hlt2] at hagree
        exact False.elim (hAB_contra idxs1 idxs2 hne1 hlt1 hlt2 hagree)
      · -- wordB vs plain: choose `s = km23WordB`, `s' = s0` (drop `#`)
        rw [hproj_wordB idxs1 hlt1, hproj_plain u' h1' h2'] at hagree
        rcases hdropHash idxs1 hne1 hlt1 with ⟨hs0L, hs0Hi, hs0O⟩
        exact ⟨km23WordB P idxs1, huL, _, hs0L, rfl, hs0Hi.trans hagree, hs0O.symm⟩
      · -- wordB vs wordA: impossible since `¬ PCPHasSolution P`
        rw [hproj_wordB idxs1 hlt1, hproj_wordA idxs2 hlt2] at hagree
        exact False.elim (hAB_contra idxs2 idxs1 hne2 hlt2 hlt1 hagree.symm)
      · -- wordB vs wordB: bodies equal ⇒ `proj hi` equal, contradicts `hteq`
        rw [hproj_wordB idxs1 hlt1, hproj_wordB idxs2 hlt2] at hagree
        exfalso; apply hteq
        rw [(km23_proj_core P idxs1 hlt1).2.1, (km23_proj_core P idxs2 hlt2).2.1, hagree]

/-- `km23EncodeInstance : PCPInstance Bool → EncodedInstance` is computable (in fact primitive
recursive). -/
theorem computable_km23EncodeInstance : Computable km23EncodeInstance := by
  have hkmBit : Primrec kmBit :=
    (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const 1) (Primrec.const 0)).of_eq fun b => by cases b <;> rfl
  have hkmIdx : Primrec kmIdx := Primrec.nat_add.comp (Primrec.const 6) Primrec.id
  have hkmStk : Primrec kmStk := Primrec.nat_add.comp (Primrec.const 1) Primrec.id
  have hkmStacks : Primrec km23Stacks :=
    Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.list_map Primrec.list_range (Primrec.succ.comp Primrec.snd).to₂)
  have hkmQMatchA : Primrec₂ kmQMatchA :=
    Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.comp Primrec₂.natPair Primrec.fst Primrec.snd))
  have hkmQMatchB : Primrec₂ kmQMatchB :=
    Primrec.nat_add.comp (Primrec.const 6)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec₂.comp Primrec₂.natPair Primrec.fst Primrec.snd))
  have htileMatch : ∀ isB : Bool,
      Primrec (fun x : (ℕ × ℕ) × List Bool => km23TileMatchTrans isB x.1.1 x.1.2 x.2) := by
    intro isB
    let qPop := if isB then kmQPopB else kmQPopA
    have hqMatch : Primrec₂ (fun (i k : ℕ) => if isB then kmQMatchB i k else kmQMatchA i k) := by
      cases isB <;> [exact hkmQMatchA; exact hkmQMatchB]
    have hN : Primrec (fun x : (ℕ × ℕ) × List Bool => x.1.1) := Primrec.fst.comp Primrec.fst
    have hI : Primrec (fun x : (ℕ × ℕ) × List Bool => x.1.2) := Primrec.snd.comp Primrec.fst
    have hW : Primrec (fun x : (ℕ × ℕ) × List Bool => x.2) := Primrec.snd
    have hWlen : Primrec (fun x : (ℕ × ℕ) × List Bool => x.2.length) := Primrec.list_length.comp hW
    have hHead : Primrec (fun x : (ℕ × ℕ) × List Bool =>
        match x.2[0]? with
        | none => []
        | some b => [(((qPop, some (kmBit b)), kmStk x.1.2),
            (if x.2.length ≤ 1 then qPop
             else (if isB then kmQMatchB x.1.2 1 else kmQMatchA x.1.2 1), ([] : List ℕ)))]) := by
      have h0 := Primrec.list_getElem?.comp hW (Primrec.const 0)
      have hSome : Primrec₂ (fun (x : (ℕ × ℕ) × List Bool) (b : Bool) =>
          [(((qPop, some (kmBit b)), kmStk x.1.2),
            (if x.2.length ≤ 1 then qPop
             else (if isB then kmQMatchB x.1.2 1 else kmQMatchA x.1.2 1), ([] : List ℕ)))]) := by
        have hfst : Primrec (fun p : ((ℕ × ℕ) × List Bool) × Bool => p.1) := Primrec.fst
        have hkey := ((Primrec.const qPop).pair
          (Primrec.option_some.comp (hkmBit.comp Primrec.snd))).pair
          (hkmStk.comp (hI.comp hfst))
        have hqNext := Primrec.ite
          (PrimrecRel.comp Primrec.nat_le (hWlen.comp hfst) (Primrec.const 1))
          (Primrec.const qPop)
          (hqMatch.comp (hI.comp hfst) (Primrec.const 1))
        exact Primrec.list_cons.comp (hkey.pair (hqNext.pair (Primrec.const [])))
          (Primrec.const [])
      exact (Primrec.option_casesOn h0 (Primrec.const []) hSome).of_eq fun x => by
        cases x.2[0]? <;> rfl
    have hTail : Primrec (fun x : (ℕ × ℕ) × List Bool =>
        (List.range (x.2.length - 1)).flatMap fun k =>
          match x.2[k + 1]? with
          | none => []
          | some b => (km23Stacks x.1.1).map fun γ =>
              ((((if isB then kmQMatchB x.1.2 (k + 1) else kmQMatchA x.1.2 (k + 1)),
                  some (kmBit b)), γ),
                (if k + 2 = x.2.length then qPop
                 else (if isB then kmQMatchB x.1.2 (k + 2) else kmQMatchA x.1.2 (k + 2)), [γ]))) := by
      have hRange := Primrec.list_range.comp (Primrec.pred.comp hWlen)
      have hBody : Primrec₂ (fun (x : (ℕ × ℕ) × List Bool) (k : ℕ) =>
          match x.2[k + 1]? with
          | none => []
          | some b => (km23Stacks x.1.1).map fun γ =>
              ((((if isB then kmQMatchB x.1.2 (k + 1) else kmQMatchA x.1.2 (k + 1)),
                  some (kmBit b)), γ),
                (if k + 2 = x.2.length then qPop
                 else (if isB then kmQMatchB x.1.2 (k + 2) else kmQMatchA x.1.2 (k + 2)), [γ]))) := by
        have hGet := Primrec.list_getElem?.comp (hW.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)
        have hSome : Primrec₂ (fun (xk : ((ℕ × ℕ) × List Bool) × ℕ) (b : Bool) =>
            (km23Stacks xk.1.1.1).map fun γ =>
              ((((if isB then kmQMatchB xk.1.1.2 (xk.2 + 1) else kmQMatchA xk.1.1.2 (xk.2 + 1)),
                  some (kmBit b)), γ),
                (if xk.2 + 2 = xk.1.2.length then qPop
                 else (if isB then kmQMatchB xk.1.1.2 (xk.2 + 2)
                       else kmQMatchA xk.1.1.2 (xk.2 + 2)), [γ]))) := by
          have hStks : Primrec (fun p : (((ℕ × ℕ) × List Bool) × ℕ) × Bool =>
              km23Stacks p.1.1.1.1) :=
            hkmStacks.comp (hN.comp (Primrec.fst.comp Primrec.fst))
          have hMapFn : Primrec₂ (fun (p : (((ℕ × ℕ) × List Bool) × ℕ) × Bool) (γ : ℕ) =>
              ((((if isB then kmQMatchB p.1.1.1.2 (p.1.2 + 1)
                  else kmQMatchA p.1.1.1.2 (p.1.2 + 1)),
                  some (kmBit p.2)), γ),
                (if p.1.2 + 2 = p.1.1.2.length then qPop
                 else (if isB then kmQMatchB p.1.1.1.2 (p.1.2 + 2)
                       else kmQMatchA p.1.1.1.2 (p.1.2 + 2)), [γ]))) := by
            have hI' : Primrec (fun q : ((((ℕ × ℕ) × List Bool) × ℕ) × Bool) × ℕ =>
                q.1.1.1.1.2) := hI.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            have hK' : Primrec (fun q : ((((ℕ × ℕ) × List Bool) × ℕ) × Bool) × ℕ => q.1.1.2) :=
              Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
            have hL' : Primrec (fun q : ((((ℕ × ℕ) × List Bool) × ℕ) × Bool) × ℕ =>
                q.1.1.1.2.length) := hWlen.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            have hB' : Primrec (fun q : ((((ℕ × ℕ) × List Bool) × ℕ) × Bool) × ℕ => q.1.2) :=
              Primrec.snd.comp Primrec.fst
            have hQ1 := hqMatch.comp hI' (Primrec.succ.comp hK')
            have hQ2 := Primrec.ite
              (Primrec.eq.comp (Primrec.nat_add.comp hK' (Primrec.const 2)) hL')
              (Primrec.const qPop)
              (hqMatch.comp hI' (Primrec.nat_add.comp hK' (Primrec.const 2)))
            exact ((hQ1.pair (Primrec.option_some.comp (hkmBit.comp hB'))).pair Primrec.snd).pair
              (hQ2.pair (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
          exact Primrec.list_map hStks hMapFn
        exact (Primrec.option_casesOn hGet (Primrec.const []) hSome).of_eq fun ⟨x, k⟩ => by
          cases h : x.2[k + 1]? <;> simp [h]
      exact Primrec.list_flatMap hRange hBody
    exact Primrec.list_append.comp hHead hTail
  have hRangeP : Primrec (fun P : PCPInstance Bool => List.range P.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hStksP : Primrec (fun P : PCPInstance Bool => km23Stacks P.length) :=
    hkmStacks.comp Primrec.list_length
  have hTrans : Primrec km23Trans := by
    have hStart : Primrec (fun P : PCPInstance Bool =>
        (List.range P.length).map fun i =>
          (((kmQStart, some (kmIdx i)), 0), (kmQPush, [kmStk i, 0]))) :=
      Primrec.list_map hRangeP (by
        have hI := Primrec.snd (α := PCPInstance Bool) (β := ℕ)
        exact (((Primrec.const kmQStart).pair
          (Primrec.option_some.comp (hkmIdx.comp hI))).pair (Primrec.const 0)).pair
          ((Primrec.const kmQPush).pair
            (Primrec.list_cons.comp (hkmStk.comp hI) (Primrec.const [0]))))
    have hCont : Primrec (fun P : PCPInstance Bool =>
        (List.range P.length).flatMap fun i =>
          (km23Stacks P.length).map fun γ =>
            (((kmQPush, some (kmIdx i)), γ), (kmQPush, [kmStk i, γ]))) :=
      Primrec.list_flatMap hRangeP (by
        refine Primrec.list_map (hStksP.comp Primrec.fst) ?_
        have hI : Primrec (fun q : (PCPInstance Bool × ℕ) × ℕ => q.1.2) :=
          Primrec.snd.comp Primrec.fst
        exact (((Primrec.const kmQPush).pair
          (Primrec.option_some.comp (hkmIdx.comp hI))).pair Primrec.snd).pair
          ((Primrec.const kmQPush).pair
            (Primrec.list_cons.comp (hkmStk.comp hI)
              (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))
    have hTurnA : Primrec (fun P : PCPInstance Bool =>
        (km23Stacks P.length).map fun γ => (((kmQPush, some kmDollarA), γ), (kmQPopA, [γ]))) :=
      Primrec.list_map hStksP
        (((Primrec.const (kmQPush, some kmDollarA)).pair Primrec.snd).pair
          ((Primrec.const kmQPopA).pair
            (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
    have hTurnB : Primrec (fun P : PCPInstance Bool =>
        (km23Stacks P.length).map fun γ => (((kmQPush, some kmDollarB), γ), (kmQPopB, [γ]))) :=
      Primrec.list_map hStksP
        (((Primrec.const (kmQPush, some kmDollarB)).pair Primrec.snd).pair
          ((Primrec.const kmQPopB).pair
            (Primrec.list_cons.comp Primrec.snd (Primrec.const []))))
    have hMatchA : Primrec (fun P : PCPInstance Bool =>
        (List.range P.length).flatMap fun i =>
          match P[i]? with | none => [] | some p => km23TileMatchTrans false P.length i p.1.reverse) := by
      have hBody : Primrec₂ (fun (P : PCPInstance Bool) (i : ℕ) =>
          match P[i]? with | none => [] | some p => km23TileMatchTrans false P.length i p.1.reverse) := by
        have hGet : Primrec (fun Pi : PCPInstance Bool × ℕ => Pi.1[Pi.2]?) :=
          Primrec.list_getElem?.comp Primrec.fst Primrec.snd
        have hSome : Primrec₂ (fun (Pi : PCPInstance Bool × ℕ) (p : List Bool × List Bool) =>
            km23TileMatchTrans false Pi.1.length Pi.2 p.1.reverse) :=
          (htileMatch false).comp
            (((Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.fst)).pair
              (Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd)))
        exact (Primrec.option_casesOn hGet (Primrec.const []) hSome).of_eq fun Pi => by
          cases h : Pi.1[Pi.2]? <;> simp [h]
      exact Primrec.list_flatMap hRangeP hBody
    have hMatchB : Primrec (fun P : PCPInstance Bool =>
        (List.range P.length).flatMap fun i =>
          match P[i]? with | none => [] | some p => km23TileMatchTrans true P.length i p.2.reverse) := by
      have hBody : Primrec₂ (fun (P : PCPInstance Bool) (i : ℕ) =>
          match P[i]? with | none => [] | some p => km23TileMatchTrans true P.length i p.2.reverse) := by
        have hGet : Primrec (fun Pi : PCPInstance Bool × ℕ => Pi.1[Pi.2]?) :=
          Primrec.list_getElem?.comp Primrec.fst Primrec.snd
        have hSome : Primrec₂ (fun (Pi : PCPInstance Bool × ℕ) (p : List Bool × List Bool) =>
            km23TileMatchTrans true Pi.1.length Pi.2 p.2.reverse) :=
          (htileMatch true).comp
            (((Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.fst)).pair
              (Primrec.list_reverse.comp (Primrec.snd.comp Primrec.snd)))
        exact (Primrec.option_casesOn hGet (Primrec.const []) hSome).of_eq fun Pi => by
          cases h : Pi.1[Pi.2]? <;> simp [h]
      exact Primrec.list_flatMap hRangeP hBody
    have hEnd : Primrec (fun _ : PCPInstance Bool =>
        ([(((kmQPopA, some kmAtA), 0), (kmQDone, [0])),
          (((kmQPopB, some kmHashB), 0), (kmQDone, [0]))] :
          List (((ℕ × Option ℕ) × ℕ) × (ℕ × List ℕ)))) := Primrec.const _
    exact Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (Primrec.list_append.comp hStart hCont) hTurnA) hTurnB) hMatchA) hMatchB) hEnd
  have hStates : Primrec km23States := by
    have hSub : Primrec (fun P : PCPInstance Bool =>
        (List.range P.length).flatMap fun i =>
          match P[i]? with
          | none => []
          | some p =>
            ((List.range (p.1.length - 1)).map fun k => kmQMatchA i (k + 1)) ++
            ((List.range (p.2.length - 1)).map fun k => kmQMatchB i (k + 1))) := by
      have hBody : Primrec₂ (fun (P : PCPInstance Bool) (i : ℕ) =>
          match P[i]? with
          | none => []
          | some p =>
            ((List.range (p.1.length - 1)).map fun k => kmQMatchA i (k + 1)) ++
            ((List.range (p.2.length - 1)).map fun k => kmQMatchB i (k + 1))) := by
        have hGet : Primrec (fun Pi : PCPInstance Bool × ℕ => Pi.1[Pi.2]?) :=
          Primrec.list_getElem?.comp Primrec.fst Primrec.snd
        have hSome : Primrec₂ (fun (Pi : PCPInstance Bool × ℕ) (p : List Bool × List Bool) =>
            ((List.range (p.1.length - 1)).map fun k => kmQMatchA Pi.2 (k + 1)) ++
            ((List.range (p.2.length - 1)).map fun k => kmQMatchB Pi.2 (k + 1))) := by
          have hA : Primrec (fun q : (PCPInstance Bool × ℕ) × (List Bool × List Bool) =>
              (List.range (q.2.1.length - 1)).map fun k => kmQMatchA q.1.2 (k + 1)) :=
            Primrec.list_map
              (Primrec.list_range.comp (Primrec.pred.comp
                (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))))
              (hkmQMatchA.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.succ.comp Primrec.snd)).to₂
          have hB : Primrec (fun q : (PCPInstance Bool × ℕ) × (List Bool × List Bool) =>
              (List.range (q.2.2.length - 1)).map fun k => kmQMatchB q.1.2 (k + 1)) :=
            Primrec.list_map
              (Primrec.list_range.comp (Primrec.pred.comp
                (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))))
              (hkmQMatchB.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
                (Primrec.succ.comp Primrec.snd)).to₂
          exact Primrec.list_append.comp hA hB
        exact (Primrec.option_casesOn hGet (Primrec.const []) hSome).of_eq fun Pi => by
          cases h : Pi.1[Pi.2]? <;> simp [h]
      exact Primrec.list_flatMap hRangeP hBody
    exact Primrec.list_append.comp (Primrec.const [0, 1, 2, 3, 4]) hSub
  have hIdxs : Primrec (fun P : PCPInstance Bool => (List.range P.length).map kmIdx) :=
    Primrec.list_map hRangeP (hkmIdx.comp Primrec.snd).to₂
  have hAlpha : Primrec km23Alphabet :=
    Primrec.list_append.comp (Primrec.const [0, 1, 2, 3, 4, 5]) hIdxs
  have hHigh : Primrec km23High :=
    Primrec.list_append.comp (Primrec.const [0, 1, 4, 5]) hIdxs
  have hObs : Primrec km23Obs :=
    Primrec.list_append.comp (Primrec.const [0, 1, 2, 3]) hIdxs
  have hProd : Primrec (fun P : PCPInstance Bool =>
      EncodedInstance.equivProd (km23EncodeInstance P)) :=
    hTrans.pair ((Primrec.const kmQStart).pair ((Primrec.const 0).pair
      (hStates.pair (hAlpha.pair (hHigh.pair hObs)))))
  have hPrim : Primrec km23EncodeInstance := by
    have hInv : Primrec EncodedInstance.equivProd.symm := Primrec.of_equiv_symm
    exact (hInv.comp hProd).of_eq fun P => EncodedInstance.equivProd.left_inv _
  exact hPrim.to_comp

private theorem computablePred_comp {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  rcases hp with ⟨inst, hdec⟩
  let : DecidablePred (fun a => p (f a)) := fun a => inst (f a)
  exact ⟨inferInstance, hdec.comp hf⟩

/-- **Komenda–Masopust (2023), Theorem 19 (`not_tm2Decidable_observationConsistent`):**
observation consistency is undecidable for prefix-closed one-turn deterministic pushdown automata:
no `TM2Decidable` predicate on `EncodedInstance` agrees with `ObservationConsistent` on every valid
one-turn DPDA instance (`doi:10.1109/TAC.2023.3257232`, Theorem 19). -/
theorem not_tm2Decidable_observationConsistent :
    ¬ ∃ p : EncodedInstance → Prop, TM2Decidable p ∧
      ∀ I : EncodedInstance, I.IsValid →
        (p I ↔ ObservationConsistent I.high.toFinset I.observable.toFinset I.language) := by
  rintro ⟨p, hpTM, hagree⟩
  have hpComp : ComputablePred p := computablePred_of_tm2Decidable hpTM
  apply pcp_bool_undecidable
  refine ⟨fun P => ¬ p (km23EncodeInstance P),
    (computablePred_comp hpComp computable_km23EncodeInstance).not, ?_⟩
  intro P hne hall
  dsimp only
  rw [hagree (km23EncodeInstance P) (km23EncodeInstance_isValid P),
    km23_observationConsistent_iff_not_pcp hne hall, not_not]

end KM23Undecidability

/-! ## Section 4: Strict `OC` vs. `MOC` Separations on Prefix-Closed One-Turn Languages -/

section OCvsMOCSeparations

/-- Seven-event alphabet for the solvable-PCP `OC ∧ ¬ MOC` separation (`a, b` high-level;
`i1, i2, #, 0, 1` observable). -/
inductive SolvablePCPEvent : Type
  | a
  | b
  | i1
  | i2
  | hash
  | b0
  | b1
  deriving DecidableEq, Repr

/-- High-level alphabet `Σ_hi = {a, b}` for the solvable-PCP separation. -/
def solvablePCPHigh : Finset SolvablePCPEvent := { .a, .b }

/-- Observable alphabet `Σ_o = {i1, i2, #, 0, 1}` for the solvable-PCP separation. -/
def solvablePCPObs : Finset SolvablePCPEvent := { .i1, .i2, .hash, .b0, .b1 }

/-- Solvable 2-tile binary PCP `[(0, 01), (10, 0)]` (solved by tile sequence `[0, 1]`, yielding
`010 = 010`). -/
def solvablePCPWitness : PCPInstance Bool :=
  [([false], [false, true]), ([true, false], [false])]

/-- Encode a tile index `0 ↦ i1`, `1 ↦ i2`. -/
def solvableIdxEv (i : Fin 2) : SolvablePCPEvent :=
  match i with
  | ⟨0, _⟩ => .i1
  | ⟨1, _⟩ => .i2

/-- Encode a Boolean bit `false ↦ b0`, `true ↦ b1`. -/
def solvableBitEv (b : Bool) : SolvablePCPEvent :=
  if b then .b1 else .b0

/-- Core language `{ a · i_{k_m} ... i_{k_1} · # · u_{k_1} ... u_{k_m} } ∪
{ b · i_{k_m} ... i_{k_1} · # · v_{k_1} ... v_{k_m} }` for `solvablePCPWitness`. -/
def solvablePCPCoreLang : DESLang SolvablePCPEvent :=
  { w | ∃ idxs : List (Fin 2), idxs ≠ [] ∧
      (w = SolvablePCPEvent.a :: idxs.reverse.map solvableIdxEv ++ [.hash] ++
            (idxs.flatMap fun i => (solvablePCPWitness[i.val]'(i.isLt)).1).map solvableBitEv ∨
       w = SolvablePCPEvent.b :: idxs.reverse.map solvableIdxEv ++ [.hash] ++
            (idxs.flatMap fun i => (solvablePCPWitness[i.val]'(i.isLt)).2).map solvableBitEv) }

/-- Prefix-closed one-turn language `L = prefixClosure solvablePCPCoreLang`. -/
def solvablePCPPrefixLang : Language SolvablePCPEvent :=
  prefixClosure solvablePCPCoreLang

/-- **Solvable-PCP `OC` vs. `MOC` Separation Witness (`oc_not_moc_solvable_pcp_witness`):**
1. `solvablePCPWitness = [(0, 01), (10, 0)]` has a PCP solution (`[0, 1]`, matching `010`).
2. `solvablePCPPrefixLang` is prefix-closed and observation consistent (`OC`) with respect to
   `Σ_hi = {a, b}` and `Σ_o = {i1, i2, #, 0, 1}`.
3. `solvablePCPPrefixLang` violates modified observation consistency (`¬ MOC`) at the concrete
   witness `s = [a, i2, i1, #] ∈ L` and `t' = [] ∈ Q(L)`. -/
theorem oc_not_moc_solvable_pcp_witness :
    PCPHasSolution solvablePCPWitness ∧
    IsPrefixClosed solvablePCPPrefixLang ∧
    ObservationConsistent solvablePCPHigh solvablePCPObs solvablePCPPrefixLang ∧
    ([SolvablePCPEvent.a, .i2, .i1, .hash] ∈ solvablePCPPrefixLang ∧
      (∃ u' ∈ solvablePCPPrefixLang, proj solvablePCPHigh u' = []) ∧
      proj (solvablePCPHigh ∩ solvablePCPObs)
        (proj solvablePCPHigh [SolvablePCPEvent.a, .i2, .i1, .hash]) =
        proj (solvablePCPHigh ∩ solvablePCPObs) [] ∧
      ¬ ∃ s' ∈ solvablePCPPrefixLang,
        proj solvablePCPHigh s' = [] ∧
        proj solvablePCPObs s' = proj solvablePCPObs [SolvablePCPEvent.a, .i2, .i1, .hash]) ∧
    ¬ ModifiedObservationConsistent solvablePCPHigh solvablePCPObs solvablePCPPrefixLang := by
  have hsol : PCPHasSolution solvablePCPWitness :=
    ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], by decide, by decide⟩
  have hpc : IsPrefixClosed solvablePCPPrefixLang := isPrefixClosed_prefixClosure _
  have hmemSolA : [SolvablePCPEvent.a, .i2, .i1, .hash, .b0, .b1, .b0] ∈ solvablePCPCoreLang :=
    ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], by decide, Or.inl (by decide)⟩
  have hmemSolB : [SolvablePCPEvent.b, .i2, .i1, .hash, .b0, .b1, .b0] ∈ solvablePCPCoreLang :=
    ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], by decide, Or.inr (by decide)⟩
  have hnilL : ([] : List SolvablePCPEvent) ∈ solvablePCPPrefixLang :=
    ⟨[SolvablePCPEvent.a, .i2, .i1, .hash, .b0, .b1, .b0], hmemSolA⟩
  have haL : [SolvablePCPEvent.a] ∈ solvablePCPPrefixLang :=
    ⟨[.i2, .i1, .hash, .b0, .b1, .b0], hmemSolA⟩
  have hbL : [SolvablePCPEvent.b] ∈ solvablePCPPrefixLang :=
    ⟨[.i2, .i1, .hash, .b0, .b1, .b0], hmemSolB⟩
  have hsL : [SolvablePCPEvent.a, .i2, .i1, .hash] ∈ solvablePCPPrefixLang :=
    ⟨[.b0, .b1, .b0], hmemSolA⟩
  have hproj_tail : ∀ (u : List SolvablePCPEvent),
      (∀ e ∈ u, e ≠ .a ∧ e ≠ .b) → proj solvablePCPHigh u = [] := by
    intro u hu
    induction u with
    | nil => rfl
    | cons x tl ih =>
      have hx := hu x List.mem_cons_self
      have hnot : x ∉ solvablePCPHigh := by
        simp only [solvablePCPHigh, Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h) <;> [exact hx.1 h; exact hx.2 h]
      rw [proj_cons]
      simp only [hnot, ↓reduceIte]
      exact ih (fun e he => hu e (List.mem_cons_of_mem x he))
  have hcore_head : ∀ w ∈ solvablePCPCoreLang,
      ∃ tl, (w = .a :: tl ∨ w = .b :: tl) ∧ ∀ e ∈ tl, e ≠ .a ∧ e ≠ .b := by
    rintro w ⟨idxs, _, hw⟩
    have hidx : ∀ e ∈ idxs.reverse.map solvableIdxEv, e ≠ .a ∧ e ≠ .b := by
      intro e he; rcases List.mem_map.mp he with ⟨i, _, rfl⟩
      match i with
      | ⟨0, _⟩ => simp [solvableIdxEv]
      | ⟨1, _⟩ => simp [solvableIdxEv]
    have hbit : ∀ l : List Bool, ∀ e ∈ l.map solvableBitEv, e ≠ .a ∧ e ≠ .b := by
      intro l e he; rcases List.mem_map.mp he with ⟨b, _, rfl⟩
      cases b <;> simp [solvableBitEv]
    rcases hw with rfl | rfl
    · refine ⟨idxs.reverse.map solvableIdxEv ++ [.hash] ++
          (idxs.flatMap fun i => (solvablePCPWitness[i.val]'(i.isLt)).1).map solvableBitEv,
        Or.inl (by simp [List.append_assoc]), ?_⟩
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (h | rfl) | h
      · exact hidx e h
      · decide
      · exact hbit _ e h
    · refine ⟨idxs.reverse.map solvableIdxEv ++ [.hash] ++
          (idxs.flatMap fun i => (solvablePCPWitness[i.val]'(i.isLt)).2).map solvableBitEv,
        Or.inr (by simp [List.append_assoc]), ?_⟩
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with (h | rfl) | h
      · exact hidx e h
      · decide
      · exact hbit _ e h
  have hproj_class : ∀ u ∈ solvablePCPPrefixLang,
      (u = [] ∧ proj solvablePCPHigh u = []) ∨
      proj solvablePCPHigh u = [.a] ∨ proj solvablePCPHigh u = [.b] := by
    rintro u ⟨v, hv⟩
    rcases hcore_head (u ++ v) hv with ⟨tl, hhd, htl⟩
    cases u with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons x u' =>
      have hu' : ∀ e ∈ u', e ≠ .a ∧ e ≠ .b := fun e he => by
        rcases hhd with h | h <;>
        (simp only [List.cons_append, List.cons.injEq] at h
         exact htl e (by rw [← h.2]; exact List.mem_append_left v he))
      rcases hhd with h | h
      · simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, _⟩
        right; left
        have haMem : SolvablePCPEvent.a ∈ solvablePCPHigh := by decide
        rw [proj_cons]; simp only [haMem, ↓reduceIte, hproj_tail u' hu']
      · simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, _⟩
        right; right
        have hbMem : SolvablePCPEvent.b ∈ solvablePCPHigh := by decide
        rw [proj_cons]; simp only [hbMem, ↓reduceIte, hproj_tail u' hu']
  have hOC : ObservationConsistent solvablePCPHigh solvablePCPObs solvablePCPPrefixLang := by
    rintro t t' ⟨u, huL, rfl⟩ ⟨u', hu'L, rfl⟩ _
    have hrep : ∀ x ∈ solvablePCPPrefixLang,
        ∃ s ∈ solvablePCPPrefixLang, proj solvablePCPHigh s = proj solvablePCPHigh x ∧
          proj solvablePCPObs s = [] := by
      intro x hx
      rcases hproj_class x hx with ⟨_, h0⟩ | h1 | h2
      · exact ⟨[], hnilL, h0.symm, rfl⟩
      · exact ⟨[.a], haL, h1.symm, rfl⟩
      · exact ⟨[.b], hbL, h2.symm, rfl⟩
    rcases hrep u huL with ⟨s, hsL', hsHi, hsO⟩
    rcases hrep u' hu'L with ⟨s', hs'L', hs'Hi, hs'O⟩
    exact ⟨s, hsL', s', hs'L', hsHi, hs'Hi, hsO.trans hs'O.symm⟩
  have hnoS' : ¬ ∃ s' ∈ solvablePCPPrefixLang,
      proj solvablePCPHigh s' = [] ∧
      proj solvablePCPObs s' = proj solvablePCPObs [SolvablePCPEvent.a, .i2, .i1, .hash] := by
    rintro ⟨s', hs'L, hs'Hi, hs'O⟩
    rcases hproj_class s' hs'L with ⟨rfl, _⟩ | h1 | h2
    · exact (by decide : proj solvablePCPObs [] ≠
        proj solvablePCPObs [SolvablePCPEvent.a, .i2, .i1, .hash]) hs'O
    · rw [h1] at hs'Hi; cases hs'Hi
    · rw [h2] at hs'Hi; cases hs'Hi
  have hNotMOC : ¬ ModifiedObservationConsistent solvablePCPHigh solvablePCPObs
      solvablePCPPrefixLang := by
    intro hMOC
    rcases hMOC [SolvablePCPEvent.a, .i2, .i1, .hash] hsL [] ⟨[], hnilL, rfl⟩ (by decide) with
      ⟨s', hs'L, hs'Hi, hs'O⟩
    exact hnoS' ⟨s', hs'L, hs'Hi, hs'O.symm⟩
  exact ⟨hsol, hpc, hOC, ⟨hsL, ⟨[], hnilL, rfl⟩, by decide, hnoS'⟩, hNotMOC⟩

/-- Unsolvable 2-tile binary PCP `[(0, 01), (1, 01)]` (every tile has `|uᵢ| = 1 < 2 = |vᵢ|`). -/
def km23UnsolvablePCP : PCPInstance Bool :=
  [([false], [false, true]), ([true], [false, true])]

/-- **Komenda–Masopust (2023) Appendix E `OC ∧ ¬ MOC` Separation on an Unsolvable PCP:**
on `km23UnsolvablePCP = [(0, 01), (1, 01)]`, the compiled 1-turn DPDA `I = km23EncodeInstance P`
is valid (`I.IsValid`) and satisfies `ObservationConsistent` (because `P` has no PCP solution),
yet violates `ModifiedObservationConsistent` at `s = [kmIdx 1, kmDollarB, kmBit true]` and
`t' = [kmIdx 1, kmBit true, kmAtA]`. This rigorously isolates why Theorem 19 establishes
undecidability of `OC` rather than `MOC` on the prefix-closed Appendix E reduction language. -/
theorem km23_appendixE_oc_not_moc_unsolvable_pcp :
    ¬ PCPHasSolution km23UnsolvablePCP ∧
    (km23EncodeInstance km23UnsolvablePCP).IsValid ∧
    ObservationConsistent (km23EncodeInstance km23UnsolvablePCP).high.toFinset
      (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
      (km23EncodeInstance km23UnsolvablePCP).language ∧
    ¬ ModifiedObservationConsistent (km23EncodeInstance km23UnsolvablePCP).high.toFinset
      (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
      (km23EncodeInstance km23UnsolvablePCP).language := by
  have hnoSol : ¬ PCPHasSolution km23UnsolvablePCP := by
    rintro ⟨idxs, hne, heq⟩
    have hlen1 : ∀ l : List (Fin km23UnsolvablePCP.length),
        (l.map fun i => (km23UnsolvablePCP.get i).1).flatten.length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons i tl ih =>
        have hi : (km23UnsolvablePCP.get i).1.length = 1 := by
          match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, hi, ih]
        omega
    have hlen2 : ∀ l : List (Fin km23UnsolvablePCP.length),
        (l.map fun i => (km23UnsolvablePCP.get i).2).flatten.length = 2 * l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons i tl ih =>
        have hi : (km23UnsolvablePCP.get i).2.length = 2 := by
          match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, hi, ih]
        omega
    have hlenEq := congrArg List.length heq
    unfold pcpTop pcpBot at hlenEq
    rw [hlen1 idxs, hlen2 idxs] at hlenEq
    have hpos : 0 < idxs.length := List.length_pos_of_ne_nil hne
    omega
  have hneP : km23UnsolvablePCP ≠ [] := by decide
  have hallP : km23UnsolvablePCP.AllNonempty := by
    intro p hp
    simp only [km23UnsolvablePCP, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  have hval : (km23EncodeInstance km23UnsolvablePCP).IsValid :=
    km23EncodeInstance_isValid km23UnsolvablePCP
  have hOC : ObservationConsistent (km23EncodeInstance km23UnsolvablePCP).high.toFinset
      (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
      (km23EncodeInstance km23UnsolvablePCP).language :=
    (km23_observationConsistent_iff_not_pcp hneP hallP).mpr hnoSol
  have hNotMOC : ¬ ModifiedObservationConsistent
      (km23EncodeInstance km23UnsolvablePCP).high.toFinset
      (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
      (km23EncodeInstance km23UnsolvablePCP).language := by
    intro hMOC
    rw [km23EncodeInstance_language_eq hneP hallP] at hMOC
    let s : List ℕ := [7, 3, 1]
    let t' : List ℕ := [7, 1, 4]
    have hsL : s ∈ prefixClosure (km23CoreLang km23UnsolvablePCP) :=
      ⟨[0, 5], ⟨[1], by decide, fun i hi => by simp at hi; subst hi; decide, Or.inr (by decide)⟩⟩
    have hu'L : [7, 2, 1, 4] ∈ prefixClosure (km23CoreLang km23UnsolvablePCP) :=
      subset_prefixClosure _
        ⟨[1], by decide, fun i hi => by simp at hi; subst hi; decide, Or.inl (by decide)⟩
    have ht' : ∃ u' ∈ prefixClosure (km23CoreLang km23UnsolvablePCP),
        proj (km23EncodeInstance km23UnsolvablePCP).high.toFinset u' = t' :=
      ⟨[7, 2, 1, 4], hu'L, by decide⟩
    have hagree :
        proj ((km23EncodeInstance km23UnsolvablePCP).high.toFinset ∩
              (km23EncodeInstance km23UnsolvablePCP).observable.toFinset)
          (proj (km23EncodeInstance km23UnsolvablePCP).high.toFinset s) =
        proj ((km23EncodeInstance km23UnsolvablePCP).high.toFinset ∩
              (km23EncodeInstance km23UnsolvablePCP).observable.toFinset) t' := by
      decide
    rcases hMOC s hsL t' ht' hagree with ⟨s', hs'L, hs'Hi, hs'O⟩
    have hatMem : (4 : ℕ) ∈ s' := by
      have hmem : (4 : ℕ) ∈ proj (km23EncodeInstance km23UnsolvablePCP).high.toFinset s' := by
        rw [hs'Hi]; decide
      exact (List.mem_filter.mp hmem).1
    rcases (km23_prefix_at_or_hash km23UnsolvablePCP hs'L).1 hatMem with ⟨idxs, _, hlt, rfl⟩
    have h3in : (3 : ℕ) ∈ proj (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
        (km23WordA km23UnsolvablePCP idxs) := by
      rw [← hs'O]; decide
    have h3inW : (3 : ℕ) ∈ km23WordA km23UnsolvablePCP idxs := (List.mem_filter.mp h3in).1
    rw [km23WordA, List.mem_append] at h3inW
    rcases h3inW with h1 | h2
    · exact ((km23_word_no_at_hash_before_end km23UnsolvablePCP idxs).1 3 h1).2.2 rfl
    · simp at h2
  exact ⟨hnoSol, hval, hOC, hNotMOC⟩

end OCvsMOCSeparations

/-! ## Section 5: Cross-Domain Automata Bridges, Master Atlas, & Isolated Peano Capstone -/

section BridgesAndAtlas

/-- **Tsitsiklis (1989) `FinDFA` → Rabin (1963) Isolated-Cutpoint PFA Bridge:**
every finite-state complete DFA `D : FinDFA Γ` (in particular every component automaton in the
Tsitsiklis 1989 / Kozen 1977 `PSPACE`-hardness reduction) is realized by a finite-state
probabilistic automaton (`Rabin63ProbAutomataCore.PFA`) with isolated cut-point `λ = 1/2` and
isolation radius `δ = 1/2`. -/
theorem finDFA_has_isolated_pfa {Γ : Type} (D : FinDFA Γ) :
    ∃ (n : ℕ) (A : PNP.Rabin63ProbAutomataCore.PFA n Γ),
      PNP.Rabin63ProbAutomataCore.IsIsolatedCutPoint A (1 / 2) (1 / 2) ∧
      PNP.Rabin63ProbAutomataCore.cutPointLang A (1 / 2) = { w | D.accepts w = true } := by
  let M : DFA Γ (Fin D.numStates) :=
    { step := D.step, start := D.start, accept := { q | D.accept q = true } }
  have hEval : ∀ q w, M.evalFrom q w = D.evalFrom q w := by
    intro q w
    induction w generalizing q with
    | nil => rfl
    | cons a tl ih => exact ih (D.step q a)
  have hReg : Language.IsRegular (show Language Γ from { w | D.accepts w = true }) := by
    refine ⟨Fin D.numStates, inferInstance, M, ?_⟩
    ext w
    change M.evalFrom M.start w ∈ M.accept ↔ D.accepts w = true
    rw [hEval D.start w]
    rfl
  exact PNP.Rabin63ProbAutomataCore.regular_has_isolated_pfa hReg

/-- **Supervisory Control of Discrete-Event Systems Master Atlas (Unconditional, Peano-Free):**
unifies all six primary literature results across our four-module supervisory control stack with
live cross-domain automata bridges (`Knuth65LRkDPDAEquivalenceTheorem`,
`Minsky61PostTagUndecidabilityTheorem`, `Rabin63ProbAutomataCore`) and all four unconditional
complexity/proof-complexity barriers (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`).
Honestly scoped: formal-language and discrete-event supervisory control undecidability and
PSPACE-hardness results are orthogonal to `P vs. NP`. -/
theorem supervisory_des_observation_consistency_master_atlas :
    -- (1) Ramadge–Wonham (1987): Controllability, supervisor existence, & supremal `supC`
    ((∀ {α : Type} {L K : DESLang α} {Euc : Set α},
        K ⊆ L → K.Nonempty →
          ((∃ S : Supervisor α Euc, closedLoopLang L S = K) ↔
            IsPrefixClosed K ∧ IsControllable L Euc K)) ∧
      (∀ {α : Type} (L : DESLang α) (Euc : Set α) (K : DESLang α),
        supC L Euc K ⊆ K ∧
        IsControllable L Euc (supC L Euc K) ∧
        (∀ M : DESLang α, M ⊆ K → IsControllable L Euc M → M ⊆ supC L Euc K))) ∧
    -- (2) Lin–Wonham (1988) & Tsitsiklis (1989): Observability, `Normal ⊊ Observable`,
    --     non-existence of `supO`, & PSPACE-hardness via DFA intersection non-emptiness
    ((IsPrefixClosed lwSubK₁ ∧ IsControllable lwPlantL lwUnctrl lwSubK₁ ∧
      IsObservable lwPlantL lwUnctrl lwObs lwSubK₁ ∧ ¬ IsNormal lwPlantL lwObs lwSubK₁) ∧
     (¬ ∃ S : DESLang LWEvent, S ⊆ lwSpecK ∧ IsObservable lwPlantL lwUnctrl lwObs S ∧
        ∀ M, M ⊆ lwSpecK → IsPrefixClosed M → IsControllable lwPlantL lwUnctrl M →
          IsObservable lwPlantL lwUnctrl lwObs M → M ⊆ S) ∧
     (∀ (M : SpaceBoundedTM) (s : ℕ) (hs : 0 < s) (x : List (Fin M.tapeSize)),
        AcceptsInSpace M s hs x ↔
          ∃ f : PartialObsSupervisor
            (TsEvent (TraceSym M) (kozenDFAs M s hs x).length)
            (tsUnctrl (TraceSym M) (kozenDFAs M s hs x).length)
            (tsObs (TraceSym M) (kozenDFAs M s hs x).length),
            IsNonblocking (tsPlantL (kozenDFAs M s hs x).length)
              (tsPlantLm (kozenDFAs M s hs x).length) f.toSupervisor ∧
            closedLoopLang (tsPlantL (kozenDFAs M s hs x).length) f.toSupervisor ⊆
              tsSpecE (kozenDFAs M s hs x))) ∧
    -- (3) Rudie–Wonham (1992) & Tripakis (2004): Decentralized co-observability & regular
    --     PCP undecidability of joint observability and nonblocking decentralized control
    ((IsCoObservable coObsPlantL coObsCtrl coObsObs coObsSpecK ∧
      ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 0) coObsSpecK ∧
      ¬ IsObservable coObsPlantL (systemUnctrl coObsCtrl) (coObsObs 1) coObsSpecK) ∧
     (¬ ComputablePred TripakisJointObs) ∧
     (¬ ComputablePred (fun P : PCPInstance Bool =>
        ∃ fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs,
          IsNonblocking (tripPlantL P) (tripPlantLm P) (conjSupervisor fam) ∧
          closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P))) ∧
    -- (4) Komenda–Masopust (2023): 1-Turn DPDA `OC` undecidability & strict `OC` vs. `MOC`
    --     separations (Example 1, solvable PCP witness, and Appendix E unsolvable PCP witness)
    ((¬ ∃ p : EncodedInstance → Prop, TM2Decidable p ∧
        ∀ I : EncodedInstance, I.IsValid →
          (p I ↔ ObservationConsistent I.high.toFinset I.observable.toFinset I.language)) ∧
     (ObservationConsistent km23Ex1High km23Ex1Obs km23Ex1Plant ∧
      ¬ ModifiedObservationConsistent km23Ex1High km23Ex1Obs km23Ex1Plant) ∧
     (PCPHasSolution solvablePCPWitness ∧
      ObservationConsistent solvablePCPHigh solvablePCPObs solvablePCPPrefixLang ∧
      ¬ ModifiedObservationConsistent solvablePCPHigh solvablePCPObs solvablePCPPrefixLang) ∧
     (¬ PCPHasSolution km23UnsolvablePCP ∧
      ObservationConsistent (km23EncodeInstance km23UnsolvablePCP).high.toFinset
        (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
        (km23EncodeInstance km23UnsolvablePCP).language ∧
      ¬ ModifiedObservationConsistent (km23EncodeInstance km23UnsolvablePCP).high.toFinset
        (km23EncodeInstance km23UnsolvablePCP).observable.toFinset
        (km23EncodeInstance km23UnsolvablePCP).language)) ∧
    -- (5) Live cross-domain automata bridges: Knuth (1965) LR(1) = DCFL, Minsky (1961) 2-Tag,
    --     and Rabin (1963) isolated-cutpoint PFAs for Tsitsiklis's DFAs
    ((∀ {T : Type} [Fintype T] [DecidableEq T] {L : Set (List T)},
        PNP.Knuth65LRkDPDAHelpers.IsLR1Language L ↔
          PNP.Knuth65LRkDPDAHelpers.IsDCFL L) ∧
     (REPred PNP.Minsky61.TwoTagHalting ∧ ¬ ComputablePred PNP.Minsky61.TwoTagHalting) ∧
     (∀ {Γ : Type} (D : FinDFA Γ),
        ∃ (n : ℕ) (A : PNP.Rabin63ProbAutomataCore.PFA n Γ),
          PNP.Rabin63ProbAutomataCore.IsIsolatedCutPoint A (1 / 2) (1 / 2) ∧
          PNP.Rabin63ProbAutomataCore.cutPointLang A (1 / 2) = { w | D.accepts w = true })) ∧
    -- (6) All four unconditional classical & proof-complexity barriers (live repo declarations)
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat} (_ : cVar ≠ xVar) (_ : cVar ≠ wVar) (_ : xVar ≠ wVar)
        {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : List Bool → Bool) (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
        fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
        (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
        (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
        (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
        (∀ n, 1 ≤ s n) →
        (∀ n (x : List Bool),
          PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
            (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
        PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
        IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
          [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
          [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
          [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  have hLW := lw88_normal_strict_subset_observable_and_no_supO
  have hEx1 := km23_example1_oc_not_moc_and_supN_gap
  have hSolSep := oc_not_moc_solvable_pcp_witness
  have hAppE := km23_appendixE_oc_not_moc_unsolvable_pcp
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hV := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  refine ⟨⟨fun hsub hne => rw87_supervisor_existence_prefixClosed hsub hne,
      fun L Euc K => ⟨supC_subset L Euc K, supC_controllable L Euc K,
        fun _ hsub hc => subset_supC hsub hc⟩⟩,
    ⟨hLW.1, hLW.2.2.2.1,
      fun M s hs x => (tsitsiklis89_pspace_hardness_po_supervisor M s hs x).1⟩,
    ⟨rw92_two_agent_strictly_stronger_than_single_agent,
      tripakis04_regular_joint_observability_undecidable,
      tripakis04_regular_decentralized_control_undecidable⟩,
    ⟨not_tm2Decidable_observationConsistent,
      ⟨hEx1.2.1, hEx1.2.2.1⟩,
      ⟨hSolSep.1, hSolSep.2.2.1, hSolSep.2.2.2.2⟩,
      ⟨hAppE.1, hAppE.2.2.1, hAppE.2.2.2⟩⟩,
    ⟨fun {_} _ _ {_} => PNP.Knuth65LRkDPDAEquivalenceTheorem.knuth65_lr1_eq_dcfl,
      ⟨PNP.Minsky61.minsky61_counter_and_post_tag_main.2.2.2.1.1,
       PNP.Minsky61.minsky61_counter_and_post_tag_main.2.2.2.1.2.2⟩,
      fun D => finDFA_has_isolated_pfa D⟩,
    ⟨h3b.1.1,
      fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      fun {_ _ _} hcx hcw hxw {_ _} hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hne hse hsp hfe hRes =>
        PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
          hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hne hse hsp hfe hRes,
      ⟨hV.1.2.2.2.1, hV.1.2.2.2.2.2⟩⟩⟩

/-- **Isolated Peano-Consistency Grand Barrier Capstone
(`supervisory_des_grand_barrier_peano_capstone`):**
isolated single declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
pairing the unconditional `not_tm2Decidable_observationConsistent` theorem and
`tripakis04_regular_decentralized_control_undecidable` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem supervisory_des_grand_barrier_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (¬ ∃ p : EncodedInstance → Prop, TM2Decidable p ∧
      ∀ I : EncodedInstance, I.IsValid →
        (p I ↔ ObservationConsistent I.high.toFinset I.observable.toFinset I.language)) ∧
    (¬ ComputablePred (fun P : PCPInstance Bool =>
      ∃ fam : DecentSupervisorFam 2 TripEvent tripCtrl tripObs,
        IsNonblocking (tripPlantL P) (tripPlantLm P) (conjSupervisor fam) ∧
        closedLoopLang (tripPlantL P) (conjSupervisor fam) ⊆ tripSpecE P)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
       PNP.CircuitClosureOracle.bstar q) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬ PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
        (PNP.ConstructiveKarpLipton.evalTable n
          (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) := by
  have hGB := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  exact ⟨not_tm2Decidable_observationConsistent,
    tripakis04_regular_decentralized_control_undecidable,
    ⟨hGB.1.1.1, hGB.1.1.2.2.2.2.2.1, hGB.1.1.2.2.2.2.2.2⟩,
    h3p.2.2.2.2⟩

end BridgesAndAtlas

end PNP.KomendaMasopustObservationConsistencyAtlas
