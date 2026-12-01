/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0ToVNLCounting

/-!
# Immerman–Szelepcsényi Inductive Counting Inside `VNL` (`coSTCONN` & Complement Closure)

This module mechanizes the Immerman (1988) and Szelepcsényi (1988) inductive-counting theorem inside
the two-sorted bounded-arithmetic theory `VNL = V⁰ + CONN` following Cook and Nguyen (2010,
Chapter IX, §3, *Logical Foundations of Proof Complexity*, Cambridge University Press).

**Prior-art context:** In first-order descriptive complexity, `PierreSenellart/descriptive-complexity`
(`ImmermanSzelepcsenyi.lean`) mechanizes the Immerman–Szelepcsényi theorem for first-order
transitive-closure logic `FO(TC)`. The present module instead formalizes Cook and Nguyen's
proof-theoretic counterpart inside the two-sorted sequent calculus `VNL` (`VNLProof`) over `V⁰`:

1. **Arbitrary-Source Layered BFS Reachability (`bfsReachForm`, `vnl_proves_bfs_reach`):**
   Derives inside `VNL` (under `sTerm < aTerm`) the `(a + 1) × a` BFS reachability matrix `R(d, v)`
   starting from arbitrary source `sTerm < aTerm`, with `V⁰` base, step, and monotone-persistence
   rules.
2. **Batched Inductive Counting (`indCountForm`, `vnl_proves_ind_count`):**
   Derives inside `VNL` the `(a + 1) × (a + 1) × (a + 1)` inductive counting table `N(d, i, c)`
   certifying `N_d = |{v < a | R(d, v)}|` across all depths `0 ≤ d ≤ a` simultaneously via a single
   layered-DAG `CONN` evaluation.
3. **`V⁰` Pigeonhole & Fixed-Point Closure (`v0_immerman_szelepcsenyi_pigeonhole`, `v0_bfsReach_fixedPoint`):**
   Proves inside `V⁰` that `N_0 = 1`, `N_d ≤ N_{d+1}`, `N_d = N_{d+1} → R(d + 1, ·) = R(d, ·)`, and
   `N_a ≤ a`, whence `∃ d < a, N_d = N_{d+1}` by bounded `Σ^B_0`-induction pigeonhole, yielding
   explicit edge-closure `∀ u < a, ∀ v < a, R(a, u) → E(u, v) → R(a, v)`.

Certificate packaging (`reachCertForm`, `nonReachCertForm`), `V⁰` arbitrary-length path refutation,
`vnl_proves_immerman_szelepcsenyi`, and negation closure of `ProvablyDefinesLangCN` follow in
`PNP.VNLImmermanSzelepcsenyi`.

All definitions and proof constructors are computable.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Arbitrary-Source Layered BFS Reachability (`VNL`) -/

/-- Row-shift index identity `d * W + v + W = (d + 1) * W + v`. -/
theorem shift_row_idx (d W v : Nat) : d * W + v + W = (d + 1) * W + v := by
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Rectangular flat-index bound: `d < L` and `v < W` imply `d * W + v < L * W`. -/
theorem rect_idx_lt {d L v W : Nat} (hd : d < L) (hv : v < W) : d * W + v < L * W := by
  have hm := Nat.mul_le_mul_right W (show d + 1 ≤ L by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm; omega
private theorem sat_lt_le {x y : NumTerm} {ρ L}
    (h : satArithAtomP ρ L (.lt x y)) : satArithAtomP ρ L (.le x y) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at *; exact Nat.le_of_lt h
private theorem sat_lt_add_one {x y : NumTerm} {ρ L}
    (h : satArithAtomP ρ L (.lt x y)) : satArithAtomP ρ L (.lt x (.add y .one)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at *; exact Nat.lt_succ_of_lt h
private theorem sat_add_one_lt_add_one {x y : NumTerm} {ρ L}
    (h : satArithAtomP ρ L (.lt x y)) : satArithAtomP ρ L (.lt (.add x .one) (.add y .one)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at *; exact Nat.succ_lt_succ h
private theorem sat_lt_of_add_one_le {x y : NumTerm} {ρ L}
    (h : satArithAtomP ρ L (.le (.add x .one) y)) : satArithAtomP ρ L (.lt x y) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at *; exact h
private theorem sat_lt_trans_add_one {x z y : NumTerm} {ρ L}
    (h1 : satArithAtomP ρ L (.lt x (.add z .one))) (h2 : satArithAtomP ρ L (.lt z y)) :
    satArithAtomP ρ L (.lt x (.add y .one)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
private theorem sat_succ_lt_trans_add_one {x z y : NumTerm} {ρ L}
    (h1 : satArithAtomP ρ L (.lt x (.add z .one))) (h2 : satArithAtomP ρ L (.lt z y)) :
    satArithAtomP ρ L (.lt (.add x .one) (.add y .one)) := by
  dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega
private def v0Ax (φ : SigmaB0Form) {Γ Δ : List SigmaB0Form}
    (h1 : φ ∈ Γ := by v0m) (h2 : φ ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0W (.ax φ) (fun _ h => List.mem_singleton.mp h ▸ h1) (fun _ h => List.mem_singleton.mp h ▸ h2)
private abbrev v0Wm {Γ Δ Γ' Δ' : List SigmaB0Form} (π : V0ExtProof Γ Δ)
    (h1 : ∀ φ ∈ Γ, φ ∈ Γ' := by v0m) (h2 : ∀ ψ ∈ Δ, ψ ∈ Δ' := by v0m) : V0ExtProof Γ' Δ' :=
  v0W π h1 h2
private abbrev v0EqRefl (x : NumTerm) {Γ Δ : List SigmaB0Form}
    (h : .eq x x ∈ Δ := by v0m) : V0ExtProof Γ Δ :=
  v0ATrue (.eq x x) rfl (fun _ _ => rfl) h
private abbrev c1a1 (a b : SigmaB0Form) {Γ Δ : List SigmaB0Form}
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b)
    (k : V0ExtProof (b :: Γ) Δ) (hma : a ∈ Γ := by v0m)
    (ha : a.isArithAtom = true := by rfl) (hb : b.isArithAtom = true := by rfl) : V0ExtProof Γ Δ :=
  v0Cut1 b (v0A1 a b ha hb h hma List.mem_cons_self) k
private abbrev c1a2 (a b c : SigmaB0Form) {Γ Δ : List SigmaB0Form}
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b → satArithAtomP ρ L c)
    (k : V0ExtProof (c :: Γ) Δ) (hma : a ∈ Γ := by v0m) (hmb : b ∈ Γ := by v0m)
    (ha : a.isArithAtom = true := by rfl) (hb : b.isArithAtom = true := by rfl)
    (hc : c.isArithAtom = true := by rfl) : V0ExtProof Γ Δ :=
  v0Cut1 c (v0A2 a b c ha hb hc h hma hmb List.mem_cons_self) k
private abbrev c1w {Γ₁ Δ Γ₂ : List SigmaB0Form} {φ : SigmaB0Form} (π : V0ExtProof Γ₁ [φ])
    (k : V0ExtProof (φ :: Γ₂) Δ) (h1 : ∀ ψ ∈ Γ₁, ψ ∈ Γ₂ := by v0m) : V0ExtProof Γ₂ Δ :=
  v0Cut1 φ (v0W π h1 (fun _ h => List.mem_singleton.mp h ▸ List.mem_cons_self)) k
local macro "v0so" : tactic => `(tactic| (dsimp only [satArithAtomP, NumTerm.evalLen] at *; omega))
local syntax "v0so1 " ident : tactic
local macro_rules
  | `(tactic| v0so1 $x:ident) => `(tactic| (dsimp only [satArithAtomP, $x:term, NumTerm.evalLen] at *; omega))
local syntax "v0so2 " ident ident : tactic
local macro_rules
  | `(tactic| v0so2 $x:ident $y:ident) =>
    `(tactic| (dsimp only [satArithAtomP, $x:term, $y:term, NumTerm.evalLen] at *; omega))
local macro "v0es" : tactic => `(tactic| dsimp only [evalSub, NumTerm.evalLen])
local macro "v0z" : term => `(by dsimp +zetaDelta only []; omega)
private abbrev andR' {Γ Δ φ ψ} (h1 : V0ExtProof Γ (φ :: Δ)) (h2 : V0ExtProof Γ (ψ :: Δ)) :
    V0ExtProof Γ (.and φ ψ :: Δ) := .andR φ ψ h1 h2
private abbrev orR1' {Γ Δ φ ψ} (h : V0ExtProof Γ (φ :: Δ)) : V0ExtProof Γ (.or φ ψ :: Δ) := .orR₁ φ ψ h
private abbrev orR2' {Γ Δ φ ψ} (h : V0ExtProof Γ (ψ :: Δ)) : V0ExtProof Γ (.or φ ψ :: Δ) := .orR₂ φ ψ h
private abbrev orL' {Γ Δ φ ψ} (h1 : V0ExtProof (φ :: Γ) Δ) (h2 : V0ExtProof (ψ :: Γ) Δ) :
    V0ExtProof (.or φ ψ :: Γ) Δ := .orL φ ψ h1 h2
private abbrev andL' {Γ Δ φ ψ} (h : V0ExtProof (φ :: ψ :: Γ) Δ) :
    V0ExtProof (.and φ ψ :: Γ) Δ := v0AndL φ ψ h
private abbrev impR' {Γ Δ φ ψ} (h : V0ExtProof (φ :: Γ) (ψ :: Δ)) :
    V0ExtProof Γ (φ.imp ψ :: Δ) := v0ImpR φ ψ h
private abbrev swapL' {Γ Δ φ ψ} (h : V0ExtProof (φ :: ψ :: Γ) Δ) :
    V0ExtProof (ψ :: φ :: Γ) Δ := v0SwapL φ ψ h
private def v0CutEM {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (k : V0ExtProof (.or φ (.neg φ) :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.or φ (.neg φ)) (v0Wm (buildV0ExtTT (v0EnvOf [φ]) 1 [] [.or (.atom 0) (.neg (.atom 0))] rfl)) k
private def v0BotPair {Γ Δ : List SigmaB0Form} (φ : SigmaB0Form)
    (h1 : φ ∈ Γ := by v0m) (h2 : .neg φ ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0W (buildV0ExtTT (v0EnvOf [φ]) 1 [.atom 0, .neg (.atom 0)] [] rfl)
    (fun _ h => by rcases List.mem_cons.mp h with rfl | h'; exact h1; rw [List.mem_singleton.mp h']; exact h2) (by v0m)
private def v0CutLtLe (x y : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.le x y :: Γ) Δ) (hx : .lt x y ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0Cut1 (.le x y) (v0A1 (.lt x y) (.le x y) rfl rfl (fun _ _ h => sat_lt_le h) hx List.mem_cons_self) k
private def v0CutLtAddOne (x y : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt x (.add y .one) :: Γ) Δ) (hx : .lt x y ∈ Γ := by v0m) :
    V0ExtProof Γ Δ :=
  v0Cut1 (.lt x (.add y .one)) (v0A1 (.lt x y) (.lt x (.add y .one)) rfl rfl
      (fun _ _ h => sat_lt_add_one h) hx List.mem_cons_self) k
private def v0CutSuccLtSucc (x y : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt (.add x .one) (.add y .one) :: Γ) Δ) (hx : .lt x y ∈ Γ := by v0m) :
    V0ExtProof Γ Δ :=
  v0Cut1 (.lt (.add x .one) (.add y .one)) (v0A1 (.lt x y) (.lt (.add x .one) (.add y .one)) rfl rfl
      (fun _ _ h => sat_add_one_lt_add_one h) hx List.mem_cons_self) k
private def v0CutLtOfSuccLe (x y : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt x y :: Γ) Δ) (hx : .le (.add x .one) y ∈ Γ := by v0m) :
    V0ExtProof Γ Δ :=
  v0Cut1 (.lt x y) (v0A1 (.le (.add x .one) y) (.lt x y) rfl rfl
      (fun _ _ h => sat_lt_of_add_one_le h) hx List.mem_cons_self) k
private def v0CutLtTransAddOne (x z y : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt x (.add y .one) :: Γ) Δ)
    (h1 : .lt x (.add z .one) ∈ Γ := by v0m) (h2 : .lt z y ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0Cut1 (.lt x (.add y .one)) (v0A2 (.lt x (.add z .one)) (.lt z y) (.lt x (.add y .one)) rfl rfl rfl
      (fun _ _ ha hb => sat_lt_trans_add_one ha hb) h1 h2 List.mem_cons_self) k
private def v0CutSuccLtTransAddOne (x z y : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt (.add x .one) (.add y .one) :: Γ) Δ)
    (h1 : .lt x (.add z .one) ∈ Γ := by v0m) (h2 : .lt z y ∈ Γ := by v0m) : V0ExtProof Γ Δ :=
  v0Cut1 (.lt (.add x .one) (.add y .one))
    (v0A2 (.lt x (.add z .one)) (.lt z y) (.lt (.add x .one) (.add y .one)) rfl rfl rfl
      (fun _ _ ha hb => sat_succ_lt_trans_add_one ha hb) h1 h2 List.mem_cons_self) k
private def v0CutLeRefl (x : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.le x x :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.le x x) (v0ATrue (.le x x) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self) k
private def v0CutZeroLtAddOne (x : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt .zero (.add x .one) :: Γ) Δ) : V0ExtProof Γ Δ :=
  v0Cut1 (.lt .zero (.add x .one)) (v0ATrue (.lt .zero (.add x .one)) rfl
      (fun _ _ => by dsimp only [satArithAtomP, NumTerm.evalLen]; exact Nat.succ_pos _)
      List.mem_cons_self) k
private def v0CutPairLtSq (d x a : NumTerm) {Γ Δ : List SigmaB0Form}
    (k : V0ExtProof (.lt (.add (.mul d (.add a .one)) x) (.mul (.add a .one) (.add a .one)) :: Γ) Δ)
    (h1 : .lt d (.add a .one) ∈ Γ := by v0m) (h2 : .lt x (.add a .one) ∈ Γ := by v0m) :
    V0ExtProof Γ Δ :=
  v0Cut1 _ (v0A2 (.lt d (.add a .one)) (.lt x (.add a .one))
      (.lt (.add (.mul d (.add a .one)) x) (.mul (.add a .one) (.add a .one)))
      rfl rfl rfl (fun _ _ => pair_lt_sq) h1 h2 List.mem_cons_self) k
private theorem evalSub_upd1_id {v : Nat} {t u : NumTerm} (h : u.maxVar < v) :
    ∀ ρ L, evalSub (updateEnv NumTerm.var v t) ρ L u = evalSub NumTerm.var ρ L u := fun ρ L => by
  rw [evalSub_upd1_fresh v h, evalSub_id_eq]
private theorem evalSub_upd1_ne {v w : Nat} {t : NumTerm} (h : w ≠ v) :
    ∀ ρ L, evalSub (updateEnv NumTerm.var v t) ρ L (.var w) = evalSub NumTerm.var ρ L (.var w) :=
  fun _ _ => by dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ h]; rfl
private theorem evalSub_upd1_same {v : Nat} {t : NumTerm} :
    ∀ ρ L, evalSub (updateEnv NumTerm.var v t) ρ L (.var v) = evalSub NumTerm.var ρ L t :=
  fun _ _ => by rw [evalSub_id_eq]; dsimp only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]
private abbrev EqSub (D : List SigmaB0Form) (s₁ s₂ : Nat → NumTerm) (t₁ t₂ : NumTerm) : Prop :=
  ∀ ρ L, satArithList D ρ L → evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂
private theorem es1_id {D : List SigmaB0Form} {v : Nat} {t u : NumTerm} (h : u.maxVar < v) :
    EqSub D (updateEnv NumTerm.var v t) NumTerm.var u u := fun ρ L _ => evalSub_upd1_id h ρ L
private theorem es_congr {D : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {v₁ v₂ : Nat}
    {t₁ t₂ u₁ u₂ : NumTerm} (h₁ : u₁.maxVar < v₁) (h₂ : u₂.maxVar < v₂) (hu : EqSub D s₁ s₂ u₁ u₂) :
    EqSub D (updateEnv s₁ v₁ t₁) (updateEnv s₂ v₂ t₂) u₁ u₂ :=
  fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v₁ t₁ u₁ h₁, evalSub_upd1_congr s₂ v₂ t₂ u₂ h₂]; exact hu ρ L hD
private theorem es_same {D : List SigmaB0Form} {s₁ s₂ : Nat → NumTerm} {v : Nat} {t : NumTerm} :
    EqSub D (updateEnv s₁ v t) (updateEnv s₂ v t) (.var v) (.var v) :=
  fun _ _ _ => by v0es; rw [updateEnv_same, updateEnv_same]

/-- Flat `(d, v)` index `d * a + v` inside an `(a + 1) × a` BFS reachability table. -/
def bfsReachIdx (aTerm dTerm vTerm : NumTerm) : NumTerm :=
  .add (.mul dTerm aTerm) vTerm

/-- Congruence of `evalSub` across `bfsReachIdx`. -/
theorem bfsReachIdx_evalSub {s₁ s₂ : Nat → NumTerm}
    {a₁ a₂ d₁ d₂ v₁ v₂ : NumTerm} {ρ L : Nat → Nat}
    (ha : evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hv : evalSub s₁ ρ L v₁ = evalSub s₂ ρ L v₂) :
    evalSub s₁ ρ L (bfsReachIdx a₁ d₁ v₁) = evalSub s₂ ρ L (bfsReachIdx a₂ d₂ v₂) := by
  dsimp only [bfsReachIdx]; simp only [evalSub_add_eq, evalSub_mul_eq, ha, hd, hv]

private theorem maxR {a b c : Nat} (h : a ≤ c) : a ≤ max b c :=
  Nat.le_trans h (Nat.le_max_right _ _)

/-- First-order `maxVar` bound for `bfsReachIdx`. -/
theorem bfsReachIdx_maxVar (a d v : NumTerm) :
    (bfsReachIdx a d v).maxVar ≤ max a.maxVar (max d.maxVar v.maxVar) := by
  dsimp only [bfsReachIdx, NumTerm.maxVar]
  simp only [Nat.max_le]
  exact ⟨⟨maxR (Nat.le_max_left _ _), Nat.le_max_left _ _⟩, maxR (Nat.le_max_right _ _)⟩

/-- Pure `Σ^B_0` specification `bfsReachForm E R aTerm sTerm`: string `R` of length `(a + 1) * a`
stores the layered BFS reachability matrix from source `sTerm` in graph `E` on `[0, aTerm)`. -/
def bfsReachForm (E R : Nat) (aTerm sTerm : NumTerm) : SigmaB0Form :=
  let d := max aTerm.maxVar sTerm.maxVar + 1
  let v := d + 1
  let u := v + 1
  .and (.bAll v aTerm (.iff (.mem (.var v) R) (.eq (.var v) sTerm)))
    (.bAll d aTerm (.bAll v aTerm (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R)
        (.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R) (.bEx u aTerm
            (.and (.mem (bfsReachIdx aTerm (.var d) (.var u)) R) (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)))))))

/-- Renaming `R` to `R'` in `bfsReachForm E R aTerm sTerm` yields `bfsReachForm E R' aTerm sTerm`
whenever `R ≠ E` and `R` is absent from `aTerm` and `sTerm`. -/
theorem sigmaB0RenameStr_bfsReachForm (E R R' : Nat) (aTerm sTerm : NumTerm)
    (hRE : R ≠ E) (hRa : aTerm.hasStrVar R = false) (hRs : sTerm.hasStrVar R = false) :
    sigmaB0RenameStr R R' (bfsReachForm E R aTerm sTerm) = bfsReachForm E R' aTerm sTerm := by
  have ha := numTermRenameStr_unused R R' aTerm hRa
  have hs := numTermRenameStr_unused R R' sTerm hRs
  dsimp only [bfsReachForm, bfsReachIdx, SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0RenameStr, numTermRenameStr]
  simp [ha, hs, Ne.symm hRE]

/-- `bfsReachForm` mentions no string variable `Z` distinct from `E` and `R` and absent from
`aTerm` and `sTerm`. -/
theorem bfsReachForm_hasStrVar (E R Z : Nat) (aTerm sTerm : NumTerm)
    (hZE : Z ≠ E) (hZR : Z ≠ R) (hZa : aTerm.hasStrVar Z = false) (hZs : sTerm.hasStrVar Z = false) :
    (bfsReachForm E R aTerm sTerm).hasStrVar Z = false := by
  dsimp only [bfsReachForm, bfsReachIdx, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, hZs, Ne.symm hZE, Ne.symm hZR]

/-- Quantifier-free transition predicate of the arbitrary-source BFS layered DAG: layer `0` maps
root `0` to `sTerm`, and layer `l > 0` maps `p` to `q` iff `q = p ∨ E(p, q)`. -/
def bfsStepForm (E : Nat) (aTerm sTerm l p q : NumTerm) : SigmaB0Form :=
  .or (.and (.eq l .zero) (.eq q sTerm)) (.and (.lt .zero l) (.or (.eq q p) (.mem (bfsReachIdx aTerm p q) E)))
private theorem bfsDagSpec_step_shape (E : Nat) (aTerm sTerm : NumTerm) :
    ∀ C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂, (∀ y ≤ max aTerm.maxVar sTerm.maxVar, EqSub C s₁ s₂ (.var y) (.var y)) →
      (EqSub C s₁ s₂ l₁ l₂) →
      (EqSub C s₁ s₂ p₁ p₂) →
      (EqSub C s₁ s₂ q₁ q₂) →
      SameArithShapeEnv C s₁ s₂ (bfsStepForm E aTerm sTerm l₁ p₁ q₁)
        (bfsStepForm E aTerm sTerm l₂ p₂ q₂) := fun C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂ hB hl hp hq => by
  have ha : EqSub C s₁ s₂ aTerm aTerm :=
    fun ρ L hC => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hB y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hC
  have hs : EqSub C s₁ s₂ sTerm sTerm :=
    fun ρ L hC => evalSub_maxVar_ld s₁ s₂ ρ L sTerm fun y hy => hB y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hC
  exact ⟨⟨fun ρ L hC => by simp only [evalSub_zero_eq, hl ρ L hC], fun ρ L hC => by simp only [hq ρ L hC, hs ρ L hC]⟩,
    ⟨fun ρ L hC => by simp only [evalSub_zero_eq, hl ρ L hC], ⟨fun ρ L hC => by simp only [hq ρ L hC, hp ρ L hC],
        ⟨rfl, fun ρ L hC => by
          dsimp only [bfsReachIdx]
          simp only [evalSub_add_eq, evalSub_mul_eq, hp ρ L hC, ha ρ L hC, hq ρ L hC]⟩⟩⟩⟩
private theorem bfsDagSpec_step_str_le (E : Nat) (aTerm sTerm l p q : NumTerm)
    (hl : numTermMaxStrVar l = 0) (hp : numTermMaxStrVar p = 0) (hq : numTermMaxStrVar q = 0) :
    sigmaB0MaxStrVar (bfsStepForm E aTerm sTerm l p q) ≤
      max E (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm)) := by
  dsimp only [bfsStepForm, bfsReachIdx, sigmaB0MaxStrVar, numTermMaxStrVar]
  rw [hl, hp, hq]
  simp only [Nat.max_zero, Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩
    | exact Nat.zero_le _
    | exact Nat.le_max_left _ _
    | exact maxR (Nat.le_max_left _ _)
    | exact maxR (Nat.le_max_right _ _)

/-- Layered-DAG specification for arbitrary-source BFS on `(a + 2)` layers of width `a`. -/
def bfsDagSpec (E : Nat) (aTerm sTerm : NumTerm) : LayeredDagSpec where
  layersTerm := .add aTerm .one
  widthTerm := aTerm
  baseVar := max aTerm.maxVar sTerm.maxVar
  layers_le := by dsimp only [NumTerm.maxVar]; clear * -; omega
  width_le := Nat.le_max_left _ _
  step := bfsStepForm E aTerm sTerm
  step_shape := bfsDagSpec_step_shape E aTerm sTerm
  maxStrVar := max E (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm))
  layers_str_le := by dsimp only [numTermMaxStrVar]; omega
  width_str_le := by omega
  step_str_le := bfsDagSpec_step_str_le E aTerm sTerm
private def bfsShiftCompForm (Rraw R : Nat) (aTerm : NumTerm) (idxVar : Nat) : SigmaB0Form :=
  let outLen := NumTerm.mul (.add aTerm .one) aTerm
  .bAll idxVar outLen (.iff (.mem (.var idxVar) R) (.mem (.add (.var idxVar) aTerm) Rraw))
private def v0_bfsShift_lookup (Rraw R : Nat) (aTerm dTerm vTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [bfsShiftCompForm Rraw R aTerm idxVar, .lt dTerm (.add aTerm .one), .lt vTerm aTerm]
      [((SigmaB0Form.mem (bfsReachIdx aTerm dTerm vTerm) R)).iff
        (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) Rraw)] := by
  let outLen := NumTerm.mul (.add aTerm .one) aTerm
  let pos := bfsReachIdx aTerm dTerm vTerm
  let posShift := bfsReachIdx aTerm (.add dTerm .one) vTerm
  have hlt : V0ExtProof [.lt dTerm (.add aTerm .one), .lt vTerm aTerm] [.lt pos outLen] :=
    v0A2 (.lt dTerm (.add aTerm .one)) (.lt vTerm aTerm) (.lt pos outLen) rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, pos, bfsReachIdx, outLen, NumTerm.evalLen] at *
        exact rect_idx_lt h1 h2
  refine v0Cut1 (.lt pos outLen) (v0Wm hlt) ?_
  refine v0Cut1 ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))
    (ldWL (Γ := [bfsShiftCompForm Rraw R aTerm idxVar, .lt pos outLen]) (v0BAllUse idxVar outLen pos
        ((SigmaB0Form.mem (.var idxVar) R).iff (.mem (.add (.var idxVar) aTerm) Rraw))
        ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))
        (sameShape_iff ⟨rfl, fun _ _ _ => by v0es; rw [updateEnv_same]⟩
          ⟨rfl, fun ρ L _ => by
            simp only [evalSub_add_eq, evalSub_id_eq]
            rw [evalSub_upd1_fresh idxVar (t := aTerm) hidx pos ρ L]
            v0es; rw [updateEnv_same]⟩)
        (v0Ax (.lt pos outLen))
        (v0Ax ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))))
      (by dsimp only [bfsShiftCompForm]; v0m)) ?_
  have heq : V0ExtProof [] [.eq (.add pos aTerm) posShift] := v0ATrue (.eq (.add pos aTerm) posShift) rfl
      (fun _ _ => by dsimp only [satArithAtomP, pos, posShift, bfsReachIdx, NumTerm.evalLen]; exact shift_row_idx _ _ _)
      List.mem_cons_self
  refine v0Cut1 (.eq (.add pos aTerm) posShift) (v0Wm heq) ?_
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 (.mem (.add pos aTerm) Rraw)
      (ldIffMP _ _ (v0Ax ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw))) (v0Ax (.mem pos R))) ?_
    exact v0MemTransfer Rraw (.add pos aTerm) posShift (v0Ax (.eq (.add pos aTerm) posShift))
      (v0Ax (.mem (.add pos aTerm) Rraw))
  · refine c1a1 (.eq (.add pos aTerm) posShift) (.eq posShift (.add pos aTerm)) (fun _ _ h => h.symm) ?_
    refine v0Cut1 (.mem (.add pos aTerm) Rraw) (v0MemTransfer Rraw posShift (.add pos aTerm)
        (v0Ax (.eq posShift (.add pos aTerm)))
        (v0Ax (.mem posShift Rraw))) ?_
    exact ldIffMPR _ _ (v0Ax ((SigmaB0Form.mem pos R).iff (.mem (.add pos aTerm) Rraw)))
      (v0Ax (.mem (.add pos aTerm) Rraw))
private def v0_bfsDag_base (E Rraw : Nat) (aTerm sTerm qTerm : NumTerm) :
    V0ExtProof [layeredDagForm (bfsDagSpec E aTerm sTerm) Rraw, .lt qTerm aTerm]
      [(SigmaB0Form.mem qTerm Rraw).iff (.eq qTerm .zero)] :=
  v0_layeredDag_base (bfsDagSpec E aTerm sTerm) Rraw qTerm
private def v0_bfsDag_step (E Rraw : Nat) (aTerm sTerm lTerm qTerm : NumTerm)
    (pVar : Nat) (hp : max (max aTerm.maxVar sTerm.maxVar) (max lTerm.maxVar qTerm.maxVar) < pVar) :
    V0ExtProof [layeredDagForm (bfsDagSpec E aTerm sTerm) Rraw, .lt lTerm (.add aTerm .one), .lt qTerm aTerm]
      [(SigmaB0Form.mem (bfsReachIdx aTerm (.add lTerm .one) qTerm) Rraw).iff
        (.bEx pVar aTerm (.and (.mem (bfsReachIdx aTerm lTerm (.var pVar)) Rraw)
          (bfsStepForm E aTerm sTerm lTerm (.var pVar) qTerm)))] :=
  v0_layeredDag_step (bfsDagSpec E aTerm sTerm) Rraw lTerm qTerm pVar hp
private theorem bfsStep_pV_shape (E Rraw : Nat) (aTerm sTerm d t : NumTerm) (v : Nat)
    (hv : max aTerm.maxVar sTerm.maxVar < v) (hd : d.maxVar ≤ v) :
    let pV := v + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var pV t) NumTerm.var
      (.and (.mem (bfsReachIdx aTerm d (.var pV)) Rraw) (bfsStepForm E aTerm sTerm d (.var pV) (.var v)))
      (.and (.mem (bfsReachIdx aTerm d t) Rraw) (bfsStepForm E aTerm sTerm d t (.var v))) := by
  intro pV
  have ha : aTerm.maxVar < pV := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hv) (Nat.lt_succ_self v)
  have hd' : d.maxVar < pV := Nat.lt_succ_of_le hd
  have hv_p : v ≠ pV := Nat.ne_of_lt (Nat.lt_succ_self v)
  refine ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
      (evalSub_upd1_id ha ρ L) (evalSub_upd1_id hd' ρ L) (evalSub_upd1_same ρ L)⟩,
    (bfsDagSpec E aTerm sTerm).step_shape [] (updateEnv NumTerm.var pV t) NumTerm.var
      d d (.var pV) t (.var v) (.var v)
      (fun y hy _ _ _ => by
        dsimp only [bfsDagSpec] at hy
        rw [updateEnv_ne _ _ (by clear * - hy hv; omega)])
      (fun ρ L _ => evalSub_upd1_id hd' ρ L)
      (fun ρ L _ => evalSub_upd1_same ρ L)
      (fun ρ L _ => evalSub_upd1_ne hv_p ρ L)⟩
private theorem bfsStep_bAll_d_shape (E R dv : Nat) (aTerm : NumTerm) (d : Nat)
    (ha : aTerm.maxVar < dv) (hd : dv + 2 < d) :
    let vv := dv + 1; let uv := vv + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var dv (.var d)) NumTerm.var
      (.bAll vv aTerm (.iff (.mem (bfsReachIdx aTerm (.add (.var dv) .one) (.var vv)) R)
        (.or (.mem (bfsReachIdx aTerm (.var dv) (.var vv)) R)
          (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var dv) (.var uv)) R)
            (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (.bAll vv aTerm (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) R)
        (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) R)
          (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
            (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))) := by
  intro vv uv
  have hdv_vv : dv ≠ vv := Nat.ne_of_lt (Nat.lt_succ_self dv)
  have hdv_uv : dv ≠ uv := by clear * -; dsimp only [uv, vv]; omega
  have hvv_uv : vv ≠ uv := Nat.ne_of_lt (Nat.lt_succ_self vv)
  have hvv_a : aTerm.maxVar < vv := Nat.lt_trans ha (Nat.lt_succ_self dv)
  have huv_a : aTerm.maxVar < uv := Nat.lt_trans hvv_a (Nat.lt_succ_self vv)
  have hd_vv : d ≠ vv := by clear * - hd; dsimp only [vv]; omega
  have hd_uv : d ≠ uv := by clear * - hd; dsimp only [uv, vv]; omega
  refine ⟨fun ρ L _ => evalSub_upd1_id ha ρ L, fun sv => ?_⟩
  set e1 := updateEnv (updateEnv NumTerm.var dv (.var d)) vv sv
  set e2 := updateEnv NumTerm.var vv sv
  have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
    rw [evalSub_upd2_fresh_id dv vv ha hvv_a, evalSub_upd1_fresh vv hvv_a]
  have hd1 : ∀ ρ L, evalSub e1 ρ L (.var dv) = evalSub e2 ρ L (.var d) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ hdv_vv, updateEnv_same, updateEnv_ne _ _ hd_vv]
  have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub e2 ρ L (.var vv) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  refine sameShape_iff ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
      (by simp only [evalSub_add_eq, evalSub_one_eq, hd1 ρ L]) (hv1 ρ L)⟩
    ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hd1 ρ L) (hv1 ρ L)⟩, ⟨fun ρ L _ => ha1 ρ L, fun su => ?_⟩⟩
  have ha2 : ∀ ρ L, evalSub (updateEnv e1 uv su) ρ L aTerm = evalSub (updateEnv e2 uv su) ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_congr e1 uv su aTerm huv_a, evalSub_upd1_congr e2 uv su aTerm huv_a, ha1 ρ L]
  have hu2 : ∀ ρ L, evalSub (updateEnv e1 uv su) ρ L (.var uv) =
      evalSub (updateEnv e2 uv su) ρ L (.var uv) := fun _ _ => by
    v0es; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L)
      (by v0es; rw [updateEnv_ne _ _ hdv_uv, updateEnv_ne _ _ hd_uv]; exact hd1 ρ L)
      (hu2 ρ L)⟩,
    ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hu2 ρ L)
      (by v0es; rw [updateEnv_ne _ _ hvv_uv, updateEnv_ne _ _ hvv_uv]; exact hv1 ρ L)⟩⟩
private theorem bfsStep_bAll_v_shape (E R vv uv : Nat) (aTerm : NumTerm) (d v : Nat)
    (ha : aTerm.maxVar < vv) (hvv : vv < uv) (hd : uv < d) (hv : d < v) :
    SameArithShapeEnv [] (updateEnv NumTerm.var vv (.var v)) NumTerm.var
      (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) R)
        (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) R)
          (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
            (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))
      (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R)
        (.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R)
          (.bEx uv aTerm (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
            (.mem (bfsReachIdx aTerm (.var uv) (.var v)) E))))) := by
  have huv_a : aTerm.maxVar < uv := Nat.lt_trans ha hvv
  have hd_vv : d ≠ vv := Nat.ne_of_gt (Nat.lt_trans hvv hd)
  have hd_uv : d ≠ uv := Nat.ne_of_gt hd
  have hvv_uv : vv ≠ uv := Nat.ne_of_lt hvv
  have hv_uv : v ≠ uv := Nat.ne_of_gt (Nat.lt_trans hd hv)
  set e1 := updateEnv NumTerm.var vv (.var v)
  have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => evalSub_upd1_id ha ρ L
  have hd1 : ∀ ρ L, evalSub e1 ρ L (.var d) = evalSub NumTerm.var ρ L (.var d) := fun ρ L => evalSub_upd1_ne hd_vv ρ L
  have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vv) = evalSub NumTerm.var ρ L (.var v) := fun ρ L => evalSub_upd1_same ρ L
  refine sameShape_iff ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L)
      (by simp only [evalSub_add_eq, evalSub_one_eq, hd1 ρ L]) (hv1 ρ L)⟩
    ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha1 ρ L) (hd1 ρ L) (hv1 ρ L)⟩, ⟨fun ρ L _ => ha1 ρ L, fun su => ?_⟩⟩
  have ha2 : ∀ ρ L, evalSub (updateEnv e1 uv su) ρ L aTerm =
      evalSub (updateEnv NumTerm.var uv su) ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_congr e1 uv su aTerm huv_a, evalSub_upd1_congr NumTerm.var uv su aTerm huv_a, ha1 ρ L]
  have hu2 : ∀ ρ L, evalSub (updateEnv e1 uv su) ρ L (.var uv) =
      evalSub (updateEnv NumTerm.var uv su) ρ L (.var uv) := fun _ _ => by
    v0es; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L)
        (by dsimp only [e1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ hd_uv, updateEnv_ne _ _ hd_vv, updateEnv_ne _ _ hd_uv])
        (hu2 ρ L)⟩,
    ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha2 ρ L) (hu2 ρ L)
        (by dsimp only [e1, evalSub, NumTerm.evalLen]
            rw [updateEnv_ne _ _ hvv_uv, updateEnv_same, updateEnv_ne _ _ hv_uv])⟩⟩
private theorem bfsStep_uv_shape (E R uv : Nat) (aTerm : NumTerm) (d v u : Nat)
    (ha : aTerm.maxVar < uv) (hd : d ≠ uv) (hv : v ≠ uv) :
    SameArithShapeEnv [] (updateEnv NumTerm.var uv (.var u)) NumTerm.var
      (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R) (.mem (bfsReachIdx aTerm (.var uv) (.var v)) E))
      (.and (.mem (bfsReachIdx aTerm (.var d) (.var u)) R) (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)) :=
  ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (evalSub_upd1_id ha ρ L) (evalSub_upd1_ne hd ρ L) (evalSub_upd1_same ρ L)⟩,
    ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (evalSub_upd1_id ha ρ L) (evalSub_upd1_same ρ L) (evalSub_upd1_ne hv ρ L)⟩⟩
private def v0_bfs_extract (E Rraw R : Nat) (aTerm sTerm : NumTerm)
    (idxVar : Nat) (hidx : aTerm.maxVar < idxVar) :
    V0ExtProof [.lt sTerm aTerm, layeredDagForm (bfsDagSpec E aTerm sTerm) Rraw, bfsShiftCompForm Rraw R aTerm idxVar]
      [bfsReachForm E R aTerm sTerm] := by
  let a1 := NumTerm.add aTerm .one
  let dv := max aTerm.maxVar sTerm.maxVar + 1
  let vv := dv + 1
  let uv := vv + 1
  refine andR' ?_ ?_
  · -- Base clause: ∀ v < a, R[v] ↔ v = s
    refine ldBAllIntroBnd vv aTerm ((SigmaB0Form.mem (.var vv) R).iff (.eq (.var vv) sTerm))
      (max idxVar uv)
      (fun v => (SigmaB0Form.mem (.var v) R).iff (.eq (.var v) sTerm))
      (fun v _ => sameShape_iff
        ⟨rfl, fun _ _ _ => by dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl⟩
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh vv (t := sTerm) v0z]
          dsimp +zetaDelta only [evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl))
      fun v hv => ?_
    let vTerm := NumTerm.var v
    refine v0CutZeroLtAddOne aTerm ?_
    refine c1a1 (.lt sTerm aTerm) (.lt .zero aTerm) (fun _ _ h => Nat.lt_of_le_of_lt (Nat.zero_le _) h) ?_
    let shiftIff0 := (SigmaB0Form.mem (bfsReachIdx aTerm .zero vTerm) R).iff
      (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)
    refine v0Cut1 shiftIff0 (v0Wm (v0_bfsShift_lookup Rraw R aTerm .zero vTerm idxVar hidx)) ?_
    let pV := v + 1
    let ex0 := SigmaB0Form.bEx pV aTerm (.and (.mem (bfsReachIdx aTerm .zero (.var pV)) Rraw)
      (bfsStepForm E aTerm sTerm .zero (.var pV) vTerm))
    let stepIff0 := (SigmaB0Form.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw).iff ex0
    refine v0Cut1 stepIff0 (v0Wm (v0_bfsDag_step E Rraw aTerm sTerm .zero vTerm pV
        (by clear * - hv; dsimp only [vTerm, pV, NumTerm.maxVar] at hv ⊢; omega))) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem (bfsReachIdx aTerm .zero vTerm) R)
        (v0MemTransfer R vTerm (bfsReachIdx aTerm .zero vTerm)
          (v0ATrue (.eq vTerm (bfsReachIdx aTerm .zero vTerm)) rfl
            (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
          (v0Ax (.mem vTerm R))) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw) (ldIffMP _ _ (v0Ax shiftIff0)
          (v0Ax (.mem (bfsReachIdx aTerm .zero vTerm) R))) ?_
      refine v0Cut1 ex0 (ldIffMP _ _ (v0Ax stepIff0)
          (v0Ax (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw))) ?_
      refine ldBExElimBnd pV aTerm _ pV (fun p => .and (.mem (bfsReachIdx aTerm .zero (.var p)) Rraw)
          (bfsStepForm E aTerm sTerm .zero (.var p) vTerm))
        (fun p _ => bfsStep_pV_shape E Rraw aTerm sTerm .zero (.var p) v
          (by dsimp +zetaDelta only [] at hv; omega) (Nat.zero_le _))
        fun p _ => swapL' (andL' (swapL' ?_))
      refine orL' ?_ ?_
      · exact andL' (v0Ax (.eq vTerm sTerm))
      · exact andL' (v0ABot1 (.lt .zero .zero) rfl (fun _ _ h => by cases h))
    · refine c1w (v0_bfsDag_base E Rraw aTerm sTerm .zero) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm .zero .zero) Rraw)
        (v0MemTransfer Rraw .zero (bfsReachIdx aTerm .zero .zero)
          (v0ATrue (.eq .zero (bfsReachIdx aTerm .zero .zero)) rfl
            (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
          (ldIffMPR _ _ (v0Ax ((SigmaB0Form.mem .zero Rraw).iff (.eq .zero .zero))) (v0EqRefl .zero))) ?_
      refine v0Cut1 (bfsStepForm E aTerm sTerm .zero .zero vTerm) (orR1' (andR'
          (v0EqRefl .zero)
          (v0Ax (.eq vTerm sTerm)))) ?_
      refine v0Cut1 ex0 (v0BExWit pV aTerm .zero
          (.and (.mem (bfsReachIdx aTerm .zero (.var pV)) Rraw) (bfsStepForm E aTerm sTerm .zero (.var pV) vTerm))
          (.and (.mem (bfsReachIdx aTerm .zero .zero) Rraw) (bfsStepForm E aTerm sTerm .zero .zero vTerm))
          (bfsStep_pV_shape E Rraw aTerm sTerm .zero .zero v
            (by dsimp +zetaDelta only [] at hv; omega) (Nat.zero_le _))
          (v0Ax (.lt .zero aTerm))
          (andR' (v0Ax (.mem (bfsReachIdx aTerm .zero .zero) Rraw))
            (v0Ax (bfsStepForm E aTerm sTerm .zero .zero vTerm)))) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw)
        (ldIffMPR _ _ (v0Ax stepIff0) (v0Ax ex0)) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm .zero vTerm) R) (ldIffMPR _ _ (v0Ax shiftIff0)
          (v0Ax (.mem (bfsReachIdx aTerm (.add .zero .one) vTerm) Rraw))) ?_
      exact v0MemTransfer R (bfsReachIdx aTerm .zero vTerm) vTerm
        (v0ATrue (.eq (bfsReachIdx aTerm .zero vTerm) vTerm) rfl
          (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
        (v0Ax (.mem (bfsReachIdx aTerm .zero vTerm) R))
  · -- Step clause: ∀ d < a, ∀ v < a, R(d + 1, v) ↔ R(d, v) ∨ ∃ u < a, R(d, u) ∧ E(u, v)
    refine ldBAllIntroBnd dv aTerm (.bAll vv aTerm
        (.iff (.mem (bfsReachIdx aTerm (.add (.var dv) .one) (.var vv)) R)
          (.or (.mem (bfsReachIdx aTerm (.var dv) (.var vv)) R) (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var dv) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (max idxVar uv)
      (fun d => .bAll vv aTerm (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) R)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) R) (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E))))))
      (fun d hd => bfsStep_bAll_d_shape E R dv aTerm d (by clear * -; dsimp only [dv]; omega)
        (by dsimp +zetaDelta only [] at hd; omega))
      fun d hd => ldBAllIntroBnd vv aTerm (.iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var vv)) R)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var vv)) R) (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var vv)) E)))))
        d
        (fun v => .iff (.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R)
          (.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R) (.bEx uv aTerm
              (.and (.mem (bfsReachIdx aTerm (.var d) (.var uv)) R)
                (.mem (bfsReachIdx aTerm (.var uv) (.var v)) E)))))
        (fun v hv => bfsStep_bAll_v_shape E R vv uv aTerm d v
          (by clear * -; dsimp only [vv, dv]; omega) (by clear * -; dsimp only [uv, vv]; omega)
          (by dsimp +zetaDelta only [] at hd; omega) hv)
        fun v hv => ?_
    let dTerm := NumTerm.var d; let d1 := NumTerm.add dTerm .one; let vTerm := NumTerm.var v
    refine v0CutLtAddOne dTerm aTerm ?_
    refine v0CutSuccLtSucc dTerm aTerm ?_
    let shiftIffD := (SigmaB0Form.mem (bfsReachIdx aTerm d1 vTerm) R).iff
      (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
    refine v0Cut1 shiftIffD (v0Wm (v0_bfsShift_lookup Rraw R aTerm d1 vTerm idxVar hidx)) ?_
    let pV := v + 1
    let exD := SigmaB0Form.bEx pV aTerm (.and (.mem (bfsReachIdx aTerm d1 (.var pV)) Rraw)
      (bfsStepForm E aTerm sTerm d1 (.var pV) vTerm))
    let stepIffD := (SigmaB0Form.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw).iff exD
    refine v0Cut1 stepIffD (v0Wm (v0_bfsDag_step E Rraw aTerm sTerm d1 vTerm pV
        (by clear * - hd hv; dsimp only [d1, dTerm, vTerm, pV, NumTerm.maxVar] at hd hv ⊢; omega))) ?_
    refine v0IffR _ _ ?_ ?_
    · refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
        (ldIffMP _ _ (v0Ax shiftIffD) (v0Ax (.mem (bfsReachIdx aTerm d1 vTerm) R))) ?_
      refine v0Cut1 exD (ldIffMP _ _ (v0Ax stepIffD)
          (v0Ax (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw))) ?_
      refine ldBExElimBnd pV aTerm _ pV (fun u => .and (.mem (bfsReachIdx aTerm d1 (.var u)) Rraw)
          (bfsStepForm E aTerm sTerm d1 (.var u) vTerm))
        (fun u _ => bfsStep_pV_shape E Rraw aTerm sTerm d1 (.var u) v (by dsimp +zetaDelta only [] at hd hv; omega)
          (by dsimp only [d1, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨Nat.le_of_lt hv, Nat.zero_le _⟩))
        fun u hu => swapL' (andL' ?_)
      let uTerm := NumTerm.var u
      let shiftIffU := (SigmaB0Form.mem (bfsReachIdx aTerm dTerm uTerm) R).iff
        (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)
      refine v0Cut1 shiftIffU (v0Wm (v0_bfsShift_lookup Rraw R aTerm dTerm uTerm idxVar hidx)) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm dTerm uTerm) R) (ldIffMPR _ _ (v0Ax shiftIffU)
          (v0Ax (.mem (bfsReachIdx aTerm d1 uTerm) Rraw))) ?_
      refine ldWL (Γ := [bfsStepForm E aTerm sTerm d1 uTerm vTerm, .lt uTerm aTerm,
          .mem (bfsReachIdx aTerm dTerm uTerm) R]) (orL' ?_ ?_) (by v0m)
      · exact andL' (v0ABot1 (.eq d1 .zero) rfl fun _ _ h => Nat.succ_ne_zero _ h)
      · refine andL' (swapL' (orL' ?_ ?_))
        · refine orR1' ?_
          refine c1a1 (.eq vTerm uTerm) (.eq uTerm vTerm) (fun _ _ h => h.symm) ?_
          exact v0MemTransfer R (bfsReachIdx aTerm dTerm uTerm) (bfsReachIdx aTerm dTerm vTerm)
            (v0A1 (.eq uTerm vTerm) (.eq (bfsReachIdx aTerm dTerm uTerm) (bfsReachIdx aTerm dTerm vTerm))
              rfl rfl fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
            (v0Ax (.mem (bfsReachIdx aTerm dTerm uTerm) R))
        · refine orR2' ?_
          exact v0BExWit uv aTerm uTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uv)) R)
              (.mem (bfsReachIdx aTerm (.var uv) vTerm) E))
            (.and (.mem (bfsReachIdx aTerm dTerm uTerm) R) (.mem (bfsReachIdx aTerm uTerm vTerm) E))
            (bfsStep_uv_shape E R uv aTerm d v u (by clear * -; dsimp only [uv, vv, dv]; omega)
              (by dsimp +zetaDelta only [] at hd; omega)
              (by dsimp +zetaDelta only [] at hd hv; omega))
            (v0Ax (.lt uTerm aTerm))
            (andR' (v0Ax (.mem (bfsReachIdx aTerm dTerm uTerm) R))
              (v0Ax (.mem (bfsReachIdx aTerm uTerm vTerm) E)))
    · refine orL' ?_ ?_
      · -- From R(d, v), witness pV := v
        let shiftIffV := (SigmaB0Form.mem (bfsReachIdx aTerm dTerm vTerm) R).iff
          (.mem (bfsReachIdx aTerm d1 vTerm) Rraw)
        refine v0Cut1 shiftIffV (v0Wm (v0_bfsShift_lookup Rraw R aTerm dTerm vTerm idxVar hidx)) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm d1 vTerm) Rraw) (ldIffMP _ _ (v0Ax shiftIffV)
            (v0Ax (.mem (bfsReachIdx aTerm dTerm vTerm) R))) ?_
        refine v0Cut1 (bfsStepForm E aTerm sTerm d1 vTerm vTerm) (orR2' (andR'
            (v0ATrue (.lt .zero d1) rfl (fun _ _ => Nat.succ_pos _) List.mem_cons_self)
            (orR1' (v0EqRefl vTerm)))) ?_
        refine v0Cut1 exD (v0BExWit pV aTerm vTerm
            (.and (.mem (bfsReachIdx aTerm d1 (.var pV)) Rraw) (bfsStepForm E aTerm sTerm d1 (.var pV) vTerm))
            (.and (.mem (bfsReachIdx aTerm d1 vTerm) Rraw) (bfsStepForm E aTerm sTerm d1 vTerm vTerm))
            (bfsStep_pV_shape E Rraw aTerm sTerm d1 vTerm v (by dsimp +zetaDelta only [] at hd hv; omega)
              (by dsimp only [d1, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨Nat.le_of_lt hv, Nat.zero_le _⟩))
            (v0Ax (.lt vTerm aTerm))
            (andR' (v0Ax (.mem (bfsReachIdx aTerm d1 vTerm) Rraw))
              (v0Ax (bfsStepForm E aTerm sTerm d1 vTerm vTerm)))) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
          (ldIffMPR _ _ (v0Ax stepIffD) (v0Ax exD)) ?_
        exact ldIffMPR _ _ (v0Ax shiftIffD) (v0Ax (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw))
      · -- From ∃ u < a, R(d, u) ∧ E(u, v), witness pV := u
        refine ldBExElimBnd uv aTerm _ pV (fun u => .and (.mem (bfsReachIdx aTerm dTerm (.var u)) R)
            (.mem (bfsReachIdx aTerm (.var u) vTerm) E))
          (fun u _ => bfsStep_uv_shape E R uv aTerm d v u (by clear * -; dsimp only [uv, vv, dv]; omega)
            (by dsimp +zetaDelta only [] at hd; omega)
            (by dsimp +zetaDelta only [] at hd hv; omega))
          fun u hu => swapL' (andL' ?_)
        let uTerm := NumTerm.var u
        let shiftIffU2 := (SigmaB0Form.mem (bfsReachIdx aTerm dTerm uTerm) R).iff
          (.mem (bfsReachIdx aTerm d1 uTerm) Rraw)
        refine v0Cut1 shiftIffU2 (v0Wm (v0_bfsShift_lookup Rraw R aTerm dTerm uTerm idxVar hidx)) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm d1 uTerm) Rraw) (ldIffMP _ _ (v0Ax shiftIffU2)
            (v0Ax (.mem (bfsReachIdx aTerm dTerm uTerm) R))) ?_
        refine v0Cut1 (bfsStepForm E aTerm sTerm d1 uTerm vTerm) (orR2' (andR'
            (v0ATrue (.lt .zero d1) rfl (fun _ _ => Nat.succ_pos _) List.mem_cons_self)
            (orR2' (v0Ax (.mem (bfsReachIdx aTerm uTerm vTerm) E))))) ?_
        refine v0Cut1 exD (v0BExWit pV aTerm uTerm
            (.and (.mem (bfsReachIdx aTerm d1 (.var pV)) Rraw) (bfsStepForm E aTerm sTerm d1 (.var pV) vTerm))
            (.and (.mem (bfsReachIdx aTerm d1 uTerm) Rraw) (bfsStepForm E aTerm sTerm d1 uTerm vTerm))
            (bfsStep_pV_shape E Rraw aTerm sTerm d1 uTerm v (by dsimp +zetaDelta only [] at hd hv; omega)
              (by dsimp only [d1, NumTerm.maxVar]; exact Nat.max_le.mpr ⟨Nat.le_of_lt hv, Nat.zero_le _⟩))
            (v0Ax (.lt uTerm aTerm))
            (andR' (v0Ax (.mem (bfsReachIdx aTerm d1 uTerm) Rraw))
              (v0Ax (bfsStepForm E aTerm sTerm d1 uTerm vTerm)))) ?_
        refine v0Cut1 (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw)
          (ldIffMPR _ _ (v0Ax stepIffD) (v0Ax exD)) ?_
        exact ldIffMPR _ _ (v0Ax shiftIffD) (v0Ax (.mem (bfsReachIdx aTerm (.add d1 .one) vTerm) Rraw))

/-- `VNL` proves the existence of the `(a + 1) × a` BFS reachability matrix `R` from arbitrary
source `sTerm < aTerm`. -/
def vnl_proves_bfs_reach (E R : Nat) (aTerm sTerm : NumTerm)
    (hRE : R ≠ E) (hRa : aTerm.hasStrVar R = false) (hRs : sTerm.hasStrVar R = false) :
    VNLProof [] [.lt sTerm aTerm] [.bExStr R (.mul (.add aTerm .one) aTerm) (bfsReachForm E R aTerm sTerm)] := by
  set spec := bfsDagSpec E aTerm sTerm
  set rawLen := spec.lenTerm
  set outLen := NumTerm.mul (.add aTerm .one) aTerm
  set idxVar := aTerm.maxVar + 1
  set Rraw := max (max E R) (max (numTermMaxStrVar aTerm) (numTermMaxStrVar sTerm)) + 1
  set Rtmp := Rraw + 1
  have hRaw_a : aTerm.hasStrVar Rraw = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hRaw_s : sTerm.hasStrVar Rraw = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hTmp_a : aTerm.hasStrVar Rtmp = false := numTerm_hasStrVar_of_gt aTerm (by omega)
  have hTmp_s : sTerm.hasStrVar Rtmp = false := numTerm_hasStrVar_of_gt sTerm (by omega)
  have hRaw_rawLen : rawLen.hasStrVar Rraw = false := by
    dsimp only [rawLen, spec, bfsDagSpec, LayeredDagSpec.lenTerm, NumTerm.hasStrVar]; simp [hRaw_a]
  have hTmp_rawLen : rawLen.hasStrVar Rtmp = false := by
    dsimp only [rawLen, spec, bfsDagSpec, LayeredDagSpec.lenTerm, NumTerm.hasStrVar]; simp [hTmp_a]
  have hRaw_outLen : outLen.hasStrVar Rraw = false := by
    dsimp only [outLen, NumTerm.hasStrVar]; simp [hRaw_a]
  have hTmp_outLen : outLen.hasStrVar Rtmp = false := by
    dsimp only [outLen, NumTerm.hasStrVar]; simp [hTmp_a]
  have hRaw_lt : (SigmaB0Form.lt sTerm aTerm).hasStrVar Rraw = false := by
    dsimp only [SigmaB0Form.hasStrVar]; simp [hRaw_s, hRaw_a]
  have hTmp_lt : (SigmaB0Form.lt sTerm aTerm).hasStrVar Rtmp = false := by
    dsimp only [SigmaB0Form.hasStrVar]; simp [hTmp_s, hTmp_a]
  refine .cutSigmaB1 Rraw Rraw rawLen (layeredDagForm spec Rraw) (fun _ h => (List.not_mem_nil h).elim) hRaw_rawLen
    (fun γ hγ => by rcases List.mem_singleton.mp hγ with rfl; exact hRaw_lt)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hRaw_outLen⟩,
          bfsReachForm_hasStrVar E R Rraw aTerm sTerm (by omega) (by omega) hRaw_a hRaw_s⟩)
    (Or.inl rfl)
    (cnLiftSingleton _ _ _ (vnl_layered_dag_any spec Rraw fun T' _ =>
        sigmaB0RenameStr_layeredDagForm spec Rraw T' (by dsimp only [spec, bfsDagSpec]; omega))) ?_
  rw [sigmaB0RenameStr_self]
  refine cnCompCut Rtmp outLen (.mem (.add (.var idxVar) aTerm) Rraw) idxVar
    (by dsimp only [outLen, idxVar, NumTerm.maxVar]; omega)
    hTmp_outLen
    (by dsimp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar]; simp [hTmp_a, show Rraw ≠ Rtmp by omega])
    (fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact ⟨by omega, hTmp_rawLen⟩)
    (fun γ hγ => by
      rcases List.mem_cons.mp hγ with rfl | h1
      · dsimp only [layeredDagForm, spec, bfsDagSpec, bfsStepForm, bfsReachIdx,
          LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp, SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
        simp [hTmp_a, hTmp_s, show Rraw ≠ Rtmp by omega, show E ≠ Rtmp by omega]
      · rcases List.mem_singleton.mp h1 with rfl; exact hTmp_lt)
    (fun δ hδ => by
      rcases List.mem_singleton.mp hδ with rfl
      exact Bool.or_eq_false_iff.mpr ⟨Bool.or_eq_false_iff.mpr ⟨decide_eq_false (by omega), hTmp_outLen⟩,
          bfsReachForm_hasStrVar E R Rtmp aTerm sTerm (by omega) (by omega) hTmp_a hTmp_s⟩) ?_
  refine .exStrRename R Rtmp outLen (bfsReachForm E R aTerm sTerm) List.mem_cons_self ?_
  rw [sigmaB0RenameStr_bfsReachForm E R Rtmp aTerm sTerm hRE hRa hRs]
  exact cnV0ExtSingle (v0W (Δ' := [bfsReachForm E Rtmp aTerm sTerm])
    (v0_bfs_extract E Rraw Rtmp aTerm sTerm idxVar (by omega))
    (by dsimp only [bfsShiftCompForm, outLen, spec]; v0m) (by v0m))

/-- Base clause of `bfsReachForm E R aTerm sTerm` at any `vTerm < aTerm`: `R[vTerm] ↔ vTerm = sTerm`. -/
def v0_bfsReach_base (E R : Nat) (aTerm sTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt vTerm aTerm] [(SigmaB0Form.mem vTerm R).iff (.eq vTerm sTerm)] := by
  let d := max aTerm.maxVar sTerm.maxVar + 1; let v := d + 1
  let goal := (SigmaB0Form.mem vTerm R).iff (.eq vTerm sTerm)
  exact andL' (v0Wm (v0BAllUse v aTerm vTerm (Γ := [.lt vTerm aTerm]) (Δ := [goal])
      ((SigmaB0Form.mem (.var v) R).iff (.eq (.var v) sTerm)) goal
      (sameShape_iff ⟨rfl, fun _ _ _ => by rw [evalSub_id_eq]; v0es; rw [updateEnv_same]⟩
        (fun ρ L _ => by
          rw [evalSub_upd1_fresh v (t := sTerm) v0z, evalSub_id_eq, evalSub_id_eq]
          v0es; rw [updateEnv_same]))
      (v0W (.ax (.lt vTerm aTerm)) (by v0m) (by v0m))
      (v0W (.ax goal) (by v0m) (by v0m))))

/-- Step clause of `bfsReachForm E R aTerm sTerm` at `dTerm < aTerm` and `vTerm < aTerm`, with
caller-chosen existential variable `uVar` strictly above `aTerm`, `dTerm`, and `vTerm`. -/
def v0_bfsReach_step (E R : Nat) (aTerm sTerm dTerm vTerm : NumTerm)
    (uVar : Nat) (hu : max aTerm.maxVar (max dTerm.maxVar vTerm.maxVar) < uVar) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt dTerm aTerm, .lt vTerm aTerm]
      [(SigmaB0Form.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R).iff
        (.or (.mem (bfsReachIdx aTerm dTerm vTerm) R)
          (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R)
            (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E))))] := by
  let d := max aTerm.maxVar sTerm.maxVar + 1; let v := d + 1; let u := v + 1
  let lhs0 := SigmaB0Form.mem (bfsReachIdx aTerm (.add (.var d) .one) (.var v)) R
  let rhs0 := SigmaB0Form.or (.mem (bfsReachIdx aTerm (.var d) (.var v)) R)
    (.bEx u aTerm (.and (.mem (bfsReachIdx aTerm (.var d) (.var u)) R)
      (.mem (bfsReachIdx aTerm (.var u) (.var v)) E)))
  let vFresh := max aTerm.maxVar (max dTerm.maxVar (max vTerm.maxVar uVar)) + 1
  let lhsD := SigmaB0Form.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vFresh)) R
  let rhsD := SigmaB0Form.or (.mem (bfsReachIdx aTerm dTerm (.var vFresh)) R)
    (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R)
      (.mem (bfsReachIdx aTerm (.var uVar) (.var vFresh)) E)))
  let lhsDV := SigmaB0Form.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R
  let rhsDV := SigmaB0Form.or (.mem (bfsReachIdx aTerm dTerm vTerm) R)
    (.bEx uVar aTerm (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R)
      (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E)))
  refine andL' (swapL' ?_)
  refine ldWL (Γ := [.bAll d aTerm (.bAll v aTerm (lhs0.iff rhs0)), .lt dTerm aTerm, .lt vTerm aTerm]) ?_ (by v0m)
  refine v0BAllUse d aTerm dTerm (.bAll v aTerm (lhs0.iff rhs0)) (.bAll vFresh aTerm (lhsD.iff rhsD))
    ⟨fun ρ L _ => by rw [evalSub_upd1_fresh d v0z, evalSub_id_eq], fun sv => by
        set e1 := updateEnv (updateEnv NumTerm.var d dTerm) v sv
        set e2 := updateEnv NumTerm.var vFresh sv
        have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub e2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id d v v0z v0z,
              evalSub_upd1_fresh vFresh v0z]
        have hd1 : ∀ ρ L, evalSub e1 ρ L (.var d) = evalSub e2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh vFresh (t := dTerm) v0z]
          dsimp only [e1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show d ≠ v by dsimp +zetaDelta only []; omega), updateEnv_same]
        have hv1 : ∀ ρ L, evalSub e1 ρ L (.var v) = evalSub e2 ρ L (.var vFresh) := fun _ _ => by
          dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact sameShape_iff ⟨rfl, fun ρ L _ => by
            dsimp only [bfsReachIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩
          ⟨⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩,
            ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq]
                rw [evalSub_upd1_congr e1 u su aTerm v0z,
                    evalSub_upd1_congr e2 uVar su aTerm (by omega), ha1 ρ L,
                    evalSub_upd1_congr e2 uVar su dTerm (by omega),
                    evalSub_upd1_fresh vFresh (t := dTerm) v0z]
                dsimp only [e1, evalSub, NumTerm.evalLen]
                rw [updateEnv_ne _ _ (show d ≠ u by dsimp +zetaDelta only []; omega),
                    updateEnv_ne _ _ (show d ≠ v by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_same, updateEnv_same]⟩,
              ⟨rfl, fun ρ L _ => by
                dsimp only [bfsReachIdx]
                simp only [evalSub_add_eq, evalSub_mul_eq]
                rw [evalSub_upd1_congr e1 u su aTerm v0z,
                    evalSub_upd1_congr e2 uVar su aTerm (by omega), ha1 ρ L]
                dsimp only [e1, e2, evalSub, NumTerm.evalLen]
                rw [updateEnv_same, updateEnv_same,
                    updateEnv_ne _ _ (show v ≠ u by dsimp +zetaDelta only []; omega), updateEnv_same,
                    updateEnv_ne _ _ (show vFresh ≠ uVar by dsimp +zetaDelta only []; omega),
                    updateEnv_same]⟩⟩⟩⟩⟩
    (v0Ax (.lt dTerm aTerm)) ?_
  exact v0BAllUse vFresh aTerm vTerm (lhsD.iff rhsD) (lhsDV.iff rhsDV) (by
      set e1 := updateEnv NumTerm.var vFresh vTerm
      have ha1 : ∀ ρ L, evalSub e1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vFresh v0z, evalSub_id_eq]
      have hd1 : ∀ ρ L, evalSub e1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vFresh v0z, evalSub_id_eq]
      have hv1 : ∀ ρ L, evalSub e1 ρ L (.var vFresh) = evalSub NumTerm.var ρ L vTerm := fun _ _ => by
        rw [evalSub_id_eq]; dsimp only [e1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_iff ⟨rfl, fun ρ L _ => by
          dsimp only [bfsReachIdx]
          simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩
        ⟨⟨rfl, fun ρ L _ => by
            dsimp only [bfsReachIdx]
            simp only [evalSub_add_eq, evalSub_mul_eq, hd1 ρ L, ha1 ρ L, hv1 ρ L]⟩,
          ⟨fun ρ L _ => ha1 ρ L, fun su => ⟨⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_congr e1 uVar su aTerm (by omega),
                  evalSub_upd1_congr NumTerm.var uVar su aTerm (by omega), ha1 ρ L,
                  evalSub_upd1_congr e1 uVar su dTerm (by omega),
                  evalSub_upd1_congr NumTerm.var uVar su dTerm (by omega), hd1 ρ L]
              v0es; rw [updateEnv_same, updateEnv_same]⟩,
            ⟨rfl, fun ρ L _ => by
              dsimp only [bfsReachIdx]
              simp only [evalSub_add_eq, evalSub_mul_eq]
              rw [evalSub_upd1_congr e1 uVar su aTerm (by omega),
                  evalSub_upd1_congr NumTerm.var uVar su aTerm (by omega), ha1 ρ L,
                  evalSub_upd1_congr NumTerm.var uVar su vTerm (by omega), evalSub_id_eq]
              dsimp only [e1, evalSub, NumTerm.evalLen]
              rw [updateEnv_same, updateEnv_same,
                  updateEnv_ne _ _ (show vFresh ≠ uVar by dsimp +zetaDelta only []; omega),
                  updateEnv_same]⟩⟩⟩⟩)
    (v0Ax (.lt vTerm aTerm))
    (v0Ax (lhsDV.iff rhsDV))

/-- Monotone step persistence of BFS reachability in `V⁰`: `R(d, v) → R(d + 1, v)` for `d, v < a`. -/
def v0_bfsReach_mono_step (E R : Nat) (aTerm sTerm dTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt dTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm dTerm vTerm) R]
      [.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R] := by
  let uVar := max aTerm.maxVar (max dTerm.maxVar vTerm.maxVar) + 1
  exact ldIffMPR _ _ (v0Wm (v0_bfsReach_step E R aTerm sTerm dTerm vTerm uVar (by dsimp only [uVar]; omega)))
    (orR1' (v0Ax (.mem (bfsReachIdx aTerm dTerm vTerm) R)))

/-- Edge-extension step of BFS reachability in `V⁰`: `R(d, u) ∧ E(u, v) → R(d + 1, v)`. -/
def v0_bfsReach_edge_step (E R : Nat) (aTerm sTerm dTerm uTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt dTerm aTerm, .lt uTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm dTerm uTerm) R, .mem (bfsReachIdx aTerm uTerm vTerm) E]
      [.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R] := by
  let uVar := max aTerm.maxVar (max dTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) + 1
  refine ldIffMPR _ _
    (v0Wm (v0_bfsReach_step E R aTerm sTerm dTerm vTerm uVar (by dsimp only [uVar]; omega))) (orR2' ?_)
  exact v0BExWit uVar aTerm uTerm
    (.and (.mem (bfsReachIdx aTerm dTerm (.var uVar)) R) (.mem (bfsReachIdx aTerm (.var uVar) vTerm) E))
    (.and (.mem (bfsReachIdx aTerm dTerm uTerm) R) (.mem (bfsReachIdx aTerm uTerm vTerm) E))
    ⟨⟨rfl, fun ρ L _ => by
        dsimp only [bfsReachIdx]
        simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_id_eq]
        rw [evalSub_upd1_fresh uVar (t := aTerm) v0z,
            evalSub_upd1_fresh uVar (t := dTerm) v0z]
        v0es; rw [updateEnv_same]⟩,
      ⟨rfl, fun ρ L _ => by
        dsimp only [bfsReachIdx]
        simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_id_eq]
        rw [evalSub_upd1_fresh uVar (t := aTerm) v0z,
            evalSub_upd1_fresh uVar (t := vTerm) v0z]
        v0es; rw [updateEnv_same]⟩⟩
    (v0Ax (.lt uTerm aTerm))
    (andR' (v0Ax (.mem (bfsReachIdx aTerm dTerm uTerm) R))
      (v0Ax (.mem (bfsReachIdx aTerm uTerm vTerm) E)))
private def bfsSourcePred (R : Nat) (aTerm sTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar sTerm.maxVar
  pred dTerm := .imp (.le dTerm aTerm) (.mem (bfsReachIdx aTerm dTerm sTerm) R)
  pred_maxVar dTerm := by
    dsimp only [bfsReachIdx, SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]; omega
  pred_shape D s₁ s₂ t₁ t₂ hf ht := by
    have ha : EqSub D s₁ s₂ aTerm aTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
    have hs : EqSub D s₁ s₂ sTerm sTerm :=
      fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L sTerm fun y hy => hf y (by omega) ρ L hD
    exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD]) ⟨rfl, fun ρ L hD => by
        dsimp only [bfsReachIdx]
        simp only [evalSub_add_eq, evalSub_mul_eq, ht ρ L hD, ha ρ L hD, hs ρ L hD]⟩

/-- `V⁰` proves `R(d, s)` at every depth `d ≤ a` when `s < a`. -/
def v0_bfsReach_source_at (E R : Nat) (aTerm sTerm dTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt sTerm aTerm, .le dTerm aTerm]
      [.mem (bfsReachIdx aTerm dTerm sTerm) R] := by
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, .lt sTerm aTerm]
      [(bfsSourcePred R aTerm sTerm).pred dTerm] := by
    refine v0IndPred (bfsSourcePred R aTerm sTerm) _ [] dTerm ?_ ?_
    · refine impR' ?_
      refine v0Cut1 (.mem sTerm R) (ldIffMPR _ _ (v0Wm (v0_bfsReach_base E R aTerm sTerm sTerm))
          (v0EqRefl sTerm)) ?_
      exact v0MemTransfer R sTerm (bfsReachIdx aTerm .zero sTerm)
        (v0ATrue (.eq sTerm (bfsReachIdx aTerm .zero sTerm)) rfl
          (fun _ _ => by simp [satArithAtomP, bfsReachIdx]) List.mem_cons_self)
        (v0Ax (.mem sTerm R))
    · intro z _
      let z1 := NumTerm.add (.var z) .one
      refine impR' ?_
      refine c1a1 (.le z1 aTerm) (.lt (.var z) aTerm) (fun _ _ h => by
          v0so1 z1) ?_
      refine c1a1 (.lt (.var z) aTerm) (.le (.var z) aTerm) (fun _ _ h => by
          v0so) ?_
      refine v0Cut1 (.mem (bfsReachIdx aTerm (.var z) sTerm) R) (v0ImpElim (.le (.var z) aTerm) _
          (v0W (.ax ((bfsSourcePred R aTerm sTerm).pred (.var z)))
            (by dsimp only [bfsSourcePred]; v0m) (by dsimp only [bfsSourcePred]; v0m))
          (v0Ax (.le (.var z) aTerm))) ?_
      exact v0Wm (v0_bfsReach_mono_step E R aTerm sTerm (.var z) sTerm)
  exact v0ImpElim (.le dTerm aTerm) _ (v0W hind (by v0m) (by dsimp only [bfsSourcePred]; v0m))
    (v0Ax (.le dTerm aTerm))

/-! ## Section 2: Batched Inductive Counting Table (`VNL`) -/

/-- Inner quantifier-free matrix of the positive-layer transition in `indCountStepForm`. -/
def indCountPosBody (R : Nat) (aTerm l p q d i : NumTerm) : SigmaB0Form :=
  let a1 := NumTerm.add aTerm .one
  let base := NumTerm.mul d a1
  .and (.eq (.add i .one) l) (.and (.le base p) (.and (.lt p (.add base a1))
      (.and (.le base q) (.and (.lt q (.add base a1)) (countStepForm R (bfsReachIdx aTerm d i) p q)))))
private theorem indCountPosBody_shape {C : List SigmaB0Form} (R : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ l₁ l₂ p₁ p₂ q₁ q₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : EqSub C s₁ s₂ a₁ a₂)
    (hl : EqSub C s₁ s₂ l₁ l₂)
    (hp : EqSub C s₁ s₂ p₁ p₂)
    (hq : EqSub C s₁ s₂ q₁ q₂)
    (hd : EqSub C s₁ s₂ d₁ d₂)
    (hi : EqSub C s₁ s₂ i₁ i₂) :
    SameArithShapeEnv C s₁ s₂ (indCountPosBody R a₁ l₁ p₁ q₁ d₁ i₁) (indCountPosBody R a₂ l₂ p₂ q₂ d₂ i₂) := by
  have hidx : EqSub C s₁ s₂ (bfsReachIdx a₁ d₁ i₁) (bfsReachIdx a₂ d₂ i₂) := fun ρ L hC => by
    dsimp only [bfsReachIdx]
    simp only [evalSub_add_eq, evalSub_mul_eq, hd ρ L hC, ha ρ L hC, hi ρ L hC]
  exact ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, hi ρ L hC, hl ρ L hC],
    ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hd ρ L hC, ha ρ L hC, hp ρ L hC],
      ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hp ρ L hC, hd ρ L hC, ha ρ L hC],
        ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hd ρ L hC, ha ρ L hC, hq ρ L hC],
          ⟨fun ρ L hC => by simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, hq ρ L hC, hd ρ L hC, ha ρ L hC],
            ⟨⟨⟨rfl, hidx⟩, fun ρ L hC => by simp only [hq ρ L hC, hp ρ L hC]⟩,
              ⟨⟨rfl, hidx⟩, fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, hq ρ L hC, hp ρ L hC]⟩⟩⟩⟩⟩⟩⟩

/-- Pure `Σ^B_0` transition predicate of the batched inductive-counting DAG: layer `0` maps
root `0` to `(d, 0)` for all `0 ≤ d ≤ a`, and layer `l = i + 1` (`0 ≤ i < a`) advances `(d, p)` to
`(d, c)` according to `R(d, i)`. -/
def indCountStepForm (R : Nat) (aTerm l p q : NumTerm) : SigmaB0Form :=
  let dv := max aTerm.maxVar (max l.maxVar (max p.maxVar q.maxVar)) + 1
  let iv := dv + 1
  let a1 := NumTerm.add aTerm .one
  .or (.and (.eq l .zero) (.bEx dv a1 (.eq q (.mul (.var dv) a1))))
    (.bEx dv a1 (.bEx iv aTerm (indCountPosBody R aTerm l p q (.var dv) (.var iv))))
private theorem indCountDagSpec_step_shape (R : Nat) (aTerm : NumTerm) :
    ∀ C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂, (∀ y ≤ aTerm.maxVar, EqSub C s₁ s₂ (.var y) (.var y)) →
      (EqSub C s₁ s₂ l₁ l₂) →
      (EqSub C s₁ s₂ p₁ p₂) →
      (EqSub C s₁ s₂ q₁ q₂) →
      SameArithShapeEnv C s₁ s₂ (indCountStepForm R aTerm l₁ p₁ q₁)
        (indCountStepForm R aTerm l₂ p₂ q₂) := fun C s₁ s₂ l₁ l₂ p₁ p₂ q₁ q₂ hB hl hp hq => by
  have ha : EqSub C s₁ s₂ aTerm aTerm :=
    fun ρ L hC => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hB y hy ρ L hC
  let dv1 := max aTerm.maxVar (max l₁.maxVar (max p₁.maxVar q₁.maxVar)) + 1
  let dv2 := max aTerm.maxVar (max l₂.maxVar (max p₂.maxVar q₂.maxVar)) + 1
  have hdv1_a : aTerm.maxVar < dv1 := by dsimp only [dv1]; clear * -; omega
  have hdv2_a : aTerm.maxVar < dv2 := by dsimp only [dv2]; clear * -; omega
  have hdv1_l : l₁.maxVar < dv1 := by dsimp only [dv1]; clear * -; omega
  have hdv2_l : l₂.maxVar < dv2 := by dsimp only [dv2]; clear * -; omega
  have hdv1_p : p₁.maxVar < dv1 := by dsimp only [dv1]; clear * -; omega
  have hdv2_p : p₂.maxVar < dv2 := by dsimp only [dv2]; clear * -; omega
  have hdv1_q : q₁.maxVar < dv1 := by dsimp only [dv1]; clear * -; omega
  have hdv2_q : q₂.maxVar < dv2 := by dsimp only [dv2]; clear * -; omega
  change SameArithShapeEnv C s₁ s₂
    (.or (.and (.eq l₁ .zero) (.bEx dv1 (.add aTerm .one) (.eq q₁ (.mul (.var dv1) (.add aTerm .one)))))
      (.bEx dv1 (.add aTerm .one) (.bEx (dv1 + 1) aTerm
        (indCountPosBody R aTerm l₁ p₁ q₁ (.var dv1) (.var (dv1 + 1))))))
    (.or (.and (.eq l₂ .zero) (.bEx dv2 (.add aTerm .one) (.eq q₂ (.mul (.var dv2) (.add aTerm .one)))))
      (.bEx dv2 (.add aTerm .one) (.bEx (dv2 + 1) aTerm
        (indCountPosBody R aTerm l₂ p₂ q₂ (.var dv2) (.var (dv2 + 1))))))
  refine ⟨⟨fun ρ L hC => by simp only [evalSub_zero_eq, hl ρ L hC],
      ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hC], fun sd ρ L hC => by
        simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq]
        rw [evalSub_upd1_congr s₁ dv1 sd q₁ hdv1_q, evalSub_upd1_congr s₂ dv2 sd q₂ hdv2_q, hq ρ L hC,
            evalSub_upd1_congr s₁ dv1 sd aTerm hdv1_a, evalSub_upd1_congr s₂ dv2 sd aTerm hdv2_a, ha ρ L hC]
        v0es; rw [updateEnv_same, updateEnv_same]⟩⟩,
    ⟨fun ρ L hC => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hC], fun sd => ?_⟩⟩
  set e1 := updateEnv s₁ dv1 sd; set e2 := updateEnv s₂ dv2 sd
  have ha1 : EqSub C e1 e2 aTerm aTerm := fun ρ L hC => by
    rw [evalSub_upd1_congr s₁ dv1 sd aTerm hdv1_a, evalSub_upd1_congr s₂ dv2 sd aTerm hdv2_a]
    exact ha ρ L hC
  refine ⟨ha1, fun si => ?_⟩
  set f1 := updateEnv e1 (dv1 + 1) si; set f2 := updateEnv e2 (dv2 + 1) si
  exact indCountPosBody_shape R f1 f2 aTerm aTerm l₁ l₂ p₁ p₂ q₁ q₂
    (.var dv1) (.var dv2) (.var (dv1 + 1)) (.var (dv2 + 1))
    (fun ρ L hC => by
      rw [evalSub_upd1_congr e1 (dv1 + 1) si aTerm (Nat.lt_succ_of_lt hdv1_a),
          evalSub_upd1_congr e2 (dv2 + 1) si aTerm (Nat.lt_succ_of_lt hdv2_a)]
      exact ha1 ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_upd1_congr e1 (dv1 + 1) si l₁ (Nat.lt_succ_of_lt hdv1_l), evalSub_upd1_congr s₁ dv1 sd l₁ hdv1_l,
          evalSub_upd1_congr e2 (dv2 + 1) si l₂ (Nat.lt_succ_of_lt hdv2_l),
          evalSub_upd1_congr s₂ dv2 sd l₂ hdv2_l]
      exact hl ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_upd1_congr e1 (dv1 + 1) si p₁ (Nat.lt_succ_of_lt hdv1_p), evalSub_upd1_congr s₁ dv1 sd p₁ hdv1_p,
          evalSub_upd1_congr e2 (dv2 + 1) si p₂ (Nat.lt_succ_of_lt hdv2_p),
          evalSub_upd1_congr s₂ dv2 sd p₂ hdv2_p]
      exact hp ρ L hC)
    (fun ρ L hC => by
      rw [evalSub_upd1_congr e1 (dv1 + 1) si q₁ (Nat.lt_succ_of_lt hdv1_q), evalSub_upd1_congr s₁ dv1 sd q₁ hdv1_q,
          evalSub_upd1_congr e2 (dv2 + 1) si q₂ (Nat.lt_succ_of_lt hdv2_q),
          evalSub_upd1_congr s₂ dv2 sd q₂ hdv2_q]
      exact hq ρ L hC)
    (fun _ _ _ => by
      dsimp only [f1, f2, e1, e2, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self dv1)),
          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_succ_self dv2)),
          updateEnv_same, updateEnv_same])
    (fun _ _ _ => by dsimp only [f1, f2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
private theorem indCountDagSpec_step_str_le (R : Nat) (aTerm l p q : NumTerm)
    (hl : numTermMaxStrVar l = 0) (hp : numTermMaxStrVar p = 0) (hq : numTermMaxStrVar q = 0) :
    sigmaB0MaxStrVar (indCountStepForm R aTerm l p q) ≤ max R (numTermMaxStrVar aTerm) := by
  dsimp only [indCountStepForm, indCountPosBody, countStepForm, bfsReachIdx, sigmaB0MaxStrVar, numTermMaxStrVar]
  rw [hl, hp, hq]
  simp only [Nat.max_zero, Nat.max_le, Nat.zero_le, Nat.le_max_left, Nat.le_max_right, and_self]

/-- Layered-DAG specification for batched inductive counting across all `0 ≤ d ≤ a` simultaneously
(`a + 2` layers of width `(a + 1)²`). -/
def indCountDagSpec (R : Nat) (aTerm : NumTerm) : LayeredDagSpec where
  layersTerm := .add aTerm .one
  widthTerm := .mul (.add aTerm .one) (.add aTerm .one)
  baseVar := aTerm.maxVar
  layers_le := by dsimp only [NumTerm.maxVar]; clear * -; omega
  width_le := by dsimp only [NumTerm.maxVar]; clear * -; omega
  step := indCountStepForm R aTerm
  step_shape := indCountDagSpec_step_shape R aTerm
  maxStrVar := max R (numTermMaxStrVar aTerm)
  layers_str_le := by dsimp only [numTermMaxStrVar]; omega
  width_str_le := by dsimp only [numTermMaxStrVar, Nat.max_zero]; omega
  step_str_le := indCountDagSpec_step_str_le R aTerm

/-- Flat bit index `(i + 1) * (a + 1)² + (d * (a + 1) + c)` inside the batched inductive-counting
table `N`. -/
def indCountIdx (aTerm dTerm iTerm cTerm : NumTerm) : NumTerm :=
  let a1 := NumTerm.add aTerm .one
  .add (.mul (.add iTerm .one) (.mul a1 a1)) (.add (.mul dTerm a1) cTerm)

/-- Pure `Σ^B_0` specification `indCountForm R N aTerm`: `N` is the `(a + 2) × (a + 1)²` batched
inductive-counting table for `R` across `0 ≤ d, i, c ≤ a`. -/
def indCountForm (R N : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  layeredDagForm (indCountDagSpec R aTerm) N

/-- Renaming `N` to `N'` in `indCountForm R N aTerm` yields `indCountForm R N' aTerm` whenever
`N ≠ R` and `N` is absent from `aTerm`. -/
theorem sigmaB0RenameStr_indCountForm (R N N' : Nat) (aTerm : NumTerm)
    (hNR : N ≠ R) (hNa : aTerm.hasStrVar N = false) :
    sigmaB0RenameStr N N' (indCountForm R N aTerm) = indCountForm R N' aTerm := by
  have ha := numTermRenameStr_unused N N' aTerm hNa
  dsimp only [indCountForm, layeredDagForm, indCountDagSpec, indCountStepForm, indCountPosBody,
    countStepForm, bfsReachIdx, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    sigmaB0RenameStr, numTermRenameStr]
  simp [ha, Ne.symm hNR]

/-- `indCountForm` mentions no string variable `Z` distinct from `R` and `N` and absent from `aTerm`. -/
theorem indCountForm_hasStrVar (R N Z : Nat) (aTerm : NumTerm)
    (hZR : Z ≠ R) (hZN : Z ≠ N) (hZa : aTerm.hasStrVar Z = false) :
    (indCountForm R N aTerm).hasStrVar Z = false := by
  dsimp only [indCountForm, layeredDagForm, indCountDagSpec, indCountStepForm, indCountPosBody,
    countStepForm, bfsReachIdx, LayeredDagSpec.nodeIdx, SigmaB0Form.iff, SigmaB0Form.imp,
    SigmaB0Form.hasStrVar, NumTerm.hasStrVar]
  simp [hZa, Ne.symm hZR, Ne.symm hZN]

/-- `VNL` unconditionally proves the existence of the batched inductive-counting table `N`
satisfying `indCountForm R N aTerm`. -/
def vnl_proves_ind_count (R N : Nat) (aTerm : NumTerm)
    (hNR : N ≠ R) (hNa : aTerm.hasStrVar N = false) :
    VNLProof [] [] [.bExStr N (.mul (.add (.add aTerm .one) .one) (.mul (.add aTerm .one) (.add aTerm .one)))
      (indCountForm R N aTerm)] :=
  vnl_layered_dag_any (indCountDagSpec R aTerm) N fun N' _ => sigmaB0RenameStr_indCountForm R N N' aTerm hNR hNa
private def v0_indDag_base (R N : Nat) (aTerm qTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt qTerm (.mul (.add aTerm .one) (.add aTerm .one))]
      [(SigmaB0Form.mem qTerm N).iff (.eq qTerm .zero)] :=
  v0_layeredDag_base (indCountDagSpec R aTerm) N qTerm
private def v0_indDag_step (R N : Nat) (aTerm lTerm qTerm : NumTerm)
    (pVar : Nat) (hp : max aTerm.maxVar (max lTerm.maxVar qTerm.maxVar) < pVar) :
    V0ExtProof [indCountForm R N aTerm, .lt lTerm (.add aTerm .one),
      .lt qTerm (.mul (.add aTerm .one) (.add aTerm .one))]
      [(SigmaB0Form.mem (.add (.mul (.add lTerm .one) (.mul (.add aTerm .one) (.add aTerm .one))) qTerm) N).iff
        (.bEx pVar (.mul (.add aTerm .one) (.add aTerm .one))
          (.and (.mem (.add (.mul lTerm (.mul (.add aTerm .one) (.add aTerm .one))) (.var pVar)) N)
            (indCountStepForm R aTerm lTerm (.var pVar) qTerm)))] :=
  v0_layeredDag_step (indCountDagSpec R aTerm) N lTerm qTerm pVar hp
private theorem indCountStep_pV_shape (R N : Nat) (aTerm l t q : NumTerm) (pV : Nat)
    (hpV : max aTerm.maxVar (max l.maxVar q.maxVar) < pV) :
    let W := NumTerm.mul (.add aTerm .one) (.add aTerm .one)
    SameArithShapeEnv [] (updateEnv NumTerm.var pV t) NumTerm.var
      (.and (.mem (.add (.mul l W) (.var pV)) N) (indCountStepForm R aTerm l (.var pV) q))
      (.and (.mem (.add (.mul l W) t) N) (indCountStepForm R aTerm l t q)) := by
  intro W
  have ha : aTerm.maxVar < pV := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hpV
  have hl : l.maxVar < pV := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hpV
  have hq : q.maxVar < pV := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hpV
  refine ⟨⟨rfl, fun ρ L _ => by
      simp only [W, evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq,
        evalSub_upd1_fresh pV hl, evalSub_upd1_fresh pV ha, evalSub_id_eq]
      v0es; rw [updateEnv_same]⟩,
    (indCountDagSpec R aTerm).step_shape [] (updateEnv NumTerm.var pV t) NumTerm.var l l (.var pV) t q q
      (fun y hy _ _ _ => by
        dsimp only [indCountDagSpec] at hy
        rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt hy ha))])
      (fun ρ L _ => evalSub_upd1_id hl ρ L)
      (fun ρ L _ => evalSub_upd1_same ρ L)
      (fun ρ L _ => evalSub_upd1_id hq ρ L)⟩
private theorem indCountStep_elim_d_shape (R : Nat) (aTerm l q : NumTerm) (p d' : Nat)
    (hd' : max aTerm.maxVar (max l.maxVar (max p q.maxVar)) + 2 < d') :
    let dv := max aTerm.maxVar (max l.maxVar (max (NumTerm.var p).maxVar q.maxVar)) + 1
    let iv := dv + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var dv (.var d')) NumTerm.var
      (.bEx iv aTerm (indCountPosBody R aTerm l (.var p) q (.var dv) (.var iv)))
      (.bEx iv aTerm (indCountPosBody R aTerm l (.var p) q (.var d') (.var iv))) := by
  intro dv iv
  have ha_dv : aTerm.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have hl_dv : l.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have hp_dv : p < dv := by dsimp only [dv, NumTerm.maxVar]; clear * -; omega
  have hq_dv : q.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have hdv_iv : dv < iv := Nat.lt_succ_self dv
  have hd'_iv : d' ≠ iv := by dsimp only [iv, dv, NumTerm.maxVar] at *; clear * - hd'; omega
  refine ⟨fun ρ L _ => evalSub_upd1_id ha_dv ρ L, fun si => ?_⟩
  set e1 := updateEnv (updateEnv NumTerm.var dv (.var d')) iv si
  set e2 := updateEnv NumTerm.var iv si
  exact indCountPosBody_shape R e1 e2 aTerm aTerm l l (.var p) (.var p) q q (.var dv) (.var d') (.var iv) (.var iv)
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv ha_dv (Nat.lt_trans ha_dv hdv_iv),
        evalSub_upd1_fresh iv (Nat.lt_trans ha_dv hdv_iv)])
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv hl_dv (Nat.lt_trans hl_dv hdv_iv),
        evalSub_upd1_fresh iv (Nat.lt_trans hl_dv hdv_iv)])
    (fun _ _ _ => by
      dsimp only [e1, e2, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_trans hp_dv hdv_iv)), updateEnv_ne _ _ (Nat.ne_of_lt hp_dv),
          updateEnv_ne _ _ (Nat.ne_of_lt (Nat.lt_trans hp_dv hdv_iv))])
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv hq_dv (Nat.lt_trans hq_dv hdv_iv),
        evalSub_upd1_fresh iv (Nat.lt_trans hq_dv hdv_iv)])
    (fun _ _ _ => by
      dsimp only [e1, e2, evalSub, NumTerm.evalLen]
      rw [updateEnv_ne _ _ (Nat.ne_of_lt hdv_iv), updateEnv_same, updateEnv_ne _ _ hd'_iv])
    (fun _ _ _ => by dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same])
private theorem indCountStep_elim_i_shape (R : Nat) (aTerm l q : NumTerm) (p d' i' : Nat)
    (hd' : max aTerm.maxVar (max l.maxVar (max p q.maxVar)) + 2 < d') :
    let iv := max aTerm.maxVar (max l.maxVar (max (NumTerm.var p).maxVar q.maxVar)) + 2
    SameArithShapeEnv [] (updateEnv NumTerm.var iv (.var i')) NumTerm.var
      (indCountPosBody R aTerm l (.var p) q (.var d') (.var iv))
      (indCountPosBody R aTerm l (.var p) q (.var d') (.var i')) := by
  intro iv
  have ha : aTerm.maxVar < iv := by dsimp only [iv, NumTerm.maxVar]; clear * -; omega
  have hl : l.maxVar < iv := by dsimp only [iv, NumTerm.maxVar]; clear * -; omega
  have hp : p < iv := by dsimp only [iv, NumTerm.maxVar]; clear * -; omega
  have hq : q.maxVar < iv := by dsimp only [iv, NumTerm.maxVar]; clear * -; omega
  have hd'_iv : d' ≠ iv := by dsimp only [iv, NumTerm.maxVar] at *; clear * - hd'; omega
  exact indCountPosBody_shape R (updateEnv NumTerm.var iv (.var i')) NumTerm.var
    aTerm aTerm l l (.var p) (.var p) q q (.var d') (.var d') (.var iv) (.var i')
    (fun ρ L _ => evalSub_upd1_id ha ρ L) (fun ρ L _ => evalSub_upd1_id hl ρ L)
    (fun ρ L _ => evalSub_upd1_ne (Nat.ne_of_lt hp) ρ L) (fun ρ L _ => evalSub_upd1_id hq ρ L)
    (fun ρ L _ => evalSub_upd1_ne hd'_iv ρ L) (fun ρ L _ => evalSub_upd1_same ρ L)
private theorem indCountBase_mul_shape (aTerm q : NumTerm) (dv : Nat) (t : NumTerm)
    (hdv : max aTerm.maxVar q.maxVar < dv) :
    let a1 := NumTerm.add aTerm .one
    SameArithShapeEnv [] (updateEnv NumTerm.var dv t) NumTerm.var
      (.eq q (.mul (.var dv) a1)) (.eq q (.mul t a1)) := fun _ _ _ => by
  have ha : aTerm.maxVar < dv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hdv
  have hq : q.maxVar < dv := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hdv
  simp only [evalSub_mul_eq, evalSub_add_eq, evalSub_one_eq, evalSub_id_eq,
    evalSub_upd1_fresh dv hq, evalSub_upd1_fresh dv ha]
  v0es; rw [updateEnv_same]

/-- `V⁰` derives the `i = 0` initialization `N(d, 0, c) ↔ c = 0` for `d, c < a + 1`. -/
def v0_indCount_base (R N : Nat) (aTerm dTerm cTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .lt cTerm (.add aTerm .one)]
      [(SigmaB0Form.mem (indCountIdx aTerm dTerm .zero cTerm) N).iff (.eq cTerm .zero)] := by
  let a1 := NumTerm.add aTerm .one
  let W := NumTerm.mul a1 a1
  let q := NumTerm.add (.mul dTerm a1) cTerm
  let pV := max aTerm.maxVar q.maxVar + 1
  refine v0CutPairLtSq dTerm cTerm aTerm ?_
  refine v0CutZeroLtAddOne aTerm ?_
  let exN := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul .zero W) (.var pV)) N)
    (indCountStepForm R aTerm .zero (.var pV) q))
  let stepIffN := (SigmaB0Form.mem (indCountIdx aTerm dTerm .zero cTerm) N).iff exN
  refine v0Cut1 stepIffN (v0W (v0_indDag_step R N aTerm .zero q pV (Nat.lt_succ_of_le (Nat.max_le.mpr
        ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩)))
      (by v0m) (by dsimp only [stepIffN, indCountIdx]; v0m)) ?_
  refine v0IffR _ _ ?_ ?_
  · refine v0Cut1 exN
      (ldIffMP _ _ (v0Ax stepIffN) (v0Ax (.mem (indCountIdx aTerm dTerm .zero cTerm) N))) ?_
    refine ldBExElimBnd pV W _ pV (fun p => .and (.mem (.add (.mul .zero W) (.var p)) N)
        (indCountStepForm R aTerm .zero (.var p) q))
      (fun p _ => indCountStep_pV_shape R N aTerm .zero (.var p) q pV
        (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
      fun p _ => swapL' (andL' (swapL' ?_))
    let dv := max aTerm.maxVar (max NumTerm.zero.maxVar (max (NumTerm.var p).maxVar q.maxVar)) + 1
    let iv := dv + 1
    change V0ExtProof (.or (.and (.eq .zero .zero) (.bEx dv a1 (.eq q (.mul (.var dv) a1))))
        (.bEx dv a1 (.bEx iv aTerm (indCountPosBody R aTerm .zero (.var p) q (.var dv) (.var iv)))) :: _) _
    refine orL' ?_ ?_
    · refine andL' (swapL' ?_)
      refine ldBExElimBnd dv a1 (.eq q (.mul (.var dv) a1)) dv (fun d0 => .eq q (.mul (.var d0) a1))
        (fun d0 _ => indCountBase_mul_shape aTerm q dv (.var d0) v0z)
        fun d0 _ => ?_
      exact v0A2 (.lt cTerm a1) (.eq q (.mul (.var d0) a1)) (.eq cTerm .zero) rfl rfl rfl fun ρ L h1 h2 => by
          dsimp only [satArithAtomP, q, a1, NumTerm.evalLen] at *
          have hd_eq : ρ d0 = dTerm.evalLen ρ L := quo_eq_of_band h1 (by omega) (by omega)
          rw [hd_eq] at h2; omega
    · refine ldBExElimBnd dv a1 _ iv
        (fun d0 => .bEx iv aTerm (indCountPosBody R aTerm .zero (.var p) q (.var d0) (.var iv)))
        (fun d0 hd0 => indCountStep_elim_d_shape R aTerm .zero q p d0
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hd0 ⊢; omega))
        fun d0 hd0 => swapL' ?_
      refine ldBExElimBnd iv aTerm _ d0 (fun i0 => indCountPosBody R aTerm .zero (.var p) q (.var d0) (.var i0))
        (fun i0 _ => indCountStep_elim_i_shape R aTerm .zero q p d0 i0
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hd0 ⊢; omega))
        fun i0 _ => swapL' (andL'
          (v0ABot1 (.eq (.add (.var i0) .one) .zero) rfl fun _ _ h => Nat.succ_ne_zero _ h))
  · have h0W : V0ExtProof [] [.lt .zero W] :=
      v0ATrue (.lt .zero W) rfl (fun _ _ => Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) List.mem_cons_self
    refine v0Cut1 (.lt .zero W) (v0Wm h0W) ?_
    refine c1w (v0_indDag_base R N aTerm .zero) ?_
    refine v0Cut1 (.mem (.add (.mul .zero W) .zero) N) (v0MemTransfer N .zero (.add (.mul .zero W) .zero)
        (v0ATrue (.eq .zero (.add (.mul .zero W) .zero)) rfl (fun _ _ => by simp [satArithAtomP]) List.mem_cons_self)
        (ldIffMPR _ _ (v0Ax ((SigmaB0Form.mem .zero N).iff (.eq .zero .zero))) (v0EqRefl .zero))) ?_
    let dv0 := max aTerm.maxVar (max NumTerm.zero.maxVar (max NumTerm.zero.maxVar q.maxVar)) + 1
    have hstep0 : V0ExtProof [.lt dTerm a1, .eq cTerm .zero] [indCountStepForm R aTerm .zero .zero q] := by
      refine orR1' (andR' (v0EqRefl .zero) ?_)
      refine c1a1 (.eq cTerm .zero) (.eq q (.mul dTerm a1)) (fun _ _ h => by
          v0so2 q a1) ?_
      exact v0BExWit dv0 a1 dTerm (.eq q (.mul (.var dv0) a1)) (.eq q (.mul dTerm a1))
        (indCountBase_mul_shape aTerm q dv0 dTerm v0z)
        (v0Ax (.lt dTerm a1))
        (v0Ax (.eq q (.mul dTerm a1)))
    refine v0Cut1 (indCountStepForm R aTerm .zero .zero q) (v0Wm hstep0) ?_
    refine v0Cut1 exN (v0BExWit pV W .zero
        (.and (.mem (.add (.mul .zero W) (.var pV)) N) (indCountStepForm R aTerm .zero (.var pV) q))
        (.and (.mem (.add (.mul .zero W) .zero) N) (indCountStepForm R aTerm .zero .zero q))
        (indCountStep_pV_shape R N aTerm .zero .zero q pV (by dsimp +zetaDelta only [NumTerm.maxVar]; omega))
        (v0Ax (.lt .zero W))
        (andR' (v0Ax (.mem (.add (.mul .zero W) .zero) N))
          (v0Ax (indCountStepForm R aTerm .zero .zero q)))) ?_
    exact ldIffMPR _ _ (v0Ax stepIffN) (v0Ax exN)
private theorem indCountFwd_ivf_shape (R : Nat) (aTerm i1 p0 q0 dTerm iTerm : NumTerm) (ivf : Nat)
    (hivf : max aTerm.maxVar (max i1.maxVar (max p0.maxVar (max q0.maxVar (max dTerm.maxVar iTerm.maxVar)))) < ivf) :
    SameArithShapeEnv [] (updateEnv NumTerm.var ivf iTerm) NumTerm.var
      (indCountPosBody R aTerm i1 p0 q0 dTerm (.var ivf))
      (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm) := by
  have ha : aTerm.maxVar < ivf := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hivf
  have hi1 : i1.maxVar < ivf := Nat.lt_of_le_of_lt (maxR (Nat.le_max_left _ _)) hivf
  have hp0 : p0.maxVar < ivf := Nat.lt_of_le_of_lt (maxR (maxR (Nat.le_max_left _ _))) hivf
  have hq0 : q0.maxVar < ivf := Nat.lt_of_le_of_lt (maxR (maxR (maxR (Nat.le_max_left _ _)))) hivf
  have hd : dTerm.maxVar < ivf := Nat.lt_of_le_of_lt (maxR (maxR (maxR (maxR (Nat.le_max_left _ _))))) hivf
  exact indCountPosBody_shape R (updateEnv NumTerm.var ivf iTerm) NumTerm.var
    aTerm aTerm i1 i1 p0 p0 q0 q0 dTerm dTerm (.var ivf) iTerm
    (es1_id ha)
    (es1_id hi1)
    (es1_id hp0)
    (es1_id hq0)
    (es1_id hd)
    (fun _ _ _ => by v0es; rw [updateEnv_same])
private theorem indCountFwd_dv_shape (R : Nat) (aTerm i1 p0 q0 dTerm iTerm : NumTerm) :
    let dv := max aTerm.maxVar (max i1.maxVar (max p0.maxVar q0.maxVar)) + 1
    let iv := dv + 1
    let ivf := max iv (max dTerm.maxVar iTerm.maxVar) + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var dv dTerm) NumTerm.var
      (.bEx iv aTerm (indCountPosBody R aTerm i1 p0 q0 (.var dv) (.var iv)))
      (.bEx ivf aTerm (indCountPosBody R aTerm i1 p0 q0 dTerm (.var ivf))) := by
  intro dv iv ivf
  have ha_dv : aTerm.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have ha_iv : aTerm.maxVar < iv := Nat.lt_trans ha_dv (Nat.lt_succ_self dv)
  have ha_ivf : aTerm.maxVar < ivf := by dsimp only [ivf, iv, dv]; clear * -; omega
  have hi1_dv : i1.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have hp0_dv : p0.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have hq0_dv : q0.maxVar < dv := by dsimp only [dv]; clear * -; omega
  have hd_ivf : dTerm.maxVar < ivf := by dsimp only [ivf]; clear * -; omega
  have hdv_iv : dv ≠ iv := Nat.ne_of_lt (Nat.lt_succ_self dv)
  refine ⟨fun ρ L _ => by rw [evalSub_upd1_fresh dv ha_dv, evalSub_id_eq], fun si => ?_⟩
  exact indCountPosBody_shape R (updateEnv (updateEnv NumTerm.var dv dTerm) iv si) (updateEnv NumTerm.var ivf si)
    aTerm aTerm i1 i1 p0 p0 q0 q0 (.var dv) dTerm (.var iv) (.var ivf)
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv ha_dv ha_iv, evalSub_upd1_fresh ivf ha_ivf])
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv hi1_dv (Nat.lt_trans hi1_dv (Nat.lt_succ_self dv)),
        evalSub_upd1_fresh ivf (by dsimp only [ivf, iv]; clear * - hi1_dv; omega)])
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv hp0_dv (Nat.lt_trans hp0_dv (Nat.lt_succ_self dv)),
        evalSub_upd1_fresh ivf (by dsimp only [ivf, iv]; clear * - hp0_dv; omega)])
    (fun ρ L _ => by rw [evalSub_upd2_fresh_id dv iv hq0_dv (Nat.lt_trans hq0_dv (Nat.lt_succ_self dv)),
        evalSub_upd1_fresh ivf (by dsimp only [ivf, iv]; clear * - hq0_dv; omega)])
    (fun ρ L _ => by
      rw [evalSub_upd1_fresh ivf hd_ivf]
      v0es; rw [updateEnv_ne _ _ hdv_iv, updateEnv_same])
    (fun _ _ _ => by v0es; rw [updateEnv_same, updateEnv_same])

/-- `V⁰` forward step rule for `indCountForm`: `N(d, i, p)` and `countStepForm R (d * a + i) p c`
imply `N(d, i + 1, c)` for `d, p, c < a + 1` and `i < a`. -/
def v0_indCount_step_fwd (R N : Nat) (aTerm dTerm iTerm pTerm cTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .lt iTerm aTerm,
      .lt pTerm (.add aTerm .one), .lt cTerm (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm pTerm) N,
      countStepForm R (bfsReachIdx aTerm dTerm iTerm) pTerm cTerm]
      [.mem (indCountIdx aTerm dTerm (.add iTerm .one) cTerm) N] := by
  let a1 := NumTerm.add aTerm .one
  let W := NumTerm.mul a1 a1
  let base := NumTerm.mul dTerm a1
  let p0 := NumTerm.add base pTerm
  let q0 := NumTerm.add base cTerm
  let i1 := NumTerm.add iTerm .one
  let pV := max aTerm.maxVar (max i1.maxVar (max p0.maxVar q0.maxVar)) + 1
  refine v0CutPairLtSq dTerm pTerm aTerm ?_
  refine v0CutPairLtSq dTerm cTerm aTerm ?_
  refine v0CutSuccLtSucc iTerm aTerm ?_
  let exN := SigmaB0Form.bEx pV W (.and (.mem (.add (.mul i1 W) (.var pV)) N)
    (indCountStepForm R aTerm i1 (.var pV) q0))
  let stepIffN := (SigmaB0Form.mem (indCountIdx aTerm dTerm i1 cTerm) N).iff exN
  refine v0Cut1 stepIffN (v0W (v0_indDag_step R N aTerm i1 q0 pV (Nat.lt_succ_of_le (Nat.max_le.mpr
        ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨maxR (Nat.le_max_left _ _), maxR (maxR (Nat.le_max_right _ _))⟩⟩)))
      (by v0m)
      (by dsimp only [stepIffN, exN, indCountIdx, i1, W, q0, base, a1]; v0m)) ?_
  have hcsShift : V0ExtProof [countStepForm R (bfsReachIdx aTerm dTerm iTerm) pTerm cTerm]
      [countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0] := by
    refine orL' ?_ ?_
    · exact andL' (orR1' (andR'
        (v0Ax (.neg (.mem (bfsReachIdx aTerm dTerm iTerm) R)))
        (v0A1 (.eq cTerm pTerm) (.eq q0 p0) rfl rfl fun _ _ h => by
          v0so2 p0 q0)))
    · exact andL' (orR2' (andR'
        (v0Ax (.mem (bfsReachIdx aTerm dTerm iTerm) R))
        (v0A1 (.eq cTerm (.add pTerm .one)) (.eq q0 (.add p0 .one)) rfl rfl fun _ _ h => by
          v0so2 p0 q0)))
  refine v0Cut1 (countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0) (v0Wm hcsShift) ?_
  let dv := max aTerm.maxVar (max i1.maxVar (max p0.maxVar q0.maxVar)) + 1
  let iv := dv + 1
  let ivf := max iv (max dTerm.maxVar iTerm.maxVar) + 1
  have hposBody : V0ExtProof [.lt pTerm a1, .lt cTerm a1, countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0]
      [indCountPosBody R aTerm i1 p0 q0 dTerm iTerm] :=
    andR' (v0EqRefl i1)
      (andR' (v0ATrue (.le base p0) rfl (fun _ _ => Nat.le_add_right _ _) List.mem_cons_self)
        (andR' (v0A1 (.lt pTerm a1) (.lt p0 (.add base a1)) rfl rfl fun _ _ h => Nat.add_lt_add_left h _)
          (andR' (v0ATrue (.le base q0) rfl (fun _ _ => Nat.le_add_right _ _) List.mem_cons_self)
            (andR' (v0A1 (.lt cTerm a1) (.lt q0 (.add base a1)) rfl rfl fun _ _ h => Nat.add_lt_add_left h _)
              (v0Ax (countStepForm R (bfsReachIdx aTerm dTerm iTerm) p0 q0))))))
  refine v0Cut1 (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm) (v0Wm hposBody) ?_
  let innerEx := SigmaB0Form.bEx ivf aTerm (indCountPosBody R aTerm i1 p0 q0 dTerm (.var ivf))
  refine v0Cut1 innerEx (v0BExWit ivf aTerm iTerm (indCountPosBody R aTerm i1 p0 q0 dTerm (.var ivf))
      (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm)
      (indCountFwd_ivf_shape R aTerm i1 p0 q0 dTerm iTerm ivf
        (let hm : max aTerm.maxVar (max i1.maxVar (max p0.maxVar q0.maxVar)) < ivf :=
          Nat.lt_trans (Nat.lt_succ_self _)
            (Nat.lt_trans (Nat.lt_succ_self dv) (Nat.lt_succ_of_le (Nat.le_max_left _ _)))
         Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hm,
          Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (maxR (Nat.le_max_left _ _)) hm,
            Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (maxR (maxR (Nat.le_max_left _ _))) hm,
              Nat.max_lt.mpr ⟨Nat.lt_of_le_of_lt (maxR (maxR (Nat.le_max_right _ _))) hm,
                Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩⟩⟩⟩))
      (v0Ax (.lt iTerm aTerm))
      (v0Ax (indCountPosBody R aTerm i1 p0 q0 dTerm iTerm))) ?_
  refine v0Cut1 (indCountStepForm R aTerm i1 p0 q0) (orR2' (v0BExWit dv a1 dTerm
      (.bEx iv aTerm (indCountPosBody R aTerm i1 p0 q0 (.var dv) (.var iv)))
      innerEx
      (indCountFwd_dv_shape R aTerm i1 p0 q0 dTerm iTerm)
      (v0Ax (.lt dTerm a1))
      (v0Ax innerEx))) ?_
  refine v0Cut1 exN (v0BExWit pV W p0
      (.and (.mem (.add (.mul i1 W) (.var pV)) N) (indCountStepForm R aTerm i1 (.var pV) q0))
      (.and (.mem (.add (.mul i1 W) p0) N) (indCountStepForm R aTerm i1 p0 q0))
      (indCountStep_pV_shape R N aTerm i1 p0 q0 pV (Nat.lt_succ_of_le (Nat.max_le.mpr
        ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨maxR (Nat.le_max_left _ _), maxR (maxR (Nat.le_max_right _ _))⟩⟩)))
      (v0Ax (.lt p0 W))
      (andR' (v0W (.ax (.mem (indCountIdx aTerm dTerm iTerm pTerm) N))
          (by v0m) (by dsimp only [indCountIdx, i1, W, p0, base, a1]; v0m))
        (v0Ax (indCountStepForm R aTerm i1 p0 q0)))) ?_
  exact ldIffMPR _ _ (v0Ax stepIffN) (v0Ax exN)

/-- Single-premise disjunctive arithmetic deduction rule `a ⊢ b ∨ c` in `V0ExtProof`. -/
def v0A1Or (a b c : SigmaB0Form)
    (ha : a.isArithAtom = true) (hb : b.isArithAtom = true) (hc : c.isArithAtom = true)
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b ∨ satArithAtomP ρ L c) :
    V0ExtProof [a] [.or b c] := by
  have hbase : V0ExtProof [a] [b, c] := V0ExtProof.basicArith (Γ := [a]) (Δ := [b, c])
      (fun _ hx => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> assumption)
      fun ρ L hall => by
        have ha' : satArithAtomP ρ L a := by
          have h0 := hall a List.mem_cons_self
          cases a <;> simp [satArithAtom, satArithAtomP] at h0 ⊢ <;> exact h0
        rcases h ρ L ha' with hb' | hc'
        · refine ⟨b, List.mem_cons_self, ?_⟩
          cases b <;> simp [satArithAtom, satArithAtomP] at hb' ⊢ <;> exact hb'
        · refine ⟨c, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          cases c <;> simp [satArithAtom, satArithAtomP] at hc' ⊢ <;> exact hc'
  exact .cut c (.cut b (v0Wm hbase) (v0Wm (.orR₁ b c (.ax b))))
    (v0Wm (.orR₂ b c (.ax c)))
private abbrev c1or (a b c : SigmaB0Form) {Γ Δ : List SigmaB0Form}
    (h : ∀ ρ L, satArithAtomP ρ L a → satArithAtomP ρ L b ∨ satArithAtomP ρ L c)
    (k : V0ExtProof (.or b c :: Γ) Δ) (hma : a ∈ Γ := by v0m)
    (ha : a.isArithAtom = true := by rfl) (hb : b.isArithAtom = true := by rfl)
    (hc : c.isArithAtom = true := by rfl) : V0ExtProof Γ Δ :=
  v0Cut1 (.or b c) (v0Wm (v0A1Or a b c ha hb hc h)) k

/-- Congruence of `evalSub` across `indCountIdx`. -/
theorem indCountIdx_evalSub {s₁ s₂ : Nat → NumTerm}
    {a₁ a₂ d₁ d₂ i₁ i₂ c₁ c₂ : NumTerm} {ρ L : Nat → Nat}
    (ha : evalSub s₁ ρ L a₁ = evalSub s₂ ρ L a₂)
    (hd : evalSub s₁ ρ L d₁ = evalSub s₂ ρ L d₂)
    (hi : evalSub s₁ ρ L i₁ = evalSub s₂ ρ L i₂)
    (hc : evalSub s₁ ρ L c₁ = evalSub s₂ ρ L c₂) :
    evalSub s₁ ρ L (indCountIdx a₁ d₁ i₁ c₁) = evalSub s₂ ρ L (indCountIdx a₂ d₂ i₂ c₂) := by
  dsimp only [indCountIdx]
  simp only [evalSub_add_eq, evalSub_mul_eq, evalSub_one_eq, ha, hd, hi, hc]

/-- First-order `maxVar` bound for `indCountIdx`. -/
theorem indCountIdx_maxVar (a d i c : NumTerm) :
    (indCountIdx a d i c).maxVar ≤ max a.maxVar (max d.maxVar (max i.maxVar c.maxVar)) := by
  dsimp only [indCountIdx, NumTerm.maxVar]
  simp only [Nat.max_zero, Nat.max_self, Nat.max_le]
  exact ⟨⟨maxR (maxR (Nat.le_max_left _ _)), Nat.le_max_left _ _⟩, ⟨⟨maxR (Nat.le_max_left _ _), Nat.le_max_left _ _⟩,
      maxR (maxR (Nat.le_max_right _ _))⟩⟩
private theorem indCountBackBody_shape (R N : Nat) (aTerm dTerm iTerm cTerm : NumTerm)
    (pVar m : Nat) (hp : max aTerm.maxVar (max dTerm.maxVar (max iTerm.maxVar cTerm.maxVar)) < pVar) :
    SameArithShapeEnv [] (updateEnv NumTerm.var pVar (.var m)) NumTerm.var
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var pVar)) N)
        (countStepForm R (bfsReachIdx aTerm dTerm iTerm) (.var pVar) cTerm))
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N)
        (countStepForm R (bfsReachIdx aTerm dTerm iTerm) (.var m) cTerm)) := by
  set s1 := updateEnv NumTerm.var pVar (.var m)
  have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by clear * - hp; omega), evalSub_id_eq]
  have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by clear * - hp; omega), evalSub_id_eq]
  have hi : ∀ ρ L, evalSub s1 ρ L iTerm = evalSub NumTerm.var ρ L iTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by clear * - hp; omega), evalSub_id_eq]
  have hc : ∀ ρ L, evalSub s1 ρ L cTerm = evalSub NumTerm.var ρ L cTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pVar (by clear * - hp; omega), evalSub_id_eq]
  have hpv : ∀ ρ L, evalSub s1 ρ L (.var pVar) = evalSub NumTerm.var ρ L (.var m) := fun _ _ => by
    dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L) (hpv ρ L)⟩,
    ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L)⟩, fun ρ L _ => by rw [hc ρ L, hpv ρ L]⟩,
     ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L)⟩,
      fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq, hc ρ L, hpv ρ L]⟩⟩⟩

/-- `V⁰` backward step elimination for `indCountForm`: from `N(d, i + 1, c)` (`d, c < a + 1`,
`i < a`), derives `∃ p < a + 1, N(d, i, p) ∧ countStepForm R (bfsReachIdx a d i) p c`. -/
def v0_indCount_step_back (R N : Nat) (aTerm dTerm iTerm cTerm : NumTerm)
    (pVar : Nat) (hp : max aTerm.maxVar (max dTerm.maxVar (max iTerm.maxVar cTerm.maxVar)) < pVar) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .lt iTerm aTerm,
      .lt cTerm (.add aTerm .one), .mem (indCountIdx aTerm dTerm (.add iTerm .one) cTerm) N]
      [.bEx pVar (.add aTerm .one) (.and (.mem (indCountIdx aTerm dTerm iTerm (.var pVar)) N)
          (countStepForm R (bfsReachIdx aTerm dTerm iTerm) (.var pVar) cTerm))] := by
  let a1 := NumTerm.add aTerm .one
  let W := NumTerm.mul a1 a1
  let i1 := NumTerm.add iTerm .one
  let base := NumTerm.mul dTerm a1
  let q0 := NumTerm.add base cTerm
  let rawPV := max pVar (max aTerm.maxVar (max i1.maxVar q0.maxVar)) + 1
  refine v0CutSuccLtSucc iTerm aTerm ?_
  refine v0CutPairLtSq dTerm cTerm aTerm ?_
  let exN := SigmaB0Form.bEx rawPV W
    (.and (.mem (.add (.mul i1 W) (.var rawPV)) N) (indCountStepForm R aTerm i1 (.var rawPV) q0))
  let stepIffN := (SigmaB0Form.mem (.add (.mul (.add i1 .one) W) q0) N).iff exN
  refine v0Cut1 stepIffN (v0Wm (v0_indDag_step R N aTerm i1 q0 rawPV v0z)) ?_
  refine v0Cut1 exN (ldIffMP _ _ (v0Ax stepIffN)
      (v0W (.ax (.mem (indCountIdx aTerm dTerm i1 cTerm) N))
        (by v0m) (by dsimp only [indCountIdx, i1, W, q0, base, a1]; v0m))) ?_
  refine ldBExElimBnd rawPV W _ rawPV
    (fun p => .and (.mem (.add (.mul i1 W) (.var p)) N) (indCountStepForm R aTerm i1 (.var p) q0))
    (fun p _ => indCountStep_pV_shape R N aTerm i1 (.var p) q0 rawPV v0z)
    fun p hp0 => swapL' (andL' (swapL' ?_))
  refine orL' (andL' (v0ABot1 (.eq i1 .zero) rfl fun _ _ h => Nat.succ_ne_zero _ h)) ?_
  let dv := max aTerm.maxVar (max i1.maxVar (max (NumTerm.var p).maxVar q0.maxVar)) + 1
  let iv := dv + 1
  refine ldBExElimBnd dv a1 (.bEx iv aTerm (indCountPosBody R aTerm i1 (.var p) q0 (.var dv) (.var iv))) (max p iv)
    (fun d' => .bEx iv aTerm (indCountPosBody R aTerm i1 (.var p) q0 (.var d') (.var iv)))
    (fun d' hd' => indCountStep_elim_d_shape R aTerm i1 q0 p d'
      (by dsimp +zetaDelta only [NumTerm.maxVar] at hd' ⊢; omega))
    fun d' hd' => swapL' ?_
  refine ldBExElimBnd iv aTerm (indCountPosBody R aTerm i1 (.var p) q0 (.var d') (.var iv)) d'
    (fun i' => indCountPosBody R aTerm i1 (.var p) q0 (.var d') (.var i'))
    (fun i' _ => indCountStep_elim_i_shape R aTerm i1 q0 p d' i'
      (by dsimp +zetaDelta only [NumTerm.maxVar] at hd' ⊢; omega))
    fun i' hi' => swapL' ?_
  refine andL' (swapL' (andL' (swapL' (andL'
    (swapL' (andL' (swapL' (andL' ?_))))))))
  refine c1a1 (.eq (.add (.var i') .one) i1) (.eq (.var i') iTerm) (fun _ _ h => by
      v0so1 i1) ?_
  refine v0Cut1 (.eq (.var d') dTerm)
    (v0A3 (.le (.mul (.var d') a1) q0) (.lt q0 (.add (.mul (.var d') a1) a1)) (.lt cTerm a1)
      (.eq (.var d') dTerm) rfl rfl rfl rfl fun _ _ h1 h2 h3 => quo_eq_of_band h3 h1 h2) ?_
  refine v0SubElim base (.var p) (max pVar i')
    (v0A2 (.le (.mul (.var d') a1) (.var p)) (.eq (.var d') dTerm) (.le base (.var p)) rfl rfl rfl fun _ _ h1 h2 => by
        dsimp only [satArithAtomP, base, NumTerm.evalLen] at *; rw [← h2]; exact h1)
    fun m hm => ?_
  refine v0Cut1 (.lt (.var m) a1)
    (v0A3 (.eq (.var p) (.add base (.var m))) (.lt (.var p) (.add (.mul (.var d') a1) a1))
      (.eq (.var d') dTerm) (.lt (.var m) a1) rfl rfl rfl rfl fun _ _ h1 h2 h3 => by
        dsimp only [satArithAtomP, base, NumTerm.evalLen] at *; rw [h3, h1] at h2; omega) ?_
  refine v0Cut1 (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N)
    (v0MemTransfer N (.add (.mul i1 W) (.var p)) (indCountIdx aTerm dTerm iTerm (.var m))
      (v0A1 (.eq (.var p) (.add base (.var m)))
        (.eq (.add (.mul i1 W) (.var p)) (indCountIdx aTerm dTerm iTerm (.var m))) rfl rfl
        fun _ _ h => by dsimp only [satArithAtomP, indCountIdx, i1, W, base, a1, NumTerm.evalLen] at *; rw [h])
      (v0Ax (.mem (.add (.mul i1 W) (.var p)) N))) ?_
  let bitOld := bfsReachIdx aTerm (.var d') (.var i')
  let bitNew := bfsReachIdx aTerm dTerm iTerm
  refine c1a2 (.eq (.var d') dTerm) (.eq (.var i') iTerm) (.eq bitOld bitNew)
      (fun _ _ h1 h2 => by dsimp only [satArithAtomP, bitOld, bitNew, bfsReachIdx, NumTerm.evalLen] at *; rw [h1, h2])
          ?_
  refine v0Cut1 (countStepForm R bitNew (.var m) cTerm)
    (ldWL (Γ := [countStepForm R bitOld (.var p) q0, .eq bitOld bitNew, .eq (.var p) (.add base (.var m))]) (orL'
        (andL' (orR1' (andR' (.negR _ (swapL' (.negL _ (v0MemTransfer R bitNew bitOld
            (v0A1 (.eq bitOld bitNew) (.eq bitNew bitOld) rfl rfl fun _ _ h => h.symm)
            (v0Ax (.mem bitNew R))))))
          (v0A2 (.eq q0 (.var p)) (.eq (.var p) (.add base (.var m))) (.eq cTerm (.var m))
            rfl rfl rfl fun _ _ h1 h2 => by
              v0so2 q0 base))))
        (andL' (orR2' (andR' (v0MemTransfer R bitOld bitNew (v0Ax (.eq bitOld bitNew))
            (v0Ax (.mem bitOld R)))
          (v0A2 (.eq q0 (.add (.var p) .one)) (.eq (.var p) (.add base (.var m)))
            (.eq cTerm (.add (.var m) .one)) rfl rfl rfl fun _ _ h1 h2 => by
              v0so2 q0 base)))))
      (by v0m)) ?_
  exact v0BExWit pVar a1 (.var m) (.and (.mem (indCountIdx aTerm dTerm iTerm (.var pVar)) N)
      (countStepForm R bitNew (.var pVar) cTerm))
    (.and (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N) (countStepForm R bitNew (.var m) cTerm))
    (indCountBackBody_shape R N aTerm dTerm iTerm cTerm pVar m hp)
    (v0Ax (.lt (.var m) a1))
    (andR' (v0Ax (.mem (indCountIdx aTerm dTerm iTerm (.var m)) N))
      (v0Ax (countStepForm R bitNew (.var m) cTerm)))

/-- Pointwise uniqueness formula `∀ c₁, c₂ < a + 1, N(d, i, c₁) → N(d, i, c₂) → c₁ = c₂`. -/
def indCountUniqAtForm (N : Nat) (aTerm dTerm iTerm : NumTerm) : SigmaB0Form :=
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let c2 := c1 + 1
  let a1 := NumTerm.add aTerm .one
  .bAll c1 a1 (.bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var c1) (.var c2)))))
private theorem indCountUniqAtForm_maxVar (N : Nat) (aTerm dTerm iTerm : NumTerm) :
    (indCountUniqAtForm N aTerm dTerm iTerm).maxVar ≤ max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2 := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let c2 := c1 + 1
  let a1 := NumTerm.add aTerm .one
  change (SigmaB0Form.bAll c1 a1 (.bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var c1) (.var c2)))))).maxVar ≤ c1 + 1
  have h1 := indCountIdx_maxVar aTerm dTerm iTerm (.var c1)
  have h2 := indCountIdx_maxVar aTerm dTerm iTerm (.var c2)
  have ha : aTerm.maxVar ≤ c1 := Nat.le_succ_of_le (Nat.le_max_left _ _)
  have hd : dTerm.maxVar ≤ c1 := Nat.le_succ_of_le (maxR (Nat.le_max_left _ _))
  have hi : iTerm.maxVar ≤ c1 := Nat.le_succ_of_le (maxR (Nat.le_max_right _ _))
  have h1' : (indCountIdx aTerm dTerm iTerm (.var c1)).maxVar ≤ c1 :=
    Nat.le_trans h1 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hd, Nat.max_le.mpr ⟨hi, Nat.le_refl _⟩⟩⟩)
  have h2' : (indCountIdx aTerm dTerm iTerm (.var c2)).maxVar ≤ c1 + 1 :=
    Nat.le_trans h2 (Nat.max_le.mpr ⟨Nat.le_succ_of_le ha,
      Nat.max_le.mpr ⟨Nat.le_succ_of_le hd, Nat.max_le.mpr ⟨Nat.le_succ_of_le hi, Nat.le_refl _⟩⟩⟩)
  dsimp only [SigmaB0Form.imp, SigmaB0Form.or, SigmaB0Form.neg, SigmaB0Form.maxVar, NumTerm.maxVar, a1]
  dsimp only [c2] at h2' ⊢
  simp only [Nat.max_zero, Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact Nat.le_refl _
    | exact Nat.le_succ _ | exact Nat.le_succ_of_le ha | exact Nat.le_succ_of_le h1' | exact h2'
private theorem indCountUniqAtForm_shape {D : List SigmaB0Form} (N : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : EqSub D s₁ s₂ a₁ a₂)
    (hd : EqSub D s₁ s₂ d₁ d₂)
    (hi : EqSub D s₁ s₂ i₁ i₂) :
    SameArithShapeEnv D s₁ s₂ (indCountUniqAtForm N a₁ d₁ i₁) (indCountUniqAtForm N a₂ d₂ i₂) := by
  dsimp only [indCountUniqAtForm]
  let c1a := max a₁.maxVar (max d₁.maxVar i₁.maxVar) + 1
  let c1b := max a₂.maxVar (max d₂.maxVar i₂.maxVar) + 1
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hD], fun u1 => ?_⟩
  refine ⟨fun ρ L hD => by
    simp only [evalSub_add_eq, evalSub_one_eq]
    rw [evalSub_upd1_congr s₁ c1a u1 a₁ v0z,
        evalSub_upd1_congr s₂ c1b u1 a₂ v0z, ha ρ L hD], fun u2 => ?_⟩
  set e1 := updateEnv (updateEnv s₁ c1a u1) (c1a + 1) u2
  set e2 := updateEnv (updateEnv s₂ c1b u1) (c1b + 1) u2
  have hae : EqSub D e1 e2 a₁ a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 a₁ v0z,
        evalSub_upd1_congr s₁ c1a u1 a₁ v0z,
        evalSub_upd1_congr _ (c1b + 1) u2 a₂ v0z,
        evalSub_upd1_congr s₂ c1b u1 a₂ v0z]; exact ha ρ L hD
  have hde : EqSub D e1 e2 d₁ d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 d₁ v0z,
        evalSub_upd1_congr s₁ c1a u1 d₁ v0z,
        evalSub_upd1_congr _ (c1b + 1) u2 d₂ v0z,
        evalSub_upd1_congr s₂ c1b u1 d₂ v0z]; exact hd ρ L hD
  have hie : EqSub D e1 e2 i₁ i₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 i₁ v0z,
        evalSub_upd1_congr s₁ c1a u1 i₁ v0z,
        evalSub_upd1_congr _ (c1b + 1) u2 i₂ v0z,
        evalSub_upd1_congr s₂ c1b u1 i₂ v0z]; exact hi ρ L hD
  have hu1 : ∀ ρ L, evalSub e1 ρ L (.var c1a) = evalSub e2 ρ L (.var c1b) := fun ρ L => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    simp only [updateEnv_same, updateEnv_ne _ _ (show c1a ≠ c1a + 1 by omega),
      updateEnv_ne _ _ (show c1b ≠ c1b + 1 by omega)]
  have hu2 : ∀ ρ L, evalSub e1 ρ L (.var (c1a + 1)) = evalSub e2 ρ L (.var (c1b + 1)) := fun ρ L => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp ⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (hde ρ L hD) (hie ρ L hD) (hu1 ρ L)⟩
    (sameShape_imp ⟨rfl, fun ρ L hD => indCountIdx_evalSub
        (hae ρ L hD) (hde ρ L hD) (hie ρ L hD) (hu2 ρ L)⟩
      (fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L]))
private theorem indCountUniqBody_shape {s₁ s₂ : Nat → NumTerm} (N : Nat) (a d i x₁ x₂ y₁ y₂ : NumTerm)
    (ha : ∀ ρ L, evalSub s₁ ρ L a = evalSub s₂ ρ L a)
    (hd : ∀ ρ L, evalSub s₁ ρ L d = evalSub s₂ ρ L d)
    (hi : ∀ ρ L, evalSub s₁ ρ L i = evalSub s₂ ρ L i)
    (hx : ∀ ρ L, evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂)
    (hy : ∀ ρ L, evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) :
    SameArithShapeEnv [] s₁ s₂
      (.imp (.mem (indCountIdx a d i x₁) N) (.imp (.mem (indCountIdx a d i y₁) N) (.eq x₁ y₁)))
      (.imp (.mem (indCountIdx a d i x₂) N) (.imp (.mem (indCountIdx a d i y₂) N) (.eq x₂ y₂))) :=
  sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L) (hx ρ L)⟩
    (sameShape_imp ⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L) (hy ρ L)⟩
      (fun ρ L _ => by rw [hx ρ L, hy ρ L]))
private theorem indCountUseUniq_shape₁ (N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    let m1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
    let m2 := m1 + 1
    let mf := max m2 (max c1Term.maxVar c2Term.maxVar) + 1
    let a1 := NumTerm.add aTerm .one
    SameArithShapeEnv [] (updateEnv NumTerm.var m1 c1Term) NumTerm.var
      (.bAll m2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var m1)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var m2)) N) (.eq (.var m1) (.var m2)))))
      (.bAll mf a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var mf)) N) (.eq c1Term (.var mf))))) := by
  intro m1 m2 mf a1
  have hm1_a : aTerm.maxVar < m1 := by dsimp only [m1]; clear * -; omega
  have hm1_d : dTerm.maxVar < m1 := by dsimp only [m1]; clear * -; omega
  have hm1_i : iTerm.maxVar < m1 := by dsimp only [m1]; clear * -; omega
  have hm2_a : aTerm.maxVar < m2 := Nat.lt_trans hm1_a (Nat.lt_succ_self m1)
  have hm2_d : dTerm.maxVar < m2 := Nat.lt_trans hm1_d (Nat.lt_succ_self m1)
  have hm2_i : iTerm.maxVar < m2 := Nat.lt_trans hm1_i (Nat.lt_succ_self m1)
  have hmf_a : aTerm.maxVar < mf := by dsimp only [mf, m2]; clear * - hm2_a; omega
  have hmf_d : dTerm.maxVar < mf := by dsimp only [mf, m2]; clear * - hm2_d; omega
  have hmf_i : iTerm.maxVar < mf := by dsimp only [mf, m2]; clear * - hm2_i; omega
  have hmf_c1 : c1Term.maxVar < mf := by dsimp only [mf]; clear * -; omega
  have hm12 : m1 ≠ m2 := Nat.ne_of_lt (Nat.lt_succ_self m1)
  refine ⟨fun ρ L _ => by
      simp only [a1, evalSub_add_eq, evalSub_one_eq, evalSub_upd1_fresh m1 hm1_a c1Term ρ L, evalSub_id_eq],
    fun u2 => indCountUniqBody_shape N aTerm dTerm iTerm (.var m1) c1Term (.var m2) (.var mf)
      (fun ρ L => by rw [evalSub_upd2_fresh_id m1 m2 hm1_a hm2_a, evalSub_upd1_fresh mf hmf_a])
      (fun ρ L => by rw [evalSub_upd2_fresh_id m1 m2 hm1_d hm2_d, evalSub_upd1_fresh mf hmf_d])
      (fun ρ L => by rw [evalSub_upd2_fresh_id m1 m2 hm1_i hm2_i, evalSub_upd1_fresh mf hmf_i])
      (fun ρ L => by
        rw [evalSub_upd1_fresh mf hmf_c1]
        v0es; rw [updateEnv_ne _ _ hm12, updateEnv_same])
      (fun _ _ => by v0es; rw [updateEnv_same, updateEnv_same])⟩
private theorem indCountUseUniq_shape₂ (N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    let m2 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
    let mf := max m2 (max c1Term.maxVar c2Term.maxVar) + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var mf c2Term) NumTerm.var
      (.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var mf)) N) (.eq c1Term (.var mf))))
      (.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm c2Term) N) (.eq c1Term c2Term))) := by
  intro m2 mf
  exact indCountUniqBody_shape N aTerm dTerm iTerm c1Term c1Term (.var mf) c2Term
    (evalSub_upd1_id (by dsimp only [mf, m2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [mf, m2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [mf, m2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [mf]; clear * -; omega))
    evalSub_upd1_same
private def v0_indCount_use_uniq (N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    V0ExtProof [indCountUniqAtForm N aTerm dTerm iTerm, .lt c1Term (.add aTerm .one), .lt c2Term (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm c1Term) N, .mem (indCountIdx aTerm dTerm iTerm c2Term) N]
      [.eq c1Term c2Term] := by
  let a1 := NumTerm.add aTerm .one
  let m1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1; let m2 := m1 + 1
  let mf := max m2 (max c1Term.maxVar c2Term.maxVar) + 1
  let midBody := SigmaB0Form.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
    (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var mf)) N) (.eq c1Term (.var mf)))
  let goal := SigmaB0Form.imp (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
    (.imp (.mem (indCountIdx aTerm dTerm iTerm c2Term) N) (.eq c1Term c2Term))
  refine v0BAllUse m1 a1 c1Term (.bAll m2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var m1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var m2)) N) (.eq (.var m1) (.var m2)))))
    (.bAll mf a1 midBody) (indCountUseUniq_shape₁ N aTerm dTerm iTerm c1Term c2Term)
    (v0Ax (.lt c1Term a1)) ?_
  refine v0BAllUse mf a1 c2Term midBody goal (indCountUseUniq_shape₂ N aTerm dTerm iTerm c1Term c2Term)
    (v0Ax (.lt c2Term a1)) ?_
  exact v0ImpElim (.mem (indCountIdx aTerm dTerm iTerm c2Term) N) (.eq c1Term c2Term)
    (v0ImpElim (.mem (indCountIdx aTerm dTerm iTerm c1Term) N) _ (v0Ax goal)
      (v0Ax (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)))
    (v0Ax (.mem (indCountIdx aTerm dTerm iTerm c2Term) N))
private theorem indCountUniqPred_maxVar (N : Nat) (aTerm dTerm iTerm : NumTerm) :
    (SigmaB0Form.imp (.le iTerm aTerm) (indCountUniqAtForm N aTerm dTerm iTerm)).maxVar ≤
      max aTerm.maxVar dTerm.maxVar + 2 + iTerm.maxVar := by
  have h := indCountUniqAtForm_maxVar N aTerm dTerm iTerm
  dsimp only [SigmaB0Form.imp, SigmaB0Form.or, SigmaB0Form.neg, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega
private theorem indCountUniqPred_shape (N : Nat) (aTerm dTerm : NumTerm) :
    ∀ D s₁ s₂ t₁ t₂, (∀ y ≤ max aTerm.maxVar dTerm.maxVar + 2, EqSub D s₁ s₂ (.var y) (.var y)) →
      (EqSub D s₁ s₂ t₁ t₂) →
      SameArithShapeEnv D s₁ s₂ (.imp (.le t₁ aTerm) (indCountUniqAtForm N aTerm dTerm t₁))
        (.imp (.le t₂ aTerm) (indCountUniqAtForm N aTerm dTerm t₂)) := fun D s₁ s₂ t₁ t₂ hf ht => by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm (fun y hy => hf y (by omega) ρ L hD)
  have hd : EqSub D s₁ s₂ dTerm dTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L dTerm (fun y hy => hf y (by omega) ρ L hD)
  exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
    (indCountUniqAtForm_shape N s₁ s₂ aTerm aTerm dTerm dTerm t₁ t₂ ha hd ht)
private def indCountUniqPred (N : Nat) (aTerm dTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar dTerm.maxVar + 2
  pred iTerm := .imp (.le iTerm aTerm) (indCountUniqAtForm N aTerm dTerm iTerm)
  pred_maxVar := indCountUniqPred_maxVar N aTerm dTerm
  pred_shape := indCountUniqPred_shape N aTerm dTerm
private theorem indCountUniqIntro_shape₁ (N : Nat) (aTerm dTerm iTerm : NumTerm) (ca : Nat)
    (hca : max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2 < ca) :
    let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
    let c2 := c1 + 1; let a1 := NumTerm.add aTerm .one
    SameArithShapeEnv [] (updateEnv NumTerm.var c1 (.var ca)) NumTerm.var
      (.bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var c1) (.var c2)))))
      (.bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var ca) (.var c2))))) := by
  intro c1 c2 a1
  have hc1_a : aTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc1_d : dTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc1_i : iTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc2_a : aTerm.maxVar < c2 := Nat.lt_trans hc1_a (Nat.lt_succ_self c1)
  have hc2_d : dTerm.maxVar < c2 := Nat.lt_trans hc1_d (Nat.lt_succ_self c1)
  have hc2_i : iTerm.maxVar < c2 := Nat.lt_trans hc1_i (Nat.lt_succ_self c1)
  have hc12 : c1 ≠ c2 := Nat.ne_of_lt (Nat.lt_succ_self c1)
  have hca_c2 : ca ≠ c2 := by dsimp only [c2, c1] at hca ⊢; clear * - hca; omega
  refine ⟨fun ρ L _ => by
      simp only [a1, evalSub_add_eq, evalSub_one_eq, evalSub_upd1_fresh c1 hc1_a (.var ca) ρ L, evalSub_id_eq],
    fun u2 => indCountUniqBody_shape N aTerm dTerm iTerm (.var c1) (.var ca) (.var c2) (.var c2)
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_a hc2_a, evalSub_upd1_fresh c2 hc2_a])
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_d hc2_d, evalSub_upd1_fresh c2 hc2_d])
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_i hc2_i, evalSub_upd1_fresh c2 hc2_i])
      (fun _ _ => by
      v0es
      rw [updateEnv_ne _ _ hc12, updateEnv_same, updateEnv_ne _ _ hca_c2])
      (fun _ _ => by v0es; rw [updateEnv_same, updateEnv_same])⟩
private theorem indCountUniqIntro_shape₂ (N : Nat) (aTerm dTerm iTerm : NumTerm) (ca cb : Nat)
    (hca : max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2 < ca) :
    let c2 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
    SameArithShapeEnv [] (updateEnv NumTerm.var c2 (.var cb)) NumTerm.var
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var ca) (.var c2))))
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var cb)) N) (.eq (.var ca) (.var cb)))) := by
  intro c2
  exact indCountUniqBody_shape N aTerm dTerm iTerm (.var ca) (.var ca) (.var c2) (.var cb)
    (evalSub_upd1_id (by dsimp only [c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [c2]; clear * -; omega))
    (evalSub_upd1_ne (Nat.ne_of_gt hca))
    evalSub_upd1_same
private def v0_indCount_uniq_intro (N : Nat) (aTerm dTerm iTerm : NumTerm) (Γ : List SigmaB0Form)
    (bound : Nat)
    (hbody : ∀ ca cb : Nat, max bound (max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar)) < ca → ca < cb →
      V0ExtProof (.mem (indCountIdx aTerm dTerm iTerm (.var cb)) N ::
        .mem (indCountIdx aTerm dTerm iTerm (.var ca)) N ::
        .lt (.var cb) (.add aTerm .one) :: .lt (.var ca) (.add aTerm .one) :: Γ)
        [.eq (.var ca) (.var cb)]) :
    V0ExtProof Γ [indCountUniqAtForm N aTerm dTerm iTerm] := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let c2 := c1 + 1
  let a1 := NumTerm.add aTerm .one
  refine ldBAllIntroBnd c1 a1 (.bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var c1) (.var c2)))))
    (max bound c2)
    (fun ca => .bAll c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
      (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var ca) (.var c2)))))
    (fun ca hca => indCountUniqIntro_shape₁ N aTerm dTerm iTerm ca
      (by dsimp only [c2, c1] at hca ⊢; clear * - hca; omega))
    fun ca hca => ldBAllIntroBnd c2 a1 (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var c2)) N) (.eq (.var ca) (.var c2))))
      ca
      (fun cb => .imp (.mem (indCountIdx aTerm dTerm iTerm (.var ca)) N)
        (.imp (.mem (indCountIdx aTerm dTerm iTerm (.var cb)) N) (.eq (.var ca) (.var cb))))
      (fun cb _ => indCountUniqIntro_shape₂ N aTerm dTerm iTerm ca cb
        (by dsimp only [c2, c1] at hca ⊢; clear * - hca; omega))
      fun cb hcb => impR' (impR' (hbody ca cb (by dsimp +zetaDelta only [] at hca; omega) hcb))
private theorem indCountUniqStep_elim_shape (R N : Nat) (aTerm dTerm : NumTerm) (z c pV p : Nat)
    (hpV : max z (max aTerm.maxVar (max dTerm.maxVar c)) < pV) :
    let bit := bfsReachIdx aTerm dTerm (.var z)
    SameArithShapeEnv [] (updateEnv NumTerm.var pV (.var p)) NumTerm.var
      (.and (.mem (indCountIdx aTerm dTerm (.var z) (.var pV)) N) (countStepForm R bit (.var pV) (.var c)))
      (.and (.mem (indCountIdx aTerm dTerm (.var z) (.var p)) N) (countStepForm R bit (.var p) (.var c))) := by
  intro bit
  have ha : aTerm.maxVar < pV := by clear * - hpV; omega
  have hd : dTerm.maxVar < pV := by clear * - hpV; omega
  have hz : z < pV := by clear * - hpV; omega
  have hc : c ≠ pV := by clear * - hpV; omega
  set s := updateEnv NumTerm.var pV (.var p)
  have ha' : ∀ ρ L, evalSub s ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pV ha, evalSub_id_eq]
  have hd' : ∀ ρ L, evalSub s ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
    rw [evalSub_upd1_fresh pV hd, evalSub_id_eq]
  have hz' : ∀ ρ L, evalSub s ρ L (.var z) = evalSub NumTerm.var ρ L (.var z) := fun _ _ => by
    dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ (Nat.ne_of_lt hz)]; rfl
  have hc' : ∀ ρ L, evalSub s ρ L (.var c) = evalSub NumTerm.var ρ L (.var c) := fun _ _ => by
    dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hc]; rfl
  have hp' : ∀ ρ L, evalSub s ρ L (.var pV) = evalSub NumTerm.var ρ L (.var p) := fun _ _ => by
    dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha' ρ L) (hd' ρ L) (hz' ρ L) (hp' ρ L)⟩,
    ⟨⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha' ρ L) (hd' ρ L) (hz' ρ L)⟩, fun ρ L _ => by rw [hc' ρ L, hp' ρ L]⟩,
     ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha' ρ L) (hd' ρ L) (hz' ρ L)⟩,
       fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq, hc' ρ L, hp' ρ L]⟩⟩⟩

/-- `V⁰` proves pointwise uniqueness of `N(d, i, ·)` for all `d < a + 1` and `i ≤ a`. -/
def v0_indCount_uniq_at (R N : Nat) (aTerm dTerm iTerm : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .le iTerm aTerm]
      [indCountUniqAtForm N aTerm dTerm iTerm] := by
  let a1 := NumTerm.add aTerm .one
  have hind : V0ExtProof [indCountForm R N aTerm, .lt dTerm a1] [(indCountUniqPred N aTerm dTerm).pred iTerm] := by
    refine v0IndPred (indCountUniqPred N aTerm dTerm) _ [] iTerm ?_ ?_
    · refine impR' (v0_indCount_uniq_intro N aTerm dTerm .zero _ 0 fun ca cb _ _ => ?_)
      refine v0Cut1 (.eq (.var ca) .zero) (ldIffMP _ _ (v0Wm (v0_indCount_base R N aTerm dTerm (.var ca)))
          (v0Ax (.mem (indCountIdx aTerm dTerm .zero (.var ca)) N))) ?_
      refine v0Cut1 (.eq (.var cb) .zero) (ldIffMP _ _ (v0Wm (v0_indCount_base R N aTerm dTerm (.var cb)))
          (v0Ax (.mem (indCountIdx aTerm dTerm .zero (.var cb)) N))) ?_
      exact v0A2 (.eq (.var ca) .zero) (.eq (.var cb) .zero) (.eq (.var ca) (.var cb))
        rfl rfl rfl fun _ _ h1 h2 => by v0so
    · intro z _
      let z1 := NumTerm.add (.var z) .one
      refine impR' ?_
      refine v0CutLtOfSuccLe (.var z) aTerm ?_
      refine v0CutLtLe (.var z) aTerm ?_
      refine v0Cut1 (indCountUniqAtForm N aTerm dTerm (.var z)) (v0ImpElim (.le (.var z) aTerm) _
          (v0W (.ax ((indCountUniqPred N aTerm dTerm).pred (.var z)))
            (by dsimp only [indCountUniqPred]; v0m) (by dsimp only [indCountUniqPred]; v0m))
          (v0Ax (.le (.var z) aTerm))) ?_
      refine v0_indCount_uniq_intro N aTerm dTerm z1 _ z fun ca cb hca hcb => ?_
      let bit := bfsReachIdx aTerm dTerm (.var z)
      let pV1 := cb + 1
      let ex1 := SigmaB0Form.bEx pV1 a1 (.and (.mem (indCountIdx aTerm dTerm (.var z) (.var pV1)) N)
          (countStepForm R bit (.var pV1) (.var ca)))
      refine v0Cut1 ex1 (v0Wm (v0_indCount_step_back R N aTerm dTerm (.var z) (.var ca) pV1
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb ⊢; omega))) ?_
      refine ldBExElimBnd pV1 a1 _ pV1 (fun p1 => .and (.mem (indCountIdx aTerm dTerm (.var z) (.var p1)) N)
          (countStepForm R bit (.var p1) (.var ca)))
        (fun p1 _ => indCountUniqStep_elim_shape R N aTerm dTerm z ca pV1 p1
          (by dsimp +zetaDelta only [] at hca hcb; omega))
        fun p1 hp1 => swapL' (andL' ?_)
      let pV2 := p1 + 1
      let ex2 := SigmaB0Form.bEx pV2 a1 (.and (.mem (indCountIdx aTerm dTerm (.var z) (.var pV2)) N)
          (countStepForm R bit (.var pV2) (.var cb)))
      refine v0Cut1 ex2 (v0Wm (v0_indCount_step_back R N aTerm dTerm (.var z) (.var cb) pV2
          (by dsimp +zetaDelta only [NumTerm.maxVar] at hca hcb hp1 ⊢; omega))) ?_
      refine ldBExElimBnd pV2 a1 _ pV2 (fun p2 => .and (.mem (indCountIdx aTerm dTerm (.var z) (.var p2)) N)
          (countStepForm R bit (.var p2) (.var cb)))
        (fun p2 _ => indCountUniqStep_elim_shape R N aTerm dTerm z cb pV2 p2
          (by dsimp +zetaDelta only [] at hca hcb hp1; omega))
        fun p2 hp2 => swapL' (andL' ?_)
      refine c1w (v0_indCount_use_uniq N aTerm dTerm (.var z) (.var p1) (.var p2)) ?_
      refine ldWL (Γ := [countStepForm R bit (.var p1) (.var ca), countStepForm R bit (.var p2) (.var cb),
          .eq (.var p1) (.var p2)])
        (orL' (andL' (ldWL (Γ := [countStepForm R bit (.var p2) (.var cb), .neg (.mem bit R),
              .eq (.var ca) (.var p1), .eq (.var p1) (.var p2)])
            (orL' (andL' (v0A3 (.eq (.var ca) (.var p1)) (.eq (.var cb) (.var p2)) (.eq (.var p1) (.var p2))
                (.eq (.var ca) (.var cb)) rfl rfl rfl rfl
                fun _ _ h1 h2 h3 => by v0so))
              (andL' (v0BotPair (.mem bit R)))) (by v0m)))
          (andL' (ldWL (Γ := [countStepForm R bit (.var p2) (.var cb), .mem bit R,
              .eq (.var ca) (.add (.var p1) .one), .eq (.var p1) (.var p2)])
            (orL' (andL' (v0BotPair (.mem bit R)))
              (andL' (v0A3 (.eq (.var ca) (.add (.var p1) .one)) (.eq (.var cb) (.add (.var p2) .one))
                (.eq (.var p1) (.var p2)) (.eq (.var ca) (.var cb)) rfl rfl rfl rfl
                fun _ _ h1 h2 h3 => by v0so))) (by v0m))))
        (by v0m)
  exact v0ImpElim (.le iTerm aTerm) _ (v0W hind (by v0m) (by dsimp only [indCountUniqPred]; v0m))
    (v0Ax (.le iTerm aTerm))

/-- `V⁰` determinism of `indCountForm`: `N(d, i, c₁) ∧ N(d, i, c₂) → c₁ = c₂` for `d < a + 1`,
`i ≤ a`, and `c₁, c₂ < a + 1`. -/
def v0_indCount_det (R N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    V0ExtProof [indCountForm R N aTerm, .lt dTerm (.add aTerm .one), .le iTerm aTerm,
      .lt c1Term (.add aTerm .one), .lt c2Term (.add aTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm c1Term) N, .mem (indCountIdx aTerm dTerm iTerm c2Term) N]
      [.eq c1Term c2Term] :=
  c1w (v0_indCount_uniq_at R N aTerm dTerm iTerm) (v0Wm (v0_indCount_use_uniq N aTerm dTerm iTerm c1Term c2Term))

/-! ## Section 3: `V⁰` Immerman–Szelepcsényi Pigeonhole & Fixed-Point Closure -/
private theorem depthZeroPred_maxVar (N : Nat) (aTerm sTerm iTerm : NumTerm) :
    (SigmaB0Form.imp (.le iTerm aTerm) (.or (.and (.le iTerm sTerm) (.mem (indCountIdx aTerm .zero iTerm .zero) N))
        (.and (.lt sTerm iTerm) (.mem (indCountIdx aTerm .zero iTerm .one) N)))).maxVar ≤
      max aTerm.maxVar sTerm.maxVar + iTerm.maxVar := by
  have h1 := indCountIdx_maxVar aTerm .zero iTerm .zero
  have h2 := indCountIdx_maxVar aTerm .zero iTerm .one
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar] at h1 h2 ⊢
  have hai : max aTerm.maxVar (max 0 (max iTerm.maxVar 0)) ≤ max aTerm.maxVar sTerm.maxVar + iTerm.maxVar :=
    Nat.max_le.mpr ⟨Nat.le_add_right_of_le (Nat.le_max_left _ _),
      Nat.max_le.mpr ⟨Nat.zero_le _, Nat.max_le.mpr ⟨Nat.le_add_left _ _, Nat.zero_le _⟩⟩⟩
  have h1' := Nat.le_trans h1 hai
  have h2' := Nat.le_trans h2 hai
  have hi : iTerm.maxVar ≤ max aTerm.maxVar sTerm.maxVar + iTerm.maxVar := Nat.le_add_left _ _
  have ha : aTerm.maxVar ≤ max aTerm.maxVar sTerm.maxVar + iTerm.maxVar :=
    Nat.le_add_right_of_le (Nat.le_max_left _ _)
  have hs : sTerm.maxVar ≤ max aTerm.maxVar sTerm.maxVar + iTerm.maxVar :=
    Nat.le_add_right_of_le (Nat.le_max_right _ _)
  simp only [Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact h1' | exact h2' | exact hi | exact ha | exact hs
private theorem depthZeroPred_shape (N : Nat) (aTerm sTerm : NumTerm) :
    ∀ D s₁ s₂ t₁ t₂, (∀ y ≤ max aTerm.maxVar sTerm.maxVar, EqSub D s₁ s₂ (.var y) (.var y)) →
      (EqSub D s₁ s₂ t₁ t₂) →
      SameArithShapeEnv D s₁ s₂
        (.imp (.le t₁ aTerm) (.or (.and (.le t₁ sTerm) (.mem (indCountIdx aTerm .zero t₁ .zero) N))
          (.and (.lt sTerm t₁) (.mem (indCountIdx aTerm .zero t₁ .one) N))))
        (.imp (.le t₂ aTerm) (.or (.and (.le t₂ sTerm) (.mem (indCountIdx aTerm .zero t₂ .zero) N))
          (.and (.lt sTerm t₂) (.mem (indCountIdx aTerm .zero t₂ .one) N)))) := fun D s₁ s₂ t₁ t₂ hf ht => by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hD
  have hs : EqSub D s₁ s₂ sTerm sTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L sTerm fun y hy => hf y (Nat.le_trans hy (Nat.le_max_right _ _)) ρ L hD
  exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD]) ⟨⟨fun ρ L hD => by rw [ht ρ L hD, hs ρ L hD],
      ⟨rfl, fun ρ L hD => indCountIdx_evalSub (ha ρ L hD) rfl (ht ρ L hD) rfl⟩⟩,
     ⟨fun ρ L hD => by rw [hs ρ L hD, ht ρ L hD],
      ⟨rfl, fun ρ L hD => indCountIdx_evalSub (ha ρ L hD) rfl (ht ρ L hD) rfl⟩⟩⟩
private def depthZeroPred (N : Nat) (aTerm sTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar sTerm.maxVar
  pred iTerm := .imp (.le iTerm aTerm) (.or (.and (.le iTerm sTerm) (.mem (indCountIdx aTerm .zero iTerm .zero) N))
      (.and (.lt sTerm iTerm) (.mem (indCountIdx aTerm .zero iTerm .one) N)))
  pred_maxVar := depthZeroPred_maxVar N aTerm sTerm
  pred_shape := depthZeroPred_shape N aTerm sTerm

/-- `V⁰` proves that at depth `0`, the total number of reachable vertices is `1` (`N(0, a, 1)`)
whenever `sTerm < aTerm`. -/
def v0_indCount_depth_zero (E R N : Nat) (aTerm sTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [.mem (indCountIdx aTerm .zero aTerm .one) N] := by
  let a1 := NumTerm.add aTerm .one
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [(depthZeroPred N aTerm sTerm).pred aTerm] := by
    refine v0IndPred (depthZeroPred N aTerm sTerm) _ [] aTerm ?_ ?_
    · refine impR' ?_
      refine v0CutZeroLtAddOne aTerm ?_
      refine orR1' (andR' (v0ATrue (.le .zero sTerm) rfl (fun _ _ => Nat.zero_le _) List.mem_cons_self) ?_)
      exact ldIffMPR _ _ (v0Wm (v0_indCount_base R N aTerm .zero .zero)) (v0EqRefl .zero)
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      let bitZ := bfsReachIdx aTerm .zero zTerm
      refine impR' ?_
      refine v0CutLtOfSuccLe zTerm aTerm ?_
      refine v0CutLtLe zTerm aTerm ?_
      refine v0CutZeroLtAddOne aTerm ?_
      refine c1a1 (.lt sTerm aTerm) (.lt .one a1) (fun _ _ h => by
          v0so1 a1) ?_
      refine c1w (v0_bfsReach_base E R aTerm sTerm zTerm) ?_
      have hNotBitOfNe : ∀ {Γ' : List SigmaB0Form}, (SigmaB0Form.mem zTerm R).iff (.eq zTerm sTerm) ∈ Γ' →
          .neg (.eq zTerm sTerm) ∈ Γ' →
          V0ExtProof Γ' [.neg (.mem bitZ R)] := fun hiff hne => by
        refine v0Cut1 (.neg (.mem zTerm R)) (v0W (buildV0ExtTT (v0EnvOf [.mem zTerm R, .eq zTerm sTerm]) 2
            [.iff (.atom 0) (.atom 1), .neg (.atom 1)] [.neg (.atom 0)] rfl)
            (fun ψ hψ => by
              rcases List.mem_cons.mp hψ with rfl | h1
              · exact hiff
              · rcases List.mem_singleton.mp h1 with rfl; exact hne)
            (by v0m)) ?_
        exact .negR _ (swapL' (.negL _ (v0MemTransfer R bitZ zTerm
            (v0ATrue (.eq bitZ zTerm) rfl (fun _ _ => by simp [satArithAtomP, bitZ, bfsReachIdx]) List.mem_cons_self)
            (v0Ax (.mem bitZ R)))))
      refine v0Cut1 (.or (.and (.le zTerm sTerm) (.mem (indCountIdx aTerm .zero zTerm .zero) N))
          (.and (.lt sTerm zTerm) (.mem (indCountIdx aTerm .zero zTerm .one) N)))
        (v0ImpElim (.le zTerm aTerm) _ (v0W (.ax ((depthZeroPred N aTerm sTerm).pred zTerm))
            (by dsimp only [depthZeroPred]; v0m) (by dsimp only [depthZeroPred]; v0m))
          (v0Ax (.le zTerm aTerm))) ?_
      refine orL' (andL' ?_) (andL' ?_)
      · refine c1or (.le zTerm sTerm) (.lt zTerm sTerm) (.eq zTerm sTerm)
            (fun _ _ h => Nat.lt_or_eq_of_le h) ?_
        refine orL' ?_ ?_
        · refine v0Cut1 (.neg (.eq zTerm sTerm))
            (.negR _ (v0ABot2 (.lt zTerm sTerm) (.eq zTerm sTerm) rfl rfl fun _ _ h1 h2 => Nat.ne_of_lt h1 h2)) ?_
          refine v0Cut1 (.neg (.mem bitZ R)) (hNotBitOfNe (by v0m) (by v0m)) ?_
          refine v0Cut1 (countStepForm R bitZ .zero .zero) (orR1' (andR'
              (v0Ax (.neg (.mem bitZ R)))
              (v0EqRefl .zero))) ?_
          refine orR1' (andR' (v0A1 (.lt zTerm sTerm) (.le z1 sTerm) rfl rfl fun _ _ h => h) ?_)
          exact v0Wm (v0_indCount_step_fwd R N aTerm .zero zTerm .zero .zero)
        · refine v0Cut1 (.mem zTerm R)
            (ldIffMPR _ _ (v0Ax ((SigmaB0Form.mem zTerm R).iff (.eq zTerm sTerm))) (v0Ax (.eq zTerm sTerm))) ?_
          refine v0Cut1 (.mem bitZ R) (v0MemTransfer R zTerm bitZ
              (v0ATrue (.eq zTerm bitZ) rfl (fun _ _ => by simp [satArithAtomP, bitZ, bfsReachIdx]) List.mem_cons_self)
              (v0Ax (.mem zTerm R))) ?_
          refine v0Cut1 (countStepForm R bitZ .zero .one) (orR2' (andR'
              (v0Ax (.mem bitZ R))
              (v0ATrue (.eq .one (.add .zero .one)) rfl (fun _ _ => rfl) List.mem_cons_self))) ?_
          refine orR2' (andR' (v0A1 (.eq zTerm sTerm) (.lt sTerm z1) rfl rfl fun _ _ h => by
              v0so1 z1) ?_)
          exact v0Wm (v0_indCount_step_fwd R N aTerm .zero zTerm .zero .one)
      · refine v0Cut1 (.neg (.eq zTerm sTerm))
          (.negR _ (v0ABot2 (.lt sTerm zTerm) (.eq zTerm sTerm) rfl rfl fun _ _ h1 h2 => Nat.ne_of_gt h1 h2)) ?_
        refine v0Cut1 (.neg (.mem bitZ R)) (hNotBitOfNe (by v0m) (by v0m)) ?_
        refine v0Cut1 (countStepForm R bitZ .one .one) (orR1' (andR'
            (v0Ax (.neg (.mem bitZ R)))
            (v0EqRefl .one))) ?_
        refine orR2' (andR'
          (v0A1 (.lt sTerm zTerm) (.lt sTerm z1) rfl rfl fun _ _ h => Nat.lt_succ_of_lt h) ?_)
        exact v0Wm (v0_indCount_step_fwd R N aTerm .zero zTerm .one .one)
  refine v0Cut1 (.or (.and (.le aTerm sTerm) (.mem (indCountIdx aTerm .zero aTerm .zero) N))
      (.and (.lt sTerm aTerm) (.mem (indCountIdx aTerm .zero aTerm .one) N)))
    (v0ImpElim (.le aTerm aTerm) _ (v0W hind (by v0m) (by dsimp only [depthZeroPred]; v0m))
      (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self)) ?_
  exact orL' (andL' (v0ABot2 (.le aTerm sTerm) (.lt sTerm aTerm) rfl rfl
      fun _ _ h1 h2 => Nat.not_le_of_gt h2 h1))
    (andL' (v0Ax (.mem (indCountIdx aTerm .zero aTerm .one) N)))

/-- Prefix inclusion `∀ v < iTerm, R(dTerm + 1, v) → R(dTerm, v)` up to vertex `iTerm`. -/
def bfsPrefixSubForm (R : Nat) (aTerm dTerm iTerm : NumTerm) : SigmaB0Form :=
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  .bAll vv iTerm (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))
private theorem bfsPrefixSubForm_maxVar (R : Nat) (aTerm dTerm iTerm : NumTerm) :
    (bfsPrefixSubForm R aTerm dTerm iTerm).maxVar ≤ max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1 := by
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  change (SigmaB0Form.bAll vv iTerm (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))).maxVar ≤ vv
  have h1 := bfsReachIdx_maxVar aTerm (.add dTerm .one) (.var vv)
  have h2 := bfsReachIdx_maxVar aTerm dTerm (.var vv)
  have ha : aTerm.maxVar ≤ vv := Nat.le_succ_of_le (Nat.le_max_left _ _)
  have hd : dTerm.maxVar ≤ vv := Nat.le_succ_of_le (maxR (Nat.le_max_left _ _))
  have hi : iTerm.maxVar ≤ vv := Nat.le_succ_of_le (maxR (Nat.le_max_right _ _))
  have h1' : (bfsReachIdx aTerm (.add dTerm .one) (.var vv)).maxVar ≤ vv := by
    refine Nat.le_trans h1 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨?_, Nat.le_refl _⟩⟩)
    dsimp only [NumTerm.maxVar]; simp only [Nat.max_zero]; exact hd
  have h2' : (bfsReachIdx aTerm dTerm (.var vv)).maxVar ≤ vv :=
    Nat.le_trans h2 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hd, Nat.le_refl _⟩⟩)
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
  simp only [Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact Nat.le_refl _ | exact hi | exact h1' | exact h2'
private theorem bfsPrefixSubForm_shape {D : List SigmaB0Form} (R : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : EqSub D s₁ s₂ a₁ a₂)
    (hd : EqSub D s₁ s₂ d₁ d₂)
    (hi : EqSub D s₁ s₂ i₁ i₂) :
    SameArithShapeEnv D s₁ s₂ (bfsPrefixSubForm R a₁ d₁ i₁) (bfsPrefixSubForm R a₂ d₂ i₂) := by
  dsimp only [bfsPrefixSubForm]
  let v1 := max a₁.maxVar (max d₁.maxVar i₁.maxVar) + 1
  let v2 := max a₂.maxVar (max d₂.maxVar i₂.maxVar) + 1
  refine ⟨hi, fun sv => ?_⟩
  set e1 := updateEnv s₁ v1 sv; set e2 := updateEnv s₂ v2 sv
  have hae : EqSub D e1 e2 a₁ a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v1 sv a₁ v0z,
        evalSub_upd1_congr s₂ v2 sv a₂ v0z]; exact ha ρ L hD
  have hde : EqSub D e1 e2 d₁ d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ v1 sv d₁ v0z,
        evalSub_upd1_congr s₂ v2 sv d₂ v0z]; exact hd ρ L hD
  have hve : ∀ ρ L, evalSub e1 ρ L (.var v1) = evalSub e2 ρ L (.var v2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub
      (hae ρ L hD) (by simp only [evalSub_add_eq, evalSub_one_eq, hde ρ L hD]) (hve ρ L)⟩
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hde ρ L hD) (hve ρ L)⟩
private def v0_bfsPrefixSub_use (R : Nat) (aTerm dTerm iTerm vTerm : NumTerm) :
    V0ExtProof [bfsPrefixSubForm R aTerm dTerm iTerm, .lt vTerm iTerm,
      .mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R]
      [.mem (bfsReachIdx aTerm dTerm vTerm) R] := by
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  let goal := SigmaB0Form.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R)
    (.mem (bfsReachIdx aTerm dTerm vTerm) R)
  exact v0BAllUse vv iTerm vTerm (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))
    goal
    (by
      set s1 := updateEnv NumTerm.var vv vTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv v0z, evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv v0z, evalSub_id_eq]
      have hv : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub NumTerm.var ρ L vTerm := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hv ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩)
    (v0Ax (.lt vTerm iTerm))
    (v0ImpElim (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R) _ (v0Ax goal)
      (v0Ax (.mem (bfsReachIdx aTerm (.add dTerm .one) vTerm) R)))
private def v0_bfsPrefixSub_intro (R : Nat) (aTerm dTerm iTerm : NumTerm) (Γ : List SigmaB0Form)
    (bound : Nat)
    (hbody : ∀ v : Nat, max bound (max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar)) < v →
      V0ExtProof (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var v)) R :: .lt (.var v) iTerm :: Γ)
        [.mem (bfsReachIdx aTerm dTerm (.var v)) R]) :
    V0ExtProof Γ [bfsPrefixSubForm R aTerm dTerm iTerm] := by
  let vv := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 1
  exact ldBAllIntroBnd vv iTerm (.imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var vv)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var vv)) R))
    (max bound vv)
    (fun v => .imp (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var v)) R)
      (.mem (bfsReachIdx aTerm dTerm (.var v)) R))
    (fun v _ => by
      set s1 := updateEnv NumTerm.var vv (.var v)
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv v0z, evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
        rw [evalSub_upd1_fresh vv v0z, evalSub_id_eq]
      have hv : ∀ ρ L, evalSub s1 ρ L (.var vv) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
        dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
      exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub
          (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hv ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩)
    fun v hv => impR' (hbody v (by dsimp +zetaDelta only [] at hv; omega))
private def v0_bfsPrefixSub_zero (R : Nat) (aTerm dTerm : NumTerm) :
    V0ExtProof [] [bfsPrefixSubForm R aTerm dTerm .zero] :=
  v0_bfsPrefixSub_intro R aTerm dTerm .zero [] 0 fun v _ => v0ABot1 (.lt (.var v) .zero) rfl fun _ _ h => by cases h
private def v0_bfsPrefixSub_step_true (R : Nat) (aTerm dTerm iTerm : NumTerm) :
    V0ExtProof [bfsPrefixSubForm R aTerm dTerm iTerm, .mem (bfsReachIdx aTerm dTerm iTerm) R]
      [bfsPrefixSubForm R aTerm dTerm (.add iTerm .one)] :=
  v0_bfsPrefixSub_intro R aTerm dTerm (.add iTerm .one) _ 0 fun v _ => by
    refine c1or (.lt (.var v) (.add iTerm .one)) (.lt (.var v) iTerm) (.eq (.var v) iTerm)
        (fun _ _ h => by v0so) ?_
    refine orL' ?_ ?_
    · exact v0Wm (v0_bfsPrefixSub_use R aTerm dTerm iTerm (.var v))
    · exact v0MemTransfer R (bfsReachIdx aTerm dTerm iTerm) (bfsReachIdx aTerm dTerm (.var v))
        (v0A1 (.eq (.var v) iTerm) (.eq (bfsReachIdx aTerm dTerm iTerm) (bfsReachIdx aTerm dTerm (.var v)))
          rfl rfl fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
        (v0Ax (.mem (bfsReachIdx aTerm dTerm iTerm) R))
private def v0_bfsPrefixSub_step_false (R : Nat) (aTerm dTerm iTerm : NumTerm) :
    V0ExtProof [bfsPrefixSubForm R aTerm dTerm iTerm, .neg (.mem (bfsReachIdx aTerm (.add dTerm .one) iTerm) R)]
      [bfsPrefixSubForm R aTerm dTerm (.add iTerm .one)] :=
  v0_bfsPrefixSub_intro R aTerm dTerm (.add iTerm .one) _ 0 fun v _ => by
    refine c1or (.lt (.var v) (.add iTerm .one)) (.lt (.var v) iTerm) (.eq (.var v) iTerm)
        (fun _ _ h => by v0so) ?_
    refine orL' ?_ ?_
    · exact v0Wm (v0_bfsPrefixSub_use R aTerm dTerm iTerm (.var v))
    · refine v0Cut1 (.mem (bfsReachIdx aTerm (.add dTerm .one) iTerm) R)
        (v0MemTransfer R (bfsReachIdx aTerm (.add dTerm .one) (.var v)) (bfsReachIdx aTerm (.add dTerm .one) iTerm)
          (v0A1 (.eq (.var v) iTerm)
            (.eq (bfsReachIdx aTerm (.add dTerm .one) (.var v)) (bfsReachIdx aTerm (.add dTerm .one) iTerm))
            rfl rfl fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
          (v0Ax (.mem (bfsReachIdx aTerm (.add dTerm .one) (.var v)) R))) ?_
      exact v0Wm (buildV0ExtTT (v0EnvOf [.mem (bfsReachIdx aTerm (.add dTerm .one) iTerm) R]) 1
        [.atom 0, .neg (.atom 0)] [] rfl)

/-- Monotonicity-and-stabilization invariant at `(dTerm, iTerm)` for inductive counting:
there exist `c₁, c₂ < iTerm + 1` with `N(d, i, c₁)`, `N(d + 1, i, c₂)`, `c₁ ≤ c₂`, and
`(c₁ = c₂ → bfsPrefixSubForm R aTerm dTerm iTerm)`. -/
def indCountMonoAtForm (R N : Nat) (aTerm dTerm iTerm : NumTerm) : SigmaB0Form :=
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1
  let i1 := NumTerm.add iTerm .one
  .bEx c1 i1 (.bEx c2 i1 (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N) (.and (.le (.var c1) (.var c2))
          (.imp (.eq (.var c1) (.var c2)) (bfsPrefixSubForm R aTerm dTerm iTerm))))))
private theorem indCountMonoAtForm_maxVar (R N : Nat) (aTerm dTerm iTerm : NumTerm) :
    (indCountMonoAtForm R N aTerm dTerm iTerm).maxVar ≤ max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 3 := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1; let i1 := NumTerm.add iTerm .one
  change (SigmaB0Form.bEx c1 i1 (.bEx c2 i1 (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N) (.and (.le (.var c1) (.var c2))
          (.imp (.eq (.var c1) (.var c2)) (bfsPrefixSubForm R aTerm dTerm iTerm))))))).maxVar ≤ c1 + 1
  have h1 := indCountIdx_maxVar aTerm dTerm iTerm (.var c1)
  have h2 := indCountIdx_maxVar aTerm (.add dTerm .one) iTerm (.var c2)
  have h3 := bfsPrefixSubForm_maxVar R aTerm dTerm iTerm
  have ha : aTerm.maxVar ≤ c1 := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_max_left _ _))
  have hd : dTerm.maxVar ≤ c1 := Nat.le_succ_of_le (Nat.le_succ_of_le (maxR (Nat.le_max_left _ _)))
  have hi : iTerm.maxVar ≤ c1 := Nat.le_succ_of_le (Nat.le_succ_of_le (maxR (Nat.le_max_right _ _)))
  have h1' : (indCountIdx aTerm dTerm iTerm (.var c1)).maxVar ≤ c1 :=
    Nat.le_trans h1 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hd, Nat.max_le.mpr ⟨hi, Nat.le_refl _⟩⟩⟩)
  have h2' : (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)).maxVar ≤ c1 + 1 := by
    refine Nat.le_trans h2 (Nat.max_le.mpr ⟨Nat.le_succ_of_le ha,
      Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨Nat.le_succ_of_le hi, Nat.le_refl _⟩⟩⟩)
    dsimp only [NumTerm.maxVar]; simp only [Nat.max_zero]; exact Nat.le_succ_of_le hd
  have h3' : (bfsPrefixSubForm R aTerm dTerm iTerm).maxVar ≤ c1 := Nat.le_succ_of_le h3
  dsimp only [SigmaB0Form.imp, SigmaB0Form.or, SigmaB0Form.neg, SigmaB0Form.maxVar, NumTerm.maxVar, i1]
  dsimp only [c2] at h2' ⊢; simp only [Nat.max_zero, Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact Nat.le_refl _
    | exact Nat.le_succ _ | exact Nat.le_succ_of_le hi | exact Nat.le_succ_of_le h1'
    | exact h2' | exact Nat.le_succ_of_le h3'
private theorem indCountMonoAtForm_shape {D : List SigmaB0Form} (R N : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ i₁ i₂ : NumTerm)
    (ha : EqSub D s₁ s₂ a₁ a₂)
    (hd : EqSub D s₁ s₂ d₁ d₂)
    (hi : EqSub D s₁ s₂ i₁ i₂) :
    SameArithShapeEnv D s₁ s₂ (indCountMonoAtForm R N a₁ d₁ i₁) (indCountMonoAtForm R N a₂ d₂ i₂) := by
  dsimp only [indCountMonoAtForm]
  let c1a := max a₁.maxVar (max d₁.maxVar i₁.maxVar) + 2
  let c1b := max a₂.maxVar (max d₂.maxVar i₂.maxVar) + 2
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hi ρ L hD], fun u1 => ?_⟩
  refine ⟨fun ρ L hD => by
    simp only [evalSub_add_eq, evalSub_one_eq]
    rw [evalSub_upd1_congr s₁ c1a u1 i₁ v0z,
        evalSub_upd1_congr s₂ c1b u1 i₂ v0z, hi ρ L hD], fun u2 => ?_⟩
  set e1 := updateEnv (updateEnv s₁ c1a u1) (c1a + 1) u2
  set e2 := updateEnv (updateEnv s₂ c1b u1) (c1b + 1) u2
  have hae : EqSub D e1 e2 a₁ a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 a₁ v0z,
        evalSub_upd1_congr s₁ c1a u1 a₁ v0z,
        evalSub_upd1_congr _ (c1b + 1) u2 a₂ v0z,
        evalSub_upd1_congr s₂ c1b u1 a₂ v0z]; exact ha ρ L hD
  have hde : EqSub D e1 e2 d₁ d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 d₁ v0z,
        evalSub_upd1_congr s₁ c1a u1 d₁ v0z,
        evalSub_upd1_congr _ (c1b + 1) u2 d₂ v0z,
        evalSub_upd1_congr s₂ c1b u1 d₂ v0z]; exact hd ρ L hD
  have hie : EqSub D e1 e2 i₁ i₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr _ (c1a + 1) u2 i₁ v0z,
        evalSub_upd1_congr s₁ c1a u1 i₁ v0z,
        evalSub_upd1_congr _ (c1b + 1) u2 i₂ v0z,
        evalSub_upd1_congr s₂ c1b u1 i₂ v0z]; exact hi ρ L hD
  have hu1 : ∀ ρ L, evalSub e1 ρ L (.var c1a) = evalSub e2 ρ L (.var c1b) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    simp only [updateEnv_same, updateEnv_ne _ _ (show c1a ≠ c1a + 1 by omega),
      updateEnv_ne _ _ (show c1b ≠ c1b + 1 by omega)]
  have hu2 : ∀ ρ L, evalSub e1 ρ L (.var (c1a + 1)) = evalSub e2 ρ L (.var (c1b + 1)) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub (hae ρ L hD) (hde ρ L hD) (hie ρ L hD) (hu1 ρ L)⟩,
    ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub
        (hae ρ L hD) (by simp only [evalSub_add_eq, evalSub_one_eq, hde ρ L hD]) (hie ρ L hD) (hu2 ρ L)⟩,
      ⟨fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L], sameShape_imp (fun ρ L _ => by rw [hu1 ρ L, hu2 ρ L])
          (bfsPrefixSubForm_shape R e1 e2 a₁ a₂ d₁ d₂ i₁ i₂ hae hde hie)⟩⟩⟩
private theorem indCountMonoBody_shape {s₁ s₂ : Nat → NumTerm} (R N : Nat) (a d i x₁ x₂ y₁ y₂ : NumTerm)
    (ha : ∀ ρ L, evalSub s₁ ρ L a = evalSub s₂ ρ L a)
    (hd : ∀ ρ L, evalSub s₁ ρ L d = evalSub s₂ ρ L d)
    (hi : ∀ ρ L, evalSub s₁ ρ L i = evalSub s₂ ρ L i)
    (hx : ∀ ρ L, evalSub s₁ ρ L x₁ = evalSub s₂ ρ L x₂)
    (hy : ∀ ρ L, evalSub s₁ ρ L y₁ = evalSub s₂ ρ L y₂) :
    SameArithShapeEnv [] s₁ s₂ (.and (.mem (indCountIdx a d i x₁) N)
        (.and (.mem (indCountIdx a (.add d .one) i y₁) N)
          (.and (.le x₁ y₁) (.imp (.eq x₁ y₁) (bfsPrefixSubForm R a d i)))))
      (.and (.mem (indCountIdx a d i x₂) N) (.and (.mem (indCountIdx a (.add d .one) i y₂) N)
          (.and (.le x₂ y₂) (.imp (.eq x₂ y₂) (bfsPrefixSubForm R a d i))))) :=
  ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (hi ρ L) (hx ρ L)⟩,
    ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub
        (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (hi ρ L) (hy ρ L)⟩,
      ⟨fun ρ L _ => by rw [hx ρ L, hy ρ L], sameShape_imp (fun ρ L _ => by rw [hx ρ L, hy ρ L])
          (bfsPrefixSubForm_shape R s₁ s₂ a a d d i i
            (fun ρ L _ => ha ρ L) (fun ρ L _ => hd ρ L) (fun ρ L _ => hi ρ L))⟩⟩⟩
private theorem indCountMonoWit_shape₁ (R N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    let c2 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 3
    let cf := max c2 (max c1Term.maxVar c2Term.maxVar) + 1
    let sub := bfsPrefixSubForm R aTerm dTerm iTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var cf c2Term) NumTerm.var
      (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var cf)) N)
          (.and (.le c1Term (.var cf)) (.imp (.eq c1Term (.var cf)) sub))))
      (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N)
          (.and (.le c1Term c2Term) (.imp (.eq c1Term c2Term) sub)))) := by
  intro c2 cf _
  exact indCountMonoBody_shape R N aTerm dTerm iTerm c1Term c1Term (.var cf) c2Term
    (evalSub_upd1_id (by dsimp only [cf, c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [cf, c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [cf, c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [cf]; clear * -; omega))
    evalSub_upd1_same
private theorem indCountMonoWit_shape₂ (R N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
    let c2 := c1 + 1; let cf := max c2 (max c1Term.maxVar c2Term.maxVar) + 1
    let i1 := NumTerm.add iTerm .one; let sub := bfsPrefixSubForm R aTerm dTerm iTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var c1 c1Term) NumTerm.var
      (.bEx c2 i1 (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1) (.var c2)) (.imp (.eq (.var c1) (.var c2)) sub)))))
      (.bEx cf i1 (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var cf)) N)
          (.and (.le c1Term (.var cf)) (.imp (.eq c1Term (.var cf)) sub))))) := by
  intro c1 c2 cf i1 _
  have hc1_a : aTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc1_d : dTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc1_i : iTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc2_a : aTerm.maxVar < c2 := Nat.lt_trans hc1_a (Nat.lt_succ_self c1)
  have hc2_d : dTerm.maxVar < c2 := Nat.lt_trans hc1_d (Nat.lt_succ_self c1)
  have hc2_i : iTerm.maxVar < c2 := Nat.lt_trans hc1_i (Nat.lt_succ_self c1)
  have hcf_a : aTerm.maxVar < cf := by dsimp only [cf, c2]; clear * - hc2_a; omega
  have hcf_d : dTerm.maxVar < cf := by dsimp only [cf, c2]; clear * - hc2_d; omega
  have hcf_i : iTerm.maxVar < cf := by dsimp only [cf, c2]; clear * - hc2_i; omega
  have hcf_c1 : c1Term.maxVar < cf := by dsimp only [cf]; clear * -; omega
  have hc12 : c1 ≠ c2 := Nat.ne_of_lt (Nat.lt_succ_self c1)
  refine ⟨fun ρ L _ => by
      simp only [i1, evalSub_add_eq, evalSub_one_eq, evalSub_upd1_fresh c1 hc1_i c1Term ρ L, evalSub_id_eq],
    fun u2 => indCountMonoBody_shape R N aTerm dTerm iTerm (.var c1) c1Term (.var c2) (.var cf)
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_a hc2_a, evalSub_upd1_fresh cf hcf_a])
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_d hc2_d, evalSub_upd1_fresh cf hcf_d])
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_i hc2_i, evalSub_upd1_fresh cf hcf_i])
      (fun ρ L => by
        rw [evalSub_upd1_fresh cf hcf_c1]
        v0es; rw [updateEnv_ne _ _ hc12, updateEnv_same])
      (fun _ _ => by v0es; rw [updateEnv_same, updateEnv_same])⟩
private def v0_indCount_mono_wit (R N : Nat) (aTerm dTerm iTerm c1Term c2Term : NumTerm) :
    V0ExtProof [.lt c1Term (.add iTerm .one), .lt c2Term (.add iTerm .one),
      .mem (indCountIdx aTerm dTerm iTerm c1Term) N,
      .mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N,
      .le c1Term c2Term,
      .imp (.eq c1Term c2Term) (bfsPrefixSubForm R aTerm dTerm iTerm)]
      [indCountMonoAtForm R N aTerm dTerm iTerm] := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1
  let cf := max c2 (max c1Term.maxVar c2Term.maxVar) + 1
  let i1 := NumTerm.add iTerm .one
  let sub := bfsPrefixSubForm R aTerm dTerm iTerm
  let inner := SigmaB0Form.bEx cf i1 (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var cf)) N)
        (.and (.le c1Term (.var cf)) (.imp (.eq c1Term (.var cf)) sub))))
  refine v0Cut1 inner (v0BExWit cf i1 c2Term
      (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var cf)) N)
          (.and (.le c1Term (.var cf)) (.imp (.eq c1Term (.var cf)) sub))))
      (.and (.mem (indCountIdx aTerm dTerm iTerm c1Term) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N)
          (.and (.le c1Term c2Term) (.imp (.eq c1Term c2Term) sub))))
      (indCountMonoWit_shape₁ R N aTerm dTerm iTerm c1Term c2Term)
      (v0Ax (.lt c2Term i1))
      (andR' (v0Ax (.mem (indCountIdx aTerm dTerm iTerm c1Term) N))
        (andR' (v0Ax (.mem (indCountIdx aTerm (.add dTerm .one) iTerm c2Term) N))
          (andR' (v0Ax (.le c1Term c2Term)) (v0Ax (.imp (.eq c1Term c2Term) sub)))))) ?_
  exact v0BExWit c1 i1 c1Term (.bEx c2 i1
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1) (.var c2)) (.imp (.eq (.var c1) (.var c2)) sub)))))
    inner (indCountMonoWit_shape₂ R N aTerm dTerm iTerm c1Term c2Term)
    (v0Ax (.lt c1Term i1)) (v0Ax inner)
private theorem indCountMonoElim_shape₁ (R N : Nat) (aTerm dTerm iTerm : NumTerm) (c1v : Nat)
    (hc1v : max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 3 < c1v) :
    let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
    let c2 := c1 + 1; let i1 := NumTerm.add iTerm .one; let sub := bfsPrefixSubForm R aTerm dTerm iTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var c1 (.var c1v)) NumTerm.var
      (.bEx c2 i1 (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1) (.var c2)) (.imp (.eq (.var c1) (.var c2)) sub)))))
      (.bEx c2 i1 (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1v) (.var c2)) (.imp (.eq (.var c1v) (.var c2)) sub))))) := by
  intro c1 c2 i1 _
  have hc1_a : aTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc1_d : dTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc1_i : iTerm.maxVar < c1 := by dsimp only [c1]; clear * -; omega
  have hc2_a : aTerm.maxVar < c2 := Nat.lt_trans hc1_a (Nat.lt_succ_self c1)
  have hc2_d : dTerm.maxVar < c2 := Nat.lt_trans hc1_d (Nat.lt_succ_self c1)
  have hc2_i : iTerm.maxVar < c2 := Nat.lt_trans hc1_i (Nat.lt_succ_self c1)
  have hc12 : c1 ≠ c2 := Nat.ne_of_lt (Nat.lt_succ_self c1)
  have h1v_c2 : c1v ≠ c2 := by dsimp only [c2, c1] at hc1v ⊢; clear * - hc1v; omega
  refine ⟨fun ρ L _ => by
      simp only [i1, evalSub_add_eq, evalSub_one_eq, evalSub_upd1_fresh c1 hc1_i (.var c1v) ρ L, evalSub_id_eq],
    fun u2 => indCountMonoBody_shape R N aTerm dTerm iTerm (.var c1) (.var c1v) (.var c2) (.var c2)
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_a hc2_a, evalSub_upd1_fresh c2 hc2_a])
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_d hc2_d, evalSub_upd1_fresh c2 hc2_d])
      (fun ρ L => by rw [evalSub_upd2_fresh_id c1 c2 hc1_i hc2_i, evalSub_upd1_fresh c2 hc2_i])
      (fun _ _ => by
      v0es
      rw [updateEnv_ne _ _ hc12, updateEnv_same, updateEnv_ne _ _ h1v_c2])
      (fun _ _ => by v0es; rw [updateEnv_same, updateEnv_same])⟩
private theorem indCountMonoElim_shape₂ (R N : Nat) (aTerm dTerm iTerm : NumTerm) (c1v c2v : Nat)
    (hc1v : max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 3 < c1v) :
    let c2 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 3
    let sub := bfsPrefixSubForm R aTerm dTerm iTerm
    SameArithShapeEnv [] (updateEnv NumTerm.var c2 (.var c2v)) NumTerm.var
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1v) (.var c2)) (.imp (.eq (.var c1v) (.var c2)) sub))))
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2v)) N)
          (.and (.le (.var c1v) (.var c2v)) (.imp (.eq (.var c1v) (.var c2v)) sub)))) := by
  intro c2 _
  exact indCountMonoBody_shape R N aTerm dTerm iTerm (.var c1v) (.var c1v) (.var c2) (.var c2v)
    (evalSub_upd1_id (by dsimp only [c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [c2]; clear * -; omega))
    (evalSub_upd1_id (by dsimp only [c2]; clear * -; omega))
    (evalSub_upd1_ne (Nat.ne_of_gt hc1v))
    evalSub_upd1_same
private def v0_indCount_mono_elim {Γ Δ : List SigmaB0Form} (R N : Nat) (aTerm dTerm iTerm : NumTerm)
    (bound : Nat)
    (hbody : ∀ c1v c2v : Nat, max bound (max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar)) < c1v → c1v < c2v →
      V0ExtProof (.imp (.eq (.var c1v) (.var c2v)) (bfsPrefixSubForm R aTerm dTerm iTerm) ::
        .le (.var c1v) (.var c2v) ::
        .mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2v)) N ::
        .mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N ::
        .lt (.var c2v) (.add iTerm .one) ::
        .lt (.var c1v) (.add iTerm .one) :: Γ) Δ) :
    V0ExtProof (indCountMonoAtForm R N aTerm dTerm iTerm :: Γ) Δ := by
  let c1 := max aTerm.maxVar (max dTerm.maxVar iTerm.maxVar) + 2
  let c2 := c1 + 1; let i1 := NumTerm.add iTerm .one
  let sub := bfsPrefixSubForm R aTerm dTerm iTerm
  refine ldBExElimBnd c1 i1 _ (max bound c2) (fun c1v => .bEx c2 i1
      (.and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
        (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2)) N)
          (.and (.le (.var c1v) (.var c2)) (.imp (.eq (.var c1v) (.var c2)) sub)))))
    (fun c1v hc1v => indCountMonoElim_shape₁ R N aTerm dTerm iTerm c1v
      (by dsimp only [c2, c1] at hc1v ⊢; clear * - hc1v; omega))
    fun c1v hc1v => swapL' ?_
  exact ldBExElimBnd c2 i1 _ c1v (fun c2v => .and (.mem (indCountIdx aTerm dTerm iTerm (.var c1v)) N)
      (.and (.mem (indCountIdx aTerm (.add dTerm .one) iTerm (.var c2v)) N)
        (.and (.le (.var c1v) (.var c2v)) (.imp (.eq (.var c1v) (.var c2v)) sub))))
    (fun c2v _ => indCountMonoElim_shape₂ R N aTerm dTerm iTerm c1v c2v
      (by dsimp only [c2, c1] at hc1v ⊢; clear * - hc1v; omega))
    fun c2v hc2v => swapL' (andL' (swapL' (andL' (swapL' (andL'
      (swapL' (ldWL (hbody c1v c2v (by dsimp +zetaDelta only [] at hc1v; omega) hc2v) fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | h1; · exact v0InHead
        rcases List.mem_cons.mp h1 with rfl | h2; · exact v0InTail v0InHead
        rcases List.mem_cons.mp h2 with rfl | h3; · exact v0InTail (v0InTail v0InHead)
        rcases List.mem_cons.mp h3 with rfl | h4; · exact v0InTail (v0InTail (v0InTail v0InHead))
        rcases List.mem_cons.mp h4 with rfl | h5; · exact v0InTail (v0InTail (v0InTail (v0InTail v0InHead)))
        rcases List.mem_cons.mp h5 with rfl | h6
        · exact v0InTail (v0InTail (v0InTail (v0InTail (v0InTail v0InHead))))
        · exact v0InTail (v0InTail (v0InTail (v0InTail (v0InTail (v0InTail h6))))))))))))
private theorem indCountMonoPred_maxVar (R N : Nat) (aTerm dTerm iTerm : NumTerm) :
    (SigmaB0Form.imp (.le iTerm aTerm) (indCountMonoAtForm R N aTerm dTerm iTerm)).maxVar ≤
      max aTerm.maxVar dTerm.maxVar + 3 + iTerm.maxVar := by
  have h := indCountMonoAtForm_maxVar R N aTerm dTerm iTerm
  dsimp only [SigmaB0Form.imp, SigmaB0Form.or, SigmaB0Form.neg, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega
private theorem indCountMonoPred_shape (R N : Nat) (aTerm dTerm : NumTerm) :
    ∀ D s₁ s₂ t₁ t₂, (∀ y ≤ max aTerm.maxVar dTerm.maxVar + 3, EqSub D s₁ s₂ (.var y) (.var y)) →
      (EqSub D s₁ s₂ t₁ t₂) →
      SameArithShapeEnv D s₁ s₂ (.imp (.le t₁ aTerm) (indCountMonoAtForm R N aTerm dTerm t₁))
        (.imp (.le t₂ aTerm) (indCountMonoAtForm R N aTerm dTerm t₂)) := fun D s₁ s₂ t₁ t₂ hf ht => by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm (fun y hy => hf y (by omega) ρ L hD)
  have hd : EqSub D s₁ s₂ dTerm dTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L dTerm (fun y hy => hf y (by omega) ρ L hD)
  exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
    (indCountMonoAtForm_shape R N s₁ s₂ aTerm aTerm dTerm dTerm t₁ t₂ ha hd ht)
private def indCountMonoPred (R N : Nat) (aTerm dTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar dTerm.maxVar + 3
  pred iTerm := .imp (.le iTerm aTerm) (indCountMonoAtForm R N aTerm dTerm iTerm)
  pred_maxVar := indCountMonoPred_maxVar R N aTerm dTerm
  pred_shape := indCountMonoPred_shape R N aTerm dTerm

/-- `V⁰` proves `indCountMonoAtForm R N aTerm dTerm iTerm` for all `dTerm < aTerm` and `iTerm ≤ aTerm`. -/
def v0_indCount_mono_ex (E R N : Nat) (aTerm sTerm dTerm iTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt dTerm aTerm, .le iTerm aTerm]
      [indCountMonoAtForm R N aTerm dTerm iTerm] := by
  let d1 := NumTerm.add dTerm .one
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt dTerm aTerm]
      [(indCountMonoPred R N aTerm dTerm).pred iTerm] := by
    refine v0IndPred (indCountMonoPred R N aTerm dTerm) _ [] iTerm ?_ ?_
    · refine impR' ?_
      refine v0CutLtAddOne dTerm aTerm ?_
      refine v0CutSuccLtSucc dTerm aTerm ?_
      refine v0CutZeroLtAddOne aTerm ?_
      refine v0Cut1 (.mem (indCountIdx aTerm dTerm .zero .zero) N)
        (ldIffMPR _ _ (v0Wm (v0_indCount_base R N aTerm dTerm .zero)) (v0EqRefl .zero)) ?_
      refine v0Cut1 (.mem (indCountIdx aTerm d1 .zero .zero) N)
        (ldIffMPR _ _ (v0Wm (v0_indCount_base R N aTerm d1 .zero)) (v0EqRefl .zero)) ?_
      refine v0CutZeroLtAddOne .zero ?_
      refine v0CutLeRefl .zero ?_
      refine v0Cut1 (.imp (.eq .zero .zero) (bfsPrefixSubForm R aTerm dTerm .zero))
        (impR' (v0Wm (v0_bfsPrefixSub_zero R aTerm dTerm))) ?_
      exact v0Wm (v0_indCount_mono_wit R N aTerm dTerm .zero .zero .zero)
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine impR' ?_
      refine v0CutLtOfSuccLe zTerm aTerm ?_
      refine v0CutLtLe zTerm aTerm ?_
      refine v0CutLtAddOne dTerm aTerm ?_
      refine v0CutSuccLtSucc dTerm aTerm ?_
      refine v0Cut1 (indCountMonoAtForm R N aTerm dTerm zTerm) (v0ImpElim (.le zTerm aTerm) _
          (v0W (.ax ((indCountMonoPred R N aTerm dTerm).pred zTerm))
            (by dsimp only [indCountMonoPred]; v0m) (by dsimp only [indCountMonoPred]; v0m))
          (v0Ax (.le zTerm aTerm))) ?_
      refine v0_indCount_mono_elim R N aTerm dTerm zTerm z fun c1v c2v _ _ => ?_
      let c1T := NumTerm.var c1v; let c2T := NumTerm.var c2v
      let c1S := NumTerm.add c1T .one; let c2S := NumTerm.add c2T .one
      let bitD := bfsReachIdx aTerm dTerm zTerm
      let bitD1 := bfsReachIdx aTerm d1 zTerm
      refine v0CutLtTransAddOne c1T zTerm aTerm ?_
      refine v0CutLtTransAddOne c2T zTerm aTerm ?_
      refine v0CutSuccLtTransAddOne c1T zTerm aTerm ?_
      refine v0CutSuccLtTransAddOne c2T zTerm aTerm ?_
      refine v0CutLtAddOne c1T z1 ?_
      refine v0CutLtAddOne c2T z1 ?_
      refine v0CutSuccLtSucc c1T z1 ?_
      refine v0CutSuccLtSucc c2T z1 ?_
      refine v0CutEM (.mem bitD R) ?_
      refine orL' ?_ ?_
      · -- Branch 1: R(d, z) holds, so R(d + 1, z) also holds
        refine c1w (v0_bfsReach_mono_step E R aTerm sTerm dTerm zTerm) ?_
        refine v0Cut1 (countStepForm R bitD c1T c1S) (orR2' (andR' (v0Ax (.mem bitD R)) (v0EqRefl c1S))) ?_
        refine v0Cut1 (countStepForm R bitD1 c2T c2S) (orR2' (andR' (v0Ax (.mem bitD1 R)) (v0EqRefl c2S))) ?_
        refine c1w (v0_indCount_step_fwd R N aTerm dTerm zTerm c1T c1S) ?_
        refine c1w (v0_indCount_step_fwd R N aTerm d1 zTerm c2T c2S) ?_
        refine c1a1 (.le c1T c2T) (.le c1S c2S) (fun _ _ h => Nat.succ_le_succ h) ?_
        refine v0Cut1 (.imp (.eq c1S c2S) (bfsPrefixSubForm R aTerm dTerm z1)) (impR'
            (c1a1 (.eq c1S c2S) (.eq c1T c2T) (fun _ _ h => Nat.succ.inj h)
              (v0Cut1 (bfsPrefixSubForm R aTerm dTerm zTerm) (v0ImpElim (.eq c1T c2T) _
                  (v0Ax (.imp (.eq c1T c2T) (bfsPrefixSubForm R aTerm dTerm zTerm)))
                  (v0Ax (.eq c1T c2T)))
                (v0Wm (v0_bfsPrefixSub_step_true R aTerm dTerm zTerm))))) ?_
        exact v0Wm (v0_indCount_mono_wit R N aTerm dTerm z1 c1S c2S)
      · -- ¬R(d, z): split on R(d + 1, z)
        refine v0Cut1 (countStepForm R bitD c1T c1T)
          (orR1' (andR' (v0Ax (.neg (.mem bitD R))) (v0EqRefl c1T))) ?_
        refine c1w (v0_indCount_step_fwd R N aTerm dTerm zTerm c1T c1T) ?_
        refine v0CutEM (.mem bitD1 R) ?_
        refine orL' ?_ ?_
        · -- Branch 2: ¬R(d, z) ∧ R(d + 1, z), so c1' = c1T < c2T + 1 = c2'
          refine v0Cut1 (countStepForm R bitD1 c2T c2S)
            (orR2' (andR' (v0Ax (.mem bitD1 R)) (v0EqRefl c2S))) ?_
          refine c1w (v0_indCount_step_fwd R N aTerm d1 zTerm c2T c2S) ?_
          refine c1a1 (.le c1T c2T) (.le c1T c2S) (fun _ _ h => Nat.le_succ_of_le h) ?_
          refine v0Cut1 (.imp (.eq c1T c2S) (bfsPrefixSubForm R aTerm dTerm z1))
            (impR' (v0ABot2 (.le c1T c2T) (.eq c1T c2S) rfl rfl fun _ _ h1 h2 => by
              v0so1 c2S)) ?_
          exact v0Wm (v0_indCount_mono_wit R N aTerm dTerm z1 c1T c2S)
        · -- Branch 3: ¬R(d, z) ∧ ¬R(d + 1, z)
          refine v0Cut1 (countStepForm R bitD1 c2T c2T)
            (orR1' (andR' (v0Ax (.neg (.mem bitD1 R))) (v0EqRefl c2T))) ?_
          refine c1w (v0_indCount_step_fwd R N aTerm d1 zTerm c2T c2T) ?_
          refine v0Cut1 (.imp (.eq c1T c2T) (bfsPrefixSubForm R aTerm dTerm z1)) (impR'
              (v0Cut1 (bfsPrefixSubForm R aTerm dTerm zTerm) (v0ImpElim (.eq c1T c2T) _
                  (v0Ax (.imp (.eq c1T c2T) (bfsPrefixSubForm R aTerm dTerm zTerm)))
                  (v0Ax (.eq c1T c2T)))
                (v0Wm (v0_bfsPrefixSub_step_false R aTerm dTerm zTerm)))) ?_
          exact v0Wm (v0_indCount_mono_wit R N aTerm dTerm z1 c1T c2T)
  exact v0ImpElim (.le iTerm aTerm) _ (v0W hind (by v0m) (by dsimp only [indCountMonoPred]; v0m))
    (v0Ax (.le iTerm aTerm))

/-- Pigeonhole collision formula `∃ d < a, ∃ c < a + 1, N(d, a, c) ∧ N(d + 1, a, c)`. -/
def isPigeonholeForm (N : Nat) (aTerm : NumTerm) : SigmaB0Form :=
  let dv := aTerm.maxVar + 1
  let cv := dv + 1
  let a1 := NumTerm.add aTerm .one
  .bEx dv aTerm (.bEx cv a1 (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
      (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))
private theorem isPigeonholeForm_maxVar (N : Nat) (aTerm : NumTerm) :
    (isPigeonholeForm N aTerm).maxVar ≤ aTerm.maxVar + 2 := by
  let dv := aTerm.maxVar + 1; let cv := dv + 1; let a1 := NumTerm.add aTerm .one
  change (SigmaB0Form.bEx dv aTerm (.bEx cv a1 (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
      (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))).maxVar ≤ dv + 1
  have h1 := indCountIdx_maxVar aTerm (.var dv) aTerm (.var cv)
  have h2 := indCountIdx_maxVar aTerm (.add (.var dv) .one) aTerm (.var cv)
  have ha2 : aTerm.maxVar ≤ dv + 1 := Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl _))
  have hdv : dv ≤ dv + 1 := Nat.le_succ _
  have h1' : (indCountIdx aTerm (.var dv) aTerm (.var cv)).maxVar ≤ dv + 1 :=
    Nat.le_trans h1 (Nat.max_le.mpr ⟨ha2, Nat.max_le.mpr ⟨hdv, Nat.max_le.mpr ⟨ha2, Nat.le_refl _⟩⟩⟩)
  have h2' : (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)).maxVar ≤ dv + 1 :=
    Nat.le_trans h2 (Nat.max_le.mpr ⟨ha2, Nat.max_le.mpr ⟨hdv, Nat.max_le.mpr ⟨ha2, Nat.le_refl _⟩⟩⟩)
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, a1]
  dsimp only [cv] at h1' h2' ⊢; simp only [Nat.max_zero, Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact Nat.le_refl _
    | exact hdv | exact ha2 | exact h1'
private theorem isPigeonholeForm_shape {D : List SigmaB0Form} (N : Nat) (s₁ s₂ : Nat → NumTerm)
    (aTerm : NumTerm)
    (hf : ∀ y ≤ aTerm.maxVar + 2, ∀ ρ L, satArithList D ρ L → (s₁ y).evalLen ρ L = (s₂ y).evalLen ρ L) :
    SameArithShapeEnv D s₁ s₂ (isPigeonholeForm N aTerm) (isPigeonholeForm N aTerm) := by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
  dsimp only [isPigeonholeForm]
  let dv := aTerm.maxVar + 1; let cv := dv + 1
  refine ⟨ha, fun sd => ⟨fun ρ L hD => by
    simp only [evalSub_add_eq, evalSub_one_eq]
    rw [evalSub_upd1_congr s₁ dv sd aTerm v0z,
        evalSub_upd1_congr s₂ dv sd aTerm v0z, ha ρ L hD], fun sc => ?_⟩⟩
  set e1 := updateEnv (updateEnv s₁ dv sd) cv sc
  set e2 := updateEnv (updateEnv s₂ dv sd) cv sc
  have hae : EqSub D e1 e2 aTerm aTerm := fun ρ L hD => by
    rw [evalSub_upd1_congr _ cv sc aTerm v0z,
        evalSub_upd1_congr s₁ dv sd aTerm v0z,
        evalSub_upd1_congr _ cv sc aTerm v0z,
        evalSub_upd1_congr s₂ dv sd aTerm v0z]; exact ha ρ L hD
  have hde : ∀ ρ L, evalSub e1 ρ L (.var dv) = evalSub e2 ρ L (.var dv) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega),
        updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same, updateEnv_same]
  have hce : ∀ ρ L, evalSub e1 ρ L (.var cv) = evalSub e2 ρ L (.var cv) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub (hae ρ L hD) (hde ρ L) (hae ρ L hD) (hce ρ L)⟩,
    ⟨rfl, fun ρ L hD => indCountIdx_evalSub
      (hae ρ L hD) (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hde ρ L]) (hae ρ L hD) (hce ρ L)⟩⟩
private def v0_pigeonhole_wit (N : Nat) (aTerm dTerm cTerm : NumTerm) :
    V0ExtProof [.lt dTerm aTerm, .lt cTerm (.add aTerm .one), .mem (indCountIdx aTerm dTerm aTerm cTerm) N,
      .mem (indCountIdx aTerm (.add dTerm .one) aTerm cTerm) N]
      [isPigeonholeForm N aTerm] := by
  let dv := aTerm.maxVar + 1; let cv := dv + 1
  let cf := max cv (max dTerm.maxVar cTerm.maxVar) + 1
  let a1 := NumTerm.add aTerm .one
  let inner := SigmaB0Form.bEx cf a1 (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cf)) N)
      (.mem (indCountIdx aTerm (.add dTerm .one) aTerm (.var cf)) N))
  refine v0Cut1 inner (v0BExWit cf a1 cTerm
      (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cf)) N)
        (.mem (indCountIdx aTerm (.add dTerm .one) aTerm (.var cf)) N))
      (.and (.mem (indCountIdx aTerm dTerm aTerm cTerm) N) (.mem (indCountIdx aTerm (.add dTerm .one) aTerm cTerm) N))
      (by
        set s1 := updateEnv NumTerm.var cf cTerm
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf v0z, evalSub_id_eq]
        have hd : ∀ ρ L, evalSub s1 ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf v0z, evalSub_id_eq]
        have hc : ∀ ρ L, evalSub s1 ρ L (.var cf) = evalSub NumTerm.var ρ L cTerm := fun ρ L => by
          rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
          ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩)
      (v0Ax (.lt cTerm a1))
      (andR' (v0Ax (.mem (indCountIdx aTerm dTerm aTerm cTerm) N))
        (v0Ax (.mem (indCountIdx aTerm (.add dTerm .one) aTerm cTerm) N)))) ?_
  exact v0BExWit dv aTerm dTerm (.bEx cv a1
      (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))
    inner
    ⟨fun ρ L _ => by
        rw [evalSub_upd1_fresh dv (by dsimp +zetaDelta only [a1, NumTerm.maxVar]; omega), evalSub_id_eq],
      fun sc => by
        set s1 := updateEnv (updateEnv NumTerm.var dv dTerm) cv sc
        set s2 := updateEnv NumTerm.var cf sc
        have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
          rw [evalSub_upd2_fresh_id dv cv v0z v0z,
              evalSub_upd1_fresh cf v0z]
        have hd : ∀ ρ L, evalSub s1 ρ L (.var dv) = evalSub s2 ρ L dTerm := fun ρ L => by
          rw [evalSub_upd1_fresh cf (t := dTerm) v0z]
          dsimp only [s1, evalSub, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (show dv ≠ cv by dsimp +zetaDelta only []; omega), updateEnv_same]
        have hc : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub s2 ρ L (.var cf) := fun _ _ => by
          dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
        exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
          ⟨rfl, fun ρ L _ => indCountIdx_evalSub
            (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩⟩
    (v0Ax (.lt dTerm aTerm))
    (v0Ax inner)
private def pigeonholeClimbAtForm (N : Nat) (aTerm dTerm : NumTerm) : SigmaB0Form :=
  let cv := max aTerm.maxVar dTerm.maxVar + 1
  let a1 := NumTerm.add aTerm .one
  .bEx cv a1 (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cv)) N) (.le (.add dTerm .one) (.var cv)))
private theorem pigeonholeClimbAtForm_maxVar (N : Nat) (aTerm dTerm : NumTerm) :
    (pigeonholeClimbAtForm N aTerm dTerm).maxVar ≤ max aTerm.maxVar dTerm.maxVar + 1 := by
  let cv := max aTerm.maxVar dTerm.maxVar + 1; let a1 := NumTerm.add aTerm .one
  change (SigmaB0Form.bEx cv a1 (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cv)) N)
      (.le (.add dTerm .one) (.var cv)))).maxVar ≤ cv
  have h1 := indCountIdx_maxVar aTerm dTerm aTerm (.var cv)
  have ha : aTerm.maxVar ≤ cv := Nat.le_succ_of_le (Nat.le_max_left _ _)
  have hd : dTerm.maxVar ≤ cv := Nat.le_succ_of_le (Nat.le_max_right _ _)
  have h1' : (indCountIdx aTerm dTerm aTerm (.var cv)).maxVar ≤ cv :=
    Nat.le_trans h1 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hd, Nat.max_le.mpr ⟨ha, Nat.le_refl _⟩⟩⟩)
  dsimp only [SigmaB0Form.maxVar, NumTerm.maxVar, a1]
  simp only [Nat.max_zero, Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact Nat.le_refl _ | exact ha | exact hd | exact h1'
private theorem pigeonholeClimbAtForm_shape {D : List SigmaB0Form} (N : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ : NumTerm)
    (ha : EqSub D s₁ s₂ a₁ a₂)
    (hd : EqSub D s₁ s₂ d₁ d₂) :
    SameArithShapeEnv D s₁ s₂ (pigeonholeClimbAtForm N a₁ d₁) (pigeonholeClimbAtForm N a₂ d₂) := by
  dsimp only [pigeonholeClimbAtForm]
  let c1 := max a₁.maxVar d₁.maxVar + 1; let c2 := max a₂.maxVar d₂.maxVar + 1
  refine ⟨fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, ha ρ L hD], fun sc => ?_⟩
  set e1 := updateEnv s₁ c1 sc; set e2 := updateEnv s₂ c2 sc
  have hae : EqSub D e1 e2 a₁ a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ c1 sc a₁ v0z,
        evalSub_upd1_congr s₂ c2 sc a₂ v0z]; exact ha ρ L hD
  have hde : EqSub D e1 e2 d₁ d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ c1 sc d₁ v0z,
        evalSub_upd1_congr s₂ c2 sc d₂ v0z]; exact hd ρ L hD
  have hce : ∀ ρ L, evalSub e1 ρ L (.var c1) = evalSub e2 ρ L (.var c2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L hD => indCountIdx_evalSub (hae ρ L hD) (hde ρ L hD) (hae ρ L hD) (hce ρ L)⟩,
    fun ρ L hD => by simp only [evalSub_add_eq, evalSub_one_eq, hde ρ L hD]; rw [hce ρ L]⟩
private theorem pigeonholePred_maxVar (N : Nat) (aTerm dTerm : NumTerm) :
    (SigmaB0Form.imp (.le dTerm aTerm)
      (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm dTerm))).maxVar ≤
      aTerm.maxVar + 2 + dTerm.maxVar := by
  have h1 := isPigeonholeForm_maxVar N aTerm
  have h2 := pigeonholeClimbAtForm_maxVar N aTerm dTerm
  dsimp only [SigmaB0Form.imp, SigmaB0Form.or, SigmaB0Form.neg, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega
private theorem pigeonholePred_shape (N : Nat) (aTerm : NumTerm) :
    ∀ D s₁ s₂ t₁ t₂, (∀ y ≤ aTerm.maxVar + 2, EqSub D s₁ s₂ (.var y) (.var y)) →
      (EqSub D s₁ s₂ t₁ t₂) →
      SameArithShapeEnv D s₁ s₂
        (.imp (.le t₁ aTerm) (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm t₁)))
        (.imp (.le t₂ aTerm) (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm t₂))) :=
    fun D s₁ s₂ t₁ t₂ hf ht => by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
  exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD]) ⟨isPigeonholeForm_shape N s₁ s₂ aTerm hf,
      pigeonholeClimbAtForm_shape N s₁ s₂ aTerm aTerm t₁ t₂ ha ht⟩
private def pigeonholePred (N : Nat) (aTerm : NumTerm) : TermPredForm where
  boundVar := aTerm.maxVar + 2
  pred dTerm := .imp (.le dTerm aTerm) (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm dTerm))
  pred_maxVar := pigeonholePred_maxVar N aTerm
  pred_shape := pigeonholePred_shape N aTerm
private theorem pigeonholeClimb_shape (N : Nat) (aTerm dTerm t : NumTerm) (cv : Nat)
    (hcv : max aTerm.maxVar dTerm.maxVar < cv) :
    SameArithShapeEnv [] (updateEnv NumTerm.var cv t) NumTerm.var
      (.and (.mem (indCountIdx aTerm dTerm aTerm (.var cv)) N) (.le (.add dTerm .one) (.var cv)))
      (.and (.mem (indCountIdx aTerm dTerm aTerm t) N) (.le (.add dTerm .one) t)) := by
  have ha : aTerm.maxVar < cv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hcv
  have hd : dTerm.maxVar < cv := Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hcv
  set s := updateEnv NumTerm.var cv t
  have ha' : ∀ ρ L, evalSub s ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh cv ha, evalSub_id_eq]
  have hd' : ∀ ρ L, evalSub s ρ L dTerm = evalSub NumTerm.var ρ L dTerm := fun ρ L => by
    rw [evalSub_upd1_fresh cv hd, evalSub_id_eq]
  have hc' : ∀ ρ L, evalSub s ρ L (.var cv) = evalSub NumTerm.var ρ L t := fun _ _ => by
    rw [evalSub_id_eq]; dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
  exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha' ρ L) (hd' ρ L) (ha' ρ L) (hc' ρ L)⟩,
    fun ρ L _ => by simp only [evalSub_add_eq, evalSub_one_eq, hd' ρ L, hc' ρ L]⟩

/-- `V⁰` Immerman–Szelepcsényi pigeonhole stabilization: since `1 ≤ N(0, a) ≤ N(1, a) ≤ … ≤ N(a, a) ≤ a`,
there exist `d < a` and `c < a + 1` with `N(d, a, c) ∧ N(d + 1, a, c)`. -/
def v0_immerman_szelepcsenyi_pigeonhole (E R N : Nat) (aTerm sTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [isPigeonholeForm N aTerm] := by
  let a1 := NumTerm.add aTerm .one
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm]
      [(pigeonholePred N aTerm).pred aTerm] := by
    refine v0IndPred (pigeonholePred N aTerm) _ [] aTerm ?_ ?_
    · refine impR' ?_
      refine c1w (v0_indCount_depth_zero E R N aTerm sTerm) ?_
      refine c1a1 (.lt sTerm aTerm) (.lt .one a1) (fun _ _ h => by
          v0so1 a1) ?_
      let cv0 := max aTerm.maxVar NumTerm.zero.maxVar + 1
      refine orR2' (v0BExWit cv0 a1 .one
        (.and (.mem (indCountIdx aTerm .zero aTerm (.var cv0)) N) (.le (.add .zero .one) (.var cv0)))
        (.and (.mem (indCountIdx aTerm .zero aTerm .one) N) (.le (.add .zero .one) .one))
        (pigeonholeClimb_shape N aTerm .zero .one cv0 (Nat.lt_succ_self _))
        (v0Ax (.lt .one a1))
        (andR' (v0Ax (.mem (indCountIdx aTerm .zero aTerm .one) N))
          (v0ATrue (.le (.add .zero .one) .one) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self)))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine impR' ?_
      refine v0CutLtOfSuccLe zTerm aTerm ?_
      refine v0CutLtLe zTerm aTerm ?_
      refine v0CutLtAddOne zTerm aTerm ?_
      refine v0CutLeRefl aTerm ?_
      refine v0Cut1 (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm zTerm))
        (v0ImpElim (.le zTerm aTerm) _ (v0W (.ax ((pigeonholePred N aTerm).pred zTerm))
            (by dsimp only [pigeonholePred]; v0m) (by dsimp only [pigeonholePred]; v0m))
          (v0Ax (.le zTerm aTerm))) ?_
      refine orL' (orR1' (v0Ax (isPigeonholeForm N aTerm))) ?_
      let cvZ := max aTerm.maxVar zTerm.maxVar + 1
      refine ldBExElimBnd cvZ a1 (.and (.mem (indCountIdx aTerm zTerm aTerm (.var cvZ)) N) (.le z1 (.var cvZ)))
        (max z cvZ)
        (fun c => .and (.mem (indCountIdx aTerm zTerm aTerm (.var c)) N) (.le z1 (.var c)))
        (fun c _ => pigeonholeClimb_shape N aTerm zTerm (.var c) cvZ (Nat.lt_succ_self _))
        fun c hc => swapL' (andL' ?_)
      refine c1w (v0_indCount_mono_ex E R N aTerm sTerm zTerm aTerm) ?_
      refine v0_indCount_mono_elim R N aTerm zTerm aTerm c fun c1v c2v _ _ => ?_
      refine c1w (v0_indCount_det R N aTerm zTerm aTerm (.var c) (.var c1v)) ?_
      refine c1or (.le (.var c1v) (.var c2v)) (.lt (.var c1v) (.var c2v)) (.eq (.var c1v) (.var c2v))
          (fun _ _ h => Nat.lt_or_eq_of_le h) ?_
      refine orL' ?_ ?_
      · refine v0Cut1 (.le (.add z1 .one) (.var c2v))
          (v0A3 (.le z1 (.var c)) (.eq (.var c) (.var c1v)) (.lt (.var c1v) (.var c2v))
            (.le (.add z1 .one) (.var c2v)) rfl rfl rfl rfl
            fun _ _ h1 h2 h3 => by v0so) ?_
        let cvZ1 := max aTerm.maxVar z1.maxVar + 1
        exact orR2' (v0BExWit cvZ1 a1 (.var c2v)
          (.and (.mem (indCountIdx aTerm z1 aTerm (.var cvZ1)) N) (.le (.add z1 .one) (.var cvZ1)))
          (.and (.mem (indCountIdx aTerm z1 aTerm (.var c2v)) N) (.le (.add z1 .one) (.var c2v)))
          (pigeonholeClimb_shape N aTerm z1 (.var c2v) cvZ1 (Nat.lt_succ_self _))
          (v0Ax (.lt (.var c2v) a1))
          (andR' (v0Ax (.mem (indCountIdx aTerm z1 aTerm (.var c2v)) N))
            (v0Ax (.le (.add z1 .one) (.var c2v)))))
      · refine v0Cut1 (.mem (indCountIdx aTerm z1 aTerm (.var c1v)) N)
          (v0MemTransfer N (indCountIdx aTerm z1 aTerm (.var c2v)) (indCountIdx aTerm z1 aTerm (.var c1v))
            (v0A1 (.eq (.var c1v) (.var c2v))
              (.eq (indCountIdx aTerm z1 aTerm (.var c2v)) (indCountIdx aTerm z1 aTerm (.var c1v)))
              rfl rfl fun _ _ h => by dsimp only [satArithAtomP, indCountIdx, NumTerm.evalLen] at *; rw [h])
            (v0Ax (.mem (indCountIdx aTerm z1 aTerm (.var c2v)) N))) ?_
        exact orR1' (v0Wm (v0_pigeonhole_wit N aTerm zTerm (.var c1v)))
  refine v0Cut1 (.or (isPigeonholeForm N aTerm) (pigeonholeClimbAtForm N aTerm aTerm)) (v0ImpElim (.le aTerm aTerm) _
      (v0W hind (by v0m) (by dsimp only [pigeonholePred]; v0m))
      (v0ATrue (.le aTerm aTerm) rfl (fun _ _ => Nat.le_refl _) List.mem_cons_self)) ?_
  refine orL' (v0Ax (isPigeonholeForm N aTerm)) ?_
  let cvA := max aTerm.maxVar aTerm.maxVar + 1
  exact ldBExElimBnd cvA a1 (.and (.mem (indCountIdx aTerm aTerm aTerm (.var cvA)) N) (.le a1 (.var cvA))) cvA
    (fun c => .and (.mem (indCountIdx aTerm aTerm aTerm (.var c)) N) (.le a1 (.var c)))
    (fun c _ => pigeonholeClimb_shape N aTerm aTerm (.var c) cvA (Nat.lt_succ_self _))
    fun c _ => swapL' (andL' (v0ABot2 (.lt (.var c) a1) (.le a1 (.var c)) rfl rfl
        fun _ _ h1 h2 => Nat.not_le_of_gt h1 h2))
private theorem bfsMonoLePred_maxVar (R : Nat) (aTerm d1Term vTerm d2Term : NumTerm) :
    (SigmaB0Form.imp (.le d2Term aTerm) (.imp (.le d1Term d2Term) (.mem (bfsReachIdx aTerm d2Term vTerm) R))).maxVar ≤
      max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar) + d2Term.maxVar := by
  have h := bfsReachIdx_maxVar aTerm d2Term vTerm
  have h' : max aTerm.maxVar (max d2Term.maxVar vTerm.maxVar) ≤
      max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar) + d2Term.maxVar :=
    Nat.max_le.mpr ⟨Nat.le_add_right_of_le (Nat.le_max_left _ _), Nat.max_le.mpr ⟨Nat.le_add_left _ _,
        Nat.le_add_right_of_le (maxR (Nat.le_max_right _ _))⟩⟩
  have hr := Nat.le_trans h h'
  have hd2 : d2Term.maxVar ≤ max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar) + d2Term.maxVar := Nat.le_add_left _ _
  have hd1 : d1Term.maxVar ≤ max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar) + d2Term.maxVar :=
    Nat.le_add_right_of_le (maxR (Nat.le_max_left _ _))
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
  simp only [Nat.max_le]
  exact ⟨⟨hd2, Nat.le_add_right_of_le (Nat.le_max_left _ _)⟩, ⟨⟨hd1, hd2⟩, hr⟩⟩
private theorem bfsMonoLePred_shape (R : Nat) (aTerm d1Term vTerm : NumTerm) :
    ∀ D s₁ s₂ t₁ t₂, (∀ y ≤ max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar), EqSub D s₁ s₂ (.var y) (.var y)) →
      (EqSub D s₁ s₂ t₁ t₂) →
      SameArithShapeEnv D s₁ s₂ (.imp (.le t₁ aTerm) (.imp (.le d1Term t₁) (.mem (bfsReachIdx aTerm t₁ vTerm) R)))
        (.imp (.le t₂ aTerm) (.imp (.le d1Term t₂) (.mem (bfsReachIdx aTerm t₂ vTerm) R))) :=
    fun D s₁ s₂ t₁ t₂ hf ht => by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (Nat.le_trans hy (Nat.le_max_left _ _)) ρ L hD
  have hd1 : EqSub D s₁ s₂ d1Term d1Term :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L d1Term fun y hy =>
      hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) ρ L hD
  have hv : EqSub D s₁ s₂ vTerm vTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L vTerm fun y hy =>
      hf y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) ρ L hD
  exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
    (sameShape_imp (fun ρ L hD => by rw [hd1 ρ L hD, ht ρ L hD])
      ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (ha ρ L hD) (ht ρ L hD) (hv ρ L hD)⟩)
private def bfsMonoLePred (R : Nat) (aTerm d1Term vTerm : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar (max d1Term.maxVar vTerm.maxVar)
  pred d2Term := .imp (.le d2Term aTerm) (.imp (.le d1Term d2Term) (.mem (bfsReachIdx aTerm d2Term vTerm) R))
  pred_maxVar := bfsMonoLePred_maxVar R aTerm d1Term vTerm
  pred_shape := bfsMonoLePred_shape R aTerm d1Term vTerm

/-- Multi-step depth monotonicity of BFS reachability in `V⁰`:
`d₁ ≤ d₂ ≤ a ∧ R(d₁, v) → R(d₂, v)` for `v < a`. -/
def v0_bfsReach_mono_le (E R : Nat) (aTerm sTerm d1Term d2Term vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .le d1Term d2Term, .le d2Term aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm d1Term vTerm) R]
      [.mem (bfsReachIdx aTerm d2Term vTerm) R] := by
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, .lt vTerm aTerm, .mem (bfsReachIdx aTerm d1Term vTerm) R]
      [(bfsMonoLePred R aTerm d1Term vTerm).pred d2Term] := by
    refine v0IndPred (bfsMonoLePred R aTerm d1Term vTerm) _ [] d2Term ?_ ?_
    · refine impR' (impR' ?_)
      exact v0MemTransfer R (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm .zero vTerm) (v0A1 (.le d1Term .zero)
          (.eq (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm .zero vTerm)) rfl rfl
          fun _ _ h => by
            dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *
            rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul])
        (v0Ax (.mem (bfsReachIdx aTerm d1Term vTerm) R))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine impR' (impR' ?_)
      refine v0CutLtOfSuccLe zTerm aTerm ?_
      refine v0CutLtLe zTerm aTerm ?_
      refine c1or (.le d1Term z1) (.le d1Term zTerm) (.eq d1Term z1)
          (fun _ _ h => Nat.le_or_eq_of_le_succ h) ?_
      refine orL' ?_ ?_
      · refine v0Cut1 (.mem (bfsReachIdx aTerm zTerm vTerm) R)
          (v0ImpElim (.le d1Term zTerm) _ (v0ImpElim (.le zTerm aTerm) _
              (v0W (.ax ((bfsMonoLePred R aTerm d1Term vTerm).pred zTerm))
                (by dsimp only [bfsMonoLePred]; v0m) (by dsimp only [bfsMonoLePred]; v0m))
              (v0Ax (.le zTerm aTerm)))
            (v0Ax (.le d1Term zTerm))) ?_
        exact v0Wm (v0_bfsReach_mono_step E R aTerm sTerm zTerm vTerm)
      · exact v0MemTransfer R (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm z1 vTerm)
          (v0A1 (.eq d1Term z1) (.eq (bfsReachIdx aTerm d1Term vTerm) (bfsReachIdx aTerm z1 vTerm)) rfl rfl
            fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
          (v0Ax (.mem (bfsReachIdx aTerm d1Term vTerm) R))
  exact v0ImpElim (.le d1Term d2Term) _ (v0ImpElim (.le d2Term aTerm) _
      (v0W hind (by v0m) (by dsimp only [bfsMonoLePred]; v0m))
      (v0Ax (.le d2Term aTerm)))
    (v0Ax (.le d1Term d2Term))
private def bfsCollapseAtForm (R : Nat) (aTerm d0Term kTerm : NumTerm) : SigmaB0Form :=
  let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
  .bAll uv aTerm (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R)
      (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))
private theorem bfsCollapseAtForm_maxVar (R : Nat) (aTerm d0Term kTerm : NumTerm) :
    (bfsCollapseAtForm R aTerm d0Term kTerm).maxVar ≤ max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1 := by
  let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
  change (SigmaB0Form.bAll uv aTerm (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R)
      (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))).maxVar ≤ uv
  have h1 := bfsReachIdx_maxVar aTerm kTerm (.var uv)
  have h2 := bfsReachIdx_maxVar aTerm d0Term (.var uv)
  have ha : aTerm.maxVar ≤ uv := Nat.le_succ_of_le (Nat.le_max_left _ _)
  have hd : d0Term.maxVar ≤ uv := Nat.le_succ_of_le (maxR (Nat.le_max_left _ _))
  have hk : kTerm.maxVar ≤ uv := Nat.le_succ_of_le (maxR (Nat.le_max_right _ _))
  have h1' : (bfsReachIdx aTerm kTerm (.var uv)).maxVar ≤ uv :=
    Nat.le_trans h1 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hk, Nat.le_refl _⟩⟩)
  have h2' : (bfsReachIdx aTerm d0Term (.var uv)).maxVar ≤ uv :=
    Nat.le_trans h2 (Nat.max_le.mpr ⟨ha, Nat.max_le.mpr ⟨hd, Nat.le_refl _⟩⟩)
  dsimp only [SigmaB0Form.imp, SigmaB0Form.maxVar, NumTerm.maxVar]
  simp only [Nat.max_le]
  repeat' first
    | refine ⟨?_, ?_⟩ | exact Nat.zero_le _ | exact Nat.le_refl _ | exact ha | exact h1' | exact h2'
private theorem bfsCollapseAtForm_shape {D : List SigmaB0Form} (R : Nat) (s₁ s₂ : Nat → NumTerm)
    (a₁ a₂ d₁ d₂ k₁ k₂ : NumTerm)
    (ha : EqSub D s₁ s₂ a₁ a₂)
    (hd : EqSub D s₁ s₂ d₁ d₂)
    (hk : EqSub D s₁ s₂ k₁ k₂) :
    SameArithShapeEnv D s₁ s₂ (bfsCollapseAtForm R a₁ d₁ k₁) (bfsCollapseAtForm R a₂ d₂ k₂) := by
  dsimp only [bfsCollapseAtForm]
  let u1 := max a₁.maxVar (max d₁.maxVar k₁.maxVar) + 1
  let u2 := max a₂.maxVar (max d₂.maxVar k₂.maxVar) + 1
  refine ⟨ha, fun su => ?_⟩
  set e1 := updateEnv s₁ u1 su; set e2 := updateEnv s₂ u2 su
  have hae : EqSub D e1 e2 a₁ a₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ u1 su a₁ v0z,
        evalSub_upd1_congr s₂ u2 su a₂ v0z]; exact ha ρ L hD
  have hde : EqSub D e1 e2 d₁ d₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ u1 su d₁ v0z,
        evalSub_upd1_congr s₂ u2 su d₂ v0z]; exact hd ρ L hD
  have hke : EqSub D e1 e2 k₁ k₂ := fun ρ L hD => by
    rw [evalSub_upd1_congr s₁ u1 su k₁ v0z,
        evalSub_upd1_congr s₂ u2 su k₂ v0z]; exact hk ρ L hD
  have hue : ∀ ρ L, evalSub e1 ρ L (.var u1) = evalSub e2 ρ L (.var u2) := fun _ _ => by
    dsimp only [e1, e2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact sameShape_imp ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hke ρ L hD) (hue ρ L)⟩
    ⟨rfl, fun ρ L hD => bfsReachIdx_evalSub (hae ρ L hD) (hde ρ L hD) (hue ρ L)⟩
private def v0_bfsCollapseAt_use (R : Nat) (aTerm d0Term kTerm uTerm : NumTerm) :
    V0ExtProof [bfsCollapseAtForm R aTerm d0Term kTerm, .lt uTerm aTerm, .mem (bfsReachIdx aTerm kTerm uTerm) R]
      [.mem (bfsReachIdx aTerm d0Term uTerm) R] := by
  let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
  let goal := SigmaB0Form.imp (.mem (bfsReachIdx aTerm kTerm uTerm) R) (.mem (bfsReachIdx aTerm d0Term uTerm) R)
  exact v0BAllUse uv aTerm uTerm
    (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R) (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))
    goal
    (by
      set s1 := updateEnv NumTerm.var uv uTerm
      have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
        rw [evalSub_upd1_fresh uv v0z, evalSub_id_eq]
      have hd : ∀ ρ L, evalSub s1 ρ L d0Term = evalSub NumTerm.var ρ L d0Term := fun ρ L => by
        rw [evalSub_upd1_fresh uv v0z, evalSub_id_eq]
      have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub NumTerm.var ρ L kTerm := fun ρ L => by
        rw [evalSub_upd1_fresh uv v0z, evalSub_id_eq]
      have hu : ∀ ρ L, evalSub s1 ρ L (.var uv) = evalSub NumTerm.var ρ L uTerm := fun ρ L => by
        rw [evalSub_id_eq]; dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]
      exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hk ρ L) (hu ρ L)⟩
        ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hu ρ L)⟩)
    (v0Ax (.lt uTerm aTerm))
    (v0ImpElim (.mem (bfsReachIdx aTerm kTerm uTerm) R) _ (v0Ax goal)
      (v0Ax (.mem (bfsReachIdx aTerm kTerm uTerm) R)))
private theorem bfsCollapsePred_maxVar (R : Nat) (aTerm d0Term kTerm : NumTerm) :
    (SigmaB0Form.imp (.le kTerm aTerm) (.imp (.le d0Term kTerm) (bfsCollapseAtForm R aTerm d0Term kTerm))).maxVar ≤
      max aTerm.maxVar d0Term.maxVar + 1 + kTerm.maxVar := by
  have h := bfsCollapseAtForm_maxVar R aTerm d0Term kTerm
  dsimp only [SigmaB0Form.imp, SigmaB0Form.or, SigmaB0Form.neg, SigmaB0Form.maxVar, NumTerm.maxVar]
  omega
private theorem bfsCollapsePred_shape (R : Nat) (aTerm d0Term : NumTerm) :
    ∀ D s₁ s₂ t₁ t₂, (∀ y ≤ max aTerm.maxVar d0Term.maxVar + 1, EqSub D s₁ s₂ (.var y) (.var y)) →
      (EqSub D s₁ s₂ t₁ t₂) →
      SameArithShapeEnv D s₁ s₂ (.imp (.le t₁ aTerm) (.imp (.le d0Term t₁) (bfsCollapseAtForm R aTerm d0Term t₁)))
        (.imp (.le t₂ aTerm) (.imp (.le d0Term t₂) (bfsCollapseAtForm R aTerm d0Term t₂))) :=
    fun D s₁ s₂ t₁ t₂ hf ht => by
  have ha : EqSub D s₁ s₂ aTerm aTerm :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L aTerm fun y hy => hf y (by omega) ρ L hD
  have hd : EqSub D s₁ s₂ d0Term d0Term :=
    fun ρ L hD => evalSub_maxVar_ld s₁ s₂ ρ L d0Term fun y hy => hf y (by omega) ρ L hD
  exact sameShape_imp (fun ρ L hD => by rw [ht ρ L hD, ha ρ L hD])
    (sameShape_imp (fun ρ L hD => by rw [hd ρ L hD, ht ρ L hD])
      (bfsCollapseAtForm_shape R s₁ s₂ aTerm aTerm d0Term d0Term t₁ t₂ ha hd ht))
private def bfsCollapsePred (R : Nat) (aTerm d0Term : NumTerm) : TermPredForm where
  boundVar := max aTerm.maxVar d0Term.maxVar + 1
  pred kTerm := .imp (.le kTerm aTerm) (.imp (.le d0Term kTerm) (bfsCollapseAtForm R aTerm d0Term kTerm))
  pred_maxVar := bfsCollapsePred_maxVar R aTerm d0Term
  pred_shape := bfsCollapsePred_shape R aTerm d0Term
private theorem bfsCollapse_intro_shape (R : Nat) (aTerm d0Term kTerm : NumTerm) (v : Nat) :
    let uv := max aTerm.maxVar (max d0Term.maxVar kTerm.maxVar) + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var uv (.var v)) NumTerm.var
      (.imp (.mem (bfsReachIdx aTerm kTerm (.var uv)) R) (.mem (bfsReachIdx aTerm d0Term (.var uv)) R))
      (.imp (.mem (bfsReachIdx aTerm kTerm (.var v)) R) (.mem (bfsReachIdx aTerm d0Term (.var v)) R)) := by
  intro uv
  have ha' : aTerm.maxVar < uv := by dsimp only [uv]; clear * -; omega
  have hd' : d0Term.maxVar < uv := by dsimp only [uv]; clear * -; omega
  have hk' : kTerm.maxVar < uv := by dsimp only [uv]; clear * -; omega
  set s1 := updateEnv NumTerm.var uv (.var v)
  have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh uv ha', evalSub_id_eq]
  have hd : ∀ ρ L, evalSub s1 ρ L d0Term = evalSub NumTerm.var ρ L d0Term := fun ρ L => by
    rw [evalSub_upd1_fresh uv hd', evalSub_id_eq]
  have hk : ∀ ρ L, evalSub s1 ρ L kTerm = evalSub NumTerm.var ρ L kTerm := fun ρ L => by
    rw [evalSub_upd1_fresh uv hk', evalSub_id_eq]
  have hv : ∀ ρ L, evalSub s1 ρ L (.var uv) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
    dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact sameShape_imp ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hk ρ L) (hv ρ L)⟩
    ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha ρ L) (hd ρ L) (hv ρ L)⟩
private theorem bfsCollapse_step_elim_shape (E R : Nat) (aTerm : NumTerm) (z v w : Nat)
    (hv : max z (max aTerm.maxVar (v + 1)) < v + 1 + 1 → False → False)
    (hva : aTerm.maxVar < v + 1) (hzv : z < v + 1) :
    let wV := v + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var wV (.var w)) NumTerm.var
      (.and (.mem (bfsReachIdx aTerm (.var z) (.var wV)) R) (.mem (bfsReachIdx aTerm (.var wV) (.var v)) E))
      (.and (.mem (bfsReachIdx aTerm (.var z) (.var w)) R) (.mem (bfsReachIdx aTerm (.var w) (.var v)) E)) := by
  intro wV
  have _ := hv
  have hzv_ne : z ≠ wV := Nat.ne_of_lt hzv
  have hv_ne : v ≠ wV := Nat.ne_of_lt (Nat.lt_succ_self v)
  set s := updateEnv NumTerm.var wV (.var w)
  have ha' : ∀ ρ L, evalSub s ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh wV hva, evalSub_id_eq]
  have hz' : ∀ ρ L, evalSub s ρ L (.var z) = evalSub NumTerm.var ρ L (.var z) := fun _ _ => by
    dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hzv_ne]; rfl
  have hv' : ∀ ρ L, evalSub s ρ L (.var v) = evalSub NumTerm.var ρ L (.var v) := fun _ _ => by
    dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hv_ne]; rfl
  have hw' : ∀ ρ L, evalSub s ρ L (.var wV) = evalSub NumTerm.var ρ L (.var w) := fun _ _ => by
    dsimp only [s, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact ⟨⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha' ρ L) (hz' ρ L) (hw' ρ L)⟩,
    ⟨rfl, fun ρ L _ => bfsReachIdx_evalSub (ha' ρ L) (hw' ρ L) (hv' ρ L)⟩⟩
private def v0_bfsReach_collapse_above (E R : Nat) (aTerm sTerm d0Term kTerm uTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, .lt d0Term aTerm,
      bfsPrefixSubForm R aTerm d0Term aTerm, .le d0Term kTerm, .le kTerm aTerm, .lt uTerm aTerm,
      .mem (bfsReachIdx aTerm kTerm uTerm) R]
      [.mem (bfsReachIdx aTerm d0Term uTerm) R] := by
  have hind : V0ExtProof [bfsReachForm E R aTerm sTerm, .lt d0Term aTerm, bfsPrefixSubForm R aTerm d0Term aTerm]
      [(bfsCollapsePred R aTerm d0Term).pred kTerm] := by
    refine v0IndPred (bfsCollapsePred R aTerm d0Term) _ [] kTerm ?_ ?_
    · refine impR' (impR' ?_)
      let uv0 := max aTerm.maxVar (max d0Term.maxVar NumTerm.zero.maxVar) + 1
      refine ldBAllIntroBnd uv0 aTerm (.imp (.mem (bfsReachIdx aTerm .zero (.var uv0)) R)
          (.mem (bfsReachIdx aTerm d0Term (.var uv0)) R))
        uv0
        (fun v => .imp (.mem (bfsReachIdx aTerm .zero (.var v)) R) (.mem (bfsReachIdx aTerm d0Term (.var v)) R))
        (fun v _ => bfsCollapse_intro_shape R aTerm d0Term .zero v)
        fun v _ => impR' ?_
      exact v0MemTransfer R (bfsReachIdx aTerm .zero (.var v)) (bfsReachIdx aTerm d0Term (.var v))
        (v0A1 (.le d0Term .zero) (.eq (bfsReachIdx aTerm .zero (.var v)) (bfsReachIdx aTerm d0Term (.var v))) rfl rfl
          fun _ _ h => by
            dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *
            rw [Nat.eq_zero_of_le_zero h])
        (v0Ax (.mem (bfsReachIdx aTerm .zero (.var v)) R))
    · intro z _
      let zTerm := NumTerm.var z
      let z1 := NumTerm.add zTerm .one
      refine impR' (impR' ?_)
      refine v0CutLtOfSuccLe zTerm aTerm ?_
      refine v0CutLtLe zTerm aTerm ?_
      refine c1or (.le d0Term z1) (.le d0Term zTerm) (.eq d0Term z1)
          (fun _ _ h => Nat.le_or_eq_of_le_succ h) ?_
      let uvZ1 := max aTerm.maxVar (max d0Term.maxVar z1.maxVar) + 1
      have hIntro : ∀ {Γ' : List SigmaB0Form}, (∀ v : Nat, max z uvZ1 < v →
            V0ExtProof (.mem (bfsReachIdx aTerm z1 (.var v)) R :: .lt (.var v) aTerm :: Γ')
              [.mem (bfsReachIdx aTerm d0Term (.var v)) R]) →
          V0ExtProof Γ' [bfsCollapseAtForm R aTerm d0Term z1] := fun hbody =>
        ldBAllIntroBnd uvZ1 aTerm (.imp (.mem (bfsReachIdx aTerm z1 (.var uvZ1)) R)
            (.mem (bfsReachIdx aTerm d0Term (.var uvZ1)) R))
          (max z uvZ1)
          (fun v => .imp (.mem (bfsReachIdx aTerm z1 (.var v)) R) (.mem (bfsReachIdx aTerm d0Term (.var v)) R))
          (fun v _ => bfsCollapse_intro_shape R aTerm d0Term z1 v)
          fun v hv => impR' (hbody v hv)
      refine orL' ?_ ?_
      · refine v0Cut1 (bfsCollapseAtForm R aTerm d0Term zTerm)
          (v0ImpElim (.le d0Term zTerm) _ (v0ImpElim (.le zTerm aTerm) _
              (v0W (.ax ((bfsCollapsePred R aTerm d0Term).pred zTerm))
                (by dsimp only [bfsCollapsePred]; v0m) (by dsimp only [bfsCollapsePred]; v0m))
              (v0Ax (.le zTerm aTerm)))
            (v0Ax (.le d0Term zTerm))) ?_
        refine hIntro fun v hv => ?_
        let wV := v + 1
        let stepRhs := SigmaB0Form.or (.mem (bfsReachIdx aTerm zTerm (.var v)) R)
          (.bEx wV aTerm (.and (.mem (bfsReachIdx aTerm zTerm (.var wV)) R)
            (.mem (bfsReachIdx aTerm (.var wV) (.var v)) E)))
        refine v0Cut1 stepRhs (ldIffMP _ _ (v0Wm (v0_bfsReach_step E R aTerm sTerm zTerm (.var v) wV
              (by dsimp +zetaDelta only [NumTerm.maxVar] at hv ⊢; omega)))
            (v0Ax (.mem (bfsReachIdx aTerm z1 (.var v)) R))) ?_
        refine orL' ?_ ?_
        · exact v0Wm (v0_bfsCollapseAt_use R aTerm d0Term zTerm (.var v))
        · refine ldBExElimBnd wV aTerm _ wV
            (fun w => .and (.mem (bfsReachIdx aTerm zTerm (.var w)) R) (.mem (bfsReachIdx aTerm (.var w) (.var v)) E))
            (fun w _ => bfsCollapse_step_elim_shape E R aTerm z v w (fun _ h => h)
              (by dsimp +zetaDelta only [] at hv; omega)
              (by dsimp +zetaDelta only [] at hv; omega))
            fun w _ => swapL' (andL' ?_)
          refine c1w (v0_bfsCollapseAt_use R aTerm d0Term zTerm (.var w)) ?_
          refine c1w (v0_bfsReach_edge_step E R aTerm sTerm d0Term (.var w) (.var v)) ?_
          exact v0Wm (v0_bfsPrefixSub_use R aTerm d0Term aTerm (.var v))
      · refine hIntro fun v _ => ?_
        exact v0MemTransfer R (bfsReachIdx aTerm z1 (.var v)) (bfsReachIdx aTerm d0Term (.var v))
          (v0A1 (.eq d0Term z1) (.eq (bfsReachIdx aTerm z1 (.var v)) (bfsReachIdx aTerm d0Term (.var v))) rfl rfl
            fun _ _ h => by dsimp only [satArithAtomP, bfsReachIdx, NumTerm.evalLen] at *; rw [h])
          (v0Ax (.mem (bfsReachIdx aTerm z1 (.var v)) R))
  refine v0Cut1 (bfsCollapseAtForm R aTerm d0Term kTerm) (v0ImpElim (.le d0Term kTerm) _
      (v0ImpElim (.le kTerm aTerm) _ (v0W hind (by v0m) (by dsimp only [bfsCollapsePred]; v0m))
        (v0Ax (.le kTerm aTerm)))
      (v0Ax (.le d0Term kTerm))) ?_
  exact v0Wm (v0_bfsCollapseAt_use R aTerm d0Term kTerm uTerm)
private theorem fixedPoint_outer_shape (N : Nat) (aTerm sTerm uTerm vTerm : NumTerm) (d0 : Nat)
    (hd0 : max (aTerm.maxVar + 2) (max sTerm.maxVar (max uTerm.maxVar vTerm.maxVar)) < d0) :
    let a1 := NumTerm.add aTerm .one
    let dv := aTerm.maxVar + 1; let cv := dv + 1
    SameArithShapeEnv [] (updateEnv NumTerm.var dv (.var d0)) NumTerm.var
      (.bEx cv a1 (.and (.mem (indCountIdx aTerm (.var dv) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var dv) .one) aTerm (.var cv)) N)))
      (.bEx cv a1 (.and (.mem (indCountIdx aTerm (.var d0) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var cv)) N))) := by
  intro a1 dv cv
  have hdv_a : aTerm.maxVar < dv := Nat.lt_succ_self _
  have hcv_a : aTerm.maxVar < cv := Nat.lt_trans hdv_a (Nat.lt_succ_self _)
  have hdv_cv : dv ≠ cv := Nat.ne_of_lt (Nat.lt_succ_self _)
  have hd0_cv : d0 ≠ cv := by dsimp only [cv, dv] at hd0 ⊢; clear * - hd0; omega
  refine ⟨fun ρ L _ => by
      simp only [a1, evalSub_add_eq, evalSub_one_eq, evalSub_upd1_fresh dv hdv_a (.var d0) ρ L, evalSub_id_eq],
    fun sc => ?_⟩
  set s1 := updateEnv (updateEnv NumTerm.var dv (.var d0)) cv sc
  set s2 := updateEnv NumTerm.var cv sc
  have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub s2 ρ L aTerm := fun ρ L => by
    rw [evalSub_upd2_fresh_id dv cv hdv_a hcv_a, evalSub_upd1_fresh cv hcv_a]
  have hd : ∀ ρ L, evalSub s1 ρ L (.var dv) = evalSub s2 ρ L (.var d0) := fun _ _ => by
    dsimp only [s1, s2, evalSub, NumTerm.evalLen]
    rw [updateEnv_ne _ _ hdv_cv, updateEnv_same, updateEnv_ne _ _ hd0_cv]
  have hc : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub s2 ρ L (.var cv) := fun _ _ => by
    dsimp only [s1, s2, evalSub, NumTerm.evalLen]; rw [updateEnv_same, updateEnv_same]
  exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
    ⟨rfl, fun ρ L _ => indCountIdx_evalSub
      (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq]; rw [hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩
private theorem fixedPoint_inner_shape (N : Nat) (aTerm : NumTerm) (d0 c0 : Nat)
    (hd0 : aTerm.maxVar + 2 < d0) :
    let cv := aTerm.maxVar + 2
    SameArithShapeEnv [] (updateEnv NumTerm.var cv (.var c0)) NumTerm.var
      (.and (.mem (indCountIdx aTerm (.var d0) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var cv)) N))
      (.and (.mem (indCountIdx aTerm (.var d0) aTerm (.var c0)) N)
        (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var c0)) N)) := by
  intro cv
  have hcv_a : aTerm.maxVar < cv := by dsimp only [cv]; clear * -; omega
  have hd0_cv : d0 ≠ cv := Nat.ne_of_gt hd0
  set s1 := updateEnv NumTerm.var cv (.var c0)
  have ha : ∀ ρ L, evalSub s1 ρ L aTerm = evalSub NumTerm.var ρ L aTerm := fun ρ L => by
    rw [evalSub_upd1_fresh cv hcv_a, evalSub_id_eq]
  have hd : ∀ ρ L, evalSub s1 ρ L (.var d0) = evalSub NumTerm.var ρ L (.var d0) := fun _ _ => by
    dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_ne _ _ hd0_cv]; rfl
  have hc : ∀ ρ L, evalSub s1 ρ L (.var cv) = evalSub NumTerm.var ρ L (.var c0) := fun _ _ => by
    dsimp only [s1, evalSub, NumTerm.evalLen]; rw [updateEnv_same]; rfl
  exact ⟨⟨rfl, fun ρ L _ => indCountIdx_evalSub (ha ρ L) (hd ρ L) (ha ρ L) (hc ρ L)⟩,
    ⟨rfl, fun ρ L _ => indCountIdx_evalSub
      (ha ρ L) (by simp only [evalSub_add_eq, evalSub_one_eq, hd ρ L]) (ha ρ L) (hc ρ L)⟩⟩

/-- `V⁰` Immerman–Szelepcsényi fixed-point edge closure at depth `a`:
`R(a, u) ∧ E(u, v) → R(a, v)` for all `u, v < a` whenever `sTerm < aTerm`. -/
def v0_bfsReach_fixedPoint (E R N : Nat) (aTerm sTerm uTerm vTerm : NumTerm) :
    V0ExtProof [bfsReachForm E R aTerm sTerm, indCountForm R N aTerm, .lt sTerm aTerm,
      .lt uTerm aTerm, .lt vTerm aTerm,
      .mem (bfsReachIdx aTerm aTerm uTerm) R, .mem (bfsReachIdx aTerm uTerm vTerm) E]
      [.mem (bfsReachIdx aTerm aTerm vTerm) R] := by
  let a1 := NumTerm.add aTerm .one
  let dv := aTerm.maxVar + 1; let cv := dv + 1
  let bnd := max cv (max sTerm.maxVar (max uTerm.maxVar vTerm.maxVar))
  refine c1w (v0_immerman_szelepcsenyi_pigeonhole E R N aTerm sTerm) ?_
  refine ldBExElimBnd dv aTerm _ bnd (fun d0 => .bEx cv a1
      (.and (.mem (indCountIdx aTerm (.var d0) aTerm (.var cv)) N)
        (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var cv)) N)))
    (fun d0 hd0 => fixedPoint_outer_shape N aTerm sTerm uTerm vTerm d0 hd0)
    fun d0 hd0 => swapL' ?_
  refine ldBExElimBnd cv a1 _ d0 (fun c0 => .and (.mem (indCountIdx aTerm (.var d0) aTerm (.var c0)) N)
      (.mem (indCountIdx aTerm (.add (.var d0) .one) aTerm (.var c0)) N))
    (fun c0 _ => fixedPoint_inner_shape N aTerm d0 c0 (by dsimp only [bnd, cv, dv] at hd0; clear * - hd0; omega))
    fun c0 hc0 => swapL' (andL' ?_)
  let d0T := NumTerm.var d0; let d0S := NumTerm.add d0T .one; let c0T := NumTerm.var c0
  refine v0CutLeRefl aTerm ?_
  refine v0CutLtAddOne d0T aTerm ?_
  refine v0CutSuccLtSucc d0T aTerm ?_
  refine c1w (v0_indCount_mono_ex E R N aTerm sTerm d0T aTerm) ?_
  refine v0_indCount_mono_elim R N aTerm d0T aTerm c0 fun c1v c2v _ _ => ?_
  refine c1w (v0_indCount_det R N aTerm d0T aTerm (.var c1v) c0T) ?_
  refine c1w (v0_indCount_det R N aTerm d0S aTerm (.var c2v) c0T) ?_
  refine c1a2 (.eq (.var c1v) c0T) (.eq (.var c2v) c0T) (.eq (.var c1v) (.var c2v)) (fun _ _ h1 h2 => h1.trans h2.symm)
      ?_
  refine v0Cut1 (bfsPrefixSubForm R aTerm d0T aTerm) (v0ImpElim (.eq (.var c1v) (.var c2v)) _
      (v0Ax (.imp (.eq (.var c1v) (.var c2v)) (bfsPrefixSubForm R aTerm d0T aTerm)))
      (v0Ax (.eq (.var c1v) (.var c2v)))) ?_
  refine v0CutLtLe d0T aTerm ?_
  refine c1w (v0_bfsReach_collapse_above E R aTerm sTerm d0T aTerm uTerm) ?_
  refine c1w (v0_bfsReach_edge_step E R aTerm sTerm d0T uTerm vTerm) ?_
  refine c1a1 (.lt d0T aTerm) (.le d0S aTerm) (fun _ _ h => h) ?_
  exact v0Wm (v0_bfsReach_mono_le E R aTerm sTerm d0S aTerm vTerm)

end PNP.VLVNLSecondOrder
