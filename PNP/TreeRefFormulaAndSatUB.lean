/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlgebraicProofVerifiers

/-!
# Relativized Tree-Refutation Formulas and Satisfiable-Case Algebraic Upper Bounds

This module formalizes the block-structured relativized decision-DAG / tree-refutation formula
`treeRefCNF F s`, its unconditional unsatisfiability, and its explicit polynomial-size constant
block-degree Nullstellensatz (`NS`) and Polynomial Calculus with Resolution (`PC` / `PCR`)
refutations when `F` is satisfiable, following Susanna F. de Rezende, Mika Göös, Jakob Nordström,
Toniann Pitassi, Robert Robere, and Dmitry Sokolov (*STOC 2021* / `ECCC TR20-064` Rev 2,
*"Automating Algebraic Proof Systems is `NP`-Hard"*). The matching arbitrary-field linear
block-degree and exponential monomial-size lower bounds when `F` is unsatisfiable are formalized in
`PNP.TreeRefAndBlockDegreeLB`.

## Main Results

1. **Block-Structured Relativized Refutation Formula (`baseTreeRefCNF`, `treeRefCNF`):**
   - Given any `n`-variable `CNF` `F` (`m := F.length`) and slot parameter `s` (`P := max s 1`),
     `baseTreeRefCNF F s` is a width-`≤ 3`, block-width-`≤ 3` CNF over `(n + 1) * P` layered
     node slots `(ℓ, h)` (`0 ≤ ℓ ≤ n`, `h < P`) encoding a root-started decision DAG on
     `x_0, ..., x_{n-1}` whose active leaves at layer `n` witness falsified clauses of `F`.
   - `treeRefCNF F s := blockLiftCNF (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)`
     applies the stifling / block-lifting gadget to convert the block-degree gap into a sharp
     monomial-size gap.
2. **Unconditional Unsatisfiability (`baseTreeRefCNF_unsat`, `treeRefCNF_unsat`):**
   - Whenever `max s 1 < 2 ^ n`, both `baseTreeRefCNF F s` and `treeRefCNF F s` are unconditionally
     unsatisfiable for *every* `F : CNF n` (whether `F` is satisfiable or unsatisfiable), via the
     injective root-to-leaf path map `(Fin n → Bool) ↪ Fin (max s 1)`.
3. **YES Case (`F ∈ SAT` → Constant Block-Degree & Polynomial Monomial Size):**
   - Given `α : Fin n → Bool` with `F.eval α = true`, `baseTreeRefCNF F s` admits an explicit
     `AlgNSRefutation R` over *every* commutative ring `R` with `boolPolys = 0`, constant
     block-degree `≤ 2`, and polynomial monomial size (`baseTreeRef_sat_ns_ub`), lifting to
     polynomial-size `NS` and `PCR` refutations of `treeRefCNF F s` (`treeRef_sat_ns_poly_bound`,
     `treeRef_sat_pcr_poly_bound`) and polynomial-length `ZMod 2` proof words
     (`treeRef_sat_nsF2_witness`, `treeRef_sat_pcrF2_witness`).

*Historical note:* Revision 1 of `ECCC TR20-064` initially claimed an extension to Sherali–Adams
(`SA`), which was formally retracted in Revision 2 and the published *STOC 2021* paper; all results
in this module and downstream strictly target Nullstellensatz (`NS`) and Polynomial Calculus (`PC` /
`PCR`).
-/

namespace PNP.TreeRefAndBlockDegreeLB

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.IdealProofSystem
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.PigeonholeTreeResolution hiding Word
open PNP.AlgebraicProofCore
open PNP.AlgebraicProofSimulations
open PNP.AlgebraicBlockLifting
open PNP.AlgebraicF2PolyWordCore
open PNP.AlgebraicProofVerifiers

/-! ## Section 1: Uniform Slot Variable Layout, Block Partition, and `baseTreeRefCNF` -/

/-- Number of base propositional variables allocated to each `(ℓ, h)` node slot for an `n`-variable,
`m`-clause CNF with `P` slots per layer: `1 + 2 * n` node-core variables (`pAct` and `D`) followed
by `6 * P + 2 * m + 4` singleton-block edge and disjoint-sum chain variables. -/
def treeRefStride (n m P : Nat) : Nat :=
  (1 + 2 * n) + (6 * P + 2 * m + 4)

/-- Number of variable blocks allocated to each `(ℓ, h)` node slot: block `0` holds the `1 + 2 * n`
node-core variables (`pAct` and `D`), and blocks `1 .. 6 * P + 2 * m + 4` are singleton blocks for
the auxiliary edge and chain variables. -/
def treeRefBlockStride (m P : Nat) : Nat :=
  1 + (6 * P + 2 * m + 4)

/-- Total variable count of `baseTreeRefCNF F s` with `P = max s 1` slots across `n + 1` layers. -/
def treeRefBaseVars (n m P : Nat) : Nat :=
  (n + 1) * P * treeRefStride n m P

/-- Total block count of `baseTreeRefCNF F s` with `P = max s 1` slots across `n + 1` layers. -/
def treeRefBlocks (n m P : Nat) : Nat :=
  (n + 1) * P * treeRefBlockStride m P

/-- Total variable count of the block-lifted formula `treeRefCNF F s` (`2 * N_base + B_base`). -/
def treeRefLiftedVars (n m P : Nat) : Nat :=
  2 * treeRefBaseVars n m P + treeRefBlocks n m P

/-- `treeRefStride n m P` is always strictly positive. -/
theorem treeRefStride_pos (n m P : Nat) : 0 < treeRefStride n m P := by
  dsimp only [treeRefStride]; omega

/-- `treeRefBlockStride m P` is always strictly positive. -/
theorem treeRefBlockStride_pos (m P : Nat) : 0 < treeRefBlockStride m P := by
  dsimp only [treeRefBlockStride]; omega

/-- Flat slot index `ℓ * P + h < (n + 1) * P` for layer `ℓ : Fin (n + 1)` and slot `h : Fin P`. -/
def treeRefSlotIdx {n P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) : Fin ((n + 1) * P) :=
  ⟨ℓ.val * P + h.val, by
    have h1 : (ℓ.val + 1) * P ≤ (n + 1) * P := Nat.mul_le_mul_right P ℓ.isLt
    rw [Nat.succ_mul] at h1
    omega⟩

/-- Injectivity of `treeRefSlotIdx` in `(ℓ, h)`. -/
theorem treeRefSlotIdx_inj {n P : Nat} {ℓ₁ ℓ₂ : Fin (n + 1)} {h₁ h₂ : Fin P}
    (heq : treeRefSlotIdx ℓ₁ h₁ = treeRefSlotIdx ℓ₂ h₂) : ℓ₁ = ℓ₂ ∧ h₁ = h₂ := by
  have hv : ℓ₁.val * P + h₁.val = ℓ₂.val * P + h₂.val := congrArg Fin.val heq
  have hh₁ := h₁.isLt
  have hh₂ := h₂.isLt
  have hℓ : ℓ₁.val = ℓ₂.val := by
    rcases Nat.lt_trichotomy ℓ₁.val ℓ₂.val with hlt | heq | hgt
    · have hle : (ℓ₁.val + 1) * P ≤ ℓ₂.val * P := Nat.mul_le_mul_right P hlt
      rw [Nat.succ_mul] at hle; omega
    · exact heq
    · have hle : (ℓ₂.val + 1) * P ≤ ℓ₁.val * P := Nat.mul_le_mul_right P hgt
      rw [Nat.succ_mul] at hle; omega
  exact ⟨Fin.ext hℓ, Fin.ext (by rw [hℓ] at hv; omega)⟩

/-- Helper assembling a variable in `Fin (treeRefBaseVars n m P)` from slot `(ℓ, h)` and intra-slot
offset `off < treeRefStride n m P`. -/
def mkTreeRefVar {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (off : Nat)
    (hoff : off < treeRefStride n m P) : Fin (treeRefBaseVars n m P) :=
  ⟨(treeRefSlotIdx ℓ h).val * treeRefStride n m P + off, by
    dsimp only [treeRefBaseVars]
    have h1 : ((treeRefSlotIdx ℓ h).val + 1) * treeRefStride n m P ≤
        (n + 1) * P * treeRefStride n m P :=
      Nat.mul_le_mul_right _ (treeRefSlotIdx ℓ h).isLt
    rw [Nat.succ_mul] at h1
    omega⟩

/-- Helper assembling a block index in `Fin (treeRefBlocks n m P)` from slot `sIdx` and intra-slot
block offset `bOff < treeRefBlockStride m P`. -/
def mkTreeRefBlock {n m P : Nat} (sIdx : Fin ((n + 1) * P)) (bOff : Nat)
    (hb : bOff < treeRefBlockStride m P) : Fin (treeRefBlocks n m P) :=
  ⟨sIdx.val * treeRefBlockStride m P + bOff, by
    dsimp only [treeRefBlocks]
    have h1 : (sIdx.val + 1) * treeRefBlockStride m P ≤ (n + 1) * P * treeRefBlockStride m P :=
      Nat.mul_le_mul_right _ sIdx.isLt
    rw [Nat.succ_mul] at h1
    omega⟩

/-- Block partition map `treeRefBlockOf n m P`: intra-slot offsets `< 1 + 2 * n` (`pAct` and `D`)
map to local block `0` (`nodeBlock(ℓ, h)`), while intra-slot offsets `1 + 2 * n + k` map to their
own dedicated singleton block `1 + k`. -/
def treeRefBlockOf (n m P : Nat) (v : Fin (treeRefBaseVars n m P)) : Fin (treeRefBlocks n m P) :=
  let V := treeRefStride n m P
  have hV : 0 < V := treeRefStride_pos n m P
  let sIdx : Fin ((n + 1) * P) := ⟨v.val / V,
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm _ V))⟩
  let off := v.val % V
  have hoff : off < V := Nat.mod_lt _ hV
  if hcore : off < 1 + 2 * n then
    mkTreeRefBlock sIdx 0 (treeRefBlockStride_pos m P)
  else
    mkTreeRefBlock sIdx (1 + (off - (1 + 2 * n))) (by
      dsimp only [treeRefBlockStride, treeRefStride, V] at hoff hcore ⊢
      omega)

/-- Exact quotient and remainder of `(mkTreeRefVar ℓ h off hoff).val` modulo `treeRefStride`. -/
theorem mkTreeRefVar_div_mod {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (off : Nat)
    (hoff : off < treeRefStride n m P) :
    (mkTreeRefVar (n := n) (m := m) ℓ h off hoff).val / treeRefStride n m P =
      (treeRefSlotIdx ℓ h).val ∧
    (mkTreeRefVar (n := n) (m := m) ℓ h off hoff).val % treeRefStride n m P = off := by
  dsimp only [mkTreeRefVar]
  have hV : 0 < treeRefStride n m P := treeRefStride_pos n m P
  constructor
  · rw [Nat.mul_comm _ (treeRefStride n m P), Nat.mul_add_div hV, Nat.div_eq_of_lt hoff, add_zero]
  · rw [Nat.mul_comm _ (treeRefStride n m P), Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]

/-- Injectivity of `mkTreeRefVar` in `(ℓ, h, off)`. -/
theorem mkTreeRefVar_inj {n m P : Nat} {ℓ₁ ℓ₂ : Fin (n + 1)} {h₁ h₂ : Fin P} {off₁ off₂ : Nat}
    {ho₁ : off₁ < treeRefStride n m P} {ho₂ : off₂ < treeRefStride n m P}
    (heq : mkTreeRefVar (n := n) (m := m) ℓ₁ h₁ off₁ ho₁ =
      mkTreeRefVar (n := n) (m := m) ℓ₂ h₂ off₂ ho₂) :
    ℓ₁ = ℓ₂ ∧ h₁ = h₂ ∧ off₁ = off₂ := by
  have hd1 := mkTreeRefVar_div_mod (n := n) (m := m) ℓ₁ h₁ off₁ ho₁
  have hd2 := mkTreeRefVar_div_mod (n := n) (m := m) ℓ₂ h₂ off₂ ho₂
  rw [heq] at hd1
  have hsl : treeRefSlotIdx ℓ₁ h₁ = treeRefSlotIdx ℓ₂ h₂ := Fin.ext (hd1.1.symm.trans hd2.1)
  obtain ⟨rfl, rfl⟩ := treeRefSlotIdx_inj hsl
  exact ⟨rfl, rfl, hd1.2.symm.trans hd2.2⟩

/-- Injectivity of `mkTreeRefBlock` in `(sIdx, bOff)`. -/
theorem mkTreeRefBlock_inj {n m P : Nat} {s₁ s₂ : Fin ((n + 1) * P)} {b₁ b₂ : Nat}
    {hb₁ : b₁ < treeRefBlockStride m P} {hb₂ : b₂ < treeRefBlockStride m P}
    (heq : mkTreeRefBlock (n := n) s₁ b₁ hb₁ = mkTreeRefBlock (n := n) s₂ b₂ hb₂) :
    s₁ = s₂ ∧ b₁ = b₂ := by
  have hv : s₁.val * treeRefBlockStride m P + b₁ = s₂.val * treeRefBlockStride m P + b₂ :=
    congrArg Fin.val heq
  have hs : s₁.val = s₂.val := by
    rcases Nat.lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
    · have hle : (s₁.val + 1) * treeRefBlockStride m P ≤ s₂.val * treeRefBlockStride m P :=
        Nat.mul_le_mul_right _ hlt
      rw [Nat.succ_mul] at hle; omega
    · exact heq
    · have hle : (s₂.val + 1) * treeRefBlockStride m P ≤ s₁.val * treeRefBlockStride m P :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.succ_mul] at hle; omega
  exact ⟨Fin.ext hs, by rw [hs] at hv; omega⟩

/-- Node-core block `nodeBlock(ℓ, h)` containing `pAct[ℓ, h]` and `D[ℓ, h, r, b]`. -/
def trNodeBlock {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) : Fin (treeRefBlocks n m P) :=
  mkTreeRefBlock (treeRefSlotIdx ℓ h) 0 (treeRefBlockStride_pos m P)

/-- Active-node indicator variable `pAct[ℓ, h]` (intra-slot offset `0`). -/
def trVarPAct {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) : Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h 0 (treeRefStride_pos n m P)

/-- Partial-assignment literal variable `D[ℓ, h, r, b]` (`1 + 2 * r + bit b`). -/
def trVarD {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (r : Fin n) (b : Bool) :
    Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h (1 + 2 * r.val + if b then 1 else 0) (by
    dsimp only [treeRefStride]; have := r.isLt; split_ifs <;> omega)

/-- Left (`0`-branch) outgoing edge variable `lEdge[ℓ, h, h']`. -/
def trVarLEdge {n m P : Nat} (ℓ : Fin (n + 1)) (h h' : Fin P) : Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n) + h'.val) (by
    dsimp only [treeRefStride]; have := h'.isLt; omega)

/-- Right (`1`-branch) outgoing edge variable `rEdge[ℓ, h, h']`. -/
def trVarREdge {n m P : Nat} (ℓ : Fin (n + 1)) (h h' : Fin P) : Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n + P) + h'.val) (by
    dsimp only [treeRefStride]; have := h'.isLt; omega)

/-- Left outgoing disjoint-sum chain variable `lChain[ℓ, h, j]` (`j : Fin (P + 1)`). -/
def trVarLChain {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (j : Fin (P + 1)) :
    Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n + 2 * P) + j.val) (by
    dsimp only [treeRefStride]; have := j.isLt; omega)

/-- Right outgoing disjoint-sum chain variable `rChain[ℓ, h, j]` (`j : Fin (P + 1)`). -/
def trVarRChain {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (j : Fin (P + 1)) :
    Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n + 3 * P + 1) + j.val) (by
    dsimp only [treeRefStride]; have := j.isLt; omega)

/-- Incoming parent disjoint-sum chain variable `inChain[ℓ, h, t]` (`t : Fin (2 * P + 1)`). -/
def trVarInChain {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (t : Fin (2 * P + 1)) :
    Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n + 4 * P + 2) + t.val) (by
    dsimp only [treeRefStride]; have := t.isLt; omega)

/-- Leaf falsified-clause selector variable `cSel[ℓ, h, k]` (`k : Fin m`). -/
def trVarCSel {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (k : Fin m) :
    Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n + 6 * P + 3) + k.val) (by
    dsimp only [treeRefStride]; have := k.isLt; omega)

/-- Leaf falsified-clause disjoint-sum chain variable `cChain[ℓ, h, j]` (`j : Fin (m + 1)`). -/
def trVarCChain {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (j : Fin (m + 1)) :
    Fin (treeRefBaseVars n m P) :=
  mkTreeRefVar ℓ h ((1 + 2 * n + 6 * P + 3 + m) + j.val) (by
    dsimp only [treeRefStride]; have := j.isLt; omega)

/-- `trVarPAct ℓ h` belongs to `trNodeBlock ℓ h`. -/
@[simp] theorem treeRefBlockOf_pAct {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) :
    treeRefBlockOf n m P (trVarPAct ℓ h) = trNodeBlock ℓ h := by
  dsimp only [treeRefBlockOf, trVarPAct, trNodeBlock]
  obtain ⟨hd, hm⟩ := mkTreeRefVar_div_mod (n := n) (m := m) ℓ h 0 (treeRefStride_pos n m P)
  simp only [hd, hm, Nat.zero_lt_succ, Nat.add_pos_left, ↓reduceDIte]

/-- `trVarD ℓ h r b` belongs to `trNodeBlock ℓ h`. -/
@[simp] theorem treeRefBlockOf_D {n m P : Nat} (ℓ : Fin (n + 1)) (h : Fin P) (r : Fin n) (b : Bool) :
    treeRefBlockOf n m P (trVarD ℓ h r b) = trNodeBlock ℓ h := by
  dsimp only [treeRefBlockOf, trVarD, trNodeBlock]
  have hoff : 1 + 2 * r.val + (if b then 1 else 0) < treeRefStride n m P := by
    dsimp only [treeRefStride]; have := r.isLt; split_ifs <;> omega
  obtain ⟨hd, hm⟩ := mkTreeRefVar_div_mod (n := n) (m := m) ℓ h _ hoff
  have hlt : 1 + 2 * r.val + (if b then 1 else 0) < 1 + 2 * n := by
    have := r.isLt; split_ifs <;> omega
  simp only [hd, hm, hlt, ↓reduceDIte]

/-- Every variable in `trNodeBlock ℓ h` is either `trVarPAct ℓ h` or `trVarD ℓ h r b` for some
`r : Fin n` and `b : Bool`, and every variable in a singleton block (`bOff ≥ 1`) uniquely
determines `v` (`treeRefBlockOf v = treeRefBlockOf w → v = w`). -/
theorem treeRefBlockOf_fiber {n m P : Nat} (v : Fin (treeRefBaseVars n m P)) :
    (∃ ℓ : Fin (n + 1), ∃ h : Fin P,
      treeRefBlockOf n m P v = trNodeBlock ℓ h ∧
        (v = trVarPAct ℓ h ∨ ∃ r : Fin n, ∃ b : Bool, v = trVarD ℓ h r b)) ∨
    (∀ w : Fin (treeRefBaseVars n m P),
      treeRefBlockOf n m P w = treeRefBlockOf n m P v → w = v) := by
  let V := treeRefStride n m P
  have hV : 0 < V := treeRefStride_pos n m P
  have hdiv_lt : v.val / V < (n + 1) * P :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm _ V))
  let sIdx : Fin ((n + 1) * P) := ⟨v.val / V, hdiv_lt⟩
  let off := v.val % V
  by_cases hcore : off < 1 + 2 * n
  · left
    have hP : 0 < P := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hdiv_lt
    let ℓ : Fin (n + 1) := ⟨sIdx.val / P,
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq sIdx.isLt (Nat.mul_comm _ P))⟩
    let h : Fin P := ⟨sIdx.val % P, Nat.mod_lt _ hP⟩
    have hsl : treeRefSlotIdx ℓ h = sIdx := by
      apply Fin.ext; dsimp only [treeRefSlotIdx, ℓ, h]
      rw [Nat.mul_comm _ P, Nat.div_add_mod]
    have hv_eq : v.val = (treeRefSlotIdx ℓ h).val * V + off := by
      rw [hsl]; dsimp only [sIdx, off]; rw [Nat.mul_comm _ V, Nat.div_add_mod]
    refine ⟨ℓ, h, ?_, ?_⟩
    · dsimp only [treeRefBlockOf, trNodeBlock]
      simp only [show v.val % treeRefStride n m P < 1 + 2 * n from hcore, ↓reduceDIte]
      congr 1; exact hsl.symm
    · by_cases h0 : off = 0
      · left; apply Fin.ext; dsimp only [trVarPAct, mkTreeRefVar, V] at hv_eq ⊢; omega
      · right
        let k := off - 1
        have hk : k < 2 * n := by omega
        let r : Fin n := ⟨k / 2, by omega⟩
        let b : Bool := decide (k % 2 = 1)
        refine ⟨r, b, ?_⟩
        apply Fin.ext
        dsimp only [trVarD, mkTreeRefVar, r, b, V, k] at hv_eq ⊢
        by_cases hm : (off - 1) % 2 = 1
        · simp only [hm, decide_true, ↓reduceIte]; omega
        · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  · right
    intro w hw
    dsimp only [treeRefBlockOf] at hw
    by_cases hw_core : w.val % treeRefStride n m P < 1 + 2 * n
    · simp only [hw_core, show ¬(v.val % treeRefStride n m P < 1 + 2 * n) from hcore,
        ↓reduceDIte] at hw
      have hinj := (mkTreeRefBlock_inj hw).2
      omega
    · simp only [hw_core, show ¬(v.val % treeRefStride n m P < 1 + 2 * n) from hcore,
        ↓reduceDIte] at hw
      obtain ⟨hs_eq, hb_eq⟩ := mkTreeRefBlock_inj hw
      have hdiv_eq : w.val / V = v.val / V := congrArg Fin.val hs_eq
      have hmod_eq : w.val % V = v.val % V := by dsimp only [V, off] at hcore ⊢; omega
      apply Fin.ext
      have hw_dm := (Nat.div_add_mod w.val V).symm
      have hv_dm := (Nat.div_add_mod v.val V).symm
      rw [hv_dm, hw_dm, hdiv_eq, hmod_eq]

/-- Width-`≤ 3` CNF clauses enforcing a disjoint Boolean sum chain `z(0) = 0`,
`z(j + 1) = z(j) + item(j)` (with `¬z(j) ∨ ¬item(j)`), and `z(K) = tot`. -/
def disjointSumClauses {N : Nat} (K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) : CNF N :=
  [[⟨z 0, false⟩]] ++
  ((List.finRange K).flatMap fun j =>
    let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let ej := item j
    [ [⟨zc, false⟩, ⟨ej, false⟩],
      [⟨zc, false⟩, ⟨zn, true⟩],
      [⟨ej, false⟩, ⟨zn, true⟩],
      [⟨zn, false⟩, ⟨zc, true⟩, ⟨ej, true⟩] ]) ++
  [ [⟨z ⟨K, Nat.lt_succ_self K⟩, false⟩, ⟨tot, true⟩],
    [⟨tot, false⟩, ⟨z ⟨K, Nat.lt_succ_self K⟩, true⟩] ]

/-- Every clause in `disjointSumClauses` has length at most `3`. -/
theorem disjointSumClauses_width_le_three {N : Nat} (K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) :
    ∀ c ∈ disjointSumClauses K z item tot, c.length ≤ 3 := by
  intro c hc
  dsimp only [disjointSumClauses] at hc
  rcases List.mem_append.mp hc with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; simp
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> simp
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
    rcases h3 with rfl | rfl <;> simp

/-- Incoming edge into `(ℓ + 1, h')` indexed by `t : Fin (2 * P)`: `0 .. P - 1` are `lEdge[ℓ, t, h']`
and `P .. 2 * P - 1` are `rEdge[ℓ, t - P, h']`. -/
def trInEdgeVar {n m P : Nat} (ℓ : Fin n) (h' : Fin P) (t : Fin (2 * P)) :
    Fin (treeRefBaseVars n m P) :=
  let ℓ_cur : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  if ht : t.val < P then
    trVarLEdge ℓ_cur ⟨t.val, ht⟩ h'
  else
    trVarREdge ℓ_cur ⟨t.val - P, by omega⟩ h'

/-- Root layer (`ℓ = 0`) clauses: `pAct[0, 0] = true` and `pAct[0, h] = false` for `h > 0`. -/
def trRootClauses (n m P : Nat) (hP : 0 < P) : CNF (treeRefBaseVars n m P) :=
  [[⟨trVarPAct (m := m) (0 : Fin (n + 1)) ⟨0, hP⟩, true⟩]] ++
  ((List.finRange P).filterMap fun h =>
    if h.val = 0 then none
    else some [⟨trVarPAct (m := m) (0 : Fin (n + 1)) h, false⟩])

/-- Consistency clauses `¬D[ℓ, h, r, false] ∨ ¬D[ℓ, h, r, true]` across all slots and variables. -/
def trConsistClauses (n m P : Nat) : CNF (treeRefBaseVars n m P) :=
  (List.finRange (n + 1)).flatMap fun ℓ =>
    (List.finRange P).flatMap fun h =>
      (List.finRange n).map fun r =>
        [⟨trVarD (m := m) ℓ h r false, false⟩, ⟨trVarD (m := m) ℓ h r true, false⟩]

/-- Outgoing left and right disjoint-sum chain clauses for all internal layers `ℓ < n` and `h < P`. -/
def trOutChainClauses (n m P : Nat) : CNF (treeRefBaseVars n m P) :=
  (List.finRange n).flatMap fun ℓ =>
    let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
    (List.finRange P).flatMap fun h =>
      disjointSumClauses P (trVarLChain (m := m) ℓc h) (trVarLEdge (m := m) ℓc h)
        (trVarPAct (m := m) ℓc h) ++
      disjointSumClauses P (trVarRChain (m := m) ℓc h) (trVarREdge (m := m) ℓc h)
        (trVarPAct (m := m) ℓc h)

/-- Incoming parent disjoint-sum chain clauses for all child layers `ℓ + 1` and `h' < P`. -/
def trInChainClauses (n m P : Nat) : CNF (treeRefBaseVars n m P) :=
  (List.finRange n).flatMap fun ℓ =>
    let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    (List.finRange P).flatMap fun h' =>
      disjointSumClauses (2 * P) (trVarInChain (m := m) ℓn h') (trInEdgeVar (m := m) ℓ h')
        (trVarPAct (m := m) ℓn h')

/-- Edge-transition clauses along `e = trVarLEdge` (`b_branch = false`) or `trVarREdge` (`true`):
`e → pAct'`, `e → D'[ℓ, b_branch]`, and `e → (D[r, b] ↔ D'[r, b])` for all `r < ℓ` and `b : Bool`. -/
def trOneEdgePropClauses {n m P : Nat} (ℓ : Fin n) (h h' : Fin P) (bBranch : Bool) :
    CNF (treeRefBaseVars n m P) :=
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  let e := if bBranch then trVarREdge (m := m) ℓc h h' else trVarLEdge (m := m) ℓc h h'
  [ [⟨e, false⟩, ⟨trVarPAct (m := m) ℓn h', true⟩],
    [⟨e, false⟩, ⟨trVarD (m := m) ℓn h' ℓ bBranch, true⟩] ] ++
  ((List.finRange ℓ.val).flatMap fun rRaw =>
    let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
    [false, true].flatMap fun b =>
      [ [⟨e, false⟩, ⟨trVarD (m := m) ℓc h r b, false⟩, ⟨trVarD (m := m) ℓn h' r b, true⟩],
        [⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r b, false⟩, ⟨trVarD (m := m) ℓc h r b, true⟩] ])

/-- All edge-transition propagation clauses across `ℓ < n`, `h, h' < P`, and `bBranch ∈ {0, 1}`. -/
def trEdgePropClauses (n m P : Nat) : CNF (treeRefBaseVars n m P) :=
  (List.finRange n).flatMap fun ℓ =>
    (List.finRange P).flatMap fun h =>
      (List.finRange P).flatMap fun h' =>
        trOneEdgePropClauses (m := m) ℓ h h' false ++
        trOneEdgePropClauses (m := m) ℓ h h' true

/-- Leaf layer (`ℓ = n`) clauses: disjoint-sum clause selector `cChain` and falsified-literal
constraints `cSel[n, h, k] → D[n, h, lt.var, !lt.sign]` for every `lt ∈ F[k]`. -/
def trLeafClauses {n : Nat} (F : CNF n) (P : Nat) : CNF (treeRefBaseVars n F.length P) :=
  let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  (List.finRange P).flatMap fun h =>
    disjointSumClauses F.length (trVarCChain (m := F.length) ℓ_end h)
      (trVarCSel (m := F.length) ℓ_end h) (trVarPAct (m := F.length) ℓ_end h) ++
    ((List.finRange F.length).flatMap fun k =>
      (F[k.val]'k.isLt).map fun lt =>
        [⟨trVarCSel (m := F.length) ℓ_end h k, false⟩,
          ⟨trVarD (m := F.length) ℓ_end h lt.var (!lt.sign), true⟩])

/-- Unlifted layered decision-DAG refutation formula `baseTreeRefCNF F s` (`P := max s 1` slots per
layer, width `≤ 3`, block-width `≤ 3`). -/
def baseTreeRefCNF {n : Nat} (F : CNF n) (s : Nat) :
    CNF (treeRefBaseVars n F.length (max s 1)) :=
  let P := max s 1
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  trRootClauses n F.length P hP ++
  trConsistClauses n F.length P ++
  trOutChainClauses n F.length P ++
  trInChainClauses n F.length P ++
  trEdgePropClauses n F.length P ++
  trLeafClauses F P

/-- Stifling / block-lifted relativized tree-refutation formula `treeRefCNF F s` (`dRGNPRS21`
*STOC 2021* §§3–5). -/
def treeRefCNF {n : Nat} (F : CNF n) (s : Nat) :
    CNF (treeRefLiftedVars n F.length (max s 1)) :=
  blockLiftCNF (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)

/-- Every clause in `baseTreeRefCNF F s` has width at most `3`. -/
theorem baseTreeRefCNF_clause_width_le_three {n : Nat} (F : CNF n) (s : Nat) :
    ∀ c ∈ baseTreeRefCNF F s, c.length ≤ 3 := by
  intro c hc
  dsimp only [baseTreeRefCNF] at hc
  rcases List.mem_append.mp hc with h15 | hleaf
  · rcases List.mem_append.mp h15 with h14 | hedge
    · rcases List.mem_append.mp h14 with h13 | hin
      · rcases List.mem_append.mp h13 with h12 | hout
        · rcases List.mem_append.mp h12 with hroot | hcons
          · dsimp only [trRootClauses] at hroot
            rcases List.mem_append.mp hroot with hr0 | hrpos
            · simp only [List.mem_singleton] at hr0; subst hr0; simp
            · obtain ⟨h, _, hh⟩ := List.mem_filterMap.mp hrpos
              split_ifs at hh with hz
              simp only [Option.some.injEq] at hh; subst hh; simp
          · dsimp only [trConsistClauses] at hcons
            obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hcons
            obtain ⟨h, _, h2⟩ := List.mem_flatMap.mp h1
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp h2
            simp
        · dsimp only [trOutChainClauses] at hout
          obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hout
          obtain ⟨h, _, h2⟩ := List.mem_flatMap.mp h1
          rcases List.mem_append.mp h2 with hL | hR
          · exact disjointSumClauses_width_le_three _ _ _ _ c hL
          · exact disjointSumClauses_width_le_three _ _ _ _ c hR
      · dsimp only [trInChainClauses] at hin
        obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hin
        obtain ⟨h', _, h2⟩ := List.mem_flatMap.mp h1
        exact disjointSumClauses_width_le_three _ _ _ _ c h2
    · dsimp only [trEdgePropClauses] at hedge
      obtain ⟨ℓ, _, h1⟩ := List.mem_flatMap.mp hedge
      obtain ⟨h, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨h', _, h3⟩ := List.mem_flatMap.mp h2
      have hone : ∀ b : Bool, c ∈ trOneEdgePropClauses ℓ h h' b → c.length ≤ 3 := by
        intro b hb
        dsimp only [trOneEdgePropClauses] at hb
        rcases List.mem_append.mp hb with hb1 | hb2
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb1
          rcases hb1 with rfl | rfl <;> simp
        · obtain ⟨rRaw, _, hr1⟩ := List.mem_flatMap.mp hb2
          obtain ⟨bb, _, hr2⟩ := List.mem_flatMap.mp hr1
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr2
          rcases hr2 with rfl | rfl <;> simp
      rcases List.mem_append.mp h3 with hL | hR
      · exact hone false hL
      · exact hone true hR
  · dsimp only [trLeafClauses] at hleaf
    obtain ⟨h, _, h1⟩ := List.mem_flatMap.mp hleaf
    rcases List.mem_append.mp h1 with hcc | hcl
    · exact disjointSumClauses_width_le_three _ _ _ _ c hcc
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hcl
      obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hk
      simp

/-- Block-width of any clause `c` is bounded by `c.length`. -/
theorem blockWidth_le_clause_length {N B : Nat} (blockOf : Fin N → Fin B) (c : Clause N) :
    blockWidth blockOf c ≤ c.length := by
  dsimp only [blockWidth, clauseBlocks]
  exact le_trans (List.Sublist.length_le (List.dedup_sublist _)) (by simp)

/-- Every clause in `baseTreeRefCNF F s` has block-width at most `3`. -/
theorem baseTreeRefCNF_blockWidth_le_three {n : Nat} (F : CNF n) (s : Nat) :
    ∀ c ∈ baseTreeRefCNF F s,
      blockWidth (treeRefBlockOf n F.length (max s 1)) c ≤ 3 := fun c hc =>
  le_trans (blockWidth_le_clause_length _ c) (baseTreeRefCNF_clause_width_le_three F s c hc)

/-- Every clause in the lifted formula `treeRefCNF F s` has width at most `6`. -/
theorem treeRefCNF_clause_width_le_six {n : Nat} (F : CNF n) (s : Nat) :
    ∀ c ∈ treeRefCNF F s, c.length ≤ 6 :=
  blockLiftCNF_clause_length_le (baseTreeRefCNF_blockWidth_le_three F s)
    (baseTreeRefCNF_clause_width_le_three F s)

/-! ## Section 2: Unconditional Unsatisfiability (`baseTreeRefCNF_unsat` & `treeRefCNF_unsat`) -/

/-- Any Boolean assignment `σ` satisfying `disjointSumClauses K z item tot` with `σ tot = true`
must set `σ (item j) = true` for at least one index `j : Fin K`. -/
theorem disjointSumClauses_exists_true {N : Nat} {K : Nat} {z : Fin (K + 1) → Fin N}
    {item : Fin K → Fin N} {tot : Fin N} {σ : Fin N → Bool}
    (hsat : ∀ c ∈ disjointSumClauses K z item tot, Clause.eval c σ = true)
    (htot : σ tot = true) :
    ∃ j : Fin K, σ (item j) = true := by
  have hz0 : σ (z 0) = false := by
    have h0 := hsat [⟨z 0, false⟩] (by simp [disjointSumClauses])
    simpa [Clause.eval, Lit.eval] using h0
  have hzK : σ (z ⟨K, Nat.lt_succ_self K⟩) = true := by
    have hK := hsat [⟨tot, false⟩, ⟨z ⟨K, Nat.lt_succ_self K⟩, true⟩]
      (by simp [disjointSumClauses])
    simpa [Clause.eval, Lit.eval, htot] using hK
  have hstep : ∀ (t : Nat) (ht : t ≤ K),
      σ (z ⟨t, Nat.lt_succ_of_le ht⟩) = true →
      ∃ j : Fin K, j.val < t ∧ σ (item j) = true := by
    intro t
    induction t with
    | zero =>
        intro _ hzt
        have : z ⟨0, Nat.zero_lt_succ K⟩ = z 0 := rfl
        rw [this, hz0] at hzt; cases hzt
    | succ t ih =>
        intro ht hzt1
        let jt : Fin K := ⟨t, ht⟩
        have hdn : [⟨z ⟨t + 1, Nat.succ_lt_succ ht⟩, false⟩,
            ⟨z ⟨t, Nat.lt_succ_of_lt ht⟩, true⟩, ⟨item jt, true⟩] ∈
            disjointSumClauses K z item tot := by
          dsimp only [disjointSumClauses]
          apply List.mem_append_left
          apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨jt, List.mem_finRange jt, by simp [jt]⟩
        have hev := hsat _ hdn
        by_cases he : σ (item jt) = true
        · exact ⟨jt, Nat.lt_succ_self t, he⟩
        · have hzt : σ (z ⟨t, Nat.lt_succ_of_lt ht⟩) = true := by
            cases h1 : σ (z ⟨t, Nat.lt_succ_of_lt ht⟩) <;>
              cases h2 : σ (item jt) <;>
              simp_all [Clause.eval, Lit.eval]
          obtain ⟨j, hj_lt, hj_true⟩ := ih (Nat.le_of_lt ht) hzt
          exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj_true⟩
  obtain ⟨j, _, hj⟩ := hstep K (le_refl K) hzK
  exact ⟨j, hj⟩

/-- Unconditional unsatisfiability of `baseTreeRefCNF F s` whenever `max s 1 < 2 ^ n` (for every
`F : CNF n`, both satisfiable and unsatisfiable). -/
theorem baseTreeRefCNF_unsat {n : Nat} (F : CNF n) (s : Nat) (hs : max s 1 < 2 ^ n) :
    CNF.Unsatisfiable (baseTreeRefCNF F s) := by
  intro σ
  rw [Bool.eq_false_iff]
  intro hsat
  let P := max s 1
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  have hall : ∀ c ∈ baseTreeRefCNF F s, Clause.eval c σ = true := List.all_eq_true.mp hsat
  have hroot : σ (trVarPAct (m := F.length) (0 : Fin (n + 1)) ⟨0, hP⟩) = true := by
    have hr := hall [⟨trVarPAct (m := F.length) (0 : Fin (n + 1)) ⟨0, hP⟩, true⟩] (by
      dsimp only [baseTreeRefCNF, trRootClauses]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_singleton.mpr rfl)))))))
    simpa [Clause.eval, Lit.eval] using hr
  have hwalk : ∀ (β : Fin n → Bool) (k : Nat) (hk : k ≤ n),
      ∃ h : Fin P,
        σ (trVarPAct (m := F.length) ⟨k, Nat.lt_succ_of_le hk⟩ h) = true ∧
        ∀ (r : Fin n), r.val < k →
          σ (trVarD (m := F.length) ⟨k, Nat.lt_succ_of_le hk⟩ h r (β r)) = true := by
    intro β k
    induction k with
    | zero =>
        intro _
        exact ⟨⟨0, hP⟩, hroot, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        obtain ⟨h, hpAct, hD⟩ := ih (Nat.le_of_lt hk)
        let ℓ : Fin n := ⟨k, hk⟩
        let ℓc : Fin (n + 1) := ⟨k, Nat.lt_succ_of_lt hk⟩
        let ℓn : Fin (n + 1) := ⟨k + 1, Nat.succ_lt_succ hk⟩
        have hout_mem : ∀ c ∈ (if β ℓ then
            disjointSumClauses P (trVarRChain (m := F.length) ℓc h)
              (trVarREdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h)
          else
            disjointSumClauses P (trVarLChain (m := F.length) ℓc h)
              (trVarLEdge (m := F.length) ℓc h) (trVarPAct (m := F.length) ℓc h)),
            Clause.eval c σ = true := by
          intro c hc
          apply hall c
          dsimp only [baseTreeRefCNF]
          apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
          apply List.mem_append_right
          dsimp only [trOutChainClauses]
          refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
            List.mem_flatMap.mpr ⟨h, List.mem_finRange h, ?_⟩⟩
          cases hβ : β ℓ
          · rw [hβ] at hc; exact List.mem_append_left _ hc
          · rw [hβ] at hc; exact List.mem_append_right _ hc
        have hex_h' : ∃ h' : Fin P,
            σ (if β ℓ then trVarREdge (m := F.length) ℓc h h'
               else trVarLEdge (m := F.length) ℓc h h') = true := by
          cases hβ : β ℓ
          · simp only [hβ, Bool.false_eq_true, ↓reduceIte] at hout_mem ⊢
            exact disjointSumClauses_exists_true hout_mem hpAct
          · simp only [hβ, ↓reduceIte] at hout_mem ⊢
            exact disjointSumClauses_exists_true hout_mem hpAct
        obtain ⟨h', he_true⟩ := hex_h'
        have hedge_sat : ∀ c ∈ trOneEdgePropClauses (m := F.length) ℓ h h' (β ℓ),
            Clause.eval c σ = true := by
          intro c hc
          apply hall c
          dsimp only [baseTreeRefCNF]
          apply List.mem_append_left; apply List.mem_append_right
          dsimp only [trEdgePropClauses]
          refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
            List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
              List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ?_⟩⟩⟩
          cases hβ : β ℓ
          · rw [hβ] at hc; exact List.mem_append_left _ hc
          · rw [hβ] at hc; exact List.mem_append_right _ hc
        let e := if β ℓ then trVarREdge (m := F.length) ℓc h h'
          else trVarLEdge (m := F.length) ℓc h h'
        have hpAct' : σ (trVarPAct (m := F.length) ℓn h') = true := by
          have hc := hedge_sat [⟨e, false⟩, ⟨trVarPAct (m := F.length) ℓn h', true⟩]
            (by simp [trOneEdgePropClauses, e, ℓc, ℓn, ℓ])
          simpa [Clause.eval, Lit.eval, e, ℓc, ℓn, he_true] using hc
        have hDk : σ (trVarD (m := F.length) ℓn h' ℓ (β ℓ)) = true := by
          have hc := hedge_sat [⟨e, false⟩, ⟨trVarD (m := F.length) ℓn h' ℓ (β ℓ), true⟩]
            (by simp [trOneEdgePropClauses, e, ℓc, ℓn, ℓ])
          simpa [Clause.eval, Lit.eval, e, ℓc, ℓn, he_true] using hc
        refine ⟨h', hpAct', fun r hr => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hr_old := hD r hlt
          let rRaw : Fin ℓ.val := ⟨r.val, hlt⟩
          have hmem : [⟨e, false⟩, ⟨trVarD (m := F.length) ℓc h r (β r), false⟩,
              ⟨trVarD (m := F.length) ℓn h' r (β r), true⟩] ∈
              trOneEdgePropClauses (m := F.length) ℓ h h' (β ℓ) := by
            dsimp only [trOneEdgePropClauses]
            apply List.mem_append_right
            refine List.mem_flatMap.mpr ⟨rRaw, List.mem_finRange rRaw, ?_⟩
            refine List.mem_flatMap.mpr ⟨β r, by cases β r <;> simp, ?_⟩
            simp [e, ℓc, ℓn, ℓ, rRaw]
          have hc := hedge_sat _ hmem
          simpa [Clause.eval, Lit.eval, e, ℓc, ℓn, he_true, hr_old] using hc
        · have hr_eq : r = ℓ := Fin.ext heq
          rwa [hr_eq]
  let slotOf : (Fin n → Bool) → Fin P := fun β => (hwalk β n (le_refl n)).choose
  have hinj : Function.Injective slotOf := by
    intro β₁ β₂ heq
    funext r
    by_contra hne
    let h := slotOf β₁
    let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have h1 : σ (trVarD (m := F.length) ℓ_end h r (β₁ r)) = true :=
      (hwalk β₁ n (le_refl n)).choose_spec.2 r r.isLt
    have h2 : σ (trVarD (m := F.length) ℓ_end h r (β₂ r)) = true := by
      have := (hwalk β₂ n (le_refl n)).choose_spec.2 r r.isLt
      rwa [show (hwalk β₂ n (le_refl n)).choose = h from heq.symm] at this
    have hcons : [⟨trVarD (m := F.length) ℓ_end h r false, false⟩,
        ⟨trVarD (m := F.length) ℓ_end h r true, false⟩] ∈ baseTreeRefCNF F s := by
      dsimp only [baseTreeRefCNF]
      apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
      apply List.mem_append_left; apply List.mem_append_right
      dsimp only [trConsistClauses]
      exact List.mem_flatMap.mpr ⟨ℓ_end, List.mem_finRange ℓ_end,
        List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
          List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩⟩
    have hce := hall _ hcons
    cases hb1 : β₁ r <;> cases hb2 : β₂ r
    · exact hne (hb1.trans hb2.symm)
    · rw [hb1] at h1; rw [hb2] at h2
      simp [Clause.eval, Lit.eval, h1, h2] at hce
    · rw [hb1] at h1; rw [hb2] at h2
      simp [Clause.eval, Lit.eval, h1, h2] at hce
    · exact hne (hb1.trans hb2.symm)
  have hcard := Fintype.card_le_of_injective slotOf hinj
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hcard
  omega

/-- Block-lifting (`blockLiftCNF`) preserves unsatisfiability: any satisfying assignment `τ` to
`blockLiftCNF blockOf F₀` decodes via `projectLiftAssign blockOf τ` to a satisfying assignment of
`F₀`. -/
theorem blockLiftCNF_unsat {N B : Nat} (blockOf : Fin N → Fin B) {F₀ : CNF N}
    (hunsat : CNF.Unsatisfiable F₀) :
    CNF.Unsatisfiable (blockLiftCNF blockOf F₀) := fun τ => by
  rw [Bool.eq_false_iff]
  intro hsat
  exact Bool.eq_false_iff.mp (hunsat (projectLiftAssign blockOf τ))
    ((eval_blockLiftCNF_iff blockOf F₀ τ).mp hsat)

/-- **Unconditional Unsatisfiability of `treeRefCNF` (`treeRefCNF_unsat`):** whenever
`max s 1 < 2 ^ n`, `treeRefCNF F s` is unsatisfiable for *every* `F : CNF n` (whether `F ∈ SAT` or
`F ∉ SAT`). -/
theorem treeRefCNF_unsat {n : Nat} (F : CNF n) (s : Nat) (hs : max s 1 < 2 ^ n) :
    CNF.Unsatisfiable (treeRefCNF F s) :=
  blockLiftCNF_unsat _ (baseTreeRefCNF_unsat F s hs)

/-! ## Section 3: YES Case (`F ∈ SAT` → Constant Block-Degree & Polynomial Size Over Any Ring) -/

/-- Product `∏_{v ∈ vs} X v` of formal variables from a list `vs : List (Fin N)`. -/
noncomputable def varProd (R : Type) [CommRing R] {N : Nat} (vs : List (Fin N)) :
    MvPolynomial (Fin N) R :=
  (vs.map MvPolynomial.X).prod

@[simp] private theorem varProd_nil (R : Type) [CommRing R] {N : Nat} :
    varProd R ([] : List (Fin N)) = 1 := rfl

@[simp] private theorem varProd_cons (R : Type) [CommRing R] {N : Nat}
    (v : Fin N) (vs : List (Fin N)) :
    varProd R (v :: vs) = MvPolynomial.X v * varProd R vs := rfl

private theorem varProd_append (R : Type) [CommRing R] {N : Nat}
    (xs ys : List (Fin N)) :
    varProd R (xs ++ ys) = varProd R xs * varProd R ys := by
  simp [varProd, List.map_append, List.prod_append]

/- Every `varProd R vs` equals a single unit-coefficient monomial whose support variables lie in
`vs`. -/
private theorem varProd_eq_monomial (R : Type) [CommRing R] {N : Nat} (vs : List (Fin N)) :
    ∃ e : Fin N →₀ Nat,
      varProd R vs = MvPolynomial.monomial e (1 : R) ∧
      ∀ u ∈ e.support, u ∈ vs := by
  induction vs with
  | nil =>
      exact ⟨0, by simp [varProd, MvPolynomial.monomial_zero'], fun _ h => by simp at h⟩
  | cons v rest ih =>
      obtain ⟨e, he, hsupp⟩ := ih
      refine ⟨Finsupp.single v 1 + e, ?_, fun u hu => ?_⟩
      · simp only [varProd_cons, he, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      · rcases Finset.mem_union.mp (Finsupp.support_add hu) with hv | hr
        · exact List.mem_cons.mpr (Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hv)))
        · exact List.mem_cons_of_mem _ (hsupp u hr)

/- Any scalar multiple `c • varProd R vs` has `polySize ≤ 1` and `polyBdeg ≤ bs.card` for any
block finset `bs` covering `vs`. -/
private theorem polySize_and_bdeg_smul_varProd {R : Type} [CommRing R] {N B : Nat}
    (blockOf : Fin N → Fin B) (c : R) (vs : List (Fin N)) (bs : Finset (Fin B))
    (hbs : ∀ v ∈ vs, blockOf v ∈ bs) :
    polySize (c • varProd R vs) ≤ 1 ∧ polyBdeg blockOf (c • varProd R vs) ≤ bs.card := by
  obtain ⟨e, he, hsupp⟩ := varProd_eq_monomial R vs
  rw [he, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  constructor
  · dsimp only [polySize]
    exact Finset.card_le_one.mpr fun a ha b hb => by
      have ha' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ha)
      have hb' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
      exact ha'.trans hb'.symm
  · dsimp only [polyBdeg]
    apply Finset.sup_le
    intro m hm
    have hm_eq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    subst hm_eq
    dsimp only [monoBdeg]
    refine Finset.card_le_card fun b hb => ?_
    rcases Finset.mem_image.mp hb with ⟨u, hu, rfl⟩
    exact hbs u (hsupp u hu)

/- Evaluating `((pairs.map fun cq => cq.2 * clausePoly R cq.1).sum)` distributes over `++`. -/
private noncomputable def evalClausePairs (R : Type) [CommRing R] {N : Nat}
    (pairs : List (Clause N × MvPolynomial (Fin N) R)) : MvPolynomial (Fin N) R :=
  (pairs.map fun cq => cq.2 * clausePoly R cq.1).sum

private theorem evalClausePairs_append (R : Type) [CommRing R] {N : Nat}
    (xs ys : List (Clause N × MvPolynomial (Fin N) R)) :
    evalClausePairs R (xs ++ ys) = evalClausePairs R xs + evalClausePairs R ys := by
  simp [evalClausePairs, List.map_append, List.sum_append]

private theorem evalClausePairs_flatMap {α : Type*} (R : Type) [CommRing R] {N : Nat}
    (xs : List α) (f : α → List (Clause N × MvPolynomial (Fin N) R)) :
    evalClausePairs R (xs.flatMap f) = (xs.map fun x => evalClausePairs R (f x)).sum := by
  induction xs with
  | nil => simp [evalClausePairs]
  | cons x rest ih =>
      rw [List.flatMap_cons, evalClausePairs_append, ih, List.map_cons, List.sum_cons]

/- Compiles any list of `(clause, multiplier)` pairs from a width-`≤ 3` CNF `F₀` summing to `1`
into an explicit `AlgNSRefutation R (F₀.map (clausePoly R))` with `boolPolys = 0`, block-degree
`≤ D`, and monomial size `≤ 8 * pairs.length + 1`. -/
private noncomputable def axRefutation_of_clausePairs {R : Type} [CommRing R] {N B D : Nat}
    (blockOf : Fin N → Fin B) (F₀ : CNF N)
    (hw3 : ∀ c ∈ F₀, c.length ≤ 3)
    (pairs : List (Clause N × MvPolynomial (Fin N) R))
    (hmem : ∀ cq ∈ pairs, cq.1 ∈ F₀ ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ D)
    (hsum1 : evalClausePairs R pairs = 1) :
    { π : AlgNSRefutation R (F₀.map (clausePoly R)) //
        π.size ≤ 8 * pairs.length + 1 ∧
        (∀ j : Fin F₀.length,
          polyBdeg blockOf (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) ≤ D) ∧
        (∀ v : Fin N, polyBdeg blockOf (π.boolPolys v) ≤ D) } :=
  let axList := F₀.map (clausePoly R)
  let axOf : List (Clause N × MvPolynomial (Fin N) R) → Fin F₀.length → MvPolynomial (Fin N) R :=
    fun xs j => ((xs.filter fun cq => decide (F₀.idxOf cq.1 = j.val)).map Prod.snd).sum
  let axPolys := (List.finRange F₀.length).map (axOf pairs)
  have hax_len : axPolys.length = axList.length := by simp [axPolys, axList]
  have hsum_eq : (∑ j : Fin axList.length,
      (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * axList[j.val]) +
      (∑ _v : Fin N, (0 : MvPolynomial (Fin N) R) *
        (MvPolynomial.X _v ^ 2 - MvPolynomial.X _v)) = 1 := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    have hconv : (∑ j : Fin axList.length,
        (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) * axList[j.val]) =
        ∑ k : Fin F₀.length, axOf pairs k * clausePoly R F₀[k.val] := by
      rw [Fin.sum_univ_def, Fin.sum_univ_def]
      apply congrArg List.sum; apply List.ext_getElem <;> simp [axPolys, axList]
    rw [hconv]
    have hgen : ∀ xs : List (Clause N × MvPolynomial (Fin N) R),
        (∀ cq ∈ xs, cq.1 ∈ F₀) →
        (∑ k : Fin F₀.length, axOf xs k * clausePoly R F₀[k.val]) = evalClausePairs R xs := by
      intro xs hxs; induction xs with
      | nil => simp [axOf, evalClausePairs]
      | cons cq rs ihr =>
          have hcq_in : cq.1 ∈ F₀ := hxs cq List.mem_cons_self
          have hidx_lt : F₀.idxOf cq.1 < F₀.length := List.idxOf_lt_length_iff.mpr hcq_in
          let k₀ : Fin F₀.length := ⟨F₀.idxOf cq.1, hidx_lt⟩
          have hget_k0 : F₀[k₀.val] = cq.1 := List.getElem_idxOf hidx_lt
          have hpt : ∀ k : Fin F₀.length,
              axOf (cq :: rs) k * clausePoly R F₀[k.val] =
              (if k = k₀ then cq.2 * clausePoly R cq.1 else 0) +
                axOf rs k * clausePoly R F₀[k.val] := by
            intro k; dsimp only [axOf]; rw [List.filter_cons]
            by_cases hk : k = k₀
            · subst hk
              simp [k₀, hget_k0, add_mul]
            · have hne_val : F₀.idxOf cq.1 ≠ k.val := fun he => hk (Fin.ext he.symm)
              simp [hk, hne_val]
          simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ihr fun y hy => hxs y (List.mem_cons_of_mem _ hy), evalClausePairs, List.map_cons,
            List.sum_cons]
    rw [hgen pairs fun cq hcq => (hmem cq hcq).1]
    exact hsum1
  let π : AlgNSRefutation R (F₀.map (clausePoly R)) :=
    { axPolys := axPolys
      axLen := hax_len
      boolPolys := fun _ => 0
      sum_eq_one := hsum_eq }
  ⟨π, by
    refine ⟨?_, ?_, fun _ => by simp [π]⟩
    · dsimp only [AlgNSRefutation.size, π]
      have hpz0 : polySize (0 : MvPolynomial (Fin N) R) = 0 := by simp [polySize]
      simp only [hpz0, zero_mul, Finset.sum_const_zero, add_zero]
      have hconv : (∑ j : Fin axList.length,
          polySize (axPolys[j.val]'(by rw [hax_len]; exact j.isLt)) *
            polySize axList[j.val]) =
          ∑ k : Fin F₀.length, polySize (axOf pairs k) * polySize (clausePoly R F₀[k.val]) := by
        rw [Fin.sum_univ_def, Fin.sum_univ_def]
        apply congrArg List.sum; apply List.ext_getElem <;> simp [axPolys, axList]
      rw [hconv]
      have hcl8 : ∀ k : Fin F₀.length, polySize (clausePoly R F₀[k.val]) ≤ 8 := fun k => by
        have hw := hw3 F₀[k.val] (List.getElem_mem k.isLt)
        exact le_trans (polySize_clausePoly_le R _)
          (le_trans (Nat.pow_le_pow_right (by decide) hw) (by decide))
      have hstep1 : (∑ k : Fin F₀.length,
          polySize (axOf pairs k) * polySize (clausePoly R F₀[k.val])) ≤
          (∑ k : Fin F₀.length, polySize (axOf pairs k)) * 8 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => Nat.mul_le_mul_left _ (hcl8 k)
      have hgen_sz : ∀ xs : List (Clause N × MvPolynomial (Fin N) R),
          (∀ cq ∈ xs, polySize cq.2 ≤ 1) →
          (∑ k : Fin F₀.length, polySize (axOf xs k)) ≤ xs.length := by
        intro xs hxs; induction xs with
        | nil => simp [axOf, polySize]
        | cons cq rs ihr =>
            rw [List.length_cons, Nat.add_comm]
            have hpt : ∀ k : Fin F₀.length, polySize (axOf (cq :: rs) k) ≤
                (if F₀.idxOf cq.1 = k.val then polySize cq.2 else 0) + polySize (axOf rs k) := by
              intro k; dsimp only [axOf]; rw [List.filter_cons]
              by_cases hjk : F₀.idxOf cq.1 = k.val
              · simp only [hjk, decide_true, ↓reduceIte, List.map_cons, List.sum_cons]
                exact polySize_add_le _ _
              · simp [hjk]
            refine le_trans (Finset.sum_le_sum fun k _ => hpt k) ?_
            rw [Finset.sum_add_distrib]
            have h1 : (∑ k : Fin F₀.length, if F₀.idxOf cq.1 = k.val then polySize cq.2 else 0) ≤ 1 := by
              by_cases hlt : F₀.idxOf cq.1 < F₀.length
              · let k₀ : Fin F₀.length := ⟨F₀.idxOf cq.1, hlt⟩
                have heq : (∑ k : Fin F₀.length,
                    if F₀.idxOf cq.1 = k.val then polySize cq.2 else 0) = polySize cq.2 := by
                  rw [Finset.sum_eq_single k₀]
                  · simp [k₀]
                  · intro k _ hne
                    have hnev : F₀.idxOf cq.1 ≠ k.val := fun he => hne (Fin.ext he.symm)
                    simp [hnev]
                  · intro h; exact absurd (Finset.mem_univ k₀) h
                rw [heq]; exact hxs cq List.mem_cons_self
              · rw [Finset.sum_eq_zero]
                · omega
                · intro k _; have hne : F₀.idxOf cq.1 ≠ k.val := by omega
                  simp [hne]
            exact Nat.add_le_add h1 (ihr fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      have htot := le_trans hstep1
        (Nat.mul_le_mul_right 8 (hgen_sz pairs fun cq hcq => (hmem cq hcq).2.1))
      omega
    · intro j
      have hget : π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt) = axOf pairs j := by
        simp [π, axPolys]
      rw [hget]
      have hgen_bd : ∀ xs : List (MvPolynomial (Fin N) R),
          (∀ p ∈ xs, polyBdeg blockOf p ≤ D) →
          polyBdeg blockOf xs.sum ≤ D := by
        intro xs hxs; induction xs with
        | nil => simp
        | cons p rs ihr =>
            rw [List.sum_cons]
            exact le_trans (polyBdeg_add_le blockOf p rs.sum)
              (max_le (hxs p List.mem_cons_self) (ihr fun q hq => hxs q (List.mem_cons_of_mem _ hq)))
      refine hgen_bd _ fun p hp => ?_
      obtain ⟨cq, hcq_f, rfl⟩ := List.mem_map.mp hp
      exact (hmem cq (List.mem_of_mem_filter hcq_f)).2.2⟩

/- Explicit `4 * K + 3` clause-multiplier pairs from `disjointSumClauses K z item tot` summing to
`(c • varProd R vs) * (X tot - ∑_{j : Fin K} X (item j))`, with every multiplier having
`polySize ≤ 1` and `polyBdeg ≤ bs.card + 1`. -/
private noncomputable def disjointSum_axPairs (R : Type) [CommRing R] {N : Nat}
    (K : Nat) (z : Fin (K + 1) → Fin N) (item : Fin K → Fin N) (tot : Fin N)
    (c : R) (vs : List (Fin N)) :
    List (Clause N × MvPolynomial (Fin N) R) :=
  [([⟨z 0, false⟩], c • varProd R vs)] ++
  ((List.finRange K).flatMap fun j =>
    let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
    let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    let ej := item j
    [ ([⟨zc, false⟩, ⟨ej, false⟩], (-c) • varProd R (zn :: vs)),
      ([⟨zc, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
      ([⟨ej, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
      ([⟨zn, false⟩, ⟨zc, true⟩, ⟨ej, true⟩], c • varProd R vs) ]) ++
  [ ([⟨z ⟨K, Nat.lt_succ_self K⟩, false⟩, ⟨tot, true⟩], (-c) • varProd R vs),
    ([⟨tot, false⟩, ⟨z ⟨K, Nat.lt_succ_self K⟩, true⟩], c • varProd R vs) ]

private theorem disjointSum_axPairs_spec {R : Type} [CommRing R] {N B : Nat}
    (blockOf : Fin N → Fin B) (K : Nat) (z : Fin (K + 1) → Fin N)
    (item : Fin K → Fin N) (tot : Fin N) (c : R) (vs : List (Fin N))
    (bs : Finset (Fin B)) (hbs : ∀ v ∈ vs, blockOf v ∈ bs) :
    (disjointSum_axPairs R K z item tot c vs).length = 4 * K + 3 ∧
    (∀ cq ∈ disjointSum_axPairs R K z item tot c vs,
      cq.1 ∈ disjointSumClauses K z item tot ∧
      polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ bs.card + 1) ∧
    evalClausePairs R (disjointSum_axPairs R K z item tot c vs) =
      (c • varProd R vs) * (MvPolynomial.X tot - ∑ j : Fin K, MvPolynomial.X (item j)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [disjointSum_axPairs]
    have hfl : ((List.finRange K).flatMap fun j : Fin K =>
        let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        let ej := item j
        ([ ([⟨zc, false⟩, ⟨ej, false⟩], (-c) • varProd R (zn :: vs)),
          ([⟨zc, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
          ([⟨ej, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
          ([⟨zn, false⟩, ⟨zc, true⟩, ⟨ej, true⟩], c • varProd R vs) ] :
            List (Clause N × MvPolynomial (Fin N) R))).length = 4 * K := by
      rw [List.length_flatMap]
      have hmap : ((List.finRange K).map fun _ => 4) = List.replicate K 4 := by
        apply List.ext_getElem <;> simp
      have hsum4 := congrArg List.sum hmap
      rw [List.sum_replicate, smul_eq_mul, Nat.mul_comm] at hsum4
      simpa [Function.comp_def] using hsum4
    simp only [List.length_append, hfl, List.length_cons, List.length_nil]
    omega
  · intro cq hcq
    have hbd0 : ∀ a : R, polySize (a • varProd R vs) ≤ 1 ∧
        polyBdeg blockOf (a • varProd R vs) ≤ bs.card + 1 := fun a => by
      obtain ⟨h1, h2⟩ := polySize_and_bdeg_smul_varProd blockOf a vs bs hbs
      exact ⟨h1, le_trans h2 (Nat.le_succ _)⟩
    dsimp only [disjointSum_axPairs] at hcq
    rcases List.mem_append.mp hcq with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · simp only [List.mem_singleton] at h1; subst h1
        exact ⟨by simp [disjointSumClauses], (hbd0 c).1, (hbd0 c).2⟩
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
        let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        have hbd_zn : polySize ((-c) • varProd R (zn :: vs)) ≤ 1 ∧
            polyBdeg blockOf ((-c) • varProd R (zn :: vs)) ≤ bs.card + 1 := by
          obtain ⟨h1, h2⟩ := polySize_and_bdeg_smul_varProd blockOf (-c) (zn :: vs)
            (insert (blockOf zn) bs) (fun v hv => by
              rcases List.mem_cons.mp hv with rfl | hr
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hbs v hr))
          exact ⟨h1, le_trans h2 (Finset.card_insert_le (blockOf zn) bs)⟩
        have hcl_in : ∀ cl ∈ [ [⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩, ⟨item j, false⟩],
            [⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, false⟩, ⟨zn, true⟩],
            [⟨item j, false⟩, ⟨zn, true⟩],
            [⟨zn, false⟩, ⟨z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, true⟩, ⟨item j, true⟩] ],
            cl ∈ disjointSumClauses K z item tot := fun cl hcl => by
          dsimp only [disjointSumClauses]
          apply List.mem_append_left; apply List.mem_append_right
          exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hcl⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact ⟨hcl_in _ (by simp [zn]), hbd_zn.1, hbd_zn.2⟩
        · exact ⟨hcl_in _ (by simp [zn]), (hbd0 (-c)).1, (hbd0 (-c)).2⟩
        · exact ⟨hcl_in _ (by simp [zn]), (hbd0 (-c)).1, (hbd0 (-c)).2⟩
        · exact ⟨hcl_in _ (by simp [zn]), (hbd0 c).1, (hbd0 c).2⟩
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h3
      rcases h3 with rfl | rfl
      · exact ⟨by simp [disjointSumClauses], (hbd0 (-c)).1, (hbd0 (-c)).2⟩
      · exact ⟨by simp [disjointSumClauses], (hbd0 c).1, (hbd0 c).2⟩
  · dsimp only [disjointSum_axPairs]
    rw [evalClausePairs_append, evalClausePairs_append, evalClausePairs_flatMap]
    let M := c • varProd R vs
    have hnegM : (-c) • varProd R vs = -M := neg_smul c (varProd R vs)
    have h0 : evalClausePairs R [([⟨z 0, false⟩], c • varProd R vs)] =
        M * MvPolynomial.X (z 0) := by
      simp [evalClausePairs, clausePoly, litPoly, M]
    have hend : evalClausePairs R
        [ ([⟨z ⟨K, Nat.lt_succ_self K⟩, false⟩, ⟨tot, true⟩], (-c) • varProd R vs),
          ([⟨tot, false⟩, ⟨z ⟨K, Nat.lt_succ_self K⟩, true⟩], c • varProd R vs) ] =
        M * (MvPolynomial.X tot - MvPolynomial.X (z ⟨K, Nat.lt_succ_self K⟩)) := by
      simp only [evalClausePairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        clausePoly, litPoly, ↓reduceIte, Bool.false_eq_true, List.prod_cons, List.prod_nil,
        mul_one, hnegM]
      change (-M) * (MvPolynomial.X (z ⟨K, Nat.lt_succ_self K⟩) * (1 - MvPolynomial.X tot)) +
        (M * (MvPolynomial.X tot * (1 - MvPolynomial.X (z ⟨K, Nat.lt_succ_self K⟩))) + 0) = _
      ring
    have hstep : ∀ j : Fin K,
        evalClausePairs R
          (let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
           let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
           let ej := item j
           [ ([⟨zc, false⟩, ⟨ej, false⟩], (-c) • varProd R (zn :: vs)),
             ([⟨zc, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
             ([⟨ej, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
             ([⟨zn, false⟩, ⟨zc, true⟩, ⟨ej, true⟩], c • varProd R vs) ]) =
        M * (MvPolynomial.X (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
          MvPolynomial.X (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) -
          MvPolynomial.X (item j)) := fun j => by
      dsimp only [M]
      simp only [evalClausePairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        varProd_cons, clausePoly, litPoly, ↓reduceIte, Bool.false_eq_true, List.prod_cons,
        List.prod_nil, mul_one, Algebra.smul_def, map_neg]
      ring
    have htel : ∀ (t : Nat) (ht : t ≤ K),
        (((List.finRange t).map fun jRaw =>
          M * (MvPolynomial.X (z ⟨jRaw.val + 1, Nat.succ_lt_succ (lt_of_lt_of_le jRaw.isLt ht)⟩) -
            MvPolynomial.X (z ⟨jRaw.val, Nat.lt_succ_of_lt (lt_of_lt_of_le jRaw.isLt ht)⟩) -
            MvPolynomial.X (item ⟨jRaw.val, lt_of_lt_of_le jRaw.isLt ht⟩))).sum) =
        M * MvPolynomial.X (z ⟨t, Nat.lt_succ_of_le ht⟩) - M * MvPolynomial.X (z 0) -
          ((List.finRange t).map fun jRaw =>
            M * MvPolynomial.X (item ⟨jRaw.val, lt_of_lt_of_le jRaw.isLt ht⟩)).sum := by
      intro t; induction t with
      | zero =>
          intro _
          simp only [List.finRange_zero, List.map_nil, List.sum_nil, sub_zero]
          have : z ⟨0, Nat.zero_lt_succ K⟩ = z 0 := rfl
          rw [this, sub_self]
      | succ t ih =>
          intro ht
          rw [List.finRange_succ_last, List.map_append, List.sum_append, List.map_append,
            List.sum_append]
          simp only [List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton,
            Fin.val_castSucc, Fin.val_last]
          have hprev := ih (Nat.le_of_lt ht)
          rw [hprev]
          ring
    have hmap_eq : ((List.finRange K).map fun j =>
        evalClausePairs R
          (let zc := z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
           let zn := z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
           let ej := item j
           [ ([⟨zc, false⟩, ⟨ej, false⟩], (-c) • varProd R (zn :: vs)),
             ([⟨zc, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
             ([⟨ej, false⟩, ⟨zn, true⟩], (-c) • varProd R vs),
             ([⟨zn, false⟩, ⟨zc, true⟩, ⟨ej, true⟩], c • varProd R vs) ])) =
        (List.finRange K).map fun j =>
          M * (MvPolynomial.X (z ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) -
            MvPolynomial.X (z ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) -
            MvPolynomial.X (item j)) :=
      List.map_congr_left fun j _ => hstep j
    rw [h0, hmap_eq, htel K (le_refl K), hend, Fin.sum_univ_def]
    have hitem_sum : ((List.finRange K).map fun jRaw => M * MvPolynomial.X (item jRaw)).sum =
        M * ((List.finRange K).map fun jRaw => MvPolynomial.X (item jRaw)).sum := by
      have hgen_m : ∀ xs : List (Fin K),
          (xs.map fun j => M * MvPolynomial.X (item j)).sum =
            M * (xs.map fun j => MvPolynomial.X (item j)).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x rs ihr => rw [List.map_cons, List.sum_cons, ihr, List.map_cons, List.sum_cons, mul_add]
      exact hgen_m _
    change M * MvPolynomial.X (z 0) +
      (M * MvPolynomial.X (z ⟨K, Nat.lt_succ_self K⟩) - M * MvPolynomial.X (z 0) -
        ((List.finRange K).map fun jRaw => M * MvPolynomial.X (item jRaw)).sum) +
      M * (MvPolynomial.X tot - MvPolynomial.X (z ⟨K, Nat.lt_succ_self K⟩)) =
      M * (MvPolynomial.X tot - ((List.finRange K).map fun j => MvPolynomial.X (item j)).sum)
    rw [hitem_sum]
    ring

/- Variable list `[D[ℓ, h, start, α start], ..., D[ℓ, h, start + len - 1, α (...)]]` inside
`trNodeBlock ℓ h`. -/
private def trDList {n m P : Nat} (α : Fin n → Bool) (ℓ : Fin (n + 1)) (h : Fin P) :
    (start len : Nat) → (start + len ≤ n) → List (Fin (treeRefBaseVars n m P))
  | _, 0, _ => []
  | start, len + 1, hle =>
      let r : Fin n := ⟨start, by omega⟩
      trVarD (m := m) ℓ h r (α r) :: trDList α ℓ h (start + 1) len (by omega)

private theorem trDList_block {n m P : Nat} (α : Fin n → Bool) (ℓ : Fin (n + 1)) (h : Fin P) :
    ∀ (start len : Nat) (hle : start + len ≤ n) (v : Fin (treeRefBaseVars n m P)),
      v ∈ trDList (m := m) α ℓ h start len hle →
      treeRefBlockOf n m P v = trNodeBlock ℓ h
  | _, 0, _, _, hv => by simp [trDList] at hv
  | start, len + 1, hle, v, hv => by
      rcases List.mem_cons.mp hv with rfl | hrest
      · exact treeRefBlockOf_D ℓ h _ _
      · exact trDList_block α ℓ h (start + 1) len _ v hrest

private theorem trDList_congr {n m P : Nat} (α : Fin n → Bool) (ℓ : Fin (n + 1)) (h : Fin P)
    {s₁ s₂ l₁ l₂ : Nat} (hs : s₁ = s₂) (hl : l₁ = l₂) (h₁ : s₁ + l₁ ≤ n) (h₂ : s₂ + l₂ ≤ n) :
    trDList (m := m) α ℓ h s₁ l₁ h₁ = trDList (m := m) α ℓ h s₂ l₂ h₂ := by
  subst hs; subst hl; rfl

private theorem trDList_snoc {n m P : Nat} (α : Fin n → Bool) (ℓ : Fin (n + 1)) (h : Fin P) :
    ∀ (start len : Nat) (hle : start + (len + 1) ≤ n),
      trDList (m := m) α ℓ h start (len + 1) hle =
        trDList (m := m) α ℓ h start len (by omega) ++
          [trVarD (m := m) ℓ h ⟨start + len, by omega⟩ (α ⟨start + len, by omega⟩)]
  | start, 0, hle => by simp [trDList]
  | start, len + 1, hle => by
      conv_lhs => rw [trDList]
      rw [trDList_snoc α ℓ h (start + 1) len (by omega)]
      simp [trDList, Nat.add_assoc, Nat.add_comm 1 len]

/- Splits `trDList α ℓ h 0 n` at any coordinate `r₀ : Fin n`, isolating `trVarD ℓ h r₀ (α r₀)`. -/
private theorem trDList_extract_at {n m P : Nat} (α : Fin n → Bool) (ℓ : Fin (n + 1)) (h : Fin P)
    (r₀ : Fin n) :
    ∃ rest : List (Fin (treeRefBaseVars n m P)),
      (∀ v ∈ rest, treeRefBlockOf n m P v = trNodeBlock ℓ h) ∧
      ∀ R : Type, ∀ [CommRing R],
        varProd R (trDList (m := m) α ℓ h 0 n (by omega)) =
          MvPolynomial.X (trVarD (m := m) ℓ h r₀ (α r₀)) * varProd R rest := by
  have hsplit : ∀ (start len : Nat) (hle : start + len ≤ n),
      start ≤ r₀.val → r₀.val < start + len →
      ∃ rest : List (Fin (treeRefBaseVars n m P)),
        (∀ v ∈ rest, treeRefBlockOf n m P v = trNodeBlock ℓ h) ∧
        ∀ R : Type, ∀ [CommRing R],
          varProd R (trDList (m := m) α ℓ h start len hle) =
            MvPolynomial.X (trVarD (m := m) ℓ h r₀ (α r₀)) * varProd R rest := by
    intro start len
    induction len generalizing start with
    | zero => intro _ h1 h2; omega
    | succ len ih =>
        intro hle hlo hhi
        by_cases heq : r₀.val = start
        · have hr : (⟨start, by omega⟩ : Fin n) = r₀ := Fin.ext heq.symm
          refine ⟨trDList (m := m) α ℓ h (start + 1) len (by omega),
            trDList_block α ℓ h (start + 1) len _, fun R _ => ?_⟩
          simp only [trDList, hr, varProd_cons]
        · obtain ⟨rest, hrb, hrp⟩ := ih (start + 1) (by omega) (by omega) (by omega)
          let rHead : Fin n := ⟨start, by omega⟩
          refine ⟨trVarD (m := m) ℓ h rHead (α rHead) :: rest, fun v hv => ?_, fun R _ => ?_⟩
          · rcases List.mem_cons.mp hv with rfl | hm
            · exact treeRefBlockOf_D ℓ h _ _
            · exact hrb v hm
          · simp only [trDList, varProd_cons, hrp R, rHead]
            ring
  exact hsplit 0 n (by omega) (Nat.zero_le _) ((Nat.zero_add n).symm ▸ r₀.isLt)

/- Node invariant polynomial `M_α(ℓ, h) := X(pAct[ℓ, h]) * ∏_{r < ℓ} X(D[ℓ, h, r, α r])`. -/
private noncomputable def trNodePoly (R : Type) [CommRing R] {n m P : Nat}
    (α : Fin n → Bool) (ℓ : Fin (n + 1)) (h : Fin P) :
    MvPolynomial (Fin (treeRefBaseVars n m P)) R :=
  varProd R (trVarPAct (m := m) ℓ h :: trDList (m := m) α ℓ h 0 ℓ.val (by omega))

/- Edge-swap clause pairs converting `X e * varProd(D_c[0..ℓ-1])` to
`X e * varProd(D_n[0..ℓ])` along `e = (if α ℓ then rEdge else lEdge)[ℓ, h, h']`. -/
private noncomputable def trEdgeSwapPairs (R : Type) [CommRing R] {n m P : Nat}
    (α : Fin n → Bool) (ℓ : Fin n) (h h' : Fin P) :
    List (Clause (treeRefBaseVars n m P) × MvPolynomial (Fin (treeRefBaseVars n m P)) R) :=
  let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
  let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
  let e := if α ℓ then trVarREdge (m := m) ℓc h h' else trVarLEdge (m := m) ℓc h h'
  let dLast := trVarD (m := m) ℓn h' ℓ (α ℓ)
  let baseStep : List (Clause (treeRefBaseVars n m P) ×
      MvPolynomial (Fin (treeRefBaseVars n m P)) R) :=
    [([⟨e, false⟩, ⟨dLast, true⟩],
      (1 : R) • varProd R (trDList (m := m) α ℓc h 0 ℓ.val (by omega)))]
  let swapSteps := (List.finRange ℓ.val).flatMap fun rRaw =>
    let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
    let pref_n := trDList (m := m) α ℓn h' 0 rRaw.val (by omega)
    let suff_c := trDList (m := m) α ℓc h (rRaw.val + 1) (ℓ.val - 1 - rRaw.val) (by omega)
    let ctxVars := dLast :: (pref_n ++ suff_c)
    [ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
          ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
        (1 : R) • varProd R ctxVars),
      ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
          ⟨trVarD (m := m) ℓc h r (α r), true⟩],
        (-1 : R) • varProd R ctxVars) ]
  baseStep ++ swapSteps

private theorem trEdgeSwapPairs_spec {R : Type} [CommRing R] {n m P : Nat}
    (α : Fin n → Bool) (ℓ : Fin n) (h h' : Fin P) :
    let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
    let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    let e := if α ℓ then trVarREdge (m := m) ℓc h h' else trVarLEdge (m := m) ℓc h h'
    (trEdgeSwapPairs (m := m) R α ℓ h h').length = 2 * ℓ.val + 1 ∧
    (∀ cq ∈ trEdgeSwapPairs (m := m) R α ℓ h h',
      cq.1 ∈ trOneEdgePropClauses (m := m) ℓ h h' (α ℓ) ∧
      polySize cq.2 ≤ 1 ∧ polyBdeg (treeRefBlockOf n m P) cq.2 ≤ 2) ∧
    evalClausePairs R (trEdgeSwapPairs (m := m) R α ℓ h h') =
      MvPolynomial.X e * varProd R (trDList (m := m) α ℓc h 0 ℓ.val (by omega)) -
      MvPolynomial.X e * varProd R (trDList (m := m) α ℓn h' 0 (ℓ.val + 1) (by omega)) := by
  intro ℓc ℓn e
  let bs2 : Finset (Fin (treeRefBlocks n m P)) := {trNodeBlock ℓc h, trNodeBlock ℓn h'}
  have hbs2_card : bs2.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [trEdgeSwapPairs]
    have hfl : ∀ (k : Nat) (hk : k ≤ ℓ.val),
        ((List.finRange k).flatMap fun rRaw : Fin k =>
          let r : Fin n := ⟨rRaw.val, lt_trans (lt_of_lt_of_le rRaw.isLt hk) ℓ.isLt⟩
          let pref_n := trDList (m := m) α ℓn h' 0 rRaw.val (by omega)
          let suff_c := trDList (m := m) α ℓc h (rRaw.val + 1) (ℓ.val - 1 - rRaw.val) (by omega)
          let ctxVars := trVarD (m := m) ℓn h' ℓ (α ℓ) :: (pref_n ++ suff_c)
          ([ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
                ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
              (1 : R) • varProd R ctxVars),
            ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
                ⟨trVarD (m := m) ℓc h r (α r), true⟩],
              (-1 : R) • varProd R ctxVars) ] :
            List (Clause (treeRefBaseVars n m P) ×
              MvPolynomial (Fin (treeRefBaseVars n m P)) R))).length = 2 * k := by
      intro k hk; rw [List.length_flatMap]
      have hm : ((List.finRange k).map fun _ => 2) = List.replicate k 2 := by
        apply List.ext_getElem <;> simp
      have hsum2 := congrArg List.sum hm
      rw [List.sum_replicate, smul_eq_mul, Nat.mul_comm] at hsum2
      simpa [Function.comp_def] using hsum2
    rw [List.length_append, hfl ℓ.val (le_refl _)]
    simp [Nat.add_comm]
  · intro cq hcq
    dsimp only [trEdgeSwapPairs] at hcq
    rcases List.mem_append.mp hcq with hb | hs
    · simp only [List.mem_singleton] at hb; subst hb
      obtain ⟨hsz, hbd⟩ := polySize_and_bdeg_smul_varProd (treeRefBlockOf n m P) (1 : R)
        (trDList (m := m) α ℓc h 0 ℓ.val (by omega)) bs2 (fun v hv => by
          rw [trDList_block α ℓc h 0 ℓ.val _ v hv]; simp [bs2])
      refine ⟨?_, hsz, le_trans hbd hbs2_card⟩
      dsimp only [trOneEdgePropClauses]; simp
    · obtain ⟨rRaw, _, hr⟩ := List.mem_flatMap.mp hs
      let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
      let pref_n := trDList (m := m) α ℓn h' 0 rRaw.val (by omega)
      let suff_c := trDList (m := m) α ℓc h (rRaw.val + 1) (ℓ.val - 1 - rRaw.val) (by omega)
      let ctxVars := trVarD (m := m) ℓn h' ℓ (α ℓ) :: (pref_n ++ suff_c)
      have hctx_bs : ∀ v ∈ ctxVars, treeRefBlockOf n m P v ∈ bs2 := fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hps
        · simp [bs2]
        · rcases List.mem_append.mp hps with hp | hsuf
          · rw [trDList_block α ℓn h' 0 rRaw.val _ v hp]; simp [bs2]
          · rw [trDList_block α ℓc h _ _ _ v hsuf]; simp [bs2]
      have hmem_one : ∀ cl ∈
          [ [⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
              ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
            [⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
              ⟨trVarD (m := m) ℓc h r (α r), true⟩] ],
          cl ∈ trOneEdgePropClauses (m := m) ℓ h h' (α ℓ) := fun cl hcl => by
        dsimp only [trOneEdgePropClauses]
        apply List.mem_append_right
        refine List.mem_flatMap.mpr ⟨rRaw, List.mem_finRange rRaw, ?_⟩
        refine List.mem_flatMap.mpr ⟨α r, by cases α r <;> simp, ?_⟩
        exact hcl
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl
      · obtain ⟨hsz, hbd⟩ := polySize_and_bdeg_smul_varProd (treeRefBlockOf n m P) (1 : R)
          ctxVars bs2 hctx_bs
        exact ⟨hmem_one _ List.mem_cons_self, hsz, le_trans hbd hbs2_card⟩
      · obtain ⟨hsz, hbd⟩ := polySize_and_bdeg_smul_varProd (treeRefBlockOf n m P) (-1 : R)
          ctxVars bs2 hctx_bs
        exact ⟨hmem_one _ (List.mem_cons_of_mem _ List.mem_cons_self),
          hsz, le_trans hbd hbs2_card⟩
  · dsimp only [trEdgeSwapPairs]
    rw [evalClausePairs_append, evalClausePairs_flatMap]
    let dLast := trVarD (m := m) ℓn h' ℓ (α ℓ)
    have hbase : evalClausePairs R
        [([⟨e, false⟩, ⟨dLast, true⟩],
          (1 : R) • varProd R (trDList (m := m) α ℓc h 0 ℓ.val (by omega)))] =
        MvPolynomial.X e * varProd R (trDList (m := m) α ℓc h 0 ℓ.val (by omega)) -
          MvPolynomial.X e * MvPolynomial.X dLast *
            varProd R (trDList (m := m) α ℓc h 0 ℓ.val (by omega)) := by
      simp only [evalClausePairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        one_smul, clausePoly, litPoly, ↓reduceIte, Bool.false_eq_true, List.prod_cons,
        List.prod_nil, mul_one, add_zero]
      ring
    have hhyb : ∀ (t : Nat) (ht : t ≤ ℓ.val),
        (((List.finRange t).map fun rRaw =>
          evalClausePairs R
            (let r : Fin n := ⟨rRaw.val, lt_trans (lt_of_lt_of_le rRaw.isLt ht) ℓ.isLt⟩
             let pref_n := trDList (m := m) α ℓn h' 0 rRaw.val (by omega)
             let suff_c := trDList (m := m) α ℓc h (rRaw.val + 1) (ℓ.val - 1 - rRaw.val) (by omega)
             let ctxVars := dLast :: (pref_n ++ suff_c)
             [ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
                   ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
                 (1 : R) • varProd R ctxVars),
               ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
                   ⟨trVarD (m := m) ℓc h r (α r), true⟩],
                 (-1 : R) • varProd R ctxVars) ])).sum) =
        MvPolynomial.X e * MvPolynomial.X dLast *
          varProd R (trDList (m := m) α ℓc h 0 ℓ.val (by omega)) -
        MvPolynomial.X e * MvPolynomial.X dLast *
          (varProd R (trDList (m := m) α ℓn h' 0 t (by omega)) *
            varProd R (trDList (m := m) α ℓc h t (ℓ.val - t) (by omega))) := by
      intro t; induction t with
      | zero =>
          intro _
          rw [trDList_congr α ℓc h rfl (Nat.sub_zero ℓ.val) _ (by omega)]
          simp [trDList]
      | succ t ih =>
          intro ht
          rw [List.finRange_succ_last, List.map_append, List.sum_append]
          simp only [List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton,
            Fin.val_castSucc, Fin.val_last]
          have hprev := ih (Nat.le_of_lt ht)
          let r : Fin n := ⟨t, lt_of_lt_of_le ht (le_of_lt ℓ.isLt)⟩
          let pref_n := trDList (m := m) α ℓn h' 0 t (by omega)
          let suff_c := trDList (m := m) α ℓc h (t + 1) (ℓ.val - 1 - t) (by omega)
          have hstep_t : evalClausePairs R
              [ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
                    ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
                  (1 : R) • varProd R (dLast :: (pref_n ++ suff_c))),
                ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
                    ⟨trVarD (m := m) ℓc h r (α r), true⟩],
                  (-1 : R) • varProd R (dLast :: (pref_n ++ suff_c))) ] =
              MvPolynomial.X e * MvPolynomial.X dLast *
                (varProd R pref_n *
                  (MvPolynomial.X (trVarD (m := m) ℓc h r (α r)) * varProd R suff_c)) -
              MvPolynomial.X e * MvPolynomial.X dLast *
                ((varProd R pref_n * MvPolynomial.X (trVarD (m := m) ℓn h' r (α r))) *
                  varProd R suff_c) := by
            simp only [evalClausePairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              one_smul, neg_smul, varProd_cons, varProd_append, clausePoly, litPoly, ↓reduceIte,
              Bool.false_eq_true, List.prod_cons, List.prod_nil, mul_one, add_zero]
            ring
          have hc_eq : trDList (m := m) α ℓc h t (ℓ.val - t) (by omega) =
              trVarD (m := m) ℓc h r (α r) :: suff_c := by
            rw [trDList_congr α ℓc h rfl (show ℓ.val - t = (ℓ.val - 1 - t) + 1 by omega)
              _ (by omega)]
            rfl
          have hn_eq : trDList (m := m) α ℓn h' 0 (t + 1) (by omega) =
              pref_n ++ [trVarD (m := m) ℓn h' r (α r)] := by
            simpa [pref_n, r] using trDList_snoc (m := m) α ℓn h' 0 t (by omega)
          have hrhs_suf : trDList (m := m) α ℓc h (t + 1) (ℓ.val - (t + 1)) (by omega) = suff_c :=
            trDList_congr α ℓc h rfl (by omega) _ _
          change _ + evalClausePairs R
              [ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
                    ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
                  (1 : R) • varProd R (dLast :: (pref_n ++ suff_c))),
                ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
                    ⟨trVarD (m := m) ℓc h r (α r), true⟩],
                  (-1 : R) • varProd R (dLast :: (pref_n ++ suff_c))) ] = _
          rw [hprev, hstep_t, hc_eq, hn_eq, varProd_cons, varProd_append, hrhs_suf]
          simp only [varProd_cons, varProd_nil, mul_one]
          dsimp only [pref_n]
          ring
    have hfull := hhyb ℓ.val (le_refl _)
    have hmap_eq : ((List.finRange ℓ.val).map fun rRaw =>
        evalClausePairs R
          (let r : Fin n := ⟨rRaw.val, lt_trans rRaw.isLt ℓ.isLt⟩
           let pref_n := trDList (m := m) α ℓn h' 0 rRaw.val (by omega)
           let suff_c := trDList (m := m) α ℓc h (rRaw.val + 1) (ℓ.val - 1 - rRaw.val) (by omega)
           let ctxVars := dLast :: (pref_n ++ suff_c)
           [ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
                 ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
               (1 : R) • varProd R ctxVars),
             ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
                 ⟨trVarD (m := m) ℓc h r (α r), true⟩],
               (-1 : R) • varProd R ctxVars) ])) =
        (List.finRange ℓ.val).map fun rRaw =>
          evalClausePairs R
            (let r : Fin n := ⟨rRaw.val, lt_trans (lt_of_lt_of_le rRaw.isLt (le_refl _)) ℓ.isLt⟩
             let pref_n := trDList (m := m) α ℓn h' 0 rRaw.val (by omega)
             let suff_c := trDList (m := m) α ℓc h (rRaw.val + 1) (ℓ.val - 1 - rRaw.val) (by omega)
             let ctxVars := dLast :: (pref_n ++ suff_c)
             [ ([⟨e, false⟩, ⟨trVarD (m := m) ℓc h r (α r), false⟩,
                   ⟨trVarD (m := m) ℓn h' r (α r), true⟩],
                 (1 : R) • varProd R ctxVars),
               ([⟨e, false⟩, ⟨trVarD (m := m) ℓn h' r (α r), false⟩,
                   ⟨trVarD (m := m) ℓc h r (α r), true⟩],
                 (-1 : R) • varProd R ctxVars) ]) := rfl
    rw [hbase, hmap_eq, hfull]
    have hsnoc_end : trDList (m := m) α ℓn h' 0 (ℓ.val + 1) (by omega) =
        trDList (m := m) α ℓn h' 0 ℓ.val (by omega) ++ [dLast] := by
      simpa [dLast] using trDList_snoc (m := m) α ℓn h' 0 ℓ.val (by omega)
    have hzero_end : trDList (m := m) α ℓc h ℓ.val (ℓ.val - ℓ.val) (by omega) = [] := by
      rw [trDList_congr α ℓc h rfl (Nat.sub_self ℓ.val) _ (by omega)]; rfl
    rw [hsnoc_end, hzero_end, varProd_append]
    simp only [varProd_cons, varProd_nil, mul_one]
    ring

/- Annihilates `- X g * (X (D[ℓ, h, r₀, b₀]) * varProd R rest)` in two clauses using
`[⟨g, false⟩, ⟨D[ℓ, h, r₀, !b₀], true⟩]` and consistency `[⟨D_false, false⟩, ⟨D_true, false⟩]`. -/
private noncomputable def conflictKillPairs (R : Type) [CommRing R] {n m P : Nat}
    (g : Fin (treeRefBaseVars n m P)) (ℓ : Fin (n + 1)) (h : Fin P)
    (r₀ : Fin n) (b₀ : Bool) (signCoeff : R)
    (rest : List (Fin (treeRefBaseVars n m P))) :
    List (Clause (treeRefBaseVars n m P) × MvPolynomial (Fin (treeRefBaseVars n m P)) R) :=
  let dRight := trVarD (m := m) ℓ h r₀ b₀
  let dWrong := trVarD (m := m) ℓ h r₀ (!b₀)
  [ ([⟨g, false⟩, ⟨dWrong, true⟩], signCoeff • varProd R (dRight :: rest)),
    ([⟨trVarD (m := m) ℓ h r₀ false, false⟩, ⟨trVarD (m := m) ℓ h r₀ true, false⟩],
      signCoeff • varProd R (g :: rest)) ]

private theorem conflictKillPairs_spec {R : Type} [CommRing R] {n m P : Nat}
    (g : Fin (treeRefBaseVars n m P)) (ℓ : Fin (n + 1)) (h : Fin P)
    (r₀ : Fin n) (b₀ : Bool) (signCoeff : R)
    (rest : List (Fin (treeRefBaseVars n m P)))
    (hrest : ∀ v ∈ rest, treeRefBlockOf n m P v = trNodeBlock ℓ h) :
    (conflictKillPairs R g ℓ h r₀ b₀ signCoeff rest).length = 2 ∧
    (∀ cq ∈ conflictKillPairs R g ℓ h r₀ b₀ signCoeff rest,
      (cq.1 = [⟨g, false⟩, ⟨trVarD (m := m) ℓ h r₀ (!b₀), true⟩] ∨
       cq.1 = [⟨trVarD (m := m) ℓ h r₀ false, false⟩, ⟨trVarD (m := m) ℓ h r₀ true, false⟩]) ∧
      polySize cq.2 ≤ 1 ∧ polyBdeg (treeRefBlockOf n m P) cq.2 ≤ 2) ∧
    evalClausePairs R (conflictKillPairs R g ℓ h r₀ b₀ signCoeff rest) =
      signCoeff • (MvPolynomial.X g *
        (MvPolynomial.X (trVarD (m := m) ℓ h r₀ b₀) * varProd R rest)) := by
  let bs2 : Finset (Fin (treeRefBlocks n m P)) := {treeRefBlockOf n m P g, trNodeBlock ℓ h}
  have hbs2 : bs2.card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
  refine ⟨rfl, ?_, ?_⟩
  · intro cq hcq
    dsimp only [conflictKillPairs] at hcq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcq
    rcases hcq with rfl | rfl
    · obtain ⟨hsz, hbd⟩ := polySize_and_bdeg_smul_varProd (treeRefBlockOf n m P) signCoeff
        (trVarD (m := m) ℓ h r₀ b₀ :: rest) bs2 (fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hm
          · simp [bs2]
          · rw [hrest v hm]; simp [bs2])
      exact ⟨Or.inl rfl, hsz, le_trans hbd hbs2⟩
    · obtain ⟨hsz, hbd⟩ := polySize_and_bdeg_smul_varProd (treeRefBlockOf n m P) signCoeff
        (g :: rest) bs2 (fun v hv => by
          rcases List.mem_cons.mp hv with rfl | hm
          · simp [bs2]
          · rw [hrest v hm]; simp [bs2])
      exact ⟨Or.inr rfl, hsz, le_trans hbd hbs2⟩
  · dsimp only [conflictKillPairs]
    simp only [evalClausePairs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      varProd_cons, clausePoly, litPoly, ↓reduceIte, Bool.false_eq_true, List.prod_cons,
      List.prod_nil, mul_one, add_zero, Algebra.smul_def]
    cases b₀ <;> simp only [Bool.not_false, Bool.not_true] <;> ring

/-- **Explicit Constant-Block-Degree, Polynomial-Size `NS` Refutation of `baseTreeRefCNF`
(`baseTreeRef_sat_ns_ub`):** whenever `F.eval α = true`, `baseTreeRefCNF F s` admits an explicit
`AlgNSRefutation R` over *any* commutative ring `R` with `boolPolys = 0`, block-degree `≤ 2` on
every multiplier (`π.bdeg ≤ 5`), and monomial size
`≤ 256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)`. -/
theorem baseTreeRef_sat_ns_ub (R : Type) [CommRing R] {n : Nat} (F : CNF n) (s : Nat)
    {α : Fin n → Bool} (hsat : F.eval α = true) :
    let P := max s 1
    let blockOf := treeRefBlockOf n F.length P
    ∃ π : AlgNSRefutation R ((baseTreeRefCNF F s).map (clausePoly R)),
      π.size ≤ 256 * (n + 1) ^ 2 * (P + 1) ^ 2 + 128 * (P + 1) * (F.length + 1) ∧
      (∀ j : Fin (baseTreeRefCNF F s).length,
        polyBdeg blockOf (π.axPolys[j.val]'(by rw [π.axLen, List.length_map]; exact j.isLt)) ≤ 2) ∧
      (∀ v : Fin (treeRefBaseVars n F.length P), polyBdeg blockOf (π.boolPolys v) ≤ 2) := by
  intro P blockOf
  have hP : 0 < P := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right s 1)
  have hcons_in : ∀ (ℓ : Fin (n + 1)) (h : Fin P) (r : Fin n),
      [⟨trVarD (m := F.length) ℓ h r false, false⟩,
        ⟨trVarD (m := F.length) ℓ h r true, false⟩] ∈ baseTreeRefCNF F s := fun ℓ h r => by
    dsimp only [baseTreeRefCNF]
    apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
    apply List.mem_append_left; apply List.mem_append_right
    dsimp only [trConsistClauses]
    exact List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
      List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
        List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩⟩⟩
  -- 1. Root pairs: `1 - ∑_{h : Fin P} trNodePoly R α 0 h`
  let rootPairs : List (Clause (treeRefBaseVars n F.length P) ×
      MvPolynomial (Fin (treeRefBaseVars n F.length P)) R) :=
    [([⟨trVarPAct (m := F.length) 0 ⟨0, hP⟩, true⟩], (1 : R) • varProd R [])] ++
    ((List.finRange P).filterMap fun h =>
      if h.val = 0 then none
      else some ([⟨trVarPAct (m := F.length) 0 h, false⟩], (-1 : R) • varProd R []))
  have hroot_spec :
      rootPairs.length ≤ P + 1 ∧
      (∀ cq ∈ rootPairs,
        cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
      evalClausePairs R rootPairs = 1 - ∑ h : Fin P, trNodePoly R α 0 h := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [rootPairs]
      rw [List.length_append]
      have hfm : ((List.finRange P).filterMap fun h : Fin P =>
          if h.val = 0 then none
          else some (([⟨trVarPAct (m := F.length) 0 h, false⟩] :
              Clause (treeRefBaseVars n F.length P)),
            (-1 : R) • varProd R ([] : List (Fin (treeRefBaseVars n F.length P))))).length ≤ P :=
        le_trans (List.length_filterMap_le _ _) (by simp)
      simp only [List.length_singleton]; omega
    · intro cq hcq
      have h0 : ∀ a : R, polySize (a • varProd R ([] : List (Fin (treeRefBaseVars n F.length P)))) ≤ 1 ∧
          polyBdeg blockOf (a • varProd R []) ≤ 2 := fun a => by
        obtain ⟨h1, h2⟩ := polySize_and_bdeg_smul_varProd blockOf a [] ∅ (by simp)
        exact ⟨h1, le_trans h2 (by simp)⟩
      dsimp only [rootPairs] at hcq
      rcases List.mem_append.mp hcq with hr0 | hrpos
      · simp only [List.mem_singleton] at hr0; subst hr0
        refine ⟨?_, (h0 1).1, (h0 1).2⟩
        dsimp only [baseTreeRefCNF, trRootClauses]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_singleton.mpr rfl))))))
      · obtain ⟨h, _, hh⟩ := List.mem_filterMap.mp hrpos
        split_ifs at hh with hz
        simp only [Option.some.injEq] at hh; subst hh
        refine ⟨?_, (h0 (-1)).1, (h0 (-1)).2⟩
        dsimp only [baseTreeRefCNF]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_left; apply List.mem_append_left
        dsimp only [trRootClauses]
        apply List.mem_append_right
        exact List.mem_filterMap.mpr ⟨h, List.mem_finRange h, by simp [hz]⟩
    · dsimp only [rootPairs]
      rw [evalClausePairs_append]
      have h1 : evalClausePairs R
          [([⟨trVarPAct (n := n) (m := F.length) 0 ⟨0, hP⟩, true⟩], (1 : R) • varProd R [])] =
          1 - MvPolynomial.X (trVarPAct (n := n) (m := F.length) 0 ⟨0, hP⟩) := by
        simp [evalClausePairs, clausePoly, litPoly]
      have h2_gen : ∀ hs : List (Fin P),
          evalClausePairs R (hs.filterMap fun h =>
            if h.val = 0 then none
            else some ([⟨trVarPAct (n := n) (m := F.length) 0 h, false⟩],
              (-1 : R) • varProd R [])) =
          -(hs.map fun h =>
            if h.val = 0 then (0 : MvPolynomial (Fin (treeRefBaseVars n F.length P)) R)
            else MvPolynomial.X (trVarPAct (n := n) (m := F.length) 0 h)).sum := by
        intro hs; induction hs with
        | nil => simp [evalClausePairs]
        | cons h rest ih =>
            by_cases hz : h.val = 0
            · simp only [List.filterMap_cons, hz, ↓reduceIte, List.map_cons, List.sum_cons,
                zero_add]
              exact ih
            · have hcons_ev : evalClausePairs R
                  (([⟨trVarPAct (n := n) (m := F.length) 0 h, false⟩],
                    (-1 : R) • varProd R []) ::
                    rest.filterMap fun h' =>
                      if h'.val = 0 then none
                      else some ([⟨trVarPAct (n := n) (m := F.length) 0 h', false⟩],
                        (-1 : R) • varProd R [])) =
                  -MvPolynomial.X (trVarPAct (n := n) (m := F.length) 0 h) +
                  evalClausePairs R (rest.filterMap fun h' =>
                    if h'.val = 0 then none
                    else some ([⟨trVarPAct (n := n) (m := F.length) 0 h', false⟩],
                      (-1 : R) • varProd R [])) := by
                simp [evalClausePairs, clausePoly, litPoly]
              simp only [List.filterMap_cons, hz, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [hcons_ev, ih]
              ring
      rw [h1, h2_gen (List.finRange P), Fin.sum_univ_def]
      have hnode0 : ∀ h : Fin P, trNodePoly R α 0 h =
          MvPolynomial.X (trVarPAct (n := n) (m := F.length) 0 h) := fun h => by
        simp [trNodePoly, trDList]
      have hsplit0 : ((List.finRange P).map fun h => trNodePoly R α 0 h).sum =
          MvPolynomial.X (trVarPAct (n := n) (m := F.length) 0 ⟨0, hP⟩) +
          ((List.finRange P).map fun h =>
            if h.val = 0 then (0 : MvPolynomial (Fin (treeRefBaseVars n F.length P)) R)
            else MvPolynomial.X (trVarPAct (n := n) (m := F.length) 0 h)).sum := by
        rw [← Fin.sum_univ_def, ← Fin.sum_univ_def]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hP⟩ : Fin P))]
        rw [hnode0 ⟨0, hP⟩]
        congr 1
        conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hP⟩ : Fin P))]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hne0 : h.val ≠ 0 := fun he =>
          (Finset.ne_of_mem_erase hh) (Fin.ext he)
        rw [hnode0 h]; simp [hne0]
      rw [hsplit0]
      ring
  -- 2. Internal layer transition `ℓ : Fin n`: `(∑_h M_α(ℓ, h)) - (∑_{h'} M_α(ℓ + 1, h'))`
  let layerPairs : Fin n → List (Clause (treeRefBaseVars n F.length P) ×
      MvPolynomial (Fin (treeRefBaseVars n F.length P)) R) := fun ℓ =>
    let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
    let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
    let outPart := (List.finRange P).flatMap fun h =>
      let vs_c := trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)
      if α ℓ then
        disjointSum_axPairs R P (trVarRChain ℓc h) (trVarREdge ℓc h) (trVarPAct ℓc h) 1 vs_c
      else
        disjointSum_axPairs R P (trVarLChain ℓc h) (trVarLEdge ℓc h) (trVarPAct ℓc h) 1 vs_c
    let swapPart := (List.finRange P).flatMap fun h =>
      (List.finRange P).flatMap fun h' =>
        trEdgeSwapPairs (m := F.length) R α ℓ h h'
    let killWrongPart := (List.finRange P).flatMap fun h =>
      (List.finRange P).flatMap fun h' =>
        let eWrong := if α ℓ then trVarLEdge (m := F.length) ℓc h h'
          else trVarREdge (m := F.length) ℓc h h'
        let rest_n := trDList (m := F.length) α ℓn h' 0 ℓ.val (by omega)
        conflictKillPairs R eWrong ℓn h' ℓ (α ℓ) (-1) rest_n
    let inPart := (List.finRange P).flatMap fun h' =>
      let vs_n := trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega)
      disjointSum_axPairs R (2 * P) (trVarInChain ℓn h') (trInEdgeVar ℓ h')
        (trVarPAct ℓn h') (-1) vs_n
    outPart ++ swapPart ++ killWrongPart ++ inPart
  have hlayer_spec : ∀ ℓ : Fin n,
      let ℓc : Fin (n + 1) := ⟨ℓ.val, Nat.lt_succ_of_lt ℓ.isLt⟩
      let ℓn : Fin (n + 1) := ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩
      (layerPairs ℓ).length ≤ 16 * (n + 1) * (P + 1) ^ 2 ∧
      (∀ cq ∈ layerPairs ℓ,
        cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
      evalClausePairs R (layerPairs ℓ) =
        (∑ h : Fin P, trNodePoly R α ℓc h) - (∑ h' : Fin P, trNodePoly R α ℓn h') := by
    intro ℓ ℓc ℓn
    have hout_sp : ∀ h : Fin P,
        let vs_c := trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)
        let ps := if α ℓ then
            disjointSum_axPairs R P (trVarRChain ℓc h) (trVarREdge ℓc h) (trVarPAct ℓc h) 1 vs_c
          else
            disjointSum_axPairs R P (trVarLChain ℓc h) (trVarLEdge ℓc h) (trVarPAct ℓc h) 1 vs_c
        ps.length = 4 * P + 3 ∧
        (∀ cq ∈ ps, cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
        evalClausePairs R ps = trNodePoly R α ℓc h -
          ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
              varProd R vs_c := fun h => by
      intro vs_c ps
      have hbs_c : ∀ v ∈ vs_c, blockOf v ∈ ({trNodeBlock ℓc h} : Finset _) := fun v hv => by
        dsimp only [blockOf]; rw [trDList_block α ℓc h 0 ℓ.val _ v hv]; simp
      have hcard1 : ({trNodeBlock (m := F.length) ℓc h} : Finset _).card + 1 ≤ 2 := by simp
      have hout_in : ∀ (b : Bool) (c : Clause _),
          c ∈ (if b then disjointSumClauses P (trVarRChain ℓc h) (trVarREdge ℓc h) (trVarPAct ℓc h)
               else disjointSumClauses P (trVarLChain ℓc h) (trVarLEdge ℓc h) (trVarPAct ℓc h)) →
          c ∈ baseTreeRefCNF F s := fun b c hc => by
        dsimp only [baseTreeRefCNF]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
        apply List.mem_append_right
        dsimp only [trOutChainClauses]
        refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
          List.mem_flatMap.mpr ⟨h, List.mem_finRange h, ?_⟩⟩
        cases b
        · exact List.mem_append_left _ hc
        · exact List.mem_append_right _ hc
      cases hα : α ℓ
      · dsimp only [ps]; simp only [hα, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hl, hm, hev⟩ := disjointSum_axPairs_spec blockOf P (trVarLChain ℓc h)
          (trVarLEdge ℓc h) (trVarPAct ℓc h) (1 : R) vs_c {trNodeBlock ℓc h} hbs_c
        refine ⟨hl, fun cq hcq => ⟨hout_in false cq.1 (hm cq hcq).1, (hm cq hcq).2.1,
          le_trans (hm cq hcq).2.2 hcard1⟩, ?_⟩
        rw [hev, one_smul, mul_sub, Finset.mul_sum]
        have hnp : varProd R vs_c * MvPolynomial.X (trVarPAct ℓc h) = trNodePoly R α ℓc h := by
          dsimp only [trNodePoly, vs_c]; rw [varProd_cons, mul_comm]
        rw [hnp]
        congr 1; refine Finset.sum_congr rfl fun h' _ => mul_comm _ _
      · dsimp only [ps]; simp only [hα, ↓reduceIte]
        obtain ⟨hl, hm, hev⟩ := disjointSum_axPairs_spec blockOf P (trVarRChain ℓc h)
          (trVarREdge ℓc h) (trVarPAct ℓc h) (1 : R) vs_c {trNodeBlock ℓc h} hbs_c
        refine ⟨hl, fun cq hcq => ⟨hout_in true cq.1 (hm cq hcq).1, (hm cq hcq).2.1,
          le_trans (hm cq hcq).2.2 hcard1⟩, ?_⟩
        rw [hev, one_smul, mul_sub, Finset.mul_sum]
        have hnp : varProd R vs_c * MvPolynomial.X (trVarPAct ℓc h) = trNodePoly R α ℓc h := by
          dsimp only [trNodePoly, vs_c]; rw [varProd_cons, mul_comm]
        rw [hnp]
        congr 1; refine Finset.sum_congr rfl fun h' _ => mul_comm _ _
    have hin_sp : ∀ h' : Fin P,
        let vs_n := trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega)
        let ps := disjointSum_axPairs R (2 * P) (trVarInChain ℓn h') (trInEdgeVar ℓ h')
          (trVarPAct ℓn h') (-1) vs_n
        ps.length = 8 * P + 3 ∧
        (∀ cq ∈ ps, cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
        evalClausePairs R ps =
          (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t) * varProd R vs_n) -
            trNodePoly R α ℓn h' := fun h' => by
      intro vs_n ps
      have hbs_n : ∀ v ∈ vs_n, blockOf v ∈ ({trNodeBlock ℓn h'} : Finset _) := fun v hv => by
        dsimp only [blockOf]; rw [trDList_block α ℓn h' 0 (ℓ.val + 1) _ v hv]; simp
      obtain ⟨hl, hm, hev⟩ := disjointSum_axPairs_spec blockOf (2 * P) (trVarInChain ℓn h')
        (trInEdgeVar ℓ h') (trVarPAct ℓn h') (-1 : R) vs_n {trNodeBlock ℓn h'} hbs_n
      refine ⟨by dsimp only [ps]; rw [hl]; omega, fun cq hcq => ⟨?_, (hm cq hcq).2.1,
        le_trans (hm cq hcq).2.2 (by simp)⟩, ?_⟩
      · dsimp only [baseTreeRefCNF]
        apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
        dsimp only [trInChainClauses]
        exact List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
          List.mem_flatMap.mpr ⟨h', List.mem_finRange h', (hm cq hcq).1⟩⟩
      · rw [hev, neg_one_smul]
        have hnp : MvPolynomial.X (trVarPAct ℓn h') * varProd R vs_n = trNodePoly R α ℓn h' := by
          dsimp only [trNodePoly, vs_n]; rw [varProd_cons]
        have hsum_comm : varProd R vs_n * (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t)) =
            ∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t) * varProd R vs_n := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => mul_comm _ _
        calc (-varProd R vs_n) *
              (MvPolynomial.X (trVarPAct ℓn h') - ∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t))
            = varProd R vs_n * (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t)) -
                MvPolynomial.X (trVarPAct ℓn h') * varProd R vs_n := by ring
          _ = (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t) * varProd R vs_n) -
                trNodePoly R α ℓn h' := by rw [hsum_comm, hnp]
    have hkill_sp : ∀ (h h' : Fin P),
        let eWrong := if α ℓ then trVarLEdge (m := F.length) ℓc h h'
          else trVarREdge (m := F.length) ℓc h h'
        let rest_n := trDList (m := F.length) α ℓn h' 0 ℓ.val (by omega)
        let ps := conflictKillPairs R eWrong ℓn h' ℓ (α ℓ) (-1) rest_n
        ps.length = 2 ∧
        (∀ cq ∈ ps, cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
        evalClausePairs R ps =
          -(MvPolynomial.X eWrong *
            varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := fun h h' => by
      intro eWrong rest_n ps
      obtain ⟨hl, hm, hev⟩ := conflictKillPairs_spec eWrong ℓn h' ℓ (α ℓ) (-1 : R) rest_n
        (trDList_block α ℓn h' 0 ℓ.val _)
      refine ⟨hl, fun cq hcq => ⟨?_, (hm cq hcq).2.1, (hm cq hcq).2.2⟩, ?_⟩
      · rcases (hm cq hcq).1 with h1 | h2
        · rw [h1]
          dsimp only [baseTreeRefCNF]
          apply List.mem_append_left; apply List.mem_append_right
          dsimp only [trEdgePropClauses]
          refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
            List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
              List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ?_⟩⟩⟩
          cases hα : α ℓ
          · apply List.mem_append_right
            simp [trOneEdgePropClauses, eWrong, hα, ℓc, ℓn]
          · apply List.mem_append_left
            simp [trOneEdgePropClauses, eWrong, hα, ℓc, ℓn]
        · rw [h2]; exact hcons_in ℓn h' ℓ
      · rw [hev, neg_one_smul]
        have hsnoc : trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega) =
            rest_n ++ [trVarD (m := F.length) ℓn h' ℓ (α ℓ)] := by
          simpa [rest_n] using trDList_snoc (m := F.length) α ℓn h' 0 ℓ.val (by omega)
        rw [hsnoc, varProd_append]
        simp only [varProd_cons, varProd_nil, mul_one]
        ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [layerPairs]
      have hlen_finRange : ∀ {β' : Type} (f : Fin P → List β') (B : Nat),
          (∀ x : Fin P, (f x).length ≤ B) → ((List.finRange P).flatMap f).length ≤ P * B := by
        intro β' f B hb
        have hgen : ∀ xs : List (Fin P), (xs.flatMap f).length ≤ xs.length * B := by
          intro xs; induction xs with
          | nil => simp
          | cons x rs ih =>
              simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
              have := hb x; omega
        simpa using hgen (List.finRange P)
      have h1 : ((List.finRange P).flatMap fun h =>
          let vs_c := trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)
          if α ℓ then
            disjointSum_axPairs R P (trVarRChain ℓc h) (trVarREdge ℓc h) (trVarPAct ℓc h) 1 vs_c
          else
            disjointSum_axPairs R P (trVarLChain ℓc h) (trVarLEdge ℓc h) (trVarPAct ℓc h) 1 vs_c).length ≤
          P * (4 * P + 3) :=
        hlen_finRange _ (4 * P + 3) fun h => (hout_sp h).1.le
      have h2 : ((List.finRange P).flatMap fun h =>
          (List.finRange P).flatMap fun h' => trEdgeSwapPairs (m := F.length) R α ℓ h h').length ≤
          P * (P * (2 * n + 1)) :=
        hlen_finRange _ (P * (2 * n + 1)) fun h =>
          hlen_finRange _ (2 * n + 1) fun h' => by
            have := (trEdgeSwapPairs_spec (R := R) (m := F.length) α ℓ h h').1
            have := ℓ.isLt; omega
      have h3 : ((List.finRange P).flatMap fun h =>
          (List.finRange P).flatMap fun h' =>
            conflictKillPairs R
              (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h')
              ℓn h' ℓ (α ℓ) (-1) (trDList α ℓn h' 0 ℓ.val (by omega))).length ≤ P * (P * 2) :=
        hlen_finRange _ (P * 2) fun h =>
          hlen_finRange _ 2 fun h' => (hkill_sp h h').1.le
      have h4 : ((List.finRange P).flatMap fun h' =>
          disjointSum_axPairs R (2 * P) (trVarInChain ℓn h') (trInEdgeVar ℓ h')
            (trVarPAct ℓn h') (-1) (trDList α ℓn h' 0 (ℓ.val + 1) (by omega))).length ≤
          P * (8 * P + 3) :=
        hlen_finRange _ (8 * P + 3) fun h' => (hin_sp h').1.le
      simp only [List.length_append]
      have hpoly : P * (4 * P + 3) + P * (P * (2 * n + 1)) + P * (P * 2) + P * (8 * P + 3) ≤
          16 * (n + 1) * (P + 1) ^ 2 := by
        have : P * (4 * P + 3) + P * (P * (2 * n + 1)) + P * (P * 2) + P * (8 * P + 3) +
            (P ^ 2 + (32 * n + 26) * P + 16 * n + 16 + 14 * n * P ^ 2) =
            16 * (n + 1) * (P + 1) ^ 2 := by ring
        omega
      exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) hpoly
    · intro cq hcq
      dsimp only [layerPairs] at hcq
      rcases List.mem_append.mp hcq with h13 | h4
      · rcases List.mem_append.mp h13 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp h1
            exact (hout_sp h).2.1 cq hh
          · obtain ⟨h, _, hh1⟩ := List.mem_flatMap.mp h2
            obtain ⟨h', _, hh2⟩ := List.mem_flatMap.mp hh1
            obtain ⟨hmem_one, hsz, hbd⟩ :=
              (trEdgeSwapPairs_spec (R := R) (m := F.length) α ℓ h h').2.1 cq hh2
            refine ⟨?_, hsz, hbd⟩
            dsimp only [baseTreeRefCNF]
            apply List.mem_append_left; apply List.mem_append_right
            dsimp only [trEdgePropClauses]
            refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ,
              List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
                List.mem_flatMap.mpr ⟨h', List.mem_finRange h', ?_⟩⟩⟩
            cases hα : α ℓ
            · rw [hα] at hmem_one; exact List.mem_append_left _ hmem_one
            · rw [hα] at hmem_one; exact List.mem_append_right _ hmem_one
        · obtain ⟨h, _, hh1⟩ := List.mem_flatMap.mp h3
          obtain ⟨h', _, hh2⟩ := List.mem_flatMap.mp hh1
          exact (hkill_sp h h').2.1 cq hh2
      · obtain ⟨h', _, hh⟩ := List.mem_flatMap.mp h4
        exact (hin_sp h').2.1 cq hh
    · dsimp only [layerPairs]
      rw [evalClausePairs_append, evalClausePairs_append, evalClausePairs_append]
      have s1 : evalClausePairs R ((List.finRange P).flatMap fun h =>
          let vs_c := trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)
          if α ℓ then
            disjointSum_axPairs R P (trVarRChain ℓc h) (trVarREdge ℓc h) (trVarPAct ℓc h) 1 vs_c
          else
            disjointSum_axPairs R P (trVarLChain ℓc h) (trVarLEdge ℓc h) (trVarPAct ℓc h) 1 vs_c) =
          (∑ h : Fin P, trNodePoly R α ℓc h) -
          ∑ h : Fin P, ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)) := by
        rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
        have hm : ∀ h : Fin P, evalClausePairs R
            (let vs_c := trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)
             if α ℓ then
               disjointSum_axPairs R P (trVarRChain ℓc h) (trVarREdge ℓc h) (trVarPAct ℓc h) 1 vs_c
             else
               disjointSum_axPairs R P (trVarLChain ℓc h) (trVarLEdge ℓc h) (trVarPAct ℓc h) 1 vs_c) =
            trNodePoly R α ℓc h -
              ∑ h' : Fin P,
                MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
                  varProd R (trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)) :=
          fun h => (hout_sp h).2.2
        rw [Finset.sum_congr rfl fun h _ => hm h, Finset.sum_sub_distrib]
      have s2 : evalClausePairs R ((List.finRange P).flatMap fun h =>
          (List.finRange P).flatMap fun h' => trEdgeSwapPairs (m := F.length) R α ℓ h h') =
          (∑ h : Fin P, ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓc h 0 ℓ.val (by omega))) -
          (∑ h : Fin P, ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := by
        rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
        have hinner : ∀ h : Fin P,
            evalClausePairs R ((List.finRange P).flatMap fun h' =>
              trEdgeSwapPairs (m := F.length) R α ℓ h h') =
            (∑ h' : Fin P,
              MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
                varProd R (trDList (m := F.length) α ℓc h 0 ℓ.val (by omega))) -
            (∑ h' : Fin P,
              MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
                varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := fun h => by
          rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
          have hm : ∀ h' : Fin P,
              evalClausePairs R (trEdgeSwapPairs (m := F.length) R α ℓ h h') =
              MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
                varProd R (trDList (m := F.length) α ℓc h 0 ℓ.val (by omega)) -
              MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
                varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega)) :=
            fun h' => (trEdgeSwapPairs_spec (R := R) (m := F.length) α ℓ h h').2.2
          rw [Finset.sum_congr rfl fun h' _ => hm h', Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl fun h _ => hinner h, Finset.sum_sub_distrib]
      have s3 : evalClausePairs R ((List.finRange P).flatMap fun h =>
          (List.finRange P).flatMap fun h' =>
            conflictKillPairs R
              (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h')
              ℓn h' ℓ (α ℓ) (-1) (trDList α ℓn h' 0 ℓ.val (by omega))) =
          -(∑ h : Fin P, ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := by
        rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
        have hinner : ∀ h : Fin P,
            evalClausePairs R ((List.finRange P).flatMap fun h' =>
              conflictKillPairs R
                (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h')
                ℓn h' ℓ (α ℓ) (-1) (trDList α ℓn h' 0 ℓ.val (by omega))) =
            -(∑ h' : Fin P,
              MvPolynomial.X (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h') *
                varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := fun h => by
          rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
          have hm : ∀ h' : Fin P,
              evalClausePairs R (conflictKillPairs R
                (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h')
                ℓn h' ℓ (α ℓ) (-1) (trDList α ℓn h' 0 ℓ.val (by omega))) =
              -(MvPolynomial.X (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h') *
                varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) :=
            fun h' => (hkill_sp h h').2.2
          rw [Finset.sum_congr rfl fun h' _ => hm h', Finset.sum_neg_distrib]
        rw [Finset.sum_congr rfl fun h _ => hinner h, Finset.sum_neg_distrib]
      have s4 : evalClausePairs R ((List.finRange P).flatMap fun h' =>
          disjointSum_axPairs R (2 * P) (trVarInChain ℓn h') (trInEdgeVar ℓ h')
            (trVarPAct ℓn h') (-1) (trDList α ℓn h' 0 (ℓ.val + 1) (by omega))) =
          (∑ h' : Fin P, ∑ t : Fin (2 * P),
            MvPolynomial.X (trInEdgeVar ℓ h' t) *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) -
          (∑ h' : Fin P, trNodePoly R α ℓn h') := by
        rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
        have hm : ∀ h' : Fin P, evalClausePairs R
            (disjointSum_axPairs R (2 * P) (trVarInChain ℓn h') (trInEdgeVar ℓ h')
              (trVarPAct ℓn h') (-1) (trDList α ℓn h' 0 (ℓ.val + 1) (by omega))) =
            (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar ℓ h' t) *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) -
            trNodePoly R α ℓn h' := fun h' => (hin_sp h').2.2
        rw [Finset.sum_congr rfl fun h' _ => hm h', Finset.sum_sub_distrib]
      have hsplit_2P : ∀ h' : Fin P,
          (∑ t : Fin (2 * P),
            MvPolynomial.X (trInEdgeVar (m := F.length) ℓ h' t) *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) =
          (∑ h : Fin P,
            MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) +
          (∑ h : Fin P,
            MvPolynomial.X (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := fun h' => by
        let M_n := varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))
        have heq2 : 2 * P = P + P := Nat.two_mul P
        have hsum_add : (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar (m := F.length) ℓ h' t) * M_n) =
            (∑ h : Fin P, MvPolynomial.X (trVarLEdge (m := F.length) ℓc h h') * M_n) +
            (∑ h : Fin P, MvPolynomial.X (trVarREdge (m := F.length) ℓc h h') * M_n) := by
          let eqv : Fin P ⊕ Fin P ≃ Fin (2 * P) :=
            finSumFinEquiv.trans (finCongr heq2.symm)
          rw [← eqv.sum_comp, Fintype.sum_sum_type]
          congr 1
          · refine Finset.sum_congr rfl fun h _ => ?_
            have ht : (eqv (Sum.inl h)).val < P := by simp [eqv, h.isLt]
            dsimp only [trInEdgeVar]
            simp only [ht, ↓reduceDIte]
            have : (⟨(eqv (Sum.inl h)).val, ht⟩ : Fin P) = h := by
              apply Fin.ext; simp [eqv]
            rw [this]
          · refine Finset.sum_congr rfl fun h _ => ?_
            have ht : ¬ ((eqv (Sum.inr h)).val < P) := by simp [eqv]
            dsimp only [trInEdgeVar]
            simp only [ht, ↓reduceDIte]
            have : (⟨(eqv (Sum.inr h)).val - P, by omega⟩ : Fin P) = h := by
              apply Fin.ext; simp [eqv]
            rw [this]
        change (∑ t : Fin (2 * P), MvPolynomial.X (trInEdgeVar (m := F.length) ℓ h' t) * M_n) =
          (∑ h : Fin P, MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') * M_n) +
          (∑ h : Fin P, MvPolynomial.X (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h') * M_n)
        rw [hsum_add]
        cases α ℓ
        · simp only [Bool.false_eq_true, ↓reduceIte]
        · simp only [↓reduceIte]; exact add_comm _ _
      have hmatch :
          (∑ h' : Fin P, ∑ t : Fin (2 * P),
            MvPolynomial.X (trInEdgeVar ℓ h' t) *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) =
          (∑ h : Fin P, ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarREdge ℓc h h' else trVarLEdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) +
          (∑ h : Fin P, ∑ h' : Fin P,
            MvPolynomial.X (if α ℓ then trVarLEdge ℓc h h' else trVarREdge ℓc h h') *
              varProd R (trDList (m := F.length) α ℓn h' 0 (ℓ.val + 1) (by omega))) := by
        rw [Finset.sum_congr rfl fun h' _ => hsplit_2P h', Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
      rw [s1, s2, s3, s4, hmatch]
      ring
  -- 3. Leaf layer (`ℓ = n`) pairs: `∑_{h : Fin P} trNodePoly R α n h`
  let ℓ_end : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hsat_cl : ∀ k : Fin F.length,
      ∃ lt ∈ F[k.val]'k.isLt, α lt.var = lt.sign := fun k => by
    have hce : Clause.eval (F[k.val]'k.isLt) α = true :=
      (List.all_eq_true.mp hsat) _ (List.getElem_mem k.isLt)
    obtain ⟨lt, hlt_in, hlt_ev⟩ := List.any_eq_true.mp hce
    refine ⟨lt, hlt_in, ?_⟩
    cases hs : lt.sign <;> cases ha : α lt.var <;> simp_all [Lit.eval]
  let witLit : Fin F.length → Lit n := fun k => (hsat_cl k).choose
  let leafPairs : List (Clause (treeRefBaseVars n F.length P) ×
      MvPolynomial (Fin (treeRefBaseVars n F.length P)) R) :=
    (List.finRange P).flatMap fun h =>
      let vs_end := trDList (m := F.length) α ℓ_end h 0 n (by omega)
      disjointSum_axPairs R F.length (trVarCChain ℓ_end h) (trVarCSel ℓ_end h)
        (trVarPAct ℓ_end h) 1 vs_end ++
      ((List.finRange F.length).flatMap fun k =>
        let lt := witLit k
        let rest_k := (trDList_extract_at (m := F.length) α ℓ_end h lt.var).choose
        conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h lt.var (α lt.var) 1 rest_k)
  have hleaf_spec :
      leafPairs.length ≤ 7 * (P + 1) * (F.length + 1) ∧
      (∀ cq ∈ leafPairs,
        cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
      evalClausePairs R leafPairs = ∑ h : Fin P, trNodePoly R α ℓ_end h := by
    have hone_h : ∀ h : Fin P,
        let vs_end := trDList (m := F.length) α ℓ_end h 0 n (by omega)
        let ps := disjointSum_axPairs R F.length (trVarCChain ℓ_end h) (trVarCSel ℓ_end h)
            (trVarPAct ℓ_end h) 1 vs_end ++
          ((List.finRange F.length).flatMap fun k =>
            let lt := witLit k
            let rest_k := (trDList_extract_at (m := F.length) α ℓ_end h lt.var).choose
            conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h lt.var (α lt.var) 1 rest_k)
        ps.length = 6 * F.length + 3 ∧
        (∀ cq ∈ ps, cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
        evalClausePairs R ps = trNodePoly R α ℓ_end h := fun h => by
      intro vs_end ps
      have hbs_e : ∀ v ∈ vs_end, blockOf v ∈ ({trNodeBlock ℓ_end h} : Finset _) := fun v hv => by
        dsimp only [blockOf]; rw [trDList_block α ℓ_end h 0 n _ v hv]; simp
      obtain ⟨hl1, hm1, hev1⟩ := disjointSum_axPairs_spec blockOf F.length (trVarCChain ℓ_end h)
        (trVarCSel ℓ_end h) (trVarPAct ℓ_end h) (1 : R) vs_end {trNodeBlock ℓ_end h} hbs_e
      have hk_sp : ∀ k : Fin F.length,
          let lt := witLit k
          let rest_k := (trDList_extract_at (m := F.length) α ℓ_end h lt.var).choose
          let pk := conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h lt.var (α lt.var) 1 rest_k
          pk.length = 2 ∧
          (∀ cq ∈ pk, cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2) ∧
          evalClausePairs R pk = MvPolynomial.X (trVarCSel ℓ_end h k) * varProd R vs_end := fun k => by
        intro lt rest_k pk
        have hextr := (trDList_extract_at (m := F.length) α ℓ_end h lt.var).choose_spec
        obtain ⟨hlk, hmk, hevk⟩ := conflictKillPairs_spec (trVarCSel (m := F.length) ℓ_end h k)
          ℓ_end h lt.var (α lt.var) (1 : R) rest_k hextr.1
        refine ⟨hlk, fun cq hcq => ⟨?_, (hmk cq hcq).2.1, (hmk cq hcq).2.2⟩, ?_⟩
        · rcases (hmk cq hcq).1 with hcl | hcon
          · rw [hcl]
            have hwit := (hsat_cl k).choose_spec
            dsimp only [baseTreeRefCNF]
            apply List.mem_append_right
            dsimp only [trLeafClauses]
            refine List.mem_flatMap.mpr ⟨h, List.mem_finRange h, List.mem_append_right _ ?_⟩
            refine List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩
            refine List.mem_map.mpr ⟨lt, hwit.1, ?_⟩
            dsimp only [ℓ_end, lt, witLit]
            rw [hwit.2]
          · rw [hcon]; exact hcons_in ℓ_end h lt.var
        · rw [hevk, one_smul, ← hextr.2 R]
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [ps]
        rw [List.length_append, hl1, List.length_flatMap]
        have hm2 : ((List.finRange F.length).map fun k =>
            (conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h (witLit k).var
              (α (witLit k).var) 1
              (trDList_extract_at (m := F.length) α ℓ_end h (witLit k).var).choose).length) =
            List.replicate F.length 2 := by
          apply List.ext_getElem <;> simp [conflictKillPairs]
        have hs2 : ((List.finRange F.length).map fun k =>
            (conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h (witLit k).var
              (α (witLit k).var) 1
              (trDList_extract_at (m := F.length) α ℓ_end h (witLit k).var).choose).length).sum =
            2 * F.length := by
          have hsum2 := congrArg List.sum hm2
          rw [List.sum_replicate, smul_eq_mul, Nat.mul_comm] at hsum2
          simpa [Function.comp_def] using hsum2
        rw [hs2]; omega
      · intro cq hcq
        rcases List.mem_append.mp hcq with h1 | h2
        · refine ⟨?_, (hm1 cq h1).2.1, le_trans (hm1 cq h1).2.2 (by simp)⟩
          dsimp only [baseTreeRefCNF]; apply List.mem_append_right
          dsimp only [trLeafClauses]
          exact List.mem_flatMap.mpr ⟨h, List.mem_finRange h,
            List.mem_append_left _ (hm1 cq h1).1⟩
        · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h2
          exact (hk_sp k).2.1 cq hk
      · dsimp only [ps]
        rw [evalClausePairs_append, hev1, evalClausePairs_flatMap, ← Fin.sum_univ_def]
        have hmk : ∀ k : Fin F.length, evalClausePairs R
            (conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h (witLit k).var
              (α (witLit k).var) 1
              (trDList_extract_at (m := F.length) α ℓ_end h (witLit k).var).choose) =
            MvPolynomial.X (trVarCSel ℓ_end h k) * varProd R vs_end := fun k => (hk_sp k).2.2
        rw [Finset.sum_congr rfl fun k _ => hmk k, one_smul]
        have hnp : varProd R vs_end * MvPolynomial.X (trVarPAct ℓ_end h) =
            trNodePoly R α ℓ_end h := by
          dsimp only [trNodePoly, vs_end]; rw [varProd_cons, mul_comm]
        have hsum_c : varProd R vs_end * (∑ j : Fin F.length, MvPolynomial.X (trVarCSel ℓ_end h j)) =
            ∑ j : Fin F.length, MvPolynomial.X (trVarCSel ℓ_end h j) * varProd R vs_end := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [mul_sub, hnp, hsum_c]
        ring
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [leafPairs]; rw [List.length_flatMap]
      have hall : ∀ x ∈ (List.finRange P).map (fun h =>
          (disjointSum_axPairs R F.length (trVarCChain ℓ_end h) (trVarCSel ℓ_end h)
            (trVarPAct ℓ_end h) 1 (trDList α ℓ_end h 0 n (by omega)) ++
          ((List.finRange F.length).flatMap fun k =>
            conflictKillPairs R (trVarCSel ℓ_end h k) ℓ_end h (witLit k).var (α (witLit k).var) 1
              (trDList_extract_at α ℓ_end h (witLit k).var).choose)).length),
          x ≤ 6 * F.length + 3 := by
        intro x hx; obtain ⟨h, _, rfl⟩ := List.mem_map.mp hx; exact (hone_h h).1.le
      have hle := List.sum_le_length_nsmul _ (6 * F.length + 3) hall
      simp only [List.length_map, List.length_finRange, smul_eq_mul] at hle
      have h7 : P * (6 * F.length + 3) + (P * (F.length + 4) + 7 * F.length + 7) =
          7 * (P + 1) * (F.length + 1) := by ring
      omega
    · intro cq hcq
      obtain ⟨h, _, hh⟩ := List.mem_flatMap.mp hcq
      exact (hone_h h).2.1 cq hh
    · dsimp only [leafPairs]
      rw [evalClausePairs_flatMap, ← Fin.sum_univ_def]
      exact Finset.sum_congr rfl fun h _ => (hone_h h).2.2
  -- 4. Concatenate `rootPairs ++ allLayerPairs ++ leafPairs` and telescope `0 .. n`
  let allPairs := rootPairs ++ (List.finRange n).flatMap layerPairs ++ leafPairs
  have hall_sum1 : evalClausePairs R allPairs = 1 := by
    dsimp only [allPairs]
    rw [evalClausePairs_append, evalClausePairs_append, hroot_spec.2.2, hleaf_spec.2.2,
      evalClausePairs_flatMap]
    have htel_layers : ∀ (t : Nat) (ht : t ≤ n),
        (((List.finRange t).map fun ℓRaw =>
          evalClausePairs R (layerPairs ⟨ℓRaw.val, lt_of_lt_of_le ℓRaw.isLt ht⟩)).sum) =
        (∑ h : Fin P, trNodePoly R α 0 h) -
        (∑ h : Fin P, trNodePoly R α ⟨t, Nat.lt_succ_of_le ht⟩ h) := by
      intro t; induction t with
      | zero =>
          intro _
          simp only [List.finRange_zero, List.map_nil, List.sum_nil]
          have : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
          rw [this, sub_self]
      | succ t ih =>
          intro ht
          rw [List.finRange_succ_last, List.map_append, List.sum_append]
          simp only [List.map_map, Function.comp_def, List.map_singleton, List.sum_singleton,
            Fin.val_castSucc, Fin.val_last]
          rw [ih (Nat.le_of_lt ht), (hlayer_spec ⟨t, ht⟩).2.2]
          ring
    have hmap_l : ((List.finRange n).map fun ℓ => evalClausePairs R (layerPairs ℓ)) =
        (List.finRange n).map fun ℓRaw =>
          evalClausePairs R (layerPairs ⟨ℓRaw.val, lt_of_lt_of_le ℓRaw.isLt (le_refl n)⟩) := rfl
    rw [hmap_l, htel_layers n (le_refl n)]
    dsimp only [ℓ_end]
    ring
  have hall_mem : ∀ cq ∈ allPairs,
      cq.1 ∈ baseTreeRefCNF F s ∧ polySize cq.2 ≤ 1 ∧ polyBdeg blockOf cq.2 ≤ 2 := by
    intro cq hcq
    rcases List.mem_append.mp hcq with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hroot_spec.2.1 cq h1
      · obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp h2
        exact (hlayer_spec ℓ).2.1 cq hℓ
    · exact hleaf_spec.2.1 cq h3
  have hall_len : 8 * allPairs.length + 1 ≤
      256 * (n + 1) ^ 2 * (P + 1) ^ 2 + 128 * (P + 1) * (F.length + 1) := by
    dsimp only [allPairs]
    simp only [List.length_append]
    have hfl_len : ((List.finRange n).flatMap layerPairs).length ≤
        n * (16 * (n + 1) * (P + 1) ^ 2) := by
      rw [List.length_flatMap]
      have hall_l : ∀ y ∈ (List.finRange n).map (fun ℓ => (layerPairs ℓ).length),
          y ≤ 16 * (n + 1) * (P + 1) ^ 2 := by
        intro y hy; obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hy; exact (hlayer_spec ℓ).1
      simpa [List.length_map] using List.sum_le_length_nsmul _ _ hall_l
    have hrl := hroot_spec.1
    have hll := hleaf_spec.1
    have ha : 8 * (P + 1) + 1 ≤ 256 * ((n + 1) * (P + 1) ^ 2) := by
      have hpos : 1 ≤ (n + 1) * (P + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      have hp_le : P + 1 ≤ (n + 1) * (P + 1) ^ 2 := by
        calc P + 1 = 1 * (P + 1) := (Nat.one_mul _).symm
          _ ≤ ((n + 1) * (P + 1)) * (P + 1) := Nat.mul_le_mul_right _ hpos
          _ = (n + 1) * (P + 1) ^ 2 := by ring
      have h1_le : 1 ≤ (n + 1) * (P + 1) ^ 2 := le_trans (by omega) hp_le
      omega
    have hb : 8 * (n * (16 * (n + 1) * (P + 1) ^ 2)) ≤ 256 * (n * (n + 1) * (P + 1) ^ 2) := by
      have : 8 * (n * (16 * (n + 1) * (P + 1) ^ 2)) = 128 * (n * (n + 1) * (P + 1) ^ 2) := by ring
      omega
    have hc : 8 * (7 * (P + 1) * (F.length + 1)) ≤ 128 * ((P + 1) * (F.length + 1)) := by
      have : 8 * (7 * (P + 1) * (F.length + 1)) = 56 * ((P + 1) * (F.length + 1)) := by ring
      omega
    have hcomb : 256 * ((n + 1) * (P + 1) ^ 2) + 256 * (n * (n + 1) * (P + 1) ^ 2) =
        256 * (n + 1) ^ 2 * (P + 1) ^ 2 := by ring
    have hc_eq : 128 * ((P + 1) * (F.length + 1)) = 128 * (P + 1) * (F.length + 1) := by ring
    omega
  obtain ⟨π, hsz, hbd_ax, hbd_bool⟩ :=
    axRefutation_of_clausePairs blockOf (baseTreeRefCNF F s)
      (baseTreeRefCNF_clause_width_le_three F s) allPairs hall_mem hall_sum1
  exact ⟨π, le_trans hsz hall_len, hbd_ax, hbd_bool⟩

/-- **YES-Case Polynomial-Size `NS` Refutation of `treeRefCNF` (`treeRef_sat_ns_poly_bound`):**
over any commutative ring `R`, if `F.eval α = true`, then `treeRefCNF F s` admits an explicit
`AlgNSRefutation R` of polynomial monomial size bounded purely in `(n, F.length, s)`. -/
theorem treeRef_sat_ns_poly_bound (R : Type) [CommRing R] {n : Nat} (F : CNF n) (s : Nat)
    {α : Fin n → Bool} (hsat : F.eval α = true) :
    ∃ π : AlgNSRefutation R ((treeRefCNF F s).map (clausePoly R)),
      π.size ≤ 16 * 3 * 4 ^ 3 * 3 ^ 6 *
        (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)) := by
  obtain ⟨π₀, hsz₀, hD_ax, hD_bool⟩ := baseTreeRef_sat_ns_ub R F s hsat
  obtain ⟨π', hsz'⟩ := ns_blockLift_poly_ub (treeRefBlockOf n F.length (max s 1))
    (baseTreeRefCNF F s) (baseTreeRefCNF_blockWidth_le_three F s) π₀ hD_ax hD_bool
  exact ⟨π', le_trans hsz' (Nat.mul_le_mul_left _ hsz₀)⟩

/-- **YES-Case Polynomial-Size `PCR` Refutation of `treeRefCNF` (`treeRef_sat_pcr_poly_bound`):**
over every commutative ring `R`, there exist universal constants `C, K` such that whenever `F` is
satisfiable, `treeRefCNF F s` admits a `PCRProof R` of monomial size bounded by
`C * ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +`
`cnfSize (treeRefCNF F s) + treeRefLiftedVars n F.length (max s 1) + 2) ^ K`. -/
theorem treeRef_sat_pcr_poly_bound (R : Type) [CommRing R] [Nontrivial R] :
    ∃ C K : Nat, ∀ {n : Nat} (F : CNF n) (s : Nat) {α : Fin n → Bool},
      F.eval α = true →
      ∃ π : PCRProof R (treeRefCNF F s),
        π.size ≤ C *
          ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
            BussFregePHP.cnfSize (treeRefCNF F s) +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ K := by
  obtain ⟨c_sim, k_sim, hsim⟩ := pcr_p_simulates_algNS R
  let K_lift := 16 * 3 * 4 ^ 3 * 3 ^ 6
  let C_ns := K_lift * 256 + 1
  refine ⟨c_sim * C_ns ^ k_sim, k_sim, fun {n} F s {α} hsat => ?_⟩
  obtain ⟨π_ns, hns_sz⟩ := treeRef_sat_ns_poly_bound R F s hsat
  obtain ⟨π_pcr, hpcr_sz⟩ := hsim π_ns
  refine ⟨π_pcr, le_trans hpcr_sz ?_⟩
  let Base := (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
    BussFregePHP.cnfSize (treeRefCNF F s) + treeRefLiftedVars n F.length (max s 1) + 2
  have h1 : π_ns.size + BussFregePHP.cnfSize (treeRefCNF F s) +
      treeRefLiftedVars n F.length (max s 1) + 2 ≤ C_ns * Base := by
    change π_ns.size ≤ K_lift *
      (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)) at hns_sz
    have hns_le : π_ns.size ≤ K_lift * 256 *
        ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1)) := by
      refine le_trans hns_sz ?_
      have hid : K_lift *
            (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)) +
          K_lift * 128 * (max s 1 + 1) * (F.length + 1) =
          K_lift * 256 *
            ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1)) := by ring
      omega
    have hmul_split : C_ns * Base = K_lift * 256 * Base + Base := by
      dsimp only [C_ns]; rw [Nat.add_mul, Nat.one_mul]
    rw [hmul_split]
    have hsub : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) ≤ Base := by
      dsimp only [Base]; omega
    have := Nat.mul_le_mul_left (K_lift * 256) hsub
    dsimp only [Base]; omega
  calc c_sim * (π_ns.size + BussFregePHP.cnfSize (treeRefCNF F s) +
        treeRefLiftedVars n F.length (max s 1) + 2) ^ k_sim
      ≤ c_sim * (C_ns * Base) ^ k_sim :=
        Nat.mul_le_mul_left c_sim (Nat.pow_le_pow_left h1 k_sim)
    _ = c_sim * C_ns ^ k_sim * Base ^ k_sim := by rw [Nat.mul_pow, ← Nat.mul_assoc]

/-- **YES-Case Polynomial-Length `nsF2Verifier` Witness (`treeRef_sat_nsF2_witness`):**
when `F.eval α = true`, `nsF2Verifier` accepts `encodeFormula (treeRefCNF F s).toFormula` with a
proof word of polynomial length. -/
theorem treeRef_sat_nsF2_witness :
    ∃ C K : Nat, ∀ {n : Nat} (F : CNF n) (s : Nat) {α : Fin n → Bool},
      F.eval α = true →
      ∃ pf : BWord,
        pf.length ≤ C *
          ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
            (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ K ∧
        nsF2Verifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pf = true := by
  let K_lift := 16 * (2 + 1) * 4 ^ 3 * 3 ^ (2 + 3 + 1)
  let C_in := K_lift * 256 + 1
  let W_out := 2048 * (3 + 3 + 1) * 2 ^ (3 + 3)
  refine ⟨W_out * C_in ^ 3, 3, fun {n} F s {α} hsat => ?_⟩
  obtain ⟨π₀, hsz₀, hD_ax, hD_bool⟩ := baseTreeRef_sat_ns_ub (ZMod 2) F s hsat
  obtain ⟨pf, hpf_len, hpf_acc⟩ := nsF2_blockLift_poly_witness
    (treeRefBlockOf n F.length (max s 1)) (baseTreeRefCNF F s)
    (baseTreeRefCNF_blockWidth_le_three F s) (baseTreeRefCNF_clause_width_le_three F s)
    π₀ hD_ax hD_bool
  refine ⟨pf, le_trans hpf_len ?_, hpf_acc⟩
  let Base := (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
    (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2
  have hin : K_lift * π₀.size +
      (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2 ≤
      C_in * Base := by
    have h1 : K_lift * π₀.size ≤
        K_lift * 256 * ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1)) := by
      refine le_trans (Nat.mul_le_mul_left _ hsz₀) ?_
      have hid : K_lift *
            (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)) +
          K_lift * 128 * (max s 1 + 1) * (F.length + 1) =
          K_lift * 256 *
            ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1)) := by ring
      omega
    have hsplit : C_in * Base = K_lift * 256 * Base + Base := by
      dsimp only [C_in]; rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit]
    have hsub : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) ≤ Base := by
      dsimp only [Base]; omega
    have := Nat.mul_le_mul_left (K_lift * 256) hsub
    dsimp only [Base]; omega
  change W_out * (K_lift * π₀.size + (encodeCNFW (treeRefCNF F s)).length +
      treeRefLiftedVars n F.length (max s 1) + 2) ^ 3 ≤ _
  calc W_out * (K_lift * π₀.size + (encodeCNFW (treeRefCNF F s)).length +
          treeRefLiftedVars n F.length (max s 1) + 2) ^ 3
      ≤ W_out * (C_in * Base) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hin 3)
    _ = W_out * C_in ^ 3 * Base ^ 3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]

/-- **YES-Case Polynomial-Length `pcrF2Verifier` Witness (`treeRef_sat_pcrF2_witness`):**
when `F.eval α = true`, `pcrF2Verifier` accepts `encodeFormula (treeRefCNF F s).toFormula` with a
proof word of polynomial length. -/
theorem treeRef_sat_pcrF2_witness :
    ∃ C K : Nat, ∀ {n : Nat} (F : CNF n) (s : Nat) {α : Fin n → Bool},
      F.eval α = true →
      ∃ pf : BWord,
        pf.length ≤ C *
          ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
            BussFregePHP.cnfSize (treeRefCNF F s) +
            (encodeCNFW (treeRefCNF F s)).length +
            treeRefLiftedVars n F.length (max s 1) + 2) ^ K ∧
        pcrF2Verifier.accepts (encodeFormula (treeRefCNF F s).toFormula) pf = true := by
  obtain ⟨Cp, Kp, hpcr⟩ := pcrF2_blockLift_poly_witness
  let K_lift := 16 * (2 + 1) * 4 ^ 3 * 3 ^ (2 + 3 + 1)
  let C_in := K_lift * 256 + 1
  refine ⟨Cp * C_in ^ Kp, Kp, fun {n} F s {α} hsat => ?_⟩
  obtain ⟨π₀, hsz₀, hD_ax, hD_bool⟩ := baseTreeRef_sat_ns_ub (ZMod 2) F s hsat
  obtain ⟨pf, hpf_len, hpf_acc⟩ := hpcr (treeRefBlockOf n F.length (max s 1))
    (baseTreeRefCNF F s) (baseTreeRefCNF_blockWidth_le_three F s) π₀ hD_ax hD_bool
  refine ⟨pf, le_trans hpf_len ?_, hpf_acc⟩
  let Base := (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) +
    BussFregePHP.cnfSize (treeRefCNF F s) +
    (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2
  have hin : K_lift * π₀.size +
      BussFregePHP.cnfSize (treeRefCNF F s) +
      (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2 ≤
      C_in * Base := by
    have h1 : K_lift * π₀.size ≤
        K_lift * 256 * ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1)) := by
      refine le_trans (Nat.mul_le_mul_left _ hsz₀) ?_
      have hid : K_lift *
            (256 * (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + 128 * (max s 1 + 1) * (F.length + 1)) +
          K_lift * 128 * (max s 1 + 1) * (F.length + 1) =
          K_lift * 256 *
            ((n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1)) := by ring
      omega
    have hsplit : C_in * Base = K_lift * 256 * Base + Base := by
      dsimp only [C_in]; rw [Nat.add_mul, Nat.one_mul]
    rw [hsplit]
    have hsub : (n + 1) ^ 2 * (max s 1 + 1) ^ 2 + (max s 1 + 1) * (F.length + 1) ≤ Base := by
      dsimp only [Base]; omega
    have := Nat.mul_le_mul_left (K_lift * 256) hsub
    dsimp only [Base]; omega
  change Cp * (K_lift * π₀.size + BussFregePHP.cnfSize (treeRefCNF F s) +
      (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2) ^ Kp ≤ _
  calc Cp * (K_lift * π₀.size + BussFregePHP.cnfSize (treeRefCNF F s) +
          (encodeCNFW (treeRefCNF F s)).length + treeRefLiftedVars n F.length (max s 1) + 2) ^ Kp
      ≤ Cp * (C_in * Base) ^ Kp := Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hin Kp)
    _ = Cp * C_in ^ Kp * Base ^ Kp := by rw [Nat.mul_pow, ← Nat.mul_assoc]

end PNP.TreeRefAndBlockDegreeLB
