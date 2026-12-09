/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20ExtendedBPCore
import PNP.BDK20Depth1LKSimTheorem
import PNP.FregeTreeAndLogDepthEquiv
import PNP.BDK20LKFregeEquiv

/-!
# Buss–Das–Knop (2020): `eLDT ≤_p LK / Frege` (Thm 6.1) & `LK / Frege ≤_{qp} eLNDT` (Thm 6.2)

This module formalizes Section 6 of Sam Buss, Anupam Das, and Alexander Knop (*CSL 2020*,
LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`) and connects the extended
branching-program sequent calculi `eLDT` and `eLNDT` directly to both unrestricted Gentzen `LK`
(`lkCNFSystem`) and live DAG Frege (`dagFregeCNFSystem` from `PNP.FregeTreeAndLogDepthEquiv`):

1. **Section 1 — Theorem 6.1 (`eLDT` polynomially simulates `LK`):**
   - Linear-size two-exit branching-program compiler `bpCompile` (`Φ(A, F, T)`) compiling any
     unbalanced `BDKLKForm n` into `≤ |A|` extension definitions of RHS size `3` (`BPCompiles`),
   - Cut-free linear-size monotonicity and context induction (`bp_mono_ctx`, `bp_upper_bound`,
     `bp_lower_bound`), yielding polynomial-size `eLDT` simulations of all `LK` rules and the
     CNF bridge `dtDisj C ⟹ Φ(clauseToBDKLK C, 0, 1)`,
   - **`eLDT_p_simulates_lk : PSimulates eLDTCNFSystem lkCNFSystem`** and
     `eLNDT_p_simulates_lk : PSimulates eLNDTCNFSystem lkCNFSystem`.
2. **Section 2 — `LK ≡_p DAGFrege` Bridge & Simulation Composition:**
   - Bidirectional polynomial equivalence between `lkCNFSystem` and live `dagFregeCNFSystem`
     (`lk_p_simulates_dagFrege`, `dagFrege_p_simulates_lk`),
   - General transitivity and composition lemmas for `PSimulates` and `QPSimulates`,
   - **`eLDT_p_simulates_dagFrege : PSimulates eLDTCNFSystem dagFregeCNFSystem`** and
     `eLNDT_p_simulates_dagFrege : PSimulates eLNDTCNFSystem dagFregeCNFSystem`.
3. **Section 3 — Theorem 6.2 (`LK` & `Frege` quasipolynomially simulate `eLNDT`):**
   - Topological rank-ordered subformula DAG extraction `buildSubDAG` and dyadic
     interval-bisection reachability encoding `dyReach` (Savitch / Buss 2015 / BDK20 §6.2 Eq. (22))
     of quasipolynomial size `|π|^{O(log |π|)}`,
   - Constructive `TreeBDKLK` derivations of both directions of the midpoint-reachability recurrence
     (`lk_dyReach_step_intro`, `lk_dyReach_step_elim`) and all `eLNDT` rules,
   - **`lk_qp_simulates_eLNDT : QPSimulates lkCNFSystem eLNDTCNFSystem`**,
     `lk_qp_simulates_eLDT`, **`dagFrege_qp_simulates_eLNDT`**, and `dagFrege_qp_simulates_eLDT`.
4. **Section 4 — Master Synthesis:**
   - `bdk20_extended_bp_frege_synthesis` uniting all Section 5 and Section 6 results.

## Literature Reference

- S. Buss, A. Das, & A. Knop, *Proof Complexity of Systems of (Non-Deterministic) Decision Trees
  and Branching Programs*, *28th EACSL Annual Conference on Computer Science Logic (CSL 2020)*,
  LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`.
-/

set_option autoImplicit false

namespace PNP.BDK20ExtendedBPFregeSimulation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates length_lt_cnfSize)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono)
open PNP.KrajicekRLogWPHPUpperBounds (QPSimulates qpsimulates_of_psimulates)
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BDK20DecisionTreeSequentCore
open PNP.BDK20Depth1LKSimTheorem
open PNP.BDK20ExtendedBPCore
open PNP.BDK20LKFregeEquiv

/-! ## Section 1: Theorem 6.1 — Polynomial Simulation `eLDT` of `LK` -/

/-- Linear-size two-exit branching-program compiler `Φ(A, F, T)` (Buss–Das–Knop §6.1): given
existing acyclic extension definitions `defs`, a `BDKLKForm n`, and size-1 false/true exit targets
`F, T`, appends `≤ A.size` extension definitions of size `3` and returns a size-1 root formula. -/
def bpCompile {n : Nat} (defs : List (EDTForm n)) :
    BDKLKForm n → EDTForm n → EDTForm n → List (EDTForm n) × EDTForm n
  | .const false, F, _ => (defs, F)
  | .const true, _, T => (defs, T)
  | .atom p, F, T => (defs ++ [.ite F p T], .ext defs.length)
  | .and A B, F, T =>
      let p1 := bpCompile defs B F T
      bpCompile p1.1 A F p1.2
  | .or A B, F, T =>
      let p1 := bpCompile defs B F T
      bpCompile p1.1 A p1.2 T

/-- Structural compilation witness `BPCompiles env A F T r` asserting that `r` is a valid two-exit
branching-program compilation of `A` with false exit `F` and true exit `T` inside `env`. -/
inductive BPCompiles {n : Nat} (env : EDTExtEnv n) :
    BDKLKForm n → EDTForm n → EDTForm n → EDTForm n → Prop where
  | constFalse (F T : EDTForm n) : BPCompiles env (.const false) F T F
  | constTrue (F T : EDTForm n) : BPCompiles env (.const true) F T T
  | atom (p : Lit n) (F T : EDTForm n) (k : Nat) (hdef : env.defs[k]? = some (.ite F p T)) :
      BPCompiles env (.atom p) F T (.ext k)
  | and (A B : BDKLKForm n) (F T rB rAB : EDTForm n)
      (hB : BPCompiles env B F T rB) (hA : BPCompiles env A F rB rAB) :
      BPCompiles env (.and A B) F T rAB
  | or (A B : BDKLKForm n) (F T rB rAB : EDTForm n)
      (hB : BPCompiles env B F T rB) (hA : BPCompiles env A rB T rAB) :
      BPCompiles env (.or A B) F T rAB

/-- `BPCompiles` is preserved when extending `env.defs` on the right. -/
theorem BPCompiles.mono {n : Nat} {env env' : EDTExtEnv n} {A : BDKLKForm n}
    {F T r : EDTForm n} (hpre : ∀ (i : Nat) (D : EDTForm n), env.defs[i]? = some D → env'.defs[i]? = some D)
    (h : BPCompiles env A F T r) : BPCompiles env' A F T r := by
  induction h with
  | constFalse F T => exact .constFalse F T
  | constTrue F T => exact .constTrue F T
  | atom p F T k hdef => exact .atom p F T k (hpre k _ hdef)
  | and A B F T rB rAB _ _ ihB ihA => exact .and A B F T rB rAB ihB ihA
  | or A B F T rB rAB _ _ ihB ihA => exact .or A B F T rB rAB ihB ihA

/-- Every compiled root under `BPCompiles` has syntactic size `1` whenever `F` and `T` do. -/
theorem BPCompiles.root_size_eq_one {n : Nat} {env : EDTExtEnv n} {A : BDKLKForm n}
    {F T r : EDTForm n} (h : BPCompiles env A F T r) (hF : F.size = 1) (hT : T.size = 1) :
    r.size = 1 := by
  induction h with
  | constFalse _ _ => exact hF
  | constTrue _ _ => exact hT
  | atom _ _ _ _ _ => rfl
  | and _ _ _ _ _ _ _ _ ihB ihA => exact ihA hF (ihB hF hT)
  | or _ _ _ _ _ _ _ _ ihB ihA => exact ihA (ihB hF hT) hT

/-- Exact semantic specification of `BPCompiles env A F T r`: `r` evaluates to `T` when `A` is
true and to `F` when `A` is false. -/
theorem BPCompiles.eval_eq {n : Nat} {env : EDTExtEnv n} {A : BDKLKForm n}
    {F T r : EDTForm n} (h : BPCompiles env A F T r) (α : Assignment n) :
    r.eval env α = if A.eval α then T.eval env α else F.eval env α := by
  induction h with
  | constFalse _ _ => rfl
  | constTrue _ _ => rfl
  | atom p F T k hdef =>
      rw [EDTForm.eval_ext_eq env α hdef]
      dsimp only [EDTForm.eval, EDTForm.evalWith, BDKLKForm.eval]; rfl
  | and A B F T rB rAB _ _ ihB ihA =>
      rw [ihA, ihB]; dsimp only [BDKLKForm.eval]
      rcases Bool.eq_false_or_eq_true (A.eval α) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (B.eval α) with h2 | h2 <;> simp [h1, h2]
  | or A B F T rB rAB _ _ ihB ihA =>
      rw [ihA, ihB]; dsimp only [BDKLKForm.eval]
      rcases Bool.eq_false_or_eq_true (A.eval α) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (B.eval α) with h2 | h2 <;> simp [h1, h2]

private theorem acyclicEDTDefs_append_one {n : Nat} {defs : List (EDTForm n)} {D : EDTForm n}
    (hac : acyclicEDTDefs defs = true) (hD : D.extVarsLt defs.length = true) :
    acyclicEDTDefs (defs ++ [D]) = true := by
  rw [acyclicEDTDefs_iff] at hac ⊢
  intro i X hX
  by_cases hi : i < defs.length
  · rw [List.getElem?_append_left hi] at hX; exact hac i X hX
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at hX
    cases hk : i - defs.length with
    | zero => simp [hk] at hX; subst hX; rwa [show i = defs.length by omega]
    | succ _ => simp [hk] at hX

/-- Full specification of `bpCompile`: prefix extension, acyclicity, linear size (`+ 4 * A.size`),
unit root size, extension-variable bound, and `BPCompiles` witness. -/
theorem bpCompile_spec {n : Nat} :
    ∀ (A : BDKLKForm n) (defs : List (EDTForm n)) (F T : EDTForm n),
      acyclicEDTDefs defs = true → F.extVarsLt defs.length = true →
      T.extVarsLt defs.length = true → F.size = 1 → T.size = 1 →
      let p := bpCompile defs A F T
      (∃ extra, p.1 = defs ++ extra) ∧
      ∃ (hac : acyclicEDTDefs p.1 = true),
        p.2.extVarsLt p.1.length = true ∧
        p.2.size = 1 ∧
        (p.1.map (fun D => D.size + 1)).sum ≤ (defs.map (fun D => D.size + 1)).sum + 4 * A.size ∧
        BPCompiles ⟨p.1, hac⟩ A F T p.2 := by
  intro A; induction A with
  | const b =>
      intro defs F T hac hF hT hFs hTs
      cases b
      · exact ⟨⟨[], by simp [bpCompile]⟩, hac, hF, hFs, by simp [bpCompile], .constFalse F T⟩
      · exact ⟨⟨[], by simp [bpCompile]⟩, hac, hT, hTs, by simp [bpCompile], .constTrue F T⟩
  | atom p =>
      intro defs F T hac hF hT hFs hTs
      dsimp only [bpCompile]
      have hite : (EDTForm.ite F p T).extVarsLt defs.length = true := by
        simp [EDTForm.extVarsLt, hF, hT]
      have hac' := acyclicEDTDefs_append_one hac hite
      have hget : getElem? (defs ++ [EDTForm.ite F p T]) defs.length = some (.ite F p T) := by
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      refine ⟨⟨[.ite F p T], rfl⟩, hac', by simp [EDTForm.extVarsLt], rfl, ?_,
        .atom p F T defs.length hget⟩
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        EDTForm.size, BDKLKForm.size, hFs, hTs]; omega
  | and A B ihA ihB =>
      intro defs F T hac hF hT hFs hTs
      dsimp only [bpCompile]
      obtain ⟨⟨ex1, h1⟩, hac1, hlt1, hsz1, hsum1, hbc1⟩ := ihB defs F T hac hF hT hFs hTs
      set defs1 := (bpCompile defs B F T).1; set rB := (bpCompile defs B F T).2
      have hF1 : F.extVarsLt defs1.length = true := F.extVarsLt_mono (by rw [h1]; simp) hF
      obtain ⟨⟨ex2, h2⟩, hac2, hlt2, hsz2, hsum2, hbc2⟩ := ihA defs1 F rB hac1 hF1 hlt1 hFs hsz1
      set defs2 := (bpCompile defs1 A F rB).1; set rAB := (bpCompile defs1 A F rB).2
      have hpre : ∀ (i : Nat) (D : EDTForm n), defs1[i]? = some D → defs2[i]? = some D := by
        intro i D hi; rw [h2]; exact getElem?_append_left_some hi
      refine ⟨⟨ex1 ++ ex2, by change defs2 = defs ++ (ex1 ++ ex2); rw [h2, h1, List.append_assoc]⟩,
        hac2, hlt2, hsz2, ?_, .and A B F T rB rAB (hbc1.mono hpre) hbc2⟩
      change (List.map (fun D => D.size + 1) defs2).sum ≤ _
      simp only [BDKLKForm.size]; omega
  | or A B ihA ihB =>
      intro defs F T hac hF hT hFs hTs
      dsimp only [bpCompile]
      obtain ⟨⟨ex1, h1⟩, hac1, hlt1, hsz1, hsum1, hbc1⟩ := ihB defs F T hac hF hT hFs hTs
      set defs1 := (bpCompile defs B F T).1; set rB := (bpCompile defs B F T).2
      have hT1 : T.extVarsLt defs1.length = true := T.extVarsLt_mono (by rw [h1]; simp) hT
      obtain ⟨⟨ex2, h2⟩, hac2, hlt2, hsz2, hsum2, hbc2⟩ := ihA defs1 rB T hac1 hlt1 hT1 hsz1 hTs
      set defs2 := (bpCompile defs1 A rB T).1; set rAB := (bpCompile defs1 A rB T).2
      have hpre : ∀ (i : Nat) (D : EDTForm n), defs1[i]? = some D → defs2[i]? = some D := by
        intro i D hi; rw [h2]; exact getElem?_append_left_some hi
      refine ⟨⟨ex1 ++ ex2, by change defs2 = defs ++ (ex1 ++ ex2); rw [h2, h1, List.append_assoc]⟩,
        hac2, hlt2, hsz2, ?_, .or A B F T rB rAB (hbc1.mono hpre) hbc2⟩
      change (List.map (fun D => D.size + 1) defs2).sum ≤ _
      simp only [BDKLKForm.size]; omega

private theorem bp_bin_arith (c a b w : Nat) :
    c * (a + b + 1) * w = c * a * w + c * b * w + c * w := by ring

/-- **Cut-Free Linear-Size Branching-Program Monotonicity & Context Induction (`bp_mono_ctx`):**
Given two compilations `r₁` of `A` with exits `(F₁, T₁)` and `r₂` of `A` with exits `(F₂, T₂)`
(all exits of size `1`), together with derived lines `F₁, Γ ⟹ F₂, Δ` and `T₁, Γ ⟹ T₂, Δ`, derives
`r₁, Γ ⟹ r₂, Δ` cut-free in `≤ 9 * A.size * (∑ Γ + ∑ Δ + 12)` total symbols. -/
theorem bp_mono_ctx {n : Nat} {env : EDTExtEnv n} :
    ∀ {A : BDKLKForm n} {F₁ T₁ r₁ F₂ T₂ r₂ : EDTForm n},
      BPCompiles env A F₁ T₁ r₁ → BPCompiles env A F₂ T₂ r₂ →
      F₁.size = 1 → T₁.size = 1 → F₂.size = 1 → T₂.size = 1 →
      ∀ (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env) (iF iT : Nat),
        b.cutFree = true →
        b.seqAt iF = some ⟨F₁ :: Γ, F₂ :: Δ⟩ → b.seqAt iT = some ⟨T₁ :: Γ, T₂ :: Δ⟩ →
        ∃ (b' : ELDTBuf n env) (idx : Nat),
          (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
          b'.seqAt idx = some ⟨r₁ :: Γ, r₂ :: Δ⟩ ∧
          b'.size ≤ b.size + 9 * A.size *
            ((Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 12) := by
  intro A; induction A with
  | const c =>
      intro F₁ T₁ r₁ F₂ T₂ r₂ h1 h2 _ _ _ _ Γ Δ b iF iT hcf hF hT
      cases c <;> cases h1 <;> cases h2
      · exact ⟨b, iF, fun _ _ h => h, hcf, hF, Nat.le_add_right _ _⟩
      · exact ⟨b, iT, fun _ _ h => h, hcf, hT, Nat.le_add_right _ _⟩
  | atom p =>
      intro F₁ T₁ r₁ F₂ T₂ r₂ h1 h2 hF1 hT1 hF2 hT2 Γ Δ b iF iT hcf hF hT
      cases h1 with | atom _ _ _ k₁ hd₁ => cases h2 with | atom _ _ _ k₂ hd₂ =>
      obtain ⟨b1, jF, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_struct b iF _
        ⟨F₁ :: Γ, F₂ :: .atom p :: Δ⟩ hF hcf (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
      obtain ⟨b2, jT, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_struct b1 iT _
        ⟨T₁ :: .atom p :: Γ, T₂ :: Δ⟩ (h1o _ _ hT) h1c
        (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
      obtain ⟨b3, jI, h3o, h3c, h3s, h3z⟩ :=
        eldtBuf_ite_cong b2 F₁ T₁ F₂ T₂ p Γ Δ jF jT (h2o _ _ h1s) h2s h2c
      obtain ⟨b4, idx, h4o, h4c, h4s, h4z⟩ := eldtBuf_ext_lr b3 k₁ k₂ (.ite F₁ p T₁)
        (.ite F₂ p T₂) Γ Δ jI hd₁ hd₂ h3s h3c
      refine ⟨b4, idx, fun k S hk => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk))), h4c, h4s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size, BDKLKForm.size,
        hF1, hT1, hF2, hT2] at h1z h2z h3z h4z ⊢; omega
  | and A B ihA ihB =>
      intro F₁ T₁ r₁ F₂ T₂ r₂ h1 h2 hF1 hT1 hF2 hT2 Γ Δ b iF iT hcf hF hT
      cases h1 with | and _ _ _ _ rB₁ _ hB₁ hA₁ => cases h2 with | and _ _ _ _ rB₂ _ hB₂ hA₂ =>
      obtain ⟨b1, iB, h1o, h1c, h1s, h1z⟩ := ihB hB₁ hB₂ hF1 hT1 hF2 hT2 Γ Δ b iF iT hcf hF hT
      obtain ⟨b2, idx, h2o, h2c, h2s, h2z⟩ := ihA hA₁ hA₂ hF1 (hB₁.root_size_eq_one hF1 hT1)
        hF2 (hB₂.root_size_eq_one hF2 hT2) Γ Δ b1 iF iB h1c (h1o _ _ hF) h1s
      refine ⟨b2, idx, fun k S hk => h2o _ _ (h1o _ _ hk), h2c, h2s, ?_⟩
      simp only [BDKLKForm.size, bp_bin_arith]; omega
  | or A B ihA ihB =>
      intro F₁ T₁ r₁ F₂ T₂ r₂ h1 h2 hF1 hT1 hF2 hT2 Γ Δ b iF iT hcf hF hT
      cases h1 with | or _ _ _ _ rB₁ _ hB₁ hA₁ => cases h2 with | or _ _ _ _ rB₂ _ hB₂ hA₂ =>
      obtain ⟨b1, iB, h1o, h1c, h1s, h1z⟩ := ihB hB₁ hB₂ hF1 hT1 hF2 hT2 Γ Δ b iF iT hcf hF hT
      obtain ⟨b2, idx, h2o, h2c, h2s, h2z⟩ := ihA hA₁ hA₂ (hB₁.root_size_eq_one hF1 hT1) hT1
        (hB₂.root_size_eq_one hF2 hT2) hT2 Γ Δ b1 iB iT h1c h1s (h1o _ _ hT)
      refine ⟨b2, idx, fun k S hk => h2o _ _ (h1o _ _ hk), h2c, h2s, ?_⟩
      simp only [BDKLKForm.size, bp_bin_arith]; omega

/-- Cut-free linear-size upper-bound elimination for `BPCompiles`: if `F, Γ ⟹ X, Δ` and
`T, Γ ⟹ X, Δ`, then `r, Γ ⟹ X, Δ`. -/
theorem bp_upper_bound {n : Nat} {env : EDTExtEnv n} :
    ∀ {A : BDKLKForm n} {F T r : EDTForm n}, BPCompiles env A F T r →
      F.size = 1 → T.size = 1 →
      ∀ (X : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env) (iF iT : Nat),
        b.cutFree = true →
        b.seqAt iF = some ⟨F :: Γ, X :: Δ⟩ → b.seqAt iT = some ⟨T :: Γ, X :: Δ⟩ →
        ∃ (b' : ELDTBuf n env) (idx : Nat),
          (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
          b'.seqAt idx = some ⟨r :: Γ, X :: Δ⟩ ∧
          b'.size ≤ b.size + 4 * A.size *
            (X.size + (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 6) := by
  intro A; induction A with
  | const c =>
      intro F T r h _ _ X Γ Δ b iF iT hcf hF hT
      cases c <;> cases h
      · exact ⟨b, iF, fun _ _ h => h, hcf, hF, Nat.le_add_right _ _⟩
      · exact ⟨b, iT, fun _ _ h => h, hcf, hT, Nat.le_add_right _ _⟩
  | atom p =>
      intro F T r h hFs hTs X Γ Δ b iF iT hcf hF hT
      cases h with | atom _ _ _ k hdef =>
      obtain ⟨b1, jF, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_struct b iF _
        ⟨F :: Γ, .atom p :: X :: Δ⟩ hF hcf (fun _ h => h) (fun Y hY => List.mem_cons_of_mem _ hY)
      obtain ⟨b2, jT, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_struct b1 iT _
        ⟨.atom p :: T :: Γ, X :: Δ⟩ (h1o _ _ hT) h1c
        (fun Z hZ => List.mem_cons_of_mem _ hZ) (fun _ h => h)
      obtain ⟨b3, jD, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decL b2 jF jT F T p _ _
        ⟨.ite F p T :: Γ, X :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self
        (fun Z hZ => by simp only [List.mem_cons] at hZ ⊢; tauto)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
        (fun Z hZ => by simp only [List.mem_cons] at hZ ⊢; tauto) (fun _ h => h)
      obtain ⟨b4, idx, h4o, h4c, h4s, h4z⟩ := eldtBuf_push_extL b3 jD k (.ite F p T) _
        ⟨.ext k :: Γ, X :: Δ⟩ h3s hdef h3c List.mem_cons_self
        (fun Z hZ => by simp only [List.mem_cons] at hZ ⊢; tauto) (fun _ h => h)
      refine ⟨b4, idx, fun m S hm => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm))), h4c, h4s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size, BDKLKForm.size,
        hFs, hTs] at h1z h2z h3z h4z ⊢; omega
  | and A B ihA ihB =>
      intro F T r h hFs hTs X Γ Δ b iF iT hcf hF hT
      cases h with | and _ _ _ _ rB _ hB hA =>
      obtain ⟨b1, iB, h1o, h1c, h1s, h1z⟩ := ihB hB hFs hTs X Γ Δ b iF iT hcf hF hT
      obtain ⟨b2, idx, h2o, h2c, h2s, h2z⟩ :=
        ihA hA hFs (hB.root_size_eq_one hFs hTs) X Γ Δ b1 iF iB h1c (h1o _ _ hF) h1s
      refine ⟨b2, idx, fun m S hm => h2o _ _ (h1o _ _ hm), h2c, h2s, ?_⟩
      simp only [BDKLKForm.size, bp_bin_arith]; omega
  | or A B ihA ihB =>
      intro F T r h hFs hTs X Γ Δ b iF iT hcf hF hT
      cases h with | or _ _ _ _ rB _ hB hA =>
      obtain ⟨b1, iB, h1o, h1c, h1s, h1z⟩ := ihB hB hFs hTs X Γ Δ b iF iT hcf hF hT
      obtain ⟨b2, idx, h2o, h2c, h2s, h2z⟩ :=
        ihA hA (hB.root_size_eq_one hFs hTs) hTs X Γ Δ b1 iB iT h1c h1s (h1o _ _ hT)
      refine ⟨b2, idx, fun m S hm => h2o _ _ (h1o _ _ hm), h2c, h2s, ?_⟩
      simp only [BDKLKForm.size, bp_bin_arith]; omega

/-- Cut-free linear-size lower-bound introduction for `BPCompiles`: if `X, Γ ⟹ F, Δ` and
`X, Γ ⟹ T, Δ`, then `X, Γ ⟹ r, Δ`. -/
theorem bp_lower_bound {n : Nat} {env : EDTExtEnv n} :
    ∀ {A : BDKLKForm n} {F T r : EDTForm n}, BPCompiles env A F T r →
      F.size = 1 → T.size = 1 →
      ∀ (X : EDTForm n) (Γ Δ : List (EDTForm n)) (b : ELDTBuf n env) (iF iT : Nat),
        b.cutFree = true →
        b.seqAt iF = some ⟨X :: Γ, F :: Δ⟩ → b.seqAt iT = some ⟨X :: Γ, T :: Δ⟩ →
        ∃ (b' : ELDTBuf n env) (idx : Nat),
          (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
          b'.seqAt idx = some ⟨X :: Γ, r :: Δ⟩ ∧
          b'.size ≤ b.size + 4 * A.size *
            (X.size + (Γ.map EDTForm.size).sum + (Δ.map EDTForm.size).sum + 6) := by
  intro A; induction A with
  | const c =>
      intro F T r h _ _ X Γ Δ b iF iT hcf hF hT
      cases c <;> cases h
      · exact ⟨b, iF, fun _ _ h => h, hcf, hF, Nat.le_add_right _ _⟩
      · exact ⟨b, iT, fun _ _ h => h, hcf, hT, Nat.le_add_right _ _⟩
  | atom p =>
      intro F T r h hFs hTs X Γ Δ b iF iT hcf hF hT
      cases h with | atom _ _ _ k hdef =>
      obtain ⟨b1, jF, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_struct b iF _
        ⟨X :: Γ, F :: .atom p :: Δ⟩ hF hcf (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
      obtain ⟨b2, jT, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_struct b1 iT _
        ⟨.atom p :: X :: Γ, T :: Δ⟩ (h1o _ _ hT) h1c
        (fun Z hZ => List.mem_cons_of_mem _ hZ) (fun _ h => h)
      obtain ⟨b3, jD, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decR b2 jF jT F T p _ _
        ⟨X :: Γ, .ite F p T :: Δ⟩ (h2o _ _ h1s) h2s h2c List.mem_cons_self (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
        (fun Z hZ => by simp only [List.mem_cons] at hZ ⊢; tauto)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
      obtain ⟨b4, idx, h4o, h4c, h4s, h4z⟩ := eldtBuf_push_extR b3 jD k (.ite F p T) _
        ⟨X :: Γ, .ext k :: Δ⟩ h3s hdef h3c List.mem_cons_self (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
      refine ⟨b4, idx, fun m S hm => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm))), h4c, h4s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, EDTForm.size, BDKLKForm.size,
        hFs, hTs] at h1z h2z h3z h4z ⊢; omega
  | and A B ihA ihB =>
      intro F T r h hFs hTs X Γ Δ b iF iT hcf hF hT
      cases h with | and _ _ _ _ rB _ hB hA =>
      obtain ⟨b1, iB, h1o, h1c, h1s, h1z⟩ := ihB hB hFs hTs X Γ Δ b iF iT hcf hF hT
      obtain ⟨b2, idx, h2o, h2c, h2s, h2z⟩ :=
        ihA hA hFs (hB.root_size_eq_one hFs hTs) X Γ Δ b1 iF iB h1c (h1o _ _ hF) h1s
      refine ⟨b2, idx, fun m S hm => h2o _ _ (h1o _ _ hm), h2c, h2s, ?_⟩
      simp only [BDKLKForm.size, bp_bin_arith]; omega
  | or A B ihA ihB =>
      intro F T r h hFs hTs X Γ Δ b iF iT hcf hF hT
      cases h with | or _ _ _ _ rB _ hB hA =>
      obtain ⟨b1, iB, h1o, h1c, h1s, h1z⟩ := ihB hB hFs hTs X Γ Δ b iF iT hcf hF hT
      obtain ⟨b2, idx, h2o, h2c, h2s, h2z⟩ :=
        ihA hA (hB.root_size_eq_one hFs hTs) hTs X Γ Δ b1 iB iT h1c h1s (h1o _ _ hT)
      refine ⟨b2, idx, fun m S hm => h2o _ _ (h1o _ _ hm), h2c, h2s, ?_⟩
      simp only [BDKLKForm.size, bp_bin_arith]; omega

private theorem bp_mono_01 {n : Nat} {env : EDTExtEnv n} {A : BDKLKForm n} {r₁ r₂ : EDTForm n}
    (h1 : BPCompiles env A (.const false) (.const true) r₁)
    (h2 : BPCompiles env A (.const false) (.const true) r₂)
    (b : ELDTBuf n env) (hcf : b.cutFree = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
      b'.seqAt idx = some ⟨[r₁], [r₂]⟩ ∧ b'.size ≤ b.size + 108 * A.size + 6 := by
  obtain ⟨b1, jF, h1o, h1c, h1s, h1z⟩ :=
    eldtBuf_push_axFalse b ⟨[.const false], [.const false]⟩ List.mem_cons_self hcf
  obtain ⟨b2, jT, h2o, h2c, h2s, h2z⟩ :=
    eldtBuf_push_axTrue b1 ⟨[.const true], [.const true]⟩ List.mem_cons_self h1c
  obtain ⟨b3, idx, h3o, h3c, h3s, h3z⟩ :=
    bp_mono_ctx h1 h2 rfl rfl rfl rfl [] [] b2 jF jT h2c (h2o _ _ h1s) h2s
  refine ⟨b3, idx, fun k S hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3c, h3s, ?_⟩
  simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, EDTForm.size] at h1z h2z h3z; omega

/-- All six cut-free linear-size `LK` connective gadgets in `eLDT` derived directly from
`bp_mono_ctx`, `bp_upper_bound`, and `bp_lower_bound`. -/
theorem bp_lk_gadgets {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env) (hcf : b.cutFree = true)
    (A B : BDKLKForm n) (rA rB rAB : EDTForm n)
    (hA : BPCompiles env A (.const false) (.const true) rA)
    (hB : BPCompiles env B (.const false) (.const true) rB) :
    (BPCompiles env (.and A B) (.const false) (.const true) rAB →
      (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.cutFree = true ∧ b'.seqAt i = some ⟨[rAB], [rA]⟩ ∧
        b'.size ≤ b.size + 140 * (A.size + B.size + 1)) ∧
      (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.cutFree = true ∧ b'.seqAt i = some ⟨[rAB], [rB]⟩ ∧
        b'.size ≤ b.size + 140 * (A.size + B.size + 1)) ∧
      (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.cutFree = true ∧ b'.seqAt i = some ⟨[rA, rB], [rAB]⟩ ∧
        b'.size ≤ b.size + 280 * (A.size + B.size + 1))) ∧
    (BPCompiles env (.or A B) (.const false) (.const true) rAB →
      (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.cutFree = true ∧ b'.seqAt i = some ⟨[rA], [rAB]⟩ ∧
        b'.size ≤ b.size + 140 * (A.size + B.size + 1)) ∧
      (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.cutFree = true ∧ b'.seqAt i = some ⟨[rB], [rAB]⟩ ∧
        b'.size ≤ b.size + 140 * (A.size + B.size + 1)) ∧
      (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
        b'.cutFree = true ∧ b'.seqAt i = some ⟨[rAB], [rA, rB]⟩ ∧
        b'.size ≤ b.size + 280 * (A.size + B.size + 1))) := by
  have hrBsz := hB.root_size_eq_one rfl rfl
  constructor
  · intro hAB; cases hAB with | and _ _ _ _ rB₀ _ hB₀ hA₀ =>
    have hrB0sz := hB₀.root_size_eq_one rfl rfl; refine ⟨?_, ?_, ?_⟩
    · obtain ⟨b1, jF, h1o, h1c, h1s, h1z⟩ :=
        eldtBuf_push_axFalse b ⟨[.const false], [.const false]⟩ List.mem_cons_self hcf
      obtain ⟨b2, jT, h2o, h2c, h2s, h2z⟩ :=
        eldtBuf_push_axTrue b1 ⟨[rB₀], [.const true]⟩ List.mem_cons_self h1c
      obtain ⟨b3, idx, h3o, h3c, h3s, h3z⟩ :=
        bp_mono_ctx hA₀ hA rfl hrB0sz rfl rfl [] [] b2 jF jT h2c (h2o _ _ h1s) h2s
      refine ⟨b3, idx, fun k S hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3c, h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, EDTForm.size, hrB0sz] at h1z h2z h3z; omega
    · obtain ⟨b3, jB, h3o, h3c, h3s, h3z⟩ := bp_mono_01 hB₀ hB b hcf
      obtain ⟨b4, jF', h4o, h4c, h4s, h4z⟩ :=
        eldtBuf_push_axFalse b3 ⟨[.const false], [rB]⟩ List.mem_cons_self h3c
      obtain ⟨b5, idx, h5o, h5c, h5s, h5z⟩ :=
        bp_upper_bound hA₀ rfl hrB0sz rB [] [] b4 jF' jB h4c h4s (h4o _ _ h3s)
      refine ⟨b5, idx, fun k S hk => h5o _ _ (h4o _ _ (h3o _ _ hk)), h5c, h5s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, EDTForm.size, hrBsz] at h3z h4z h5z; omega
    · obtain ⟨b3, jB, h3o, h3c, h3s, h3z⟩ := bp_mono_01 hB hB₀ b hcf
      obtain ⟨b4, jF', h4o, h4c, h4s, h4z⟩ :=
        eldtBuf_push_axFalse b3 ⟨[.const false, rB], [.const false]⟩ List.mem_cons_self h3c
      obtain ⟨b5, jT', h5o, h5c, h5s, h5z⟩ := eldtBuf_push_struct b4 jB _
        ⟨[.const true, rB], [rB₀]⟩ (h4o _ _ h3s) h4c
        (fun X hX => by obtain rfl := List.mem_singleton.mp hX; simp) (fun _ h => h)
      obtain ⟨b6, idx, h6o, h6c, h6s, h6z⟩ :=
        bp_mono_ctx hA hA₀ rfl rfl rfl hrB0sz [rB] [] b5 jF' jT' h5c (h5o _ _ h4s) h5s
      refine ⟨b6, idx, fun k S hk => h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ hk))), h6c, h6s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, EDTForm.size, hrBsz, hrB0sz] at h3z h4z h5z h6z; omega
  · intro hAB; cases hAB with | or _ _ _ _ rB₀ _ hB₀ hA₀ =>
    have hrB0sz := hB₀.root_size_eq_one rfl rfl; refine ⟨?_, ?_, ?_⟩
    · obtain ⟨b1, jF, h1o, h1c, h1s, h1z⟩ :=
        eldtBuf_push_axFalse b ⟨[.const false], [rB₀]⟩ List.mem_cons_self hcf
      obtain ⟨b2, jT, h2o, h2c, h2s, h2z⟩ :=
        eldtBuf_push_axTrue b1 ⟨[.const true], [.const true]⟩ List.mem_cons_self h1c
      obtain ⟨b3, idx, h3o, h3c, h3s, h3z⟩ :=
        bp_mono_ctx hA hA₀ rfl rfl hrB0sz rfl [] [] b2 jF jT h2c (h2o _ _ h1s) h2s
      refine ⟨b3, idx, fun k S hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3c, h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, EDTForm.size, hrB0sz] at h1z h2z h3z; omega
    · obtain ⟨b3, jB, h3o, h3c, h3s, h3z⟩ := bp_mono_01 hB hB₀ b hcf
      obtain ⟨b4, jT', h4o, h4c, h4s, h4z⟩ :=
        eldtBuf_push_axTrue b3 ⟨[rB], [.const true]⟩ List.mem_cons_self h3c
      obtain ⟨b5, idx, h5o, h5c, h5s, h5z⟩ :=
        bp_lower_bound hA₀ hrB0sz rfl rB [] [] b4 jB jT' h4c (h4o _ _ h3s) h4s
      refine ⟨b5, idx, fun k S hk => h5o _ _ (h4o _ _ (h3o _ _ hk)), h5c, h5s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, EDTForm.size, hrBsz] at h3z h4z h5z; omega
    · obtain ⟨b3, jB, h3o, h3c, h3s, h3z⟩ := bp_mono_01 hB₀ hB b hcf
      obtain ⟨b4, jF', h4o, h4c, h4s, h4z⟩ := eldtBuf_push_struct b3 jB _
        ⟨[rB₀], [.const false, rB]⟩ h3s h3c (fun _ h => h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; simp)
      obtain ⟨b5, jT', h5o, h5c, h5s, h5z⟩ :=
        eldtBuf_push_axTrue b4 ⟨[.const true], [.const true, rB]⟩ List.mem_cons_self h4c
      obtain ⟨b6, idx, h6o, h6c, h6s, h6z⟩ :=
        bp_mono_ctx hA₀ hA hrB0sz rfl rfl rfl [] [rB] b5 jF' jT' h5c (h5o _ _ h4s) h5s
      refine ⟨b6, idx, fun k S hk => h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ hk))), h6c, h6s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, EDTForm.size, hrBsz, hrB0sz] at h3z h4z h5z h6z; omega

/-- Push a general `ELDTStep` (possibly a `cut`) without requiring cut-freeness. -/
private theorem eldtBuf_push_any {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (s : ELDTStep n) (hs : s.isValid env (b.steps.map ELDTStep.sequent) = true) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some s.sequent ∧ b'.size = b.size + s.sequent.size EDTForm.size :=
  ⟨b.push s hs, b.steps.length, fun _ _ h => b.push_old s hs h, b.push_new s hs, b.push_size s hs⟩

/-- Helper: cut-free `eLDT` equivalence between an atomic literal `.atom p` and its compiled
branching-program root `r` (`BPCompiles env (.atom p) 0 1 r`). -/
private theorem bp_atom_equiv {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (p : Lit n) (r : EDTForm n) (hr : BPCompiles env (.atom p) (.const false) (.const true) r) :
    (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt i = some ⟨[r], [.atom p]⟩ ∧ b'.size ≤ b.size + 25) ∧
    (∃ (b' : ELDTBuf n env) (i : Nat), (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt i = some ⟨[.atom p], [r]⟩ ∧ b'.size ≤ b.size + 25) := by
  cases hr with | atom _ _ _ k hdef =>
  constructor
  · obtain ⟨b1, i1, h1o, h1s, h1z⟩ := eldtBuf_push_any b (.axFalse ⟨[.const false], [.atom p]⟩)
      (by simp [ELDTStep.isValid])
    obtain ⟨b2, i2, h2o, h2s, h2z⟩ := eldtBuf_push_any b1
      (.axId p ⟨[.atom p, .const true], [.atom p]⟩) (by simp [ELDTStep.isValid])
    obtain ⟨b3, i3, h3o, h3s, h3z⟩ := eldtBuf_push_any b2
      (.decL i1 i2 (.const false) (.const true) p ⟨[.ite (.const false) p (.const true)], [.atom p]⟩)
      (by have := h2o _ _ h1s; dsimp only [ELDTBuf.seqAt] at this h2s
          simp only [ELDTStep.isValid, this, h2s, Bool.and_eq_true, decide_eq_true_eq,
            listSubBool_eq_true_iff, ELDTStep.sequent]
          exact ⟨⟨⟨⟨List.mem_cons_self, fun _ h => by simp at h ⊢; tauto⟩,
            fun _ h => by simp at h ⊢; tauto⟩, fun _ h => by simp at h ⊢; tauto⟩, fun _ h => h⟩)
    obtain ⟨b4, i4, h4o, h4s, h4z⟩ := eldtBuf_push_any b3 (.extL i3 k ⟨[.ext k], [.atom p]⟩)
      (by dsimp only [ELDTBuf.seqAt] at h3s
          simp only [ELDTStep.isValid, h3s, hdef, Bool.and_eq_true, decide_eq_true_eq,
            listSubBool_eq_true_iff, ELDTStep.sequent]
          exact ⟨⟨List.mem_cons_self, fun _ h => by simp at h ⊢; tauto⟩, fun _ h => h⟩)
    exact ⟨b4, i4, fun _ _ h => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ h))), h4s, by
      simp [ELDTStep.sequent, BDKSeq.size, EDTForm.size] at h1z h2z h3z h4z; omega⟩
  · obtain ⟨b1, i1, h1o, h1s, h1z⟩ := eldtBuf_push_any b
      (.axId p ⟨[.atom p], [.const false, .atom p]⟩) (by simp [ELDTStep.isValid])
    obtain ⟨b2, i2, h2o, h2s, h2z⟩ := eldtBuf_push_any b1 (.axTrue ⟨[.atom p], [.const true]⟩)
      (by simp [ELDTStep.isValid])
    obtain ⟨b3, i3, h3o, h3s, h3z⟩ := eldtBuf_push_any b2
      (.decR i1 i2 (.const false) (.const true) p ⟨[.atom p], [.ite (.const false) p (.const true)]⟩)
      (by have := h2o _ _ h1s; dsimp only [ELDTBuf.seqAt] at this h2s
          simp only [ELDTStep.isValid, this, h2s, Bool.and_eq_true, decide_eq_true_eq,
            listSubBool_eq_true_iff, ELDTStep.sequent]
          exact ⟨⟨⟨⟨List.mem_cons_self, fun _ h => h⟩, fun _ h => by simp at h ⊢; tauto⟩,
            fun _ h => by simp at h ⊢; tauto⟩, fun _ h => by simp at h ⊢; tauto⟩)
    obtain ⟨b4, i4, h4o, h4s, h4z⟩ := eldtBuf_push_any b3 (.extR i3 k ⟨[.atom p], [.ext k]⟩)
      (by dsimp only [ELDTBuf.seqAt] at h3s
          simp only [ELDTStep.isValid, h3s, hdef, Bool.and_eq_true, decide_eq_true_eq,
            listSubBool_eq_true_iff, ELDTStep.sequent]
          exact ⟨⟨List.mem_cons_self, fun _ h => h⟩, fun _ h => by simp at h ⊢; tauto⟩)
    exact ⟨b4, i4, fun _ _ h => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ h))), h4s, by
      simp [ELDTStep.sequent, BDKSeq.size, EDTForm.size] at h1z h2z h3z h4z; omega⟩

/-- Cut-enabled `ELDTBuf` cut helper: from `S₁` and `S₂`, derives `S` by cutting `A`. -/
private theorem eldtBuf_push_cut {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i₁ i₂ : Nat) (A : EDTForm n) (S₁ S₂ S : BDKSeq (EDTForm n))
    (h1 : b.seqAt i₁ = some S₁) (h2 : b.seqAt i₂ = some S₂)
    (ha1 : ∀ X ∈ S₁.ant, X ∈ S.ant) (hs1 : ∀ Y ∈ S₁.suc, Y = A ∨ Y ∈ S.suc)
    (ha2 : ∀ X ∈ S₂.ant, X = A ∨ X ∈ S.ant) (hs2 : ∀ Y ∈ S₂.suc, Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.cut i₁ i₂ A S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at h1 h2
    simp only [ELDTStep.isValid, h1, h2, Bool.and_eq_true, listSubBool_eq_true_iff]
    refine ⟨⟨⟨ha1, fun Y hY => ?_⟩, fun X hX => ?_⟩, hs2⟩
    · rcases hs1 Y hY with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
    · rcases ha2 X hX with rfl | h; exact List.mem_cons_self; exact List.mem_cons_of_mem _ h
  exact eldtBuf_push_any b (.cut i₁ i₂ A S) hv

/-- Cut-enabled `ELDTBuf` structural weakening/contraction helper. -/
private theorem eldtBuf_push_struct_any {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (i : Nat) (S₀ S : BDKSeq (EDTForm n)) (hi : b.seqAt i = some S₀)
    (hant : ∀ X ∈ S₀.ant, X ∈ S.ant) (hsuc : ∀ Y ∈ S₀.suc, Y ∈ S.suc) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + S.size EDTForm.size := by
  have hv : (ELDTStep.struct i S).isValid env (b.steps.map ELDTStep.sequent) = true := by
    dsimp only [ELDTBuf.seqAt] at hi
    simp only [ELDTStep.isValid, hi, Bool.and_eq_true, listSubBool_eq_true_iff]; exact ⟨hant, hsuc⟩
  exact eldtBuf_push_any b (.struct i S) hv

/-- Embed an independent `ELDTBuf` derivation into any existing `ELDTBuf` (shifting step indices
by `b.steps.length`). -/
private def eldtStepShift {n : Nat} (off : Nat) : ELDTStep n → ELDTStep n
  | .axId p S => .axId p S
  | .axEM p S => .axEM p S
  | .axContra p S => .axContra p S
  | .axFalse S => .axFalse S
  | .axTrue S => .axTrue S
  | .struct i S => .struct (i + off) S
  | .cut i₁ i₂ A S => .cut (i₁ + off) (i₂ + off) A S
  | .decL i₁ i₂ A B p S => .decL (i₁ + off) (i₂ + off) A B p S
  | .decR i₁ i₂ A B p S => .decR (i₁ + off) (i₂ + off) A B p S
  | .extL k i S => .extL (k + off) i S
  | .extR k i S => .extR (k + off) i S

private theorem eldtStepShift_sequent {n : Nat} (off : Nat) (s : ELDTStep n) :
    (eldtStepShift off s).sequent = s.sequent := by cases s <;> rfl

private theorem eldtStepShift_isValid {n : Nat} (env : EDTExtEnv n)
    (pref prev : List (BDKSeq (EDTForm n))) (s : ELDTStep n)
    (hv : s.isValid env prev = true) :
    (eldtStepShift pref.length s).isValid env (pref ++ prev) = true := by
  have hget : ∀ i, getElem? (pref ++ prev) (i + pref.length) = prev[i]? := by
    intro i; rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]
  cases s <;> simpa [eldtStepShift, ELDTStep.isValid, hget] using hv

private theorem eldtBuf_append_buf {n : Nat} {env : EDTExtEnv n} (b : ELDTBuf n env)
    (b₂ : ELDTBuf n env) {idx₂ : Nat} {S : BDKSeq (EDTForm n)} (h2 : b₂.seqAt idx₂ = some S) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S', b.seqAt k = some S' → b'.seqAt k = some S') ∧
      b'.seqAt idx = some S ∧ b'.size = b.size + b₂.size := by
  have hval : ∀ (prev : List (BDKSeq (EDTForm n))) (ss : List (ELDTStep n)),
      eldtStepsValid env prev ss = true →
      eldtStepsValid env (b.steps.map ELDTStep.sequent ++ prev)
        (ss.map (eldtStepShift b.steps.length)) = true := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro _; rfl
    | cons hd tl ih =>
        intro hv; simp only [eldtStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, eldtStepsValid, Bool.and_eq_true]
        have hlen : (b.steps.map ELDTStep.sequent).length = b.steps.length := List.length_map _
        refine ⟨by rw [← hlen]; exact eldtStepShift_isValid env _ prev hd hv.1, ?_⟩
        rw [eldtStepShift_sequent, List.append_assoc]; exact ih (prev ++ [hd.sequent]) hv.2
  let b' : ELDTBuf n env :=
    { steps := b.steps ++ b₂.steps.map (eldtStepShift b.steps.length)
      valid := by
        rw [eldtStepsValid_append, Bool.and_eq_true]
        exact ⟨b.valid, by simpa using hval [] b₂.steps b₂.valid⟩ }
  refine ⟨b', idx₂ + b.steps.length, ?_, ?_, ?_⟩
  · intro k S' hk; dsimp only [ELDTBuf.seqAt, b']; rw [List.map_append]
    exact getElem?_append_left_some hk
  · dsimp only [ELDTBuf.seqAt, b'] at h2 ⊢
    rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
      List.length_map, Nat.add_sub_cancel, List.map_map]
    have hm : (ELDTStep.sequent (n := n) ∘ eldtStepShift b.steps.length) = ELDTStep.sequent := by
      funext s; exact eldtStepShift_sequent _ s
    rw [hm]; exact h2
  · dsimp only [ELDTBuf.size, b']
    rw [List.map_append, List.sum_append, List.map_map]
    congr 1; congr 1; apply List.map_congr_left
    intro s _; simp [Function.comp_apply, eldtStepShift_sequent]

/-- Sequentially compile a list of `BDKLKForm n`s into a single shared `EDTExtEnv n` and lookup
table `(A, r_A)` with `BPCompiles env A 0 1 r_A`. -/
def bpCompileList {n : Nat} :
    List (BDKLKForm n) → List (EDTForm n) → List (BDKLKForm n × EDTForm n) →
      List (EDTForm n) × List (BDKLKForm n × EDTForm n)
  | [], defs, tab => (defs, tab)
  | A :: rest, defs, tab =>
      let p := bpCompile defs A (.const false) (.const true)
      bpCompileList rest p.1 ((A, p.2) :: tab)

private theorem bpCompileList_spec {n : Nat} :
    ∀ (fs : List (BDKLKForm n)) (defs : List (EDTForm n)) (tab : List (BDKLKForm n × EDTForm n)),
      (hac0 : acyclicEDTDefs defs = true) →
      (∀ A r, (A, r) ∈ tab → BPCompiles ⟨defs, hac0⟩ A (.const false) (.const true) r) →
      let p := bpCompileList fs defs tab
      ∃ (hac : acyclicEDTDefs p.1 = true),
        (p.1.map (fun D => D.size + 1)).sum ≤
          (defs.map (fun D => D.size + 1)).sum + 4 * (fs.map BDKLKForm.size).sum ∧
        (∀ A r, (A, r) ∈ p.2 → BPCompiles ⟨p.1, hac⟩ A (.const false) (.const true) r) ∧
        (∀ A ∈ fs, ∃ r, (A, r) ∈ p.2) := by
  intro fs; induction fs with
  | nil =>
      intro defs tab hac0 htab
      exact ⟨hac0, by simp [bpCompileList], htab, fun _ h => by cases h⟩
  | cons A rest ih =>
      intro defs tab hac0 htab
      dsimp only [bpCompileList]
      obtain ⟨⟨ex, h1⟩, hac1, _, _, hsum1, hbc1⟩ := bpCompile_spec A defs (.const false) (.const true)
        hac0 rfl rfl rfl rfl
      set defs1 := (bpCompile defs A (.const false) (.const true)).1
      set rA := (bpCompile defs A (.const false) (.const true)).2
      have hpre1 : ∀ (i : Nat) (D : EDTForm n), defs[i]? = some D → defs1[i]? = some D := by
        intro i D hi; rw [h1]; exact getElem?_append_left_some hi
      have htab1 : ∀ X r, (X, r) ∈ ((A, rA) :: tab) →
          BPCompiles ⟨defs1, hac1⟩ X (.const false) (.const true) r := by
        intro X r hmem; rcases List.mem_cons.mp hmem with heq | hold
        · cases heq; exact hbc1
        · exact (htab X r hold).mono hpre1
      obtain ⟨hac2, hsum2, htab2, hcov2⟩ := ih defs1 ((A, rA) :: tab) hac1 htab1
      refine ⟨hac2, ?_, htab2, ?_⟩
      · change (List.map (fun D => D.size + 1) (bpCompileList rest defs1 ((A, rA) :: tab)).1).sum ≤ _
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
      · intro X hX; rcases List.mem_cons.mp hX with rfl | hrest
        · have hmem : ∀ (xs : List (BDKLKForm n)) (ds : List (EDTForm n))
              (tb : List (BDKLKForm n × EDTForm n)) (e : BDKLKForm n × EDTForm n),
              e ∈ tb → e ∈ (bpCompileList xs ds tb).2 := by
            intro xs; induction xs with
            | nil => intro _ _ _ h; exact h
            | cons _ tl ihtl => intro ds tb e he; exact ihtl _ _ e (List.mem_cons_of_mem _ he)
          exact ⟨rA, hmem rest defs1 ((X, rA) :: tab) (X, rA) List.mem_cons_self⟩
        · exact hcov2 X hrest

/-- Lookup function from a compiled `(BDKLKForm, EDTForm)` association list. -/
def bpLookup {n : Nat} (tab : List (BDKLKForm n × EDTForm n)) (A : BDKLKForm n) : EDTForm n :=
  match tab.find? (fun p => decide (p.1 = A)) with
  | some p => p.2
  | none => .const false

private theorem bpLookup_mem {n : Nat} {tab : List (BDKLKForm n × EDTForm n)}
    {A : BDKLKForm n} {r : EDTForm n} (h : (A, r) ∈ tab) :
    (A, bpLookup tab A) ∈ tab := by
  dsimp only [bpLookup]
  cases hf : tab.find? (fun p => decide (p.1 = A)) with
  | some q =>
      have hq := List.mem_of_find?_eq_some hf
      have heq : q.1 = A := of_decide_eq_true (by simpa using List.find?_some hf)
      rcases q with ⟨q1, q2⟩; subst heq; exact hq
  | none =>
      have := (List.find?_eq_none.mp hf) (A, r) h
      simp at this

/-- Collect all formulas appearing in the sequents and principal connective operands of a
`BDKSepLKStep`. -/
def lkStepFormulas {n : Nat} : BDKSepLKStep n → List (BDKLKForm n)
  | .axId p S => .atom p :: (S.ant ++ S.suc)
  | .axEM p S => .atom p :: .atom (negLit p) :: (S.ant ++ S.suc)
  | .axContra p S => .atom p :: .atom (negLit p) :: (S.ant ++ S.suc)
  | .axFalse S => .const false :: (S.ant ++ S.suc)
  | .axTrue S => .const true :: (S.ant ++ S.suc)
  | .struct _ S => S.ant ++ S.suc
  | .cut _ _ _ S => S.ant ++ S.suc
  | .andL _ A B S | .andR _ _ A B S | .orL _ _ A B S | .orR _ A B S =>
      A :: B :: (S.ant ++ S.suc)

private theorem lkStepFormulas_sum_le {n : Nat} (s : BDKSepLKStep n)
    (prev : List (BDKSeq (BDKLKForm n))) (hv : s.isValid prev = true) :
    ((lkStepFormulas s).map BDKLKForm.size).sum ≤ 3 * s.sequent.size BDKLKForm.size := by
  have hseq : ∀ S : BDKSeq (BDKLKForm n),
      ((S.ant ++ S.suc).map BDKLKForm.size).sum + 1 = S.size BDKLKForm.size := by
    intro S; simp [BDKSeq.size]
  have hmem_le : ∀ {xs : List (BDKLKForm n)} {X : BDKLKForm n},
      X ∈ xs → X.size ≤ (xs.map BDKLKForm.size).sum := by
    intro xs X hX; induction xs with
    | nil => cases hX
    | cons y ys ih =>
        rcases List.mem_cons.mp hX with rfl | ht
        · simp
        · have := ih ht; simp only [List.map_cons, List.sum_cons]; omega
  cases s with
  | axId p S | axEM p S | axContra p S | axFalse S | axTrue S | struct _ S | cut _ _ _ S =>
      have := hseq S
      simp only [lkStepFormulas, BDKSepLKStep.sequent, List.map_cons, List.sum_cons,
        BDKLKForm.size] at this ⊢; omega
  | andL i A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hAB := hmem_le hv.1.1; have := hseq S
      simp only [lkStepFormulas, BDKSepLKStep.sequent, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append, BDKLKForm.size] at hAB this ⊢; omega
  | andR i₁ i₂ A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hAB := hmem_le hv.1.1.1.1; have := hseq S
      simp only [lkStepFormulas, BDKSepLKStep.sequent, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append, BDKLKForm.size] at hAB this ⊢; omega
  | orL i₁ i₂ A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hAB := hmem_le hv.1.1.1.1; have := hseq S
      simp only [lkStepFormulas, BDKSepLKStep.sequent, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append, BDKLKForm.size] at hAB this ⊢; omega
  | orR i A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      have hAB := hmem_le hv.1.1; have := hseq S
      simp only [lkStepFormulas, BDKSepLKStep.sequent, List.map_cons, List.sum_cons,
        List.map_append, List.sum_append, BDKLKForm.size] at hAB this ⊢; omega

/-- Translate an `LK` sequent under `rep : BDKLKForm n → EDTForm n`. -/
def seqLKToBP {n : Nat} (rep : BDKLKForm n → EDTForm n) (S : BDKSeq (BDKLKForm n)) :
    BDKSeq (EDTForm n) :=
  ⟨S.ant.map rep, S.suc.map rep⟩

private theorem seqLKToBP_size_le {n : Nat} {rep : BDKLKForm n → EDTForm n}
    {S : BDKSeq (BDKLKForm n)} (hsz : ∀ X ∈ S.ant ++ S.suc, (rep X).size = 1) :
    (seqLKToBP rep S).size EDTForm.size ≤ S.size BDKLKForm.size := by
  have hlist : ∀ xs : List (BDKLKForm n), (∀ X ∈ xs, (rep X).size = 1) →
      ((xs.map rep).map EDTForm.size).sum ≤ (xs.map BDKLKForm.size).sum := by
    intro xs hxs; induction xs with
    | nil => simp
    | cons X Xs ih =>
        have hX := hxs X List.mem_cons_self; have hXp := X.size_pos
        have hXs := ih (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY))
        simp only [List.map_cons, List.sum_cons, hX]; omega
  have ha := hlist S.ant (fun X hX => hsz X (List.mem_append_left _ hX))
  have hs := hlist S.suc (fun Y hY => hsz Y (List.mem_append_right _ hY))
  simp only [seqLKToBP, BDKSeq.size]; omega

/-- Cut-free `eLDT` CNF bridge: for every clause `C` and any compilation `BPCompiles env
(clauseToBDKLK C) 0 1 r`, derives `dtToEDT (dtDisj C) ⟹ r` in polynomial size. -/
theorem bp_clause_bridge {n : Nat} {env : EDTExtEnv n} :
    ∀ (C : Clause n) (r : EDTForm n),
      BPCompiles env (clauseToBDKLK C) (.const false) (.const true) r →
      ∀ (b : ELDTBuf n env), b.cutFree = true →
        ∃ (b' : ELDTBuf n env) (idx : Nat),
          (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧ b'.cutFree = true ∧
          b'.seqAt idx = some ⟨[dtToEDT (dtDisj C)], [r]⟩ ∧
          b'.size ≤ b.size + 40 * (C.length + 1) ^ 2 := by
  intro C; induction C with
  | nil =>
      intro r hr b hcf
      cases hr
      obtain ⟨b', idx, ho, hc, hs, hz⟩ :=
        eldtBuf_push_axFalse b ⟨[.const false], [.const false]⟩ List.mem_cons_self hcf
      refine ⟨b', idx, ho, hc, hs, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        EDTForm.size, List.length_nil] at hz ⊢; omega
  | cons p ps ih =>
      cases ps with
      | nil =>
          intro r hr b hcf
          cases hr with | atom _ _ _ k hdef =>
          obtain ⟨b1, j1, h1o, h1c, h1s, h1z⟩ := eldtBuf_push_axId b p
            ⟨[.atom p], [.const false, .atom p]⟩ List.mem_cons_self (by simp) hcf
          obtain ⟨b2, j2, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_axTrue b1
            ⟨[.atom p], [.const true]⟩ List.mem_cons_self h1c
          obtain ⟨b3, j3, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_decR b2 j1 j2
            (.const false) (.const true) p _ _
            ⟨[.atom p], [.ite (.const false) p (.const true)]⟩ (h2o _ _ h1s) h2s h2c
            List.mem_cons_self (fun _ h => h)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
          obtain ⟨b4, idx, h4o, h4c, h4s, h4z⟩ := eldtBuf_push_extR b3 j3 k
            (.ite (.const false) p (.const true)) _ ⟨[.atom p], [.ext k]⟩ h3s hdef h3c
            List.mem_cons_self (fun _ h => h)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
          refine ⟨b4, idx, fun m S hm => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm))), h4c, h4s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            EDTForm.size, List.length_singleton] at h1z h2z h3z h4z ⊢; omega
      | cons q qs =>
          intro r hr b hcf
          have hcl : clauseToBDKLK (p :: q :: qs) = .or (.atom p) (clauseToBDKLK (q :: qs)) := by
            simp [clauseToBDKLK, lkOrList]
          rw [hcl] at hr
          cases hr with | or _ _ _ _ rB _ hB hA =>
          cases hA with | atom _ _ _ k hdef =>
          have hrBsz := hB.root_size_eq_one rfl rfl
          obtain ⟨b1, jB, h1o, h1c, h1s, h1z⟩ := ih rB hB b hcf
          set D := dtToEDT (dtDisj (q :: qs))
          have hDsz : D.size ≤ 2 * (q :: qs).length + 1 := by
            have := dtDisj_size_le (q :: qs); dsimp only [D]; rw [size_dtToEDT]; exact this
          obtain ⟨b2, jL1, h2o, h2c, h2s, h2z⟩ := eldtBuf_push_struct b1 jB _
            ⟨[D], [rB, .atom p]⟩ h1s h1c (fun _ h => h)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          obtain ⟨b3, jL2, h3o, h3c, h3s, h3z⟩ := eldtBuf_push_axId b2 p
            ⟨[.atom p, .atom p], [rB, .atom p]⟩ List.mem_cons_self (by simp) h2c
          obtain ⟨b4, jL, h4o, h4c, h4s, h4z⟩ := eldtBuf_push_decL b3 jL1 jL2 D (.atom p) p _ _
            ⟨[.ite D p (.atom p)], [rB, .atom p]⟩ (h3o _ _ h2s) h3s h3c List.mem_cons_self
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto) (fun _ h => h)
          obtain ⟨b5, jR, h5o, h5c, h5s, h5z⟩ := eldtBuf_push_axTrue b4
            ⟨[.atom p, .ite D p (.atom p)], [.const true]⟩ List.mem_cons_self h4c
          obtain ⟨b6, jD, h6o, h6c, h6s, h6z⟩ := eldtBuf_push_decR b5 jL jR rB (.const true) p _ _
            ⟨[.ite D p (.atom p)], [.ite rB p (.const true)]⟩ (h5o _ _ h4s) h5s h5c
            List.mem_cons_self (fun _ h => h)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
            (fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
          obtain ⟨b7, idx, h7o, h7c, h7s, h7z⟩ := eldtBuf_push_extR b6 jD k
            (.ite rB p (.const true)) _ ⟨[.ite D p (.atom p)], [.ext k]⟩ h6s hdef h6c
            List.mem_cons_self (fun _ h => h)
            (fun Y hY => by simp only [List.mem_cons] at hY ⊢; tauto)
          refine ⟨b7, idx, fun m S hm =>
            h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))))), h7c, h7s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, EDTForm.size, hrBsz, List.length_cons] at h1z h2z h3z h4z h5z h6z h7z hDsz ⊢
          nlinarith

/-- Simulate a single valid `BDKSepLKStep` in `ELDTBuf` under a shared branching-program
compilation table `rep`. -/
private theorem sim_lk_step_to_eLDT {n : Nat} {env : EDTExtEnv n}
    (rep : BDKLKForm n → EDTForm n)
    (prev : List (BDKSeq (BDKLKForm n))) (s : BDKSepLKStep n) (hv : s.isValid prev = true)
    (hrep : ∀ A ∈ lkStepFormulas s, BPCompiles env A (.const false) (.const true) (rep A))
    (b : ELDTBuf n env) (idxMap : Nat → Nat)
    (hMap : ∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqLKToBP rep S)) :
    ∃ (b' : ELDTBuf n env) (idx : Nat),
      (∀ k S, b.seqAt k = some S → b'.seqAt k = some S) ∧
      b'.seqAt idx = some (seqLKToBP rep s.sequent) ∧
      b'.size ≤ b.size + 600 * (s.sequent.size BDKLKForm.size + 1) := by
  have hSsz : (seqLKToBP rep s.sequent).size EDTForm.size ≤ s.sequent.size BDKLKForm.size := by
    apply seqLKToBP_size_le; intro X hX
    exact (hrep X (by cases s <;> simp only [lkStepFormulas, BDKSepLKStep.sequent] at hX ⊢ <;>
      (try exact hX) <;> simp [hX])).root_size_eq_one rfl rfl
  have h0 : (ELDTBuf.empty env).size = 0 := rfl
  have hmemSz : ∀ {xs : List (BDKLKForm n)} {X : BDKLKForm n},
      X ∈ xs → X.size ≤ (xs.map BDKLKForm.size).sum := fun hX =>
    nat_le_sum_of_mem (List.mem_map_of_mem hX)
  have hms : ∀ {ys zs : List (BDKLKForm n)}, (∀ Y ∈ ys, Y ∈ zs) →
      ∀ X ∈ ys.map rep, X ∈ zs.map rep := fun h X hX => by
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (h Y hY)
  have hms1 : ∀ {A : BDKLKForm n} {ys zs : List (BDKLKForm n)}, (∀ Y ∈ ys, Y ∈ A :: zs) →
      ∀ X ∈ ys.map rep, X = rep A ∨ X ∈ zs.map rep := fun h X hX => by
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    rcases List.mem_cons.mp (h Y hY) with rfl | ht; exact Or.inl rfl; exact Or.inr (List.mem_map_of_mem ht)
  have hms2 : ∀ {A B : BDKLKForm n} {ys zs : List (BDKLKForm n)}, (∀ Y ∈ ys, Y ∈ A :: B :: zs) →
      ∀ X ∈ ys.map rep, X = rep A ∨ X ∈ rep B :: zs.map rep := fun h X hX => by
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
    rcases List.mem_cons.mp (h Y hY) with rfl | hY'
    · exact Or.inl rfl
    · rcases List.mem_cons.mp hY' with rfl | ht
      · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem ht))
  cases s with
  | axId p S =>
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hp := hrep (.atom p) (by simp [lkStepFormulas])
      obtain ⟨b1, j1, h1o, h1s, h1z⟩ := (bp_atom_equiv b p (rep (.atom p)) hp).1
      obtain ⟨b2, j2, h2o, h2s, h2z⟩ := (bp_atom_equiv b1 p (rep (.atom p)) hp).2
      obtain ⟨b3, idx, h3o, h3s, h3z⟩ := eldtBuf_push_cut b2 j1 j2 (.atom p) _ _ (seqLKToBP rep S)
        (h2o _ _ h1s) h2s (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.2)
      exact ⟨b3, idx, fun _ _ hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3s, by
        dsimp only [BDKSepLKStep.sequent] at hSsz ⊢; omega⟩
  | axEM p S =>
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hp := hrep (.atom p) (by simp [lkStepFormulas])
      have hnp := hrep (.atom (negLit p)) (by simp [lkStepFormulas])
      obtain ⟨b1, j1, h1o, h1s, h1z⟩ := (bp_atom_equiv b p (rep (.atom p)) hp).2
      obtain ⟨b2, j2, h2o, h2s, h2z⟩ := (bp_atom_equiv b1 (negLit p) (rep (.atom (negLit p))) hnp).2
      obtain ⟨b3, j3, h3o, h3s, h3z⟩ := eldtBuf_push_any b2
        (.axEM p ⟨[], [.atom p, .atom (negLit p)]⟩) (by simp [ELDTStep.isValid])
      obtain ⟨b4, j4, h4o, h4s, h4z⟩ := eldtBuf_push_cut b3 j3 j1 (.atom p) _ _
        ⟨[], [rep (.atom p), .atom (negLit p)]⟩ h3s (h3o _ _ (h2o _ _ h1s)) (fun _ h => by cases h)
        (fun _ h => by simp only [ELDTStep.sequent, List.mem_cons] at h ⊢; tauto)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      obtain ⟨b5, idx, h5o, h5s, h5z⟩ := eldtBuf_push_cut b4 j4 j2 (.atom (negLit p)) _ _
        (seqLKToBP rep S) h4s (h4o _ _ (h3o _ _ h2s)) (fun _ h => by cases h)
        (fun Y hY => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl; exact Or.inr (List.mem_map_of_mem hv.1); exact Or.inl rfl)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.2)
      have hrp := hp.root_size_eq_one rfl rfl
      refine ⟨b5, idx, fun _ _ hk => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk)))), h5s, ?_⟩
      simp only [ELDTStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, EDTForm.size, hrp] at h3z h4z
      dsimp only [BDKSepLKStep.sequent] at hSsz ⊢; omega
  | axContra p S =>
      simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hp := hrep (.atom p) (by simp [lkStepFormulas])
      have hnp := hrep (.atom (negLit p)) (by simp [lkStepFormulas])
      obtain ⟨b1, j1, h1o, h1s, h1z⟩ := (bp_atom_equiv b p (rep (.atom p)) hp).1
      obtain ⟨b2, j2, h2o, h2s, h2z⟩ := (bp_atom_equiv b1 (negLit p) (rep (.atom (negLit p))) hnp).1
      obtain ⟨b3, j3, h3o, h3s, h3z⟩ := eldtBuf_push_any b2
        (.axContra p ⟨[.atom p, .atom (negLit p)], []⟩) (by simp [ELDTStep.isValid])
      obtain ⟨b4, j4, h4o, h4s, h4z⟩ := eldtBuf_push_cut b3 j1 j3 (.atom p) _ _
        ⟨[rep (.atom p), .atom (negLit p)], []⟩ (h3o _ _ (h2o _ _ h1s)) h3s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by simp only [ELDTStep.sequent, List.mem_cons] at h ⊢; tauto) (fun _ h => by cases h)
      obtain ⟨b5, idx, h5o, h5s, h5z⟩ := eldtBuf_push_cut b4 j2 j4 (.atom (negLit p)) _ _
        (seqLKToBP rep S) (h4o _ _ (h3o _ _ h2s)) h4s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.2)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun X hX => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl; exact Or.inr (List.mem_map_of_mem hv.1); exact Or.inl rfl)
        (fun _ h => by cases h)
      have hrp := hp.root_size_eq_one rfl rfl
      refine ⟨b5, idx, fun _ _ hk => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk)))), h5s, ?_⟩
      simp only [ELDTStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, EDTForm.size, hrp] at h3z h4z
      dsimp only [BDKSepLKStep.sequent] at hSsz ⊢; omega
  | axFalse S =>
      simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
      have hf := hrep (.const false) (by simp [lkStepFormulas])
      have hrf : rep (.const false) = .const false := by
        generalize h : rep (.const false) = r at hf; cases hf; rfl
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := eldtBuf_push_any b (.axFalse (seqLKToBP rep S))
        (by simp [ELDTStep.isValid, seqLKToBP]; exact ⟨BDKLKForm.const false, hv, hrf⟩)
      exact ⟨b1, idx, h1o, h1s, by dsimp only [BDKSepLKStep.sequent, ELDTStep.sequent] at h1z hSsz ⊢; omega⟩
  | axTrue S =>
      simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
      have ht := hrep (.const true) (by simp [lkStepFormulas])
      have hrt : rep (.const true) = .const true := by
        generalize h : rep (.const true) = r at ht; cases ht; rfl
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := eldtBuf_push_any b (.axTrue (seqLKToBP rep S))
        (by simp [ELDTStep.isValid, seqLKToBP]; exact ⟨BDKLKForm.const true, hv, hrt⟩)
      exact ⟨b1, idx, h1o, h1s, by dsimp only [BDKSepLKStep.sequent, ELDTStep.sequent] at h1z hSsz ⊢; omega⟩
  | struct i S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := eldtBuf_push_struct_any b (idxMap i) _ (seqLKToBP rep S)
        (hMap i S₁ h1) (hms hv.1) (hms hv.2)
      exact ⟨b1, idx, h1o, h1s, by dsimp only [BDKSepLKStep.sequent] at hSsz ⊢; omega⟩
  | cut i₁ i₂ A S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := eldtBuf_push_cut b (idxMap i₁) (idxMap i₂) (rep A) _ _
        (seqLKToBP rep S) (hMap i₁ S₁ h1) (hMap i₂ S₂ h2)
        (hms hv.1.1.1) (hms1 hv.1.1.2) (hms1 hv.1.2) (hms hv.2)
      exact ⟨b1, idx, h1o, h1s, by dsimp only [BDKSepLKStep.sequent] at hSsz ⊢; omega⟩
  | andL i A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hA := hrep A (by simp [lkStepFormulas]); have hB := hrep B (by simp [lkStepFormulas])
      have hAB := hrep (.and A B) (by simp [lkStepFormulas, hv.1.1])
      obtain ⟨⟨g1, j1, _, _, h1s, h1z⟩, ⟨g2, j2, _, _, h2s, h2z⟩, _⟩ :=
        (bp_lk_gadgets (.empty env) rfl A B (rep A) (rep B) (rep (.and A B)) hA hB).1 hAB
      obtain ⟨b1, k1, ho1, hs1, hz1⟩ := eldtBuf_append_buf b g1 h1s
      obtain ⟨b2, k2, ho2, hs2, hz2⟩ := eldtBuf_append_buf b1 g2 h2s
      obtain ⟨b3, k3, ho3, hs3, hz3⟩ := eldtBuf_push_cut b2 k1 (idxMap i) (rep A) _ _
        ⟨rep B :: (seqLKToBP rep S).ant, (seqLKToBP rep S).suc⟩ (ho2 _ _ hs1)
        (ho2 _ _ (ho1 _ _ (hMap i S₁ h1)))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1))
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (hms2 hv.1.2) (hms hv.2)
      obtain ⟨b4, idx, ho4, hs4, hz4⟩ := eldtBuf_push_cut b3 k2 k3 (rep B) _ _ (seqLKToBP rep S)
        (ho3 _ _ hs2) hs3 (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => List.mem_cons.mp h) (fun _ h => h)
      have hABle := hmemSz hv.1.1; have hrBsz := hB.root_size_eq_one rfl rfl
      refine ⟨b4, idx, fun _ _ hm => ho4 _ _ (ho3 _ _ (ho2 _ _ (ho1 _ _ hm))), hs4, ?_⟩
      simp only [h0, Nat.zero_add, BDKSeq.size, List.map_cons, List.sum_cons, hrBsz,
        BDKSepLKStep.sequent, BDKLKForm.size] at h1z h2z hz1 hz2 hz3 hz4 hSsz hABle ⊢; omega
  | andR i₁ i₂ A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hA := hrep A (by simp [lkStepFormulas]); have hB := hrep B (by simp [lkStepFormulas])
      have hAB := hrep (.and A B) (by simp [lkStepFormulas, hv.1.1.1.1])
      obtain ⟨_, _, ⟨g3, j3, _, _, h3s, h3z⟩⟩ :=
        (bp_lk_gadgets (.empty env) rfl A B (rep A) (rep B) (rep (.and A B)) hA hB).1 hAB
      obtain ⟨b1, k3, ho1, hs1, hz1⟩ := eldtBuf_append_buf b g3 h3s
      obtain ⟨b2, k4, ho2, hs2, hz2⟩ := eldtBuf_push_cut b1 (idxMap i₁) k3 (rep A) _ _
        ⟨rep B :: (seqLKToBP rep S).ant, (seqLKToBP rep S).suc⟩ (ho1 _ _ (hMap i₁ S₁ h1)) hs1
        (fun X hX => List.mem_cons_of_mem _ (hms hv.1.1.1.2 X hX)) (hms1 hv.1.1.2)
        (fun X hX => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl; exact Or.inl rfl; exact Or.inr List.mem_cons_self)
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1.1.1)
      obtain ⟨b3, idx, ho3, hs3, hz3⟩ := eldtBuf_push_cut b2 (idxMap i₂) k4 (rep B) _ _
        (seqLKToBP rep S) (ho2 _ _ (ho1 _ _ (hMap i₂ S₂ h2))) hs2
        (hms hv.1.2) (hms1 hv.2) (fun _ h => List.mem_cons.mp h) (fun _ h => h)
      have hABle := hmemSz hv.1.1.1.1; have hrBsz := hB.root_size_eq_one rfl rfl
      refine ⟨b3, idx, fun _ _ hm => ho3 _ _ (ho2 _ _ (ho1 _ _ hm)), hs3, ?_⟩
      simp only [h0, Nat.zero_add, BDKSeq.size, List.map_cons, List.sum_cons, hrBsz,
        BDKSepLKStep.sequent, BDKLKForm.size] at h3z hz1 hz2 hz3 hSsz hABle ⊢; omega
  | orL i₁ i₂ A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hA := hrep A (by simp [lkStepFormulas]); have hB := hrep B (by simp [lkStepFormulas])
      have hAB := hrep (.or A B) (by simp [lkStepFormulas, hv.1.1.1.1])
      obtain ⟨_, _, ⟨g3, j3, _, _, h3s, h3z⟩⟩ :=
        (bp_lk_gadgets (.empty env) rfl A B (rep A) (rep B) (rep (.or A B)) hA hB).2 hAB
      obtain ⟨b1, k3, ho1, hs1, hz1⟩ := eldtBuf_append_buf b g3 h3s
      obtain ⟨b2, k4, ho2, hs2, hz2⟩ := eldtBuf_push_cut b1 k3 (idxMap i₁) (rep A) _ _
        ⟨(seqLKToBP rep S).ant, rep B :: (seqLKToBP rep S).suc⟩ hs1 (ho1 _ _ (hMap i₁ S₁ h1))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1.1.1)
        (fun Y hY => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
          rcases hY with rfl | rfl; exact Or.inl rfl; exact Or.inr List.mem_cons_self)
        (hms1 hv.1.1.1.2) (fun X hX => List.mem_cons_of_mem _ (hms hv.1.1.2 X hX))
      obtain ⟨b3, idx, ho3, hs3, hz3⟩ := eldtBuf_push_cut b2 k4 (idxMap i₂) (rep B) _ _
        (seqLKToBP rep S) hs2 (ho2 _ _ (ho1 _ _ (hMap i₂ S₂ h2)))
        (fun _ h => h) (fun _ h => List.mem_cons.mp h) (hms1 hv.1.2) (hms hv.2)
      have hABle := hmemSz hv.1.1.1.1; have hrBsz := hB.root_size_eq_one rfl rfl
      refine ⟨b3, idx, fun _ _ hm => ho3 _ _ (ho2 _ _ (ho1 _ _ hm)), hs3, ?_⟩
      simp only [h0, Nat.zero_add, BDKSeq.size, List.map_cons, List.sum_cons, hrBsz,
        BDKSepLKStep.sequent, BDKLKForm.size] at h3z hz1 hz2 hz3 hSsz hABle ⊢; omega
  | orR i A B S =>
      dsimp only [BDKSepLKStep.isValid] at hv
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hA := hrep A (by simp [lkStepFormulas]); have hB := hrep B (by simp [lkStepFormulas])
      have hAB := hrep (.or A B) (by simp [lkStepFormulas, hv.1.1])
      obtain ⟨⟨g1, j1, _, _, h1s, h1z⟩, ⟨g2, j2, _, _, h2s, h2z⟩, _⟩ :=
        (bp_lk_gadgets (.empty env) rfl A B (rep A) (rep B) (rep (.or A B)) hA hB).2 hAB
      obtain ⟨b1, k1, ho1, hs1, hz1⟩ := eldtBuf_append_buf b g1 h1s
      obtain ⟨b2, k2, ho2, hs2, hz2⟩ := eldtBuf_append_buf b1 g2 h2s
      obtain ⟨b3, k3, ho3, hs3, hz3⟩ := eldtBuf_push_cut b2 (idxMap i) k1 (rep A) _ _
        ⟨(seqLKToBP rep S).ant, rep B :: (seqLKToBP rep S).suc⟩
        (ho2 _ _ (ho1 _ _ (hMap i S₁ h1))) (ho2 _ _ hs1)
        (hms hv.1.2) (hms2 hv.2) (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1))
      obtain ⟨b4, idx, ho4, hs4, hz4⟩ := eldtBuf_push_cut b3 k3 k2 (rep B) _ _ (seqLKToBP rep S)
        hs3 (ho3 _ _ hs2) (fun _ h => h) (fun _ h => List.mem_cons.mp h)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1)
      have hABle := hmemSz hv.1.1; have hrBsz := hB.root_size_eq_one rfl rfl
      refine ⟨b4, idx, fun _ _ hm => ho4 _ _ (ho3 _ _ (ho2 _ _ (ho1 _ _ hm))), hs4, ?_⟩
      simp only [h0, Nat.zero_add, BDKSeq.size, List.map_cons, List.sum_cons, hrBsz,
        BDKSepLKStep.sequent, BDKLKForm.size] at h1z h2z hz1 hz2 hz3 hz4 hSsz hABle ⊢; omega

/-- **Theorem 6.1 (Buss–Das–Knop 2020 — `eLDT` polynomially simulates unrestricted `LK`):**
Every DAG `BDKSepLKProof (cnfLKSeq cnf)` compiles constructively into an `ELDTProof (cnfEDTSeq cnf)`
of polynomial size. -/
theorem eLDT_p_simulates_lk : PSimulates eLDTCNFSystem lkCNFSystem := by
  refine ⟨2000, 3, fun {n cnf} π => ?_⟩
  let allFs : List (BDKLKForm n) := π.steps.flatMap lkStepFormulas
  obtain ⟨hac, hEnvSz, hTab, hCov⟩ := bpCompileList_spec allFs [] [] rfl (fun _ _ h => by cases h)
  let p := bpCompileList allFs [] []
  let env : EDTExtEnv n := ⟨p.1, hac⟩
  let rep : BDKLKForm n → EDTForm n := bpLookup p.2
  have hRepOfMem : ∀ A ∈ allFs, BPCompiles env A (.const false) (.const true) (rep A) := by
    intro A hA; obtain ⟨r, hr⟩ := hCov A hA; exact hTab A (rep A) (bpLookup_mem hr)
  -- Sum bound on `allFs`
  have hAllFsSum : ∀ (prev : List (BDKSeq (BDKLKForm n))) (ss : List (BDKSepLKStep n)),
      bdkLKStepsValid prev ss = true →
      ((ss.flatMap lkStepFormulas).map BDKLKForm.size).sum ≤
        3 * (ss.map (fun s => s.sequent.size BDKLKForm.size)).sum := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro _; simp
    | cons s rest ih =>
        intro hv; simp only [bdkLKStepsValid, Bool.and_eq_true] at hv
        have hs := lkStepFormulas_sum_le s prev hv.1
        have hr := ih (prev ++ [s.sequent]) hv.2
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]; omega
  have hEnvBound : env.size ≤ 12 * π.size := by
    have h1 := hAllFsSum [] π.steps π.valid
    dsimp only [env, EDTExtEnv.size, p, BDKSepLKProof.size] at hEnvSz ⊢
    simp only [List.map_nil, List.sum_nil, Nat.zero_add] at hEnvSz
    change (List.map (fun D => D.size + 1) (bpCompileList allFs [] []).1).sum ≤ _
    dsimp only [allFs] at hEnvSz ⊢; omega
  -- Simulate all steps of `π`
  have hSim : ∀ (prev : List (BDKSeq (BDKLKForm n))) (ss : List (BDKSepLKStep n)),
      bdkLKStepsValid prev ss = true →
      (∀ s ∈ ss, ∀ A ∈ lkStepFormulas s, BPCompiles env A (.const false) (.const true) (rep A)) →
      (∀ S ∈ prev, ∀ A ∈ S.ant ++ S.suc, BPCompiles env A (.const false) (.const true) (rep A)) →
      ∀ (b : ELDTBuf n env) (idxMap : Nat → Nat),
        (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqLKToBP rep S)) →
        ∃ (b' : ELDTBuf n env) (idxMap' : Nat → Nat),
          (∀ i S, getElem? (prev ++ ss.map BDKSepLKStep.sequent) i = some S →
            b'.seqAt (idxMap' i) = some (seqLKToBP rep S)) ∧
          b'.size ≤ b.size + 1200 * (ss.map (fun s => s.sequent.size BDKLKForm.size)).sum := by
    intro prev ss; induction ss generalizing prev with
    | nil =>
        intro _ _ _ b idxMap hMap
        exact ⟨b, idxMap, by simpa using hMap, by simp⟩
    | cons s rest ih =>
        intro hv hss hprev b idxMap hMap
        simp only [bdkLKStepsValid, Bool.and_eq_true] at hv
        obtain ⟨b1, idx1, h1o, h1s, h1z⟩ := sim_lk_step_to_eLDT rep prev s hv.1
          (hss s List.mem_cons_self) b idxMap hMap
        let idxMap1 : Nat → Nat := fun i => if i = prev.length then idx1 else idxMap i
        have hMap1 : ∀ i S, getElem? (prev ++ [s.sequent]) i = some S →
            b1.seqAt (idxMap1 i) = some (seqLKToBP rep S) := by
          intro i S hi
          by_cases heq : i = prev.length
          · subst heq; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
            cases hi; simp only [idxMap1, ↓reduceIte]; exact h1s
          · have hlt : i < prev.length := by
              by_contra hge
              rw [List.getElem?_append_right (by omega),
                List.getElem?_eq_none (show [s.sequent].length ≤ i - prev.length by simp; omega)]
                at hi
              cases hi
            rw [List.getElem?_append_left hlt] at hi
            simp only [idxMap1, heq, ↓reduceIte]; exact h1o _ _ (hMap i S hi)
        have hprev1 : ∀ S ∈ prev ++ [s.sequent], ∀ A ∈ S.ant ++ S.suc,
            BPCompiles env A (.const false) (.const true) (rep A) := by
          intro S hS A hA
          rcases List.mem_append.mp hS with ho | hn
          · exact hprev S ho A hA
          · obtain rfl := List.mem_singleton.mp hn
            apply hss s List.mem_cons_self
            cases s <;> simp only [lkStepFormulas, BDKSepLKStep.sequent] at hA ⊢ <;>
              (try exact hA) <;> simp [hA]
        obtain ⟨b2, idxMap2, hMap2, h2z⟩ := ih (prev ++ [s.sequent]) hv.2
          (fun t ht => hss t (List.mem_cons_of_mem _ ht)) hprev1 b1 idxMap1 hMap1
        refine ⟨b2, idxMap2, ?_, ?_⟩
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hMap2
        · have hspos : 1 ≤ s.sequent.size BDKLKForm.size := by simp [BDKSeq.size]
          simp only [List.map_cons, List.sum_cons]; omega
  obtain ⟨b1, idxMap, hMap, hb1z⟩ := hSim [] π.steps π.valid
    (fun s hs A hA => hRepOfMem A (List.mem_flatMap.mpr ⟨s, hs, hA⟩))
    (fun _ h => by cases h) (.empty env) (fun _ => 0) (fun _ _ h => by simp at h)
  have hlastIdx : b1.seqAt (idxMap (π.steps.length - 1)) =
      some (seqLKToBP rep (cnfLKSeq cnf)) := by
    have hpos := List.length_pos_of_ne_nil π.nonempty
    have hg : getElem? (π.steps.map BDKSepLKStep.sequent) (π.steps.length - 1) =
        some (cnfLKSeq cnf) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        ← List.getLast_eq_getElem π.nonempty, π.last_eq]
    exact hMap (π.steps.length - 1) (cnfLKSeq cnf) (by simpa using hg)
  -- Cut every compiled clause `rep (clauseToBDKLK C)` against `dtToEDT (dtDisj C) ⟹ rep (clauseToBDKLK C)`
  have hCnfCov : ∀ C ∈ cnf, BPCompiles env (clauseToBDKLK C) (.const false) (.const true)
      (rep (clauseToBDKLK C)) := by
    intro C hC
    have hlastMem : π.steps.getLast π.nonempty ∈ π.steps := List.getLast_mem π.nonempty
    have hclInAnt : clauseToBDKLK C ∈ (π.steps.getLast π.nonempty).sequent.ant := by
      rw [π.last_eq]; exact List.mem_map_of_mem hC
    apply hRepOfMem _ (List.mem_flatMap.mpr ⟨π.steps.getLast π.nonempty, hlastMem, ?_⟩)
    cases hst : π.steps.getLast π.nonempty <;>
      simp only [hst, lkStepFormulas, BDKSepLKStep.sequent] at hclInAnt ⊢ <;> simp [hclInAnt]
  let Γ_dt : List (EDTForm n) := cnf.map (fun C => dtToEDT (dtDisj C))
  have hCutClauses : ∀ (cs : List (Clause n)) (b : ELDTBuf n env) (idx : Nat),
      (∀ C ∈ cs, C ∈ cnf) →
      b.seqAt idx = some ⟨cs.map (fun C => rep (clauseToBDKLK C)) ++ Γ_dt, []⟩ →
      ∃ (b' : ELDTBuf n env) (idx' : Nat),
        b'.seqAt idx' = some ⟨Γ_dt, []⟩ ∧
        b'.size ≤ b.size + cs.length * (40 * (cnfSize cnf + 1) ^ 2 +
          cs.length + (Γ_dt.map EDTForm.size).sum + 2) := by
    intro cs; induction cs with
    | nil =>
        intro b idx _ hidx; exact ⟨b, idx, by simpa using hidx, by simp⟩
    | cons C rest ih =>
        intro b idx hsub hidx
        have hC := hsub C List.mem_cons_self
        have hClen : C.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hC
        obtain ⟨g, jg, _, _, hgs, hgz⟩ := bp_clause_bridge C (rep (clauseToBDKLK C))
          (hCnfCov C hC) (.empty env) rfl
        obtain ⟨b1, k1, ho1, hs1, hz1⟩ := eldtBuf_append_buf b g hgs
        obtain ⟨b2, k2, ho2, hs2, hz2⟩ := eldtBuf_push_cut b1 k1 idx (rep (clauseToBDKLK C)) _ _
          ⟨rest.map (fun D => rep (clauseToBDKLK D)) ++ Γ_dt, []⟩ hs1 (ho1 _ _ hidx)
          (fun X hX => by
            obtain rfl := List.mem_singleton.mp hX
            exact List.mem_append_right _ (List.mem_map_of_mem hC))
          (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact Or.inl rfl)
          (fun X hX => by
            simp only [List.map_cons, List.cons_append, List.mem_cons] at hX
            rcases hX with rfl | hrest; exact Or.inl rfl; exact Or.inr hrest)
          (fun _ h => by cases h)
        obtain ⟨b3, idx', hs3, hz3⟩ := ih b2 k2 (fun D hD => hsub D (List.mem_cons_of_mem _ hD)) hs2
        refine ⟨b3, idx', hs3, ?_⟩
        have hrestSz : ((rest.map (fun D => rep (clauseToBDKLK D))).map EDTForm.size).sum ≤
            rest.length := by
          have : ∀ xs : List (Clause n), (∀ D ∈ xs, D ∈ cnf) →
              ((xs.map (fun D => rep (clauseToBDKLK D))).map EDTForm.size).sum ≤ xs.length := by
            intro xs hxs; induction xs with
            | nil => simp
            | cons D Ds ihD =>
                have hD := (hCnfCov D (hxs D List.mem_cons_self)).root_size_eq_one rfl rfl
                have hDs := ihD (fun E hE => hxs E (List.mem_cons_of_mem _ hE))
                simp only [List.map_cons, List.sum_cons, List.length_cons, hD]; omega
          exact this rest (fun D hD => hsub D (List.mem_cons_of_mem _ hD))
        have hsq : (C.length + 1) ^ 2 ≤ (cnfSize cnf + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hmul : rest.length * (40 * (cnfSize cnf + 1) ^ 2 + rest.length +
            (Γ_dt.map EDTForm.size).sum + 2) ≤ rest.length * (40 * (cnfSize cnf + 1) ^ 2 +
            (rest.length + 1) + (Γ_dt.map EDTForm.size).sum + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        simp only [ELDTBuf.empty, ELDTBuf.size, List.map_nil, List.sum_nil, Nat.zero_add,
          BDKSeq.size, List.map_append, List.sum_append, List.length_cons, Nat.add_mul,
          Nat.one_mul] at hgz hz1 hz2 hz3 ⊢
        omega
  obtain ⟨b2, k2, _, hs2, hz2⟩ := eldtBuf_push_struct_any b1 (idxMap (π.steps.length - 1)) _
    ⟨cnf.map (fun C => rep (clauseToBDKLK C)) ++ Γ_dt, []⟩ hlastIdx
    (fun X hX => by
      simp only [seqLKToBP, cnfLKSeq, List.map_map] at hX
      exact List.mem_append_left _ (by simpa [Function.comp_def] using hX))
    (fun _ h => by simp [seqLKToBP, cnfLKSeq] at h)
  obtain ⟨b3, idx3, hs3, hz3⟩ := hCutClauses cnf b2 k2 (fun _ h => h) hs2
  have hs3' : b3.seqAt idx3 = some (cnfEDTSeq cnf) := hs3
  refine ⟨b3.toProof hs3', ?_⟩
  dsimp only [eLDTCNFSystem, lkCNFSystem]
  rw [b3.toProof_size hs3']
  set S := π.size + cnfSize cnf + n + 2
  have hΓdtSz : (Γ_dt.map EDTForm.size).sum ≤ 2 * cnfSize cnf + 1 := by
    have h1 := cnfDTSeq_size_le cnf
    have hmap : (Γ_dt.map EDTForm.size).sum = ((cnf.map dtDisj).map DTForm.size).sum := by
      dsimp only [Γ_dt]; rw [List.map_map, List.map_map]; congr 1
      apply List.map_congr_left; intro C _; exact size_dtToEDT (dtDisj C)
    simp only [cnfDTSeq, BDKSeq.size, List.map_nil, List.sum_nil] at h1; omega
  have hCnfLen : cnf.length ≤ cnfSize cnf := by
    have : ∀ xs : List (Clause n), xs.length ≤ cnfSize xs := by
      intro xs; induction xs with
      | nil => simp [cnfSize]
      | cons C Cs ih => simp only [cnfSize, List.length_cons]; omega
    exact this cnf
  have hRepSum : ((cnf.map (fun C => rep (clauseToBDKLK C))).map EDTForm.size).sum ≤
      cnf.length := by
    have : ∀ xs : List (Clause n), (∀ D ∈ xs, D ∈ cnf) →
        ((xs.map (fun D => rep (clauseToBDKLK D))).map EDTForm.size).sum ≤ xs.length := by
      intro xs hxs; induction xs with
      | nil => simp
      | cons D Ds ihD =>
          have hD := (hCnfCov D (hxs D List.mem_cons_self)).root_size_eq_one rfl rfl
          have hDs := ihD (fun E hE => hxs E (List.mem_cons_of_mem _ hE))
          simp only [List.map_cons, List.sum_cons, List.length_cons, hD]; omega
    exact this cnf (fun _ h => h)
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := by
    calc S ^ 2 = S ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ S ^ 2 * S := Nat.mul_le_mul_left _ (by omega)
      _ = S ^ 3 := by ring
  have hCnfTerm : cnf.length * (40 * (cnfSize cnf + 1) ^ 2 + cnf.length +
      (Γ_dt.map EDTForm.size).sum + 2) ≤ 45 * S ^ 3 := by
    have h1 : 40 * (cnfSize cnf + 1) ^ 2 + cnf.length + (Γ_dt.map EDTForm.size).sum + 2 ≤
        45 * S ^ 2 := by
      have : (cnfSize cnf + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have h2 := Nat.mul_le_mul (show cnf.length ≤ S by omega) h1
    have hr : S * (45 * S ^ 2) = 45 * S ^ 3 := by ring
    omega
  have hq : (π.steps.map (fun s => s.sequent.size BDKLKForm.size)).sum = π.size := rfl
  have he0 : (ELDTBuf.empty env).size = 0 := rfl
  rw [hq, he0, Nat.zero_add] at hb1z
  simp only [cnfEDTSeq, BDKSeq.size, List.map_append, List.sum_append, List.map_nil,
    List.sum_nil, Nat.add_zero] at hz2 hz3 ⊢
  change env.size + b3.size + ((Γ_dt.map EDTForm.size).sum + 1) ≤ 2000 * S ^ 3
  omega


/-- **Theorem 6.1 (`eLNDT` / `LK` form):** `eLNDT` polynomially simulates unrestricted `LK`. -/
theorem eLNDT_p_simulates_lk : PSimulates eLNDTCNFSystem lkCNFSystem :=
  psimulates_trans eLNDT_p_simulates_eLDT eLDT_p_simulates_lk

/-- **Theorem 6.1 (DAG Frege form):** `eLDT` polynomially simulates live `DAGFrege`. -/
theorem eLDT_p_simulates_dagFrege : PSimulates eLDTCNFSystem dagFregeCNFSystem :=
  psimulates_trans eLDT_p_simulates_lk lk_p_simulates_dagFrege

/-- **Theorem 6.1 (`eLNDT` / DAG Frege form):** `eLNDT` polynomially simulates live `DAGFrege`. -/
theorem eLNDT_p_simulates_dagFrege : PSimulates eLNDTCNFSystem dagFregeCNFSystem :=
  psimulates_trans eLNDT_p_simulates_eLDT eLDT_p_simulates_dagFrege

/-! ## Section 2: Theorem 6.2 — Quasipolynomial Simulation of `eLNDT` by `LK` and `DAGFrege` -/

/-! ### Part 2.1: Topologically Rank-Sorted Subformula DAG -/

/-- Structural rank of an `ENDTForm n` parameterized by an extension-variable rank map `rExt`.
The constant `.const true` is the unique rank-`0` formula; every outgoing edge strictly lowers
the rank. -/
def endtRankAux {n : Nat} (rExt : Nat → Nat) : ENDTForm n → Nat
  | .const true => 0
  | .const false => 1
  | .atom _ => 1
  | .ext i => rExt i + 1
  | .ite lo _ hi => max (endtRankAux rExt lo) (endtRankAux rExt hi) + 1
  | .or A B => max (endtRankAux rExt A) (endtRankAux rExt B) + 1

private theorem endtRankAux_congr_lt {n : Nat} (r₁ r₂ : Nat → Nat) (b : Nat)
    (h : ∀ j < b, r₁ j = r₂ j) :
    ∀ A : ENDTForm n, A.extVarsLt b = true → endtRankAux r₁ A = endtRankAux r₂ A
  | .const true, _ => rfl
  | .const false, _ => rfl
  | .atom _, _ => rfl
  | .ext i, hi => by
      simp only [ENDTForm.extVarsLt, decide_eq_true_eq] at hi
      simp only [endtRankAux, h i hi]
  | .ite lo _ hi, hlt => by
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at hlt
      simp only [endtRankAux, endtRankAux_congr_lt r₁ r₂ b h lo hlt.1,
        endtRankAux_congr_lt r₁ r₂ b h hi hlt.2]
  | .or A B, hlt => by
      simp only [ENDTForm.extVarsLt, Bool.and_eq_true] at hlt
      simp only [endtRankAux, endtRankAux_congr_lt r₁ r₂ b h A hlt.1,
        endtRankAux_congr_lt r₁ r₂ b h B hlt.2]

/-- Well-founded rank assigned to extension variable `i` under acyclic definitions `defs`. -/
def endtExtRank {n : Nat} (defs : List (ENDTForm n)) (i : Nat) : Nat :=
  match defs[i]? with
  | none => 1
  | some D => endtRankAux (fun j => if j < i then endtExtRank defs j else 0) D + 1
termination_by i

/-- Topological rank of an `ENDTForm n` under acyclic extension definitions `defs`. -/
def endtNodeRank {n : Nat} (defs : List (ENDTForm n)) (A : ENDTForm n) : Nat :=
  endtRankAux (endtExtRank defs) A

private theorem endtNodeRank_eq_zero_iff {n : Nat} (defs : List (ENDTForm n)) (A : ENDTForm n) :
    endtNodeRank defs A = 0 ↔ A = .const true := by
  cases A with
  | const b => cases b <;> simp [endtNodeRank, endtRankAux]
  | atom _ | ext _ | ite _ _ _ | or _ _ => simp [endtNodeRank, endtRankAux]

private theorem endtNodeRank_ext_gt {n : Nat} {defs : List (ENDTForm n)}
    (hac : acyclicENDTDefs defs = true) {i : Nat} {D : ENDTForm n} (hdef : defs[i]? = some D) :
    endtNodeRank defs D < endtNodeRank defs (.ext i) := by
  have hlt : D.extVarsLt i = true := (acyclicENDTDefs_iff defs).mp hac i D hdef
  have hcongr : endtRankAux (fun j => if j < i then endtExtRank defs j else 0) D =
      endtNodeRank defs D :=
    endtRankAux_congr_lt _ _ i (fun j hj => by simp [hj]) D hlt
  have heq : endtExtRank defs i = endtNodeRank defs D + 1 := by
    rw [endtExtRank, hdef]; dsimp only; rw [hcongr]
  simp only [endtNodeRank, endtRankAux, heq]; omega

private theorem endtNodeRank_ite_lt {n : Nat} (defs : List (ENDTForm n))
    (lo hi : ENDTForm n) (p : Lit n) :
    endtNodeRank defs lo < endtNodeRank defs (.ite lo p hi) ∧
    endtNodeRank defs hi < endtNodeRank defs (.ite lo p hi) := by
  simp only [endtNodeRank, endtRankAux]; omega

private theorem endtNodeRank_or_lt {n : Nat} (defs : List (ENDTForm n)) (A B : ENDTForm n) :
    endtNodeRank defs A < endtNodeRank defs (.or A B) ∧
    endtNodeRank defs B < endtNodeRank defs (.or A B) := by
  simp only [endtNodeRank, endtRankAux]; omega

/-- All syntactic subformulas of an `ENDTForm n`, including queried decision atoms `.atom p`. -/
def endtSubforms {n : Nat} : ENDTForm n → List (ENDTForm n)
  | .const b => [.const b]
  | .atom p => [.atom p]
  | .ext i => [.ext i]
  | .ite lo p hi => .ite lo p hi :: .atom p :: (endtSubforms lo ++ endtSubforms hi)
  | .or A B => .or A B :: (endtSubforms A ++ endtSubforms B)

private theorem mem_endtSubforms_self {n : Nat} : ∀ A : ENDTForm n, A ∈ endtSubforms A
  | .const _ | .atom _ | .ext _ | .ite _ _ _ | .or _ _ => List.mem_cons_self

private theorem endtSubforms_length_le {n : Nat} :
    ∀ A : ENDTForm n, (endtSubforms A).length ≤ 2 * A.size
  | .const _ | .atom _ | .ext _ => by simp [endtSubforms, ENDTForm.size]
  | .ite lo _ hi => by
      have h1 := endtSubforms_length_le lo; have h2 := endtSubforms_length_le hi
      simp only [endtSubforms, List.length_cons, List.length_append, ENDTForm.size]; omega
  | .or A B => by
      have h1 := endtSubforms_length_le A; have h2 := endtSubforms_length_le B
      simp only [endtSubforms, List.length_cons, List.length_append, ENDTForm.size]; omega

private theorem endtSubforms_trans {n : Nat} :
    ∀ {A B C : ENDTForm n}, B ∈ endtSubforms A → C ∈ endtSubforms B → C ∈ endtSubforms A
  | .const _, _, _, hB, hC => by
      obtain rfl := List.mem_singleton.mp hB; exact hC
  | .atom _, _, _, hB, hC => by
      obtain rfl := List.mem_singleton.mp hB; exact hC
  | .ext _, _, _, hB, hC => by
      obtain rfl := List.mem_singleton.mp hB; exact hC
  | .ite lo p hi, B, C, hB, hC => by
      rcases List.mem_cons.mp hB with rfl | hB1
      · exact hC
      · rcases List.mem_cons.mp hB1 with rfl | hB2
        · obtain rfl := List.mem_singleton.mp hC
          exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_append.mp hB2 with hL | hR
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_left _ (endtSubforms_trans hL hC)))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_append_right _ (endtSubforms_trans hR hC)))
  | .or A B, X, C, hX, hC => by
      rcases List.mem_cons.mp hX with rfl | hX1
      · exact hC
      · rcases List.mem_append.mp hX1 with hL | hR
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (endtSubforms_trans hL hC))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ (endtSubforms_trans hR hC))

/-- Insert `x` into a rank-sorted list preserving non-decreasing rank order. -/
def insertSorted {α : Type} (rk : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if rk x ≤ rk y then x :: y :: ys else y :: insertSorted rk x ys

/-- Deduplicate and sort a list in non-decreasing `rk` order. -/
def dedupSort {α : Type} [DecidableEq α] (rk : α → Nat) : List α → List α
  | [] => []
  | x :: xs =>
      let s := dedupSort rk xs
      if x ∈ s then s else insertSorted rk x s

private theorem mem_insertSorted {α : Type} (rk : α → Nat) (x a : α) :
    ∀ xs : List α, a ∈ insertSorted rk x xs ↔ a = x ∨ a ∈ xs
  | [] => by simp [insertSorted]
  | y :: ys => by
      dsimp only [insertSorted]; split
      · simp
      · rw [List.mem_cons, mem_insertSorted rk x a ys, List.mem_cons]; tauto

private theorem insertSorted_length {α : Type} (rk : α → Nat) (x : α) :
    ∀ xs : List α, (insertSorted rk x xs).length = xs.length + 1
  | [] => rfl
  | y :: ys => by dsimp only [insertSorted]; split <;> simp [insertSorted_length rk x ys]

private theorem insertSorted_nodup {α : Type} (rk : α → Nat) (x : α) :
    ∀ {xs : List α}, xs.Nodup → x ∉ xs → (insertSorted rk x xs).Nodup
  | [], _, _ => List.nodup_singleton x
  | y :: ys, hnd, hnx => by
      obtain ⟨hny, hndys⟩ := List.nodup_cons.mp hnd
      have hxy : x ≠ y := fun h => hnx (h ▸ List.mem_cons_self)
      have hnys : x ∉ ys := fun h => hnx (List.mem_cons_of_mem _ h)
      dsimp only [insertSorted]; split
      · exact List.nodup_cons.mpr ⟨hnx, hnd⟩
      · refine List.nodup_cons.mpr ⟨?_, insertSorted_nodup rk x hndys hnys⟩
        rw [mem_insertSorted]; rintro (rfl | hy); exact hxy rfl; exact hny hy

private theorem insertSorted_pairwise {α : Type} (rk : α → Nat) (x : α) :
    ∀ {xs : List α}, xs.Pairwise (fun a b => rk a ≤ rk b) →
      (insertSorted rk x xs).Pairwise (fun a b => rk a ≤ rk b)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
      obtain ⟨hy, hpys⟩ := List.pairwise_cons.mp hp
      dsimp only [insertSorted]; split
      · rename_i hxy
        exact List.pairwise_cons.mpr ⟨fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hzy
          · exact hxy
          · exact Nat.le_trans hxy (hy z hzy), hp⟩
      · rename_i hxy
        refine List.pairwise_cons.mpr ⟨fun z hz => ?_, insertSorted_pairwise rk x hpys⟩
        rcases (mem_insertSorted rk x z ys).mp hz with rfl | hzy
        · omega
        · exact hy z hzy

private theorem mem_dedupSort {α : Type} [DecidableEq α] (rk : α → Nat) (a : α) :
    ∀ xs : List α, a ∈ dedupSort rk xs ↔ a ∈ xs
  | [] => by simp [dedupSort]
  | x :: xs => by
      dsimp only [dedupSort]; split
      · rename_i hmem
        rw [mem_dedupSort rk a xs, List.mem_cons]
        have hx := (mem_dedupSort rk x xs).mp hmem
        exact ⟨Or.inr, fun h => h.elim (fun h1 => h1 ▸ hx) id⟩
      · rw [mem_insertSorted, mem_dedupSort rk a xs, List.mem_cons]

private theorem dedupSort_length_le {α : Type} [DecidableEq α] (rk : α → Nat) :
    ∀ xs : List α, (dedupSort rk xs).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := dedupSort_length_le rk xs
      dsimp only [dedupSort]; split
      · simp only [List.length_cons]; omega
      · rw [insertSorted_length]; simp only [List.length_cons]; omega

private theorem dedupSort_nodup {α : Type} [DecidableEq α] (rk : α → Nat) :
    ∀ xs : List α, (dedupSort rk xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      dsimp only [dedupSort]; split
      · exact dedupSort_nodup rk xs
      · rename_i hnx; exact insertSorted_nodup rk x (dedupSort_nodup rk xs) hnx

private theorem dedupSort_pairwise {α : Type} [DecidableEq α] (rk : α → Nat) :
    ∀ xs : List α, (dedupSort rk xs).Pairwise (fun a b => rk a ≤ rk b)
  | [] => List.Pairwise.nil
  | x :: xs => by
      dsimp only [dedupSort]; split
      · exact dedupSort_pairwise rk xs
      · exact insertSorted_pairwise rk x (dedupSort_pairwise rk xs)

private theorem getElem?_idxOf_eq {α : Type} [DecidableEq α] {V : List α} {a : α} (ha : a ∈ V) :
    V[V.idxOf a]? = some a := by
  have hlt : V.idxOf a < V.length := List.idxOf_lt_length_of_mem ha
  rw [List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]

private theorem getElem?_eq_some_iff_idxOf {α : Type} [DecidableEq α] {V : List α}
    (hnd : V.Nodup) {a : α} (ha : a ∈ V) {w : Nat} (hw : w < V.length) :
    V[w]? = some a ↔ w = V.idxOf a := by
  rw [List.getElem?_eq_getElem hw, Option.some.injEq]
  constructor
  · intro heq
    have hlt := List.idxOf_lt_length_of_mem ha
    exact (List.Nodup.getElem_inj_iff hnd).mp (heq.trans (List.getElem_idxOf hlt).symm)
  · rintro rfl; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)

private theorem idxOf_lt_of_rk_lt {α : Type} [DecidableEq α] {rk : α → Nat} {V : List α}
    (hp : V.Pairwise (fun a b => rk a ≤ rk b)) {a b : α} (ha : a ∈ V) (hb : b ∈ V)
    (hlt : rk a < rk b) : V.idxOf a < V.idxOf b := by
  by_contra hge
  have hne : a ≠ b := fun h => by subst h; omega
  have hltA := List.idxOf_lt_length_of_mem ha
  have hltB := List.idxOf_lt_length_of_mem hb
  have hneq : V.idxOf b ≠ V.idxOf a := fun h => by
    have h1 : V[V.idxOf b]'hltB = V[V.idxOf a]'hltA := by simp [h]
    rw [List.getElem_idxOf hltB, List.getElem_idxOf hltA] at h1; exact hne h1.symm
  have hba : V.idxOf b < V.idxOf a := by omega
  have hle := (List.pairwise_iff_getElem.mp hp) (V.idxOf b) (V.idxOf a) hltB hltA hba
  rw [List.getElem_idxOf hltB, List.getElem_idxOf hltA] at hle; omega

private theorem idxOf_true_eq_zero {n : Nat} {defs : List (ENDTForm n)} {V : List (ENDTForm n)}
    (hp : V.Pairwise (fun a b => endtNodeRank defs a ≤ endtNodeRank defs b))
    (ht : .const true ∈ V) : V[0]? = some (.const true) ∧ V.idxOf (.const true) = 0 := by
  cases V with
  | nil => cases ht
  | cons x xs =>
      have hx : x = .const true := by
        rcases List.mem_cons.mp ht with rfl | hxs
        · rfl
        · have hle := (List.pairwise_cons.mp hp).1 (.const true) hxs
          have hr0 : endtNodeRank defs (.const true) = 0 := rfl
          exact (endtNodeRank_eq_zero_iff defs x).mp (by omega)
      subst hx; simp

/-- Raw subformula list for an `eLNDT` proof `(env, steps)`. -/
def subDAGRaw {n : Nat} (env : ENDTExtEnv n) (steps : List (ELNDTStep n)) : List (ENDTForm n) :=
  .const true :: (List.range env.defs.length).map .ext ++
    env.defs.flatMap endtSubforms ++
    steps.flatMap (fun s => (s.sequent.ant ++ s.sequent.suc).flatMap endtSubforms)

/-- Topologically rank-sorted, duplicate-free subformula DAG for an `eLNDT` proof. -/
def subDAG {n : Nat} (env : ENDTExtEnv n) (steps : List (ELNDTStep n)) : List (ENDTForm n) :=
  dedupSort (endtNodeRank env.defs) (subDAGRaw env steps)

private theorem flatMap_endtSubforms_length_le {n : Nat} :
    ∀ xs : List (ENDTForm n), (xs.flatMap endtSubforms).length ≤ 2 * (xs.map ENDTForm.size).sum
  | [] => by simp
  | x :: xs => by
      have h1 := endtSubforms_length_le x; have h2 := flatMap_endtSubforms_length_le xs
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]; omega

private theorem subDAG_length_le {n : Nat} (env : ENDTExtEnv n) (steps : List (ELNDTStep n)) :
    (subDAG env steps).length ≤
      4 * (env.size + (steps.map (fun s => s.sequent.size ENDTForm.size)).sum) + 2 := by
  have hstepsSub : ∀ ss : List (ELNDTStep n),
      (ss.flatMap (fun s => (s.sequent.ant ++ s.sequent.suc).flatMap endtSubforms)).length ≤
        2 * (ss.map (fun s => s.sequent.size ENDTForm.size)).sum := by
    intro ss; induction ss with
    | nil => simp
    | cons s sr ih =>
        have hsq := flatMap_endtSubforms_length_le (s.sequent.ant ++ s.sequent.suc)
        rw [List.map_append, List.sum_append] at hsq
        have hhd : s.sequent.size ENDTForm.size =
            (s.sequent.ant.map ENDTForm.size).sum + (s.sequent.suc.map ENDTForm.size).sum + 1 := rfl
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        omega
  have h1 : (subDAG env steps).length ≤ (subDAGRaw env steps).length :=
    dedupSort_length_le (endtNodeRank env.defs) (subDAGRaw env steps)
  have hdefLen := env.length_le_size
  have hdefSub : (env.defs.flatMap endtSubforms).length ≤ 2 * env.size := by
    have ha := flatMap_endtSubforms_length_le env.defs
    have hb : (env.defs.map ENDTForm.size).sum ≤ env.size := by
      have : ∀ xs : List (ENDTForm n),
          (xs.map ENDTForm.size).sum ≤ (xs.map (fun D => D.size + 1)).sum := by
        intro xs; induction xs with | nil => simp | cons _ _ ih => simp; omega
      exact this env.defs
    omega
  have hs := hstepsSub steps
  simp only [subDAGRaw, List.cons_append, List.length_cons, List.length_append, List.length_map,
    List.length_range] at h1
  omega

/-! ### Part 2.2: Unit-Size Edge Formula and Dyadic Midpoint Reachability (BDK20 §6.2 Eq. (22)) -/

/-- Unit-size `LK` edge-condition formula `edgeStep V env u v` expressing a direct single-step
evaluation transition from vertex `u` to vertex `v` in the subformula DAG `V`. -/
def edgeStep {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n) (u v : Nat) : BDKLKForm n :=
  match V[u]?, V[v]? with
  | some (.atom p), some (.const true) => .atom p
  | some (.ext i), some B =>
      match env.defs[i]? with
      | some D => if decide (B = D) then .const true else .const false
      | none => .const false
  | some (.or A B), some C =>
      if decide (C = A) || decide (C = B) then .const true else .const false
  | some (.ite A p B), some C =>
      if decide (C = A) && decide (C = B) then .const true
      else if decide (C = A) then .atom (negLit p)
      else if decide (C = B) then .atom p
      else .const false
  | _, _ => .const false

/-- Every edge-condition formula `edgeStep V env u v` has syntactic size `1`. -/
theorem edgeStep_size_eq_one {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n) (u v : Nat) :
    (edgeStep V env u v).size = 1 := by
  unfold edgeStep
  split
  · rfl
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl

/-! ### Part 2.4: Node Equivalences, `eLNDT` Step Simulation, Theorem 6.2 & Master Synthesis -/

/-- Reachability encoding of an `ENDTForm n` inside the subformula DAG `V` at depth `D`. -/
def reachForm {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n) (D : Nat)
    (A : ENDTForm n) : BDKLKForm n :=
  dyReach (edgeStep V env) D 0 (V.idxOf A) 0

/-- Translate an `eLNDT` sequent pointwise via `reachForm V env D`. -/
def seqENDTToReach {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n) (D : Nat)
    (S : BDKSeq (ENDTForm n)) : BDKSeq (BDKLKForm n) :=
  ⟨S.ant.map (reachForm V env D), S.suc.map (reachForm V env D)⟩

private theorem reachForm_size_le {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n) (D : Nat)
    (A : ENDTForm n) :
    (reachForm V env D A).size ≤ reachBase V.length ^ D :=
  dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 (V.idxOf A) 0 List.idxOf_le_length

private theorem seqENDTToReach_size_le {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (S : BDKSeq (ENDTForm n)) :
    (seqENDTToReach V env D S).size BDKLKForm.size ≤
      S.size ENDTForm.size * reachBase V.length ^ D := by
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  have hlist : ∀ xs : List (ENDTForm n),
      ((xs.map (reachForm V env D)).map BDKLKForm.size).sum ≤
        (xs.map ENDTForm.size).sum * reachBase V.length ^ D := by
    intro xs; induction xs with
    | nil => simp
    | cons X Xs ih =>
        have h1 := reachForm_size_le V env D X; have h2 := X.size_pos
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have : reachBase V.length ^ D ≤ X.size * reachBase V.length ^ D :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
  have ha := hlist S.ant; have hs := hlist S.suc
  simp only [seqENDTToReach, BDKSeq.size, Nat.add_mul, Nat.one_mul]; omega

/-- Reusable backward elimination on `reachForm V env D A`: given a uniform derivation of
`edgeStep V env (V.idxOf A) w, dyReach ... w 0, Γ ⟹ Δ` for every `w < V.idxOf A`, derive
`reachForm V env D A, Γ ⟹ Δ`. -/
private theorem lk_reach_elim_by_cases {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (A : ENDTForm n) (hA : A ∈ V) (hpos : 0 < V.idxOf A)
    (Γ Δ : List (BDKLKForm n)) (Bw : Nat) (b : LKBuf n (fun _ => true))
    (hBr : ∀ w, w < V.idxOf A → ∀ b₀ : LKBuf n (fun _ => true),
      ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
        (∀ m S, b₀.seqAt m = some S → b'.seqAt m = some S) ∧
        b'.seqAt idx = some ⟨edgeStep V env (V.idxOf A) w ::
          dyReach (edgeStep V env) D 0 w 0 :: Γ, Δ⟩ ∧
        b'.size ≤ b₀.size + Bw) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨reachForm V env D A :: Γ, Δ⟩ ∧
      b'.size ≤ b.size + reachBase V.length ^ (2 * D + 2) +
        (V.length + 1) * (Bw + 2 * (V.length + 2) * (reachBase V.length ^ D + 2) +
          2 * (Γ.map BDKLKForm.size).sum + 2 * (Δ.map BDKLKForm.size).sum + 10) := by
  set u := V.idxOf A
  have huM : u < V.length := List.idxOf_lt_length_of_mem hA
  have hSz : ∀ w, w ≤ V.length → (dyReach (edgeStep V env) D 0 w 0).size ≤ reachBase V.length ^ D :=
    fun w hw => dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 hw
  obtain ⟨b1, iE, h1o, h1s, h1z⟩ := lk_dyReach_step_elim (edgeStep_size_eq_one V env) V.length D 0 u 0
    (Nat.zero_le _) hpos (by omega) (by omega) b
  let ys := (List.range u).map (fun w =>
    BDKLKForm.and (edgeStep V env u w) (dyReach (edgeStep V env) D 0 w 0))
  have hysEq : (List.range (u - 0)).map (fun dw =>
      BDKLKForm.and (edgeStep V env u (0 + dw)) (dyReach (edgeStep V env) D 0 (0 + dw) 0)) = ys := by
    simp [ys]
  rw [hysEq] at h1s
  obtain ⟨b2, iW, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 iE _ ⟨reachForm V env D A :: Γ, ys ++ Δ⟩
    h1s (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_self)
    (fun Y hY => List.mem_append_left _ hY)
  have hCut : ∀ Y ∈ ys, ∀ b₀ : LKBuf n (fun _ => true),
      ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
        (∀ m S, b₀.seqAt m = some S → b'.seqAt m = some S) ∧
        b'.seqAt idx = some ⟨Y :: reachForm V env D A :: Γ, Δ⟩ ∧
        b'.size ≤ b₀.size + (Bw + reachBase V.length ^ D + reachBase V.length ^ D +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 4) := by
    intro Y hY b₀
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hY; rw [List.mem_range] at hw
    obtain ⟨ba, ia, hao, has, haz⟩ := hBr w hw b₀
    obtain ⟨bb, ib, hbo, hbs, hbz⟩ := lkBuf_push_andL ba ia (edgeStep V env u w)
      (dyReach (edgeStep V env) D 0 w 0) _
      ⟨.and (edgeStep V env u w) (dyReach (edgeStep V env) D 0 w 0) :: reachForm V env D A :: Γ, Δ⟩
      has List.mem_cons_self
      (fun _ h => by rcases mem_cons_or2 h with rfl | rfl | h1
                     · exact Or.inl rfl
                     · exact Or.inr (Or.inl rfl)
                     · exact Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))))
      (fun _ h => h)
    refine ⟨bb, ib, fun _ _ hm => hbo _ _ (hao _ _ hm), hbs, ?_⟩
    have hsw := hSz w (by omega); have hsu := reachForm_size_le V env D A
    have hew := edgeStep_size_eq_one V env u w
    simp only [BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size, hew] at hbz ⊢
    omega
  obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_cut_list (reachForm V env D A :: Γ) Δ _ ys b2 iW h2s hCut
  refine ⟨b3, idx, fun _ _ hm => h3o _ _ (h2o _ _ (h1o _ _ hm)), h3s, ?_⟩
  have hysLen : ys.length ≤ V.length := by simp only [ys, List.length_map, List.length_range]; omega
  have hysSum : (ys.map BDKLKForm.size).sum ≤ V.length * (reachBase V.length ^ D + 2) := by
    have haux : ∀ r, r ≤ u →
        (((List.range r).map (fun w =>
          BDKLKForm.and (edgeStep V env u w) (dyReach (edgeStep V env) D 0 w 0))).map
          BDKLKForm.size).sum ≤ r * (reachBase V.length ^ D + 2) := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r ih =>
          intro hr; rw [List.range_succ, List.map_append, List.map_append, List.sum_append]
          have h1 := ih (by omega); have h2 := hSz r (by omega)
          have h3 := edgeStep_size_eq_one V env u r
          simp only [List.map_singleton, List.sum_singleton, BDKLKForm.size, h3,
            Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans (haux u (Nat.le_refl _)) (Nat.mul_le_mul_right _ (by omega))
  have hsu := reachForm_size_le V env D A
  have h2m : 2 * (V.length + 2) * (reachBase V.length ^ D + 2) =
      2 * V.length * (reachBase V.length ^ D + 2) + 4 * reachBase V.length ^ D + 8 := by ring
  have hVm : V.length * (reachBase V.length ^ D + 2) ≤
      2 * V.length * (reachBase V.length ^ D + 2) := by
    have : 2 * V.length * (reachBase V.length ^ D + 2) =
        2 * (V.length * (reachBase V.length ^ D + 2)) := by ring
    omega
  have hB2 : b2.size ≤ b1.size + (2 * (V.length + 2) * (reachBase V.length ^ D + 2) +
      2 * (Γ.map BDKLKForm.size).sum + 2 * (Δ.map BDKLKForm.size).sum + 10) := by
    simp only [BDKSeq.size, List.map_cons, List.sum_cons, List.map_append, List.sum_append] at h2z
    omega
  have hCut2 : ys.length * (Bw + reachBase V.length ^ D + reachBase V.length ^ D +
      (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 4 +
      ((reachForm V env D A :: Γ).map BDKLKForm.size).sum +
      (ys.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 2) ≤
      V.length * (Bw + 2 * (V.length + 2) * (reachBase V.length ^ D + 2) +
        2 * (Γ.map BDKLKForm.size).sum + 2 * (Δ.map BDKLKForm.size).sum + 10) := by
    apply Nat.mul_le_mul hysLen
    simp only [List.map_cons, List.sum_cons]; omega
  have hMulSplit : (V.length + 1) * (Bw + 2 * (V.length + 2) * (reachBase V.length ^ D + 2) +
      2 * (Γ.map BDKLKForm.size).sum + 2 * (Δ.map BDKLKForm.size).sum + 10) =
      V.length * (Bw + 2 * (V.length + 2) * (reachBase V.length ^ D + 2) +
        2 * (Γ.map BDKLKForm.size).sum + 2 * (Δ.map BDKLKForm.size).sum + 10) +
      (Bw + 2 * (V.length + 2) * (reachBase V.length ^ D + 2) +
        2 * (Γ.map BDKLKForm.size).sum + 2 * (Δ.map BDKLKForm.size).sum + 10) := by ring
  omega

/-- Helper: when `edgeStep V env u w = .const true` with `w < u < V.length ≤ 2 ^ D`, derive
`dyReach ... w 0 ⟹ dyReach ... u 0` in `LKBuf`. -/
private theorem lk_reach_intro_true {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) {u w : Nat} (hwu : w < u) (huM : u < V.length)
    (he : edgeStep V env u w = .const true) (b : LKBuf n (fun _ => true)) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[dyReach (edgeStep V env) D 0 w 0], [dyReach (edgeStep V env) D 0 u 0]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 2) := by
  obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lk_dyReach_step_intro (edgeStep_size_eq_one V env) V.length D 0 u 0 w
    (Nat.zero_le _) (Nat.zero_le _) hwu (by omega) (by omega) b
  rw [he] at h1s
  obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_any b1
    (.axTrue ⟨[], [.const true]⟩) (by simp [BDKSepLKStep.isValid])
  obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 i2 i1 (.const true) _ _
    ⟨[dyReach (edgeStep V env) D 0 w 0], [dyReach (edgeStep V env) D 0 u 0]⟩
    h2s (h2o _ _ h1s) (fun _ h => by cases h) (fun _ h => Or.inl (List.mem_singleton.mp h))
    (fun _ h => List.mem_cons.mp h) (fun _ h => h)
  refine ⟨b3, idx, fun _ _ hm => h3o _ _ (h2o _ _ (h1o _ _ hm)), h3s, ?_⟩
  have hRstep := reachBase_pow_step_le V.length D (2 * D + 2) (by omega)
  have hRpos := reachBase_pow_pos V.length D
  have hsu := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 u 0 (by omega)
  have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 (by omega)
  simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, BDKLKForm.size] at h2z h3z ⊢
  omega

private theorem reach_elim_budget_le (M D G : Nat) (hG : G ≤ 4 * reachBase M ^ D + 10) :
    reachBase M ^ (2 * D + 2) +
      (M + 1) * (12 * reachBase M ^ (2 * D + 2) +
        2 * (M + 2) * (reachBase M ^ D + 2) + G + 10) ≤
      2 * reachBase M ^ (2 * D + 3) := by
  have hRge : 1600 ≤ reachBase M := reachBase_ge M
  have hR2ge : 1600 ≤ reachBase M ^ (2 * D + 2) :=
    Nat.le_trans hRge (Nat.le_trans (Nat.pow_one _).symm.le (reachBase_pow_mono M (by omega)))
  have hM20 : 20 * (M + 2) ≤ reachBase M := reachBase_M_le M
  have hRpow : reachBase M ^ D ≤ reachBase M ^ (2 * D + 2) := reachBase_pow_mono M (by omega)
  have hRpos : 1 ≤ reachBase M ^ D := reachBase_pow_pos M D
  have h1 : (M + 2) * (reachBase M ^ D + 2) ≤ reachBase M ^ (2 * D + 2) := by
    have hRD1 : (M + 2) * (reachBase M ^ D + 2) ≤ reachBase M * (3 * reachBase M ^ D) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hRD2 : reachBase M * (3 * reachBase M ^ D) ≤ reachBase M ^ (2 * D + 2) := by
      have hr : reachBase M ^ (2 * D + 2) = reachBase M ^ 2 * reachBase M ^ (2 * D) := by
        rw [← Nat.pow_add]; congr 1; omega
      have hDD : reachBase M ^ D ≤ reachBase M ^ (2 * D) := reachBase_pow_mono M (by omega)
      have h3R : 3 * reachBase M ≤ reachBase M ^ 2 := by nlinarith only [hRge]
      have hmul := Nat.mul_le_mul h3R hDD
      have hrew : reachBase M * (3 * reachBase M ^ D) = (3 * reachBase M) * reachBase M ^ D := by ring
      rw [hr, hrew]; exact hmul
    exact Nat.le_trans hRD1 hRD2
  have h1' : 2 * (M + 2) * (reachBase M ^ D + 2) = 2 * ((M + 2) * (reachBase M ^ D + 2)) := by ring
  have h2 : (M + 1) * (12 * reachBase M ^ (2 * D + 2) +
      2 * (M + 2) * (reachBase M ^ D + 2) + G + 10) ≤ reachBase M ^ (2 * D + 3) := by
    have ha := Nat.mul_le_mul (show M + 1 ≤ M + 2 by omega)
      (show 12 * reachBase M ^ (2 * D + 2) + 2 * (M + 2) * (reachBase M ^ D + 2) + G + 10 ≤
        20 * reachBase M ^ (2 * D + 2) by omega)
    have hb : (M + 2) * (20 * reachBase M ^ (2 * D + 2)) =
        (20 * (M + 2)) * reachBase M ^ (2 * D + 2) := by ring
    have hd : reachBase M * reachBase M ^ (2 * D + 2) = reachBase M ^ (2 * D + 3) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    exact Nat.le_trans ha (by rw [hb, ← hd]; exact Nat.mul_le_mul_right _ hM20)
  have h3 : reachBase M ^ (2 * D + 2) ≤ reachBase M ^ (2 * D + 3) := reachBase_pow_mono M (by omega)
  omega

/-- Node gadget for `.const false`: `reachForm V env D (.const false) ⟹ ∅`. -/
private theorem lk_reach_constFalse {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    (ht : .const true ∈ V) (hf : .const false ∈ V) (b : LKBuf n (fun _ => true)) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D (.const false)], []⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3) := by
  have h0 := idxOf_true_eq_zero hp ht
  have hpos : 0 < V.idxOf (.const false) := by
    rw [← h0.2]; exact idxOf_lt_of_rk_lt hp ht hf (by simp [endtNodeRank, endtRankAux])
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 2) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_elim_by_cases V env D hVD (.const false) hf hpos [] []
    (12 * reachBase V.length ^ (2 * D + 2)) b (fun w hw b₀ => by
      have he : edgeStep V env (V.idxOf (.const false)) w = .const false := by
        unfold edgeStep; rw [getElem?_idxOf_eq hf]
      obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
        (.axFalse ⟨[edgeStep V env (V.idxOf (.const false)) w, dyReach (edgeStep V env) D 0 w 0], []⟩)
        (by rw [he]; simp [BDKSepLKStep.isValid])
      refine ⟨b1, i1, h1o, h1s, ?_⟩
      have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0
        (by have := List.idxOf_lt_length_of_mem hf; omega)
      simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, edgeStep_size_eq_one] at h1z; omega)
  refine ⟨b', idx, ho, hs, ?_⟩
  have hbud := reach_elim_budget_le V.length D 0 (by omega)
  simp only [Nat.add_zero] at hbud
  simp only [List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hz; omega

/-- Node gadgets for `.atom p`: both `.atom p ⟹ reachForm (.atom p)` and
`reachForm (.atom p) ⟹ .atom p`. -/
private theorem lk_reach_atom {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (hnd : V.Nodup)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    (ht : .const true ∈ V) (p : Lit n) (hat : .atom p ∈ V) (b : LKBuf n (fun _ => true)) :
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[.atom p], [reachForm V env D (.atom p)]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D (.atom p)], [.atom p]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) := by
  set u := V.idxOf (.atom p)
  have h0 := idxOf_true_eq_zero hp ht
  have huM : u < V.length := List.idxOf_lt_length_of_mem hat
  have hpos : 0 < u := by
    dsimp [u]; rw [← h0.2]; exact idxOf_lt_of_rk_lt hp ht hat (by simp [endtNodeRank, endtRankAux])
  have hRstep := reachBase_pow_step_le V.length D (2 * D + 2) (by omega)
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 2) :=
    reachBase_pow_mono V.length (by omega)
  have hRpow3 : reachBase V.length ^ (2 * D + 2) ≤ reachBase V.length ^ (2 * D + 3) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  have he0 : edgeStep V env u 0 = .atom p := by
    dsimp only [edgeStep, u]; rw [getElem?_idxOf_eq hat, h0.1]
  constructor
  · obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lk_dyReach_step_intro (edgeStep_size_eq_one V env) V.length D 0 u 0 0
      (Nat.zero_le _) (Nat.zero_le _) hpos (by omega) (by omega) b
    rw [he0, dyReach_self] at h1s
    obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_any b1
      (.axTrue ⟨[], [.const true]⟩) (by simp [BDKSepLKStep.isValid])
    obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 i2 i1 (.const true) _ _
      ⟨[.atom p], [reachForm V env D (.atom p)]⟩ h2s (h2o _ _ h1s) (fun _ h => by cases h)
      (fun _ h => Or.inl (List.mem_singleton.mp h))
      (fun _ h => mem_cons_or_swap h) (fun _ h => h)
    refine ⟨b3, idx, fun _ _ hm => h3o _ _ (h2o _ _ (h1o _ _ hm)), h3s, ?_⟩
    have hsu := reachForm_size_le V env D (.atom p)
    simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, BDKLKForm.size] at h2z h3z ⊢; omega
  · obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_elim_by_cases V env D hVD (.atom p) hat hpos [] [.atom p]
      (12 * reachBase V.length ^ (2 * D + 2)) b (fun w hw b₀ => by
        have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 (by omega)
        by_cases hw0 : w = 0
        · subst hw0
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
            (.axId p ⟨[edgeStep V env u 0, dyReach (edgeStep V env) D 0 0 0], [.atom p]⟩)
            (by rw [he0]; simp [BDKSepLKStep.isValid])
          refine ⟨b1, i1, h1o, h1s, ?_⟩
          simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at h1z; omega
        · have hew : edgeStep V env u w = .const false := by
            have hne : V[w]? ≠ some (.const true) := by
              intro h; have := (getElem?_eq_some_iff_idxOf hnd ht (by omega)).mp h
              rw [h0.2] at this; exact hw0 this
            dsimp only [edgeStep, u]; rw [getElem?_idxOf_eq hat]
            cases hvw : V[w]? with
            | none => rfl
            | some B =>
                cases B with
                | const c => cases c; rfl; exact absurd hvw hne
                | atom _ | ext _ | ite _ _ _ | or _ _ => rfl
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
            (.axFalse ⟨[edgeStep V env u w, dyReach (edgeStep V env) D 0 w 0], [.atom p]⟩)
            (by rw [hew]; simp [BDKSepLKStep.isValid])
          refine ⟨b1, i1, h1o, h1s, ?_⟩
          simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at h1z; omega)
    refine ⟨b', idx, ho, hs, ?_⟩
    have hbud := reach_elim_budget_le V.length D (2 * 1) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.add_zero,
      BDKLKForm.size] at hz; omega

/-- Node gadgets for extension variable `.ext i`: bidirectional equivalence between `reachForm (.ext i)`
and `reachForm D_i` where `env.defs[i]? = some D_i`. -/
private theorem lk_reach_ext {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (hnd : V.Nodup)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    {i : Nat} {A : ENDTForm n} (hdef : env.defs[i]? = some A) (hext : .ext i ∈ V) (hA : A ∈ V)
    (b : LKBuf n (fun _ => true)) :
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D A], [reachForm V env D (.ext i)]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D (.ext i)], [reachForm V env D A]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) := by
  set u := V.idxOf (.ext i); set wA := V.idxOf A
  have huM : u < V.length := List.idxOf_lt_length_of_mem hext
  have hlt : wA < u := idxOf_lt_of_rk_lt hp hA hext (endtNodeRank_ext_gt env.acyclic hdef)
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 2) :=
    reachBase_pow_mono V.length (by omega)
  have hRpow3 : reachBase V.length ^ (2 * D + 2) ≤ reachBase V.length ^ (2 * D + 3) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  have heA : edgeStep V env u wA = .const true := by
    dsimp only [edgeStep, u, wA]; rw [getElem?_idxOf_eq hext, getElem?_idxOf_eq hA]; dsimp only; rw [hdef]; simp
  constructor
  · obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_intro_true V env D hVD hlt huM heA b
    exact ⟨b', idx, ho, hs, by omega⟩
  · obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_elim_by_cases V env D hVD (.ext i) hext (by omega) []
      [reachForm V env D A] (12 * reachBase V.length ^ (2 * D + 2)) b (fun w hw b₀ => by
        have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 (by omega)
        have hsA := reachForm_size_le V env D A
        by_cases hww : w = wA
        · subst hww
          obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec (reachForm V env D A) [edgeStep V env u wA] []
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b₀ _ hvi; rw [hsi] at h1s
          obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
            ⟨[edgeStep V env u wA, reachForm V env D A], [reachForm V env D A]⟩ h1s
            (fun _ h => mem_swap2 h) (fun _ h => h)
          refine ⟨b2, i2, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
          have h27 := reachBase_pow_step_le V.length (2 * D) (2 * D + 2) (by omega)
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, edgeStep_size_eq_one] at hzi h1z h2z ⊢
          have hzi' : (treeLK_id (reachForm V env D A) [edgeStep V env u wA] []).size ≤
              24 * (reachBase V.length ^ D) ^ 2 :=
            Nat.le_trans hzi (mul3_le_sq (by omega) (by omega))
          have hsq : 24 * (reachBase V.length ^ D) ^ 2 = 24 * reachBase V.length ^ (2 * D) := by
            rw [← Nat.pow_mul, show D * 2 = 2 * D by omega]
          omega
        · have hew : edgeStep V env u w = .const false := by
            have hne : V[w]? ≠ some A := fun h => hww ((getElem?_eq_some_iff_idxOf hnd hA (by omega)).mp h)
            dsimp only [edgeStep, u]; rw [getElem?_idxOf_eq hext]
            cases hvw : V[w]? with
            | none => rfl
            | some C => dsimp only; rw [hdef]; have hCA : C ≠ A := fun h => hne (h ▸ hvw); simp [hCA]
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
            (.axFalse ⟨[edgeStep V env u w, dyReach (edgeStep V env) D 0 w 0], [reachForm V env D A]⟩)
            (by rw [hew]; simp [BDKSepLKStep.isValid])
          refine ⟨b1, i1, h1o, h1s, ?_⟩
          simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, Nat.add_zero, edgeStep_size_eq_one] at h1z; omega)
    refine ⟨b', idx, ho, hs, ?_⟩
    have hsA := reachForm_size_le V env D A
    have hbud := reach_elim_budget_le V.length D (2 * (reachForm V env D A).size) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hz
    omega

/-- Node gadgets for disjunction `.or A B`: left/right introductions and disjunction elimination. -/
private theorem lk_reach_or {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (hnd : V.Nodup)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    {A B : ENDTForm n} (hAB : .or A B ∈ V) (hA : A ∈ V) (hB : B ∈ V)
    (b : LKBuf n (fun _ => true)) :
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D A], [reachForm V env D (.or A B)]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D B], [reachForm V env D (.or A B)]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D (.or A B)],
        [reachForm V env D A, reachForm V env D B]⟩ ∧
      b'.size ≤ b.size + 2 * reachBase V.length ^ (2 * D + 3)) := by
  set u := V.idxOf (.or A B); set wA := V.idxOf A; set wB := V.idxOf B
  have huM : u < V.length := List.idxOf_lt_length_of_mem hAB
  have hltA : wA < u := idxOf_lt_of_rk_lt hp hA hAB (endtNodeRank_or_lt env.defs A B).1
  have hltB : wB < u := idxOf_lt_of_rk_lt hp hB hAB (endtNodeRank_or_lt env.defs A B).2
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 2) :=
    reachBase_pow_mono V.length (by omega)
  have hRpow3 : reachBase V.length ^ (2 * D + 2) ≤ reachBase V.length ^ (2 * D + 3) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  have heA : edgeStep V env u wA = .const true := by
    dsimp only [edgeStep, u, wA]; rw [getElem?_idxOf_eq hAB, getElem?_idxOf_eq hA]; simp
  have heB : edgeStep V env u wB = .const true := by
    dsimp only [edgeStep, u, wB]; rw [getElem?_idxOf_eq hAB, getElem?_idxOf_eq hB]; simp
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_intro_true V env D hVD hltA huM heA b
    exact ⟨b', idx, ho, hs, by omega⟩
  · obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_intro_true V env D hVD hltB huM heB b
    exact ⟨b', idx, ho, hs, by omega⟩
  · obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_elim_by_cases V env D hVD (.or A B) hAB (by omega) []
      [reachForm V env D A, reachForm V env D B] (12 * reachBase V.length ^ (2 * D + 2)) b (fun w hw b₀ => by
        have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 (by omega)
        have hsA := reachForm_size_le V env D A; have hsB := reachForm_size_le V env D B
        have h27 := reachBase_pow_step_le V.length (2 * D) (2 * D + 2) (by omega)
        by_cases h1 : w = wA
        · subst h1
          obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec (reachForm V env D A) [edgeStep V env u wA] []
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b₀ _ hvi; rw [hsi] at h1s
          obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
            ⟨[edgeStep V env u wA, reachForm V env D A], [reachForm V env D A, reachForm V env D B]⟩
            h1s (fun _ h => mem_swap2 h)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          refine ⟨b2, i2, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, edgeStep_size_eq_one] at hzi h1z h2z ⊢
          have hzi' : (treeLK_id (reachForm V env D A) [edgeStep V env u wA] []).size ≤
              24 * (reachBase V.length ^ D) ^ 2 :=
            Nat.le_trans hzi (mul3_le_sq (by omega) (by omega))
          have hsq : 24 * (reachBase V.length ^ D) ^ 2 = 24 * reachBase V.length ^ (2 * D) := by
            rw [← Nat.pow_mul, show D * 2 = 2 * D by omega]
          omega
        · by_cases h2 : w = wB
          · subst h2
            obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec (reachForm V env D B) [edgeStep V env u wB] []
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b₀ _ hvi; rw [hsi] at h1s
            obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
              ⟨[edgeStep V env u wB, reachForm V env D B], [reachForm V env D A, reachForm V env D B]⟩
              h1s (fun _ h => mem_swap2 h)
              (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_of_mem _ List.mem_cons_self)
            refine ⟨b2, i2, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
            simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              Nat.add_zero, edgeStep_size_eq_one] at hzi h1z h2z ⊢
            have hzi' : (treeLK_id (reachForm V env D B) [edgeStep V env u wB] []).size ≤
                24 * (reachBase V.length ^ D) ^ 2 :=
              Nat.le_trans hzi (mul3_le_sq (by omega) (by omega))
            have hsq : 24 * (reachBase V.length ^ D) ^ 2 = 24 * reachBase V.length ^ (2 * D) := by
              rw [← Nat.pow_mul, show D * 2 = 2 * D by omega]
            omega
          · have hew : edgeStep V env u w = .const false := by
              have hneA : V[w]? ≠ some A := fun h => h1 ((getElem?_eq_some_iff_idxOf hnd hA (by omega)).mp h)
              have hneB : V[w]? ≠ some B := fun h => h2 ((getElem?_eq_some_iff_idxOf hnd hB (by omega)).mp h)
              dsimp only [edgeStep, u]; rw [getElem?_idxOf_eq hAB]
              cases hvw : V[w]? with
              | none => rfl
              | some C =>
                  have hCA : C ≠ A := fun h => hneA (h ▸ hvw)
                  have hCB : C ≠ B := fun h => hneB (h ▸ hvw)
                  simp [hCA, hCB]
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
              (.axFalse ⟨[edgeStep V env u w, dyReach (edgeStep V env) D 0 w 0],
                [reachForm V env D A, reachForm V env D B]⟩)
              (by rw [hew]; simp [BDKSepLKStep.isValid])
            refine ⟨b1, i1, h1o, h1s, ?_⟩
            simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, edgeStep_size_eq_one] at h1z; omega)
    refine ⟨b', idx, ho, hs, ?_⟩
    have hsA := reachForm_size_le V env D A; have hsB := reachForm_size_le V env D B
    have hbud := reach_elim_budget_le V.length D (2 * ((reachForm V env D A).size +
      (reachForm V env D B).size)) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.add_zero] at hz
    omega

/-- Node gadgets for decision node `.ite A p B`: all four `LK` sequents governing both branches
of `.ite A p B` (handling both `A = B` and `A ≠ B`). -/
private theorem lk_reach_ite {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (hnd : V.Nodup)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    {A B : ENDTForm n} {p : Lit n} (hite : .ite A p B ∈ V) (hA : A ∈ V) (hB : B ∈ V)
    (b : LKBuf n (fun _ => true)) :
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D A], [reachForm V env D (.ite A p B), .atom p]⟩ ∧
      b'.size ≤ b.size + 3 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[.atom p, reachForm V env D B], [reachForm V env D (.ite A p B)]⟩ ∧
      b'.size ≤ b.size + 3 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[reachForm V env D (.ite A p B)], [reachForm V env D A, .atom p]⟩ ∧
      b'.size ≤ b.size + 3 * reachBase V.length ^ (2 * D + 3)) ∧
    (∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some ⟨[.atom p, reachForm V env D (.ite A p B)], [reachForm V env D B]⟩ ∧
      b'.size ≤ b.size + 3 * reachBase V.length ^ (2 * D + 3)) := by
  set u := V.idxOf (.ite A p B); set wA := V.idxOf A; set wB := V.idxOf B
  have huM : u < V.length := List.idxOf_lt_length_of_mem hite
  have hltA : wA < u := idxOf_lt_of_rk_lt hp hA hite (endtNodeRank_ite_lt env.defs A B p).1
  have hltB : wB < u := idxOf_lt_of_rk_lt hp hB hite (endtNodeRank_ite_lt env.defs A B p).2
  have hRstep := reachBase_pow_step_le V.length D (2 * D + 2) (by omega)
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 2) :=
    reachBase_pow_mono V.length (by omega)
  have hRpow3 : reachBase V.length ^ (2 * D + 2) ≤ reachBase V.length ^ (2 * D + 3) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  have h27 := reachBase_pow_step_le V.length (2 * D) (2 * D + 2) (by omega)
  have hsA := reachForm_size_le V env D A; have hsB := reachForm_size_le V env D B
  have hsU := reachForm_size_le V env D (.ite A p B)
  have hEqOff : ∀ w, w < u → w ≠ wA → w ≠ wB → edgeStep V env u w = .const false := by
    intro w hw h1 h2
    have hneA : V[w]? ≠ some A := fun h => h1 ((getElem?_eq_some_iff_idxOf hnd hA (by omega)).mp h)
    have hneB : V[w]? ≠ some B := fun h => h2 ((getElem?_eq_some_iff_idxOf hnd hB (by omega)).mp h)
    dsimp only [edgeStep, u]; rw [getElem?_idxOf_eq hite]
    cases hvw : V[w]? with
    | none => rfl
    | some C =>
        have hCA : C ≠ A := fun h => hneA (h ▸ hvw)
        have hCB : C ≠ B := fun h => hneB (h ▸ hvw)
        simp [hCA, hCB]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. `Reach A ⟹ Reach (.ite A p B), .atom p`
    by_cases hAB : A = B
    · have heA : edgeStep V env u wA = .const true := by
        dsimp only [edgeStep, u, wA]; rw [getElem?_idxOf_eq hite, getElem?_idxOf_eq hA]; simp [hAB]
      obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lk_reach_intro_true V env D hVD hltA huM heA b
      obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
        ⟨[reachForm V env D A], [reachForm V env D (.ite A p B), .atom p]⟩ h1s
        (fun _ h => h) (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      refine ⟨b2, idx, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, BDKLKForm.size] at h2z; omega
    · have heA : edgeStep V env u wA = .atom (negLit p) := by
        dsimp only [edgeStep, u, wA]; rw [getElem?_idxOf_eq hite, getElem?_idxOf_eq hA]; simp [hAB]
      obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lk_dyReach_step_intro (edgeStep_size_eq_one V env) V.length D 0 u 0 wA
        (Nat.zero_le _) (Nat.zero_le _) hltA (by omega) (by omega) b
      rw [heA] at h1s
      obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_any b1
        (.axEM p ⟨[], [.atom p, .atom (negLit p)]⟩) (by simp [BDKSepLKStep.isValid])
      obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 i2 i1 (.atom (negLit p)) _ _
        ⟨[reachForm V env D A], [reachForm V env D (.ite A p B), .atom p]⟩
        h2s (h2o _ _ h1s) (fun _ h => by cases h)
        (fun Y hY => by simp only [BDKSepLKStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hY
                        rcases hY with rfl | rfl
                        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
                        · exact Or.inl rfl)
        (fun _ h => List.mem_cons.mp h)
        (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
      refine ⟨b3, idx, fun _ _ hm => h3o _ _ (h2o _ _ (h1o _ _ hm)), h3s, ?_⟩
      simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, BDKLKForm.size] at h2z h3z; omega
  · -- 2. `.atom p, Reach B ⟹ Reach (.ite A p B)`
    by_cases hAB : A = B
    · have heB : edgeStep V env u wB = .const true := by
        dsimp only [edgeStep, u, wB]; rw [getElem?_idxOf_eq hite, getElem?_idxOf_eq hB]; simp [hAB]
      obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lk_reach_intro_true V env D hVD hltB huM heB b
      obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
        ⟨[.atom p, reachForm V env D B], [reachForm V env D (.ite A p B)]⟩ h1s
        (fun Z hZ => by obtain rfl := List.mem_singleton.mp hZ; exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun _ h => h)
      refine ⟨b2, idx, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, BDKLKForm.size] at h2z; omega
    · have heB : edgeStep V env u wB = .atom p := by
        dsimp only [edgeStep, u, wB]; rw [getElem?_idxOf_eq hite, getElem?_idxOf_eq hB]
        have hBA : B ≠ A := fun h => hAB h.symm; simp [hBA]
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := lk_dyReach_step_intro (edgeStep_size_eq_one V env) V.length D 0 u 0 wB
        (Nat.zero_le _) (Nat.zero_le _) hltB (by omega) (by omega) b
      rw [heB] at h1s; exact ⟨b1, idx, h1o, h1s, by omega⟩
  · -- 3. `Reach (.ite A p B) ⟹ Reach A, .atom p`
    obtain ⟨b', idx, ho, hs, hz⟩ := lk_reach_elim_by_cases V env D hVD (.ite A p B) hite (by omega) []
      [reachForm V env D A, .atom p] (12 * reachBase V.length ^ (2 * D + 2)) b (fun w hw b₀ => by
        have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 (by omega)
        by_cases h1 : w = wA
        · subst h1
          obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec (reachForm V env D A) [edgeStep V env u wA] []
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b₀ _ hvi; rw [hsi] at h1s
          obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
            ⟨[edgeStep V env u wA, reachForm V env D A], [reachForm V env D A, .atom p]⟩ h1s
            (fun _ h => mem_swap2 h)
            (fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          refine ⟨b2, i2, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at hzi h1z h2z ⊢
          have hzi' : (treeLK_id (reachForm V env D A) [edgeStep V env u wA] []).size ≤
              24 * (reachBase V.length ^ D) ^ 2 :=
            Nat.le_trans hzi (mul3_le_sq (by omega) (by omega))
          have hsq : 24 * (reachBase V.length ^ D) ^ 2 = 24 * reachBase V.length ^ (2 * D) := by
            rw [← Nat.pow_mul, show D * 2 = 2 * D by omega]
          omega
        · by_cases h2 : w = wB
          · subst h2
            have hBA : B ≠ A := fun h => h1 (by dsimp [wA, wB]; rw [h])
            have heB : edgeStep V env u wB = .atom p := by
              dsimp only [edgeStep, u, wB]; rw [getElem?_idxOf_eq hite, getElem?_idxOf_eq hB]; simp [hBA]
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
              (.axId p ⟨[edgeStep V env u wB, dyReach (edgeStep V env) D 0 wB 0],
                [reachForm V env D A, .atom p]⟩)
              (by rw [heB]; simp [BDKSepLKStep.isValid])
            refine ⟨b1, i1, h1o, h1s, ?_⟩
            simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at h1z; omega
          · have hew := hEqOff w hw h1 h2
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
              (.axFalse ⟨[edgeStep V env u w, dyReach (edgeStep V env) D 0 w 0],
                [reachForm V env D A, .atom p]⟩)
              (by rw [hew]; simp [BDKSepLKStep.isValid])
            refine ⟨b1, i1, h1o, h1s, ?_⟩
            simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at h1z; omega)
    refine ⟨b', idx, ho, hs, ?_⟩
    have hbud := reach_elim_budget_le V.length D (2 * ((reachForm V env D A).size + 1)) (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_zero, Nat.add_zero,
      BDKLKForm.size] at hz; omega
  · -- 4. `.atom p, Reach (.ite A p B) ⟹ Reach B`
    obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lk_reach_elim_by_cases V env D hVD (.ite A p B) hite (by omega)
      [.atom p] [reachForm V env D B] (12 * reachBase V.length ^ (2 * D + 2)) b (fun w hw b₀ => by
        have hsw := dyReach_size_le_reachBase (edgeStep_size_eq_one V env) V.length D 0 w 0 (by omega)
        by_cases h2 : w = wB
        · subst h2
          obtain ⟨hvi, hsi, hzi⟩ := treeLK_id_spec (reachForm V env D B) [edgeStep V env u wB, .atom p] []
          obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_pushTree_any b₀ _ hvi; rw [hsi] at h1s
          obtain ⟨b2, i2, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
            ⟨[edgeStep V env u wB, reachForm V env D B, .atom p], [reachForm V env D B]⟩ h1s
            (fun _ h => mem_swap2 h) (fun _ h => h)
          refine ⟨b2, i2, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
          simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at hzi h1z h2z ⊢
          have hzi' : (treeLK_id (reachForm V env D B) [edgeStep V env u wB, .atom p] []).size ≤
              24 * (reachBase V.length ^ D) ^ 2 :=
            Nat.le_trans hzi (mul3_le_sq (by omega) (by omega))
          have hsq : 24 * (reachBase V.length ^ D) ^ 2 = 24 * reachBase V.length ^ (2 * D) := by
            rw [← Nat.pow_mul, show D * 2 = 2 * D by omega]
          omega
        · by_cases h1 : w = wA
          · subst h1
            have hAB : A ≠ B := fun h => h2 (by dsimp [wA, wB]; rw [h])
            have heA : edgeStep V env u wA = .atom (negLit p) := by
              dsimp only [edgeStep, u, wA]; rw [getElem?_idxOf_eq hite, getElem?_idxOf_eq hA]; simp [hAB]
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
              (.axContra p ⟨[edgeStep V env u wA, dyReach (edgeStep V env) D 0 wA 0, .atom p],
                [reachForm V env D B]⟩)
              (by rw [heA]; simp [BDKSepLKStep.isValid])
            refine ⟨b1, i1, h1o, h1s, ?_⟩
            simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at h1z; omega
          · have hew := hEqOff w hw h1 h2
            obtain ⟨b1, i1, h1o, h1s, h1z⟩ := lkBuf_push_any b₀
              (.axFalse ⟨[edgeStep V env u w, dyReach (edgeStep V env) D 0 w 0, .atom p],
                [reachForm V env D B]⟩)
              (by rw [hew]; simp [BDKSepLKStep.isValid])
            refine ⟨b1, i1, h1o, h1s, ?_⟩
            simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
              List.sum_nil, Nat.add_zero, edgeStep_size_eq_one, BDKLKForm.size] at h1z; omega)
    obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 i1 _
      ⟨[.atom p, reachForm V env D (.ite A p B)], [reachForm V env D B]⟩ h1s
      (fun _ h => mem_swap2 h) (fun _ h => h)
    refine ⟨b2, idx, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, ?_⟩
    have hbud := reach_elim_budget_le V.length D (2 * 1 + 2 * (reachForm V env D B).size) (by omega)
    simp only [Nat.add_assoc] at hbud h1z
    simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      BDKLKForm.size] at h1z h2z; omega

/-- CNF bridge for Theorem 6.2: for every clause `C` whose decision-tree disjunction lies in `V`,
derive `clauseToBDKLK C ⟹ reachForm V env D (dtToEDT (dtDisj C)).toENDT` in `LKBuf`. -/
private theorem lk_reach_cnf_bridge {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (hnd : V.Nodup)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    (ht : .const true ∈ V) (hsub : ∀ X ∈ V, ∀ Y ∈ endtSubforms X, Y ∈ V) :
    ∀ (C : Clause n), (dtToEDT (dtDisj C)).toENDT ∈ V → ∀ b : LKBuf n (fun _ => true),
      ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
        (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
        b'.seqAt idx = some ⟨[clauseToBDKLK C], [reachForm V env D (dtToEDT (dtDisj C)).toENDT]⟩ ∧
        b'.size ≤ b.size + (C.length + 1) * (10 * reachBase V.length ^ (2 * D + 3))
  | [], _, b => by
      have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 3) :=
        reachBase_pow_mono V.length (by omega)
      have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
      obtain ⟨b', idx, ho, hs, hz⟩ := lkBuf_push_any b
        (.axFalse ⟨[clauseToBDKLK ([] : Clause n)], [reachForm V env D (.const false)]⟩)
        (by simp [clauseToBDKLK, lkOrList, BDKSepLKStep.isValid])
      refine ⟨b', idx, ho, hs, ?_⟩
      have hsf := reachForm_size_le V env D (.const false)
      simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, clauseToBDKLK, lkOrList, BDKLKForm.size, List.length_nil] at hz ⊢
      omega
  | [p], hmem, b => by
      obtain ⟨⟨b', idx, ho, hs, hz⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht p hmem b
      exact ⟨b', idx, ho, hs, by simp only [List.length_singleton]; omega⟩
  | p :: q :: qs, hmem, b => by
      have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 3) :=
        reachBase_pow_mono V.length (by omega)
      have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
      have hEqDt : (dtToEDT (dtDisj (p :: q :: qs))).toENDT =
          .ite (dtToEDT (dtDisj (q :: qs))).toENDT p (.atom p) := rfl
      rw [hEqDt] at hmem ⊢
      set Dq := (dtToEDT (dtDisj (q :: qs))).toENDT
      have hDq : Dq ∈ V := hsub _ hmem _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hat : .atom p ∈ V := hsub _ hmem _ (by simp [endtSubforms])
      obtain ⟨b1, iQ, h1o, h1s, h1z⟩ := lk_reach_cnf_bridge V env D hVD hnd hp ht hsub (q :: qs) hDq b
      obtain ⟨⟨b2, iAt, h2o, h2s, h2z⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht p hat b1
      obtain ⟨⟨b3, iI1, h3o, h3s, h3z⟩, _⟩ := lk_reach_ite V env D hVD hnd hp hmem hDq hat b2
      obtain ⟨_, ⟨b4, iI2, h4o, h4s, h4z⟩, _, _⟩ := lk_reach_ite V env D hVD hnd hp hmem hDq hat b3
      -- From `.atom p ⟹ reach (.atom p)` and `.atom p, reach (.atom p) ⟹ reach (.ite)`:
      obtain ⟨b5, iP, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 iAt iI2 (reachForm V env D (.atom p)) _ _
        ⟨[.atom p], [reachForm V env D (.ite Dq p (.atom p))]⟩
        (h4o _ _ (h3o _ _ h2s)) h4s (fun _ h => h) (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => mem_cons_or_swap h) (fun _ h => h)
      -- From `clause (q::qs) ⟹ reach Dq` and `reach Dq ⟹ reach (.ite), .atom p`:
      obtain ⟨b6, iQp, h6o, h6s, h6z⟩ := lkBuf_push_cut b5 iQ iI1 (reachForm V env D Dq) _ _
        ⟨[clauseToBDKLK (q :: qs)], [reachForm V env D (.ite Dq p (.atom p)), .atom p]⟩
        (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ h1s)))) (h5o _ _ (h4o _ _ h3s)) (fun _ h => h)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => h)
      -- Cut `.atom p` against `iP`:
      obtain ⟨b7, iQ2, h7o, h7s, h7z⟩ := lkBuf_push_cut b6 iQp iP (.atom p) _ _
        ⟨[clauseToBDKLK (q :: qs)], [reachForm V env D (.ite Dq p (.atom p))]⟩
        h6s (h6o _ _ h5s) (fun _ h => h)
        (fun Y hY => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
                        rcases hY with rfl | rfl; exact Or.inr List.mem_cons_self; exact Or.inl rfl)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => h)
      have hcl : clauseToBDKLK (p :: q :: qs) = .or (.atom p) (clauseToBDKLK (q :: qs)) := by
        simp [clauseToBDKLK, lkOrList]
      obtain ⟨b8, idx, h8o, h8s, h8z⟩ := lkBuf_push_orL b7 iP iQ2 (.atom p) (clauseToBDKLK (q :: qs))
        _ _ ⟨[clauseToBDKLK (p :: q :: qs)], [reachForm V env D (.ite Dq p (.atom p))]⟩
        (h7o _ _ (h6o _ _ h5s)) h7s (by rw [hcl]; exact List.mem_cons_self)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => h)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (fun _ h => h)
      refine ⟨b8, idx, fun _ _ hm =>
        h8o _ _ (h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm))))))), h8s, ?_⟩
      have hsu := reachForm_size_le V env D (.ite Dq p (.atom p))
      have hclSz := size_clauseToBDKLK_le (q :: qs)
      have hclSz2 := size_clauseToBDKLK_le (p :: q :: qs)
      have hlenM : (q :: qs).length ≤ V.length := by
        have haux : ∀ cs : Clause n, (dtToEDT (dtDisj cs)).toENDT ∈ V → cs.length ≤ V.length := by
          intro cs; induction cs with
          | nil => intro _; simp
          | cons a as iha =>
              cases as with
              | nil =>
                  intro h; have := List.idxOf_lt_length_of_mem h; simp; omega
              | cons b bs =>
                  intro h
                  have hsub1 : (dtToEDT (dtDisj (b :: bs))).toENDT ∈ V :=
                    hsub _ h _ (by simp [dtDisj, dtToEDT, EDTForm.toENDT, endtSubforms, mem_endtSubforms_self])
                  have hlt := idxOf_lt_of_rk_lt hp hsub1 h (endtNodeRank_ite_lt env.defs _ _ a).1
                  have : ∀ xs : Clause n, (dtToEDT (dtDisj xs)).toENDT ∈ V →
                      xs.length ≤ V.idxOf (dtToEDT (dtDisj xs)).toENDT + 1 := by
                    intro xs; induction xs with
                    | nil => intro _; simp
                    | cons x xr ihx =>
                        cases xr with
                        | nil => intro _; simp
                        | cons y ys =>
                            intro hx
                            have h1 : (dtToEDT (dtDisj (y :: ys))).toENDT ∈ V :=
                              hsub _ hx _ (by simp [dtDisj, dtToEDT, EDTForm.toENDT, endtSubforms,
                                mem_endtSubforms_self])
                            have h2 := idxOf_lt_of_rk_lt hp h1 hx (endtNodeRank_ite_lt env.defs _ _ x).1
                            have h3 := ihx h1; simp only [List.length_cons] at h3 ⊢; omega
                  have h4 := this (a :: b :: bs) h
                  have h5 := List.idxOf_lt_length_of_mem h; omega
        exact haux (q :: qs) hDq
      have hRstep := reachBase_pow_step_le V.length D (2 * D + 3) (by omega)
      have hMR : 20 * (V.length + 2) ≤ reachBase V.length ^ (2 * D + 3) :=
        Nat.le_trans (reachBase_M_le V.length)
          (Nat.le_trans (Nat.pow_one _).symm.le (reachBase_pow_mono V.length (by omega)))
      simp only [BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Nat.add_zero, BDKLKForm.size] at h5z h6z h7z h8z
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h1z hclSz hclSz2 hlenM ⊢
      omega

/-- Simulate a single valid `ELNDTStep` inside `LKBuf` under `reachForm V env D`. -/
private theorem sim_elndt_step_to_lk {n : Nat} (V : List (ENDTForm n)) (env : ENDTExtEnv n)
    (D : Nat) (hVD : V.length ≤ 2 ^ D) (hnd : V.Nodup)
    (hp : V.Pairwise (fun a b => endtNodeRank env.defs a ≤ endtNodeRank env.defs b))
    (ht : .const true ∈ V) (hsub : ∀ X ∈ V, ∀ Y ∈ endtSubforms X, Y ∈ V)
    (hextV : ∀ (i : Nat) (A : ENDTForm n), env.defs[i]? = some A → A ∈ V)
    (prev : List (BDKSeq (ENDTForm n))) (s : ELNDTStep n) (hv : s.isValid env prev = true)
    (hsV : ∀ X ∈ s.sequent.ant ++ s.sequent.suc, X ∈ V)
    (b : LKBuf n (fun _ => true)) (idxMap : Nat → Nat)
    (hMap : ∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqENDTToReach V env D S)) :
    ∃ (b' : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ m S, b.seqAt m = some S → b'.seqAt m = some S) ∧
      b'.seqAt idx = some (seqENDTToReach V env D s.sequent) ∧
      b'.size ≤ b.size + 20 * (s.sequent.size ENDTForm.size + 1) *
        reachBase V.length ^ (2 * D + 3) := by
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 3) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ D := reachBase_pow_pos V.length D
  have hSsz' : (seqENDTToReach V env D s.sequent).size BDKLKForm.size ≤
      s.sequent.size ENDTForm.size * reachBase V.length ^ (2 * D + 3) :=
    Nat.le_trans (seqENDTToReach_size_le V env D s.sequent) (Nat.mul_le_mul_left _ hRpow)
  have hSplit : ∀ k, 20 * (k + 1) * reachBase V.length ^ (2 * D + 3) =
      20 * (k * reachBase V.length ^ (2 * D + 3)) + 20 * reachBase V.length ^ (2 * D + 3) :=
    fun k => by ring
  have hms : ∀ {ys zs : List (ENDTForm n)}, (∀ Y ∈ ys, Y ∈ zs) →
      ∀ X ∈ ys.map (reachForm V env D), X ∈ zs.map (reachForm V env D) := fun h X hX => by
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX; exact List.mem_map_of_mem (h Y hY)
  have hms1 : ∀ {A : ENDTForm n} {ys zs : List (ENDTForm n)}, (∀ Y ∈ ys, Y ∈ A :: zs) →
      ∀ X ∈ ys.map (reachForm V env D), X = reachForm V env D A ∨ X ∈ zs.map (reachForm V env D) :=
    fun h X hX => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
      rcases List.mem_cons.mp (h Y hY) with rfl | ht'; exact Or.inl rfl
      exact Or.inr (List.mem_map_of_mem ht')
  have hms2 : ∀ {A B : ENDTForm n} {ys zs : List (ENDTForm n)}, (∀ Y ∈ ys, Y ∈ A :: B :: zs) →
      ∀ X ∈ ys.map (reachForm V env D),
        X = reachForm V env D A ∨ X ∈ reachForm V env D B :: zs.map (reachForm V env D) :=
    fun h X hX => by
      obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
      rcases List.mem_cons.mp (h Y hY) with rfl | h1
      · exact Or.inl rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem h2))
  cases s with
  | axId p S =>
      dsimp only [ELNDTStep.sequent] at hsV hSsz' ⊢
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hpin : .atom p ∈ V := hsV _ (List.mem_append_left _ hv.1)
      obtain ⟨⟨b1, j1, h1o, h1s, h1z⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht p hpin b
      obtain ⟨_, ⟨b2, j2, h2o, h2s, h2z⟩⟩ := lk_reach_atom V env D hVD hnd hp ht p hpin b1
      obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 j2 j1 (.atom p) _ _
        (seqENDTToReach V env D S) h2s (h2o _ _ h1s)
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.2)
      exact ⟨b3, idx, fun _ _ hk => h3o _ _ (h2o _ _ (h1o _ _ hk)), h3s, by rw [hSplit]; omega⟩
  | axEM p S =>
      dsimp only [ELNDTStep.sequent] at hsV hSsz' ⊢
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hpin : .atom p ∈ V := hsV _ (List.mem_append_right _ hv.1)
      have hnpin : .atom (negLit p) ∈ V := hsV _ (List.mem_append_right _ hv.2)
      obtain ⟨⟨b1, j1, h1o, h1s, h1z⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht p hpin b
      obtain ⟨⟨b2, j2, h2o, h2s, h2z⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht (negLit p) hnpin b1
      obtain ⟨b3, j3, h3o, h3s, h3z⟩ := lkBuf_push_any b2
        (.axEM p ⟨[], [.atom p, .atom (negLit p)]⟩) (by simp [BDKSepLKStep.isValid])
      obtain ⟨b4, j4, h4o, h4s, h4z⟩ := lkBuf_push_cut b3 j3 j1 (.atom p) _ _
        ⟨[], [reachForm V env D (.atom p), .atom (negLit p)]⟩ h3s (h3o _ _ (h2o _ _ h1s))
        (fun _ h => by cases h)
        (fun Z hZ => by simp only [BDKSepLKStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      obtain ⟨b5, idx, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 j4 j2 (.atom (negLit p)) _ _
        (seqENDTToReach V env D S) h4s (h4o _ _ (h3o _ _ h2s)) (fun _ h => by cases h)
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl; exact Or.inr (List.mem_map_of_mem hv.1); exact Or.inl rfl)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.2)
      have hs1 := reachForm_size_le V env D (.atom p)
      refine ⟨b5, idx, fun _ _ hk => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk)))), h5s, ?_⟩
      simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, BDKLKForm.size] at h3z h4z; rw [hSplit]; omega
  | axContra p S =>
      dsimp only [ELNDTStep.sequent] at hsV hSsz' ⊢
      simp only [ELNDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hpin : .atom p ∈ V := hsV _ (List.mem_append_left _ hv.1)
      have hnpin : .atom (negLit p) ∈ V := hsV _ (List.mem_append_left _ hv.2)
      obtain ⟨_, ⟨b1, j1, h1o, h1s, h1z⟩⟩ := lk_reach_atom V env D hVD hnd hp ht p hpin b
      obtain ⟨_, ⟨b2, j2, h2o, h2s, h2z⟩⟩ := lk_reach_atom V env D hVD hnd hp ht (negLit p) hnpin b1
      obtain ⟨b3, j3, h3o, h3s, h3z⟩ := lkBuf_push_any b2
        (.axContra p ⟨[.atom p, .atom (negLit p)], []⟩) (by simp [BDKSepLKStep.isValid])
      obtain ⟨b4, j4, h4o, h4s, h4z⟩ := lkBuf_push_cut b3 j1 j3 (.atom p) _ _
        ⟨[reachForm V env D (.atom p), .atom (negLit p)], []⟩ (h3o _ _ (h2o _ _ h1s)) h3s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun Z hZ => by simp only [BDKSepLKStep.sequent, List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
        (fun _ h => by cases h)
      obtain ⟨b5, idx, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 j2 j4 (.atom (negLit p)) _ _
        (seqENDTToReach V env D S) (h4o _ _ (h3o _ _ h2s)) h4s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.2)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl; exact Or.inr (List.mem_map_of_mem hv.1); exact Or.inl rfl)
        (fun _ h => by cases h)
      have hs1 := reachForm_size_le V env D (.atom p)
      refine ⟨b5, idx, fun _ _ hk => h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hk)))), h5s, ?_⟩
      simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, Nat.add_zero, BDKLKForm.size] at h3z h4z; rw [hSplit]; omega
  | axFalse S =>
      dsimp only [ELNDTStep.sequent] at hsV hSsz' ⊢
      simp only [ELNDTStep.isValid, decide_eq_true_eq] at hv
      obtain ⟨b1, j1, h1o, h1s, h1z⟩ := lk_reach_constFalse V env D hVD hp ht
        (hsV _ (List.mem_append_left _ hv)) b
      obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_struct b1 j1 _ (seqENDTToReach V env D S) h1s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv)
        (fun _ h => by cases h)
      exact ⟨b2, idx, fun _ _ hk => h2o _ _ (h1o _ _ hk), h2s, by rw [hSplit]; omega⟩
  | axTrue S =>
      dsimp only [ELNDTStep.sequent] at hsV hSsz' ⊢
      simp only [ELNDTStep.isValid, decide_eq_true_eq] at hv
      have h0 := idxOf_true_eq_zero hp ht
      have hrt : reachForm V env D (.const true) = .const true := by
        unfold reachForm; rw [h0.2, dyReach_self]
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := lkBuf_push_any b (.axTrue (seqENDTToReach V env D S))
        (by simp [BDKSepLKStep.isValid, seqENDTToReach]; exact ⟨.const true, hv, hrt⟩)
      exact ⟨b1, idx, h1o, h1s, by dsimp only [BDKSepLKStep.sequent] at h1z; rw [hSplit]; omega⟩
  | struct i S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hSsz' hv ⊢
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := lkBuf_push_struct b (idxMap i) _ (seqENDTToReach V env D S)
        (hMap i S₁ h1) (hms hv.1) (hms hv.2)
      exact ⟨b1, idx, h1o, h1s, by rw [hSplit]; omega⟩
  | cut i₁ i₂ A S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hSsz' hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      obtain ⟨b1, idx, h1o, h1s, h1z⟩ := lkBuf_push_cut b (idxMap i₁) (idxMap i₂)
        (reachForm V env D A) _ _ (seqENDTToReach V env D S) (hMap i₁ S₁ h1) (hMap i₂ S₂ h2)
        (hms hv.1.1.1) (hms1 hv.1.1.2) (hms1 hv.1.2) (hms hv.2)
      exact ⟨b1, idx, h1o, h1s, by rw [hSplit]; omega⟩
  | decL i₁ i₂ A B p S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hsV hSsz' hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hite : .ite A p B ∈ V := hsV _ (List.mem_append_left _ hv.1.1.1.1)
      have hA : A ∈ V := hsub _ hite _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hB : B ∈ V := hsub _ hite _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hat : .atom p ∈ V := hsub _ hite _ (by simp [endtSubforms])
      obtain ⟨_, _, ⟨b1, jE1, h1o, h1s, h1z⟩, _⟩ := lk_reach_ite V env D hVD hnd hp hite hA hB b
      obtain ⟨_, _, _, ⟨b2, jE2, h2o, h2s, h2z⟩⟩ := lk_reach_ite V env D hVD hnd hp hite hA hB b1
      obtain ⟨⟨b3, jAtF, h3o, h3s, h3z⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht p hat b2
      obtain ⟨_, ⟨b4, jAtB, h4o, h4s, h4z⟩⟩ := lk_reach_atom V env D hVD hnd hp ht p hat b3
      -- Cut `reach A` between `jE1` (`reach ite ⟹ reach A, .atom p`) and `S₁` (`reach A, Γ ⟹ reach (.atom p), Δ`):
      obtain ⟨b5, j5, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 jE1 (idxMap i₁) (reachForm V env D A) _ _
        ⟨(seqENDTToReach V env D S).ant,
          reachForm V env D (.atom p) :: .atom p :: (seqENDTToReach V env D S).suc⟩
        (h4o _ _ (h3o _ _ (h2o _ _ h1s)))
        (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ (hMap i₁ S₁ h1)))))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1.1.1)
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl
                        · exact Or.inl rfl
                        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
        (hms1 hv.1.1.1.2)
        (fun Z hZ => by rcases hms1 hv.1.1.2 Z hZ with rfl | ht'
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht'))
      -- Convert `reach (.atom p)` in suc to `.atom p` using `jAtB`:
      obtain ⟨b6, j6, h6o, h6s, h6z⟩ := lkBuf_push_cut b5 j5 jAtB (reachForm V env D (.atom p)) _ _
        ⟨(seqENDTToReach V env D S).ant, .atom p :: (seqENDTToReach V env D S).suc⟩
        h5s (h5o _ _ h4s) (fun _ h => h) (fun Z hZ => List.mem_cons.mp hZ)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      -- Cut `reach B` between `jE2` (`.atom p, reach ite ⟹ reach B`) and `S₂` (`reach (.atom p), reach B, Γ ⟹ Δ`):
      obtain ⟨b7, j7, h7o, h7s, h7z⟩ := lkBuf_push_cut b6 jE2 (idxMap i₂) (reachForm V env D B) _ _
        ⟨.atom p :: reachForm V env D (.atom p) :: (seqENDTToReach V env D S).ant,
          (seqENDTToReach V env D S).suc⟩
        (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ h2s))))
        (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ (hMap i₂ S₂ h2)))))))
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl
                        · exact List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1.1.1)))
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun Z hZ => by rcases hms2 hv.1.2 Z hZ with rfl | h'
                        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
                        · rcases List.mem_cons.mp h' with rfl | h''
                          · exact Or.inl rfl
                          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'')))
        (hms hv.2)
      -- Convert `reach (.atom p)` in ant to `.atom p` using `jAtF`:
      obtain ⟨b8, j8, h8o, h8s, h8z⟩ := lkBuf_push_cut b7 jAtF j7 (reachForm V env D (.atom p)) _ _
        ⟨.atom p :: (seqENDTToReach V env D S).ant, (seqENDTToReach V env D S).suc⟩
        (h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ h3s)))) h7s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => mem_cons_or_swap h) (fun _ h => h)
      -- Cut `.atom p` between `j6` and `j8`:
      obtain ⟨b9, idx, h9o, h9s, h9z⟩ := lkBuf_push_cut b8 j6 j8 (.atom p) _ _
        (seqENDTToReach V env D S) (h8o _ _ (h7o _ _ h6s)) h8s
        (fun _ h => h) (fun Z hZ => List.mem_cons.mp hZ)
        (fun Z hZ => List.mem_cons.mp hZ) (fun _ h => h)
      have hsAt := reachForm_size_le V env D (.atom p)
      refine ⟨b9, idx, fun _ _ hm =>
        h9o _ _ (h8o _ _ (h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))))))),
        h9s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size] at h5z h6z h7z h8z
      have hSsz'' : ((seqENDTToReach V env D S).ant.map BDKLKForm.size).sum +
          ((seqENDTToReach V env D S).suc.map BDKLKForm.size).sum + 1 ≤
          S.size ENDTForm.size * reachBase V.length ^ (2 * D + 3) := hSsz'
      rw [hSplit]; omega
  | decR i₁ i₂ A B p S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hsV hSsz' hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hite : .ite A p B ∈ V := hsV _ (List.mem_append_right _ hv.1.1.1.1)
      have hA : A ∈ V := hsub _ hite _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hB : B ∈ V := hsub _ hite _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hat : .atom p ∈ V := hsub _ hite _ (by simp [endtSubforms])
      obtain ⟨⟨b1, jI1, h1o, h1s, h1z⟩, _⟩ := lk_reach_ite V env D hVD hnd hp hite hA hB b
      obtain ⟨_, ⟨b2, jI2, h2o, h2s, h2z⟩, _, _⟩ := lk_reach_ite V env D hVD hnd hp hite hA hB b1
      obtain ⟨⟨b3, jAtF, h3o, h3s, h3z⟩, _⟩ := lk_reach_atom V env D hVD hnd hp ht p hat b2
      obtain ⟨_, ⟨b4, jAtB, h4o, h4s, h4z⟩⟩ := lk_reach_atom V env D hVD hnd hp ht p hat b3
      -- Cut `reach A` between `S₁` (`Γ ⟹ reach A, reach (.atom p), Δ`) and `jI1` (`reach A ⟹ reach ite, .atom p`):
      obtain ⟨b5, j5, h5o, h5s, h5z⟩ := lkBuf_push_cut b4 (idxMap i₁) jI1 (reachForm V env D A) _ _
        ⟨(seqENDTToReach V env D S).ant,
          reachForm V env D (.atom p) :: .atom p :: (seqENDTToReach V env D S).suc⟩
        (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ (hMap i₁ S₁ h1)))))
        (h4o _ _ (h3o _ _ (h2o _ _ h1s)))
        (hms hv.1.1.1.2)
        (fun Z hZ => by rcases hms2 hv.1.1.2 Z hZ with rfl | h'
                        · exact Or.inl rfl
                        · rcases List.mem_cons.mp h' with rfl | h''
                          · exact Or.inr List.mem_cons_self
                          · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h'')))
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1.1.1))
                        · exact List.mem_cons_of_mem _ List.mem_cons_self)
      -- Convert `reach (.atom p)` in suc to `.atom p`:
      obtain ⟨b6, j6, h6o, h6s, h6z⟩ := lkBuf_push_cut b5 j5 jAtB (reachForm V env D (.atom p)) _ _
        ⟨(seqENDTToReach V env D S).ant, .atom p :: (seqENDTToReach V env D S).suc⟩
        h5s (h5o _ _ h4s) (fun _ h => h) (fun Z hZ => List.mem_cons.mp hZ)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
      -- Cut `reach B` between `S₂` (`reach (.atom p), Γ ⟹ reach B, Δ`) and `jI2` (`.atom p, reach B ⟹ reach ite`):
      obtain ⟨b7, j7, h7o, h7s, h7z⟩ := lkBuf_push_cut b6 (idxMap i₂) jI2 (reachForm V env D B) _ _
        ⟨.atom p :: reachForm V env D (.atom p) :: (seqENDTToReach V env D S).ant,
          (seqENDTToReach V env D S).suc⟩
        (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ (hMap i₂ S₂ h2)))))))
        (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ h2s))))
        (fun Z hZ => by rcases hms1 hv.1.2 Z hZ with rfl | ht'
                        · exact List.mem_cons_of_mem _ List.mem_cons_self
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht'))
        (hms1 hv.2)
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl; exact Or.inr List.mem_cons_self; exact Or.inl rfl)
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1.1.1)
      -- Convert `reach (.atom p)` in ant to `.atom p`:
      obtain ⟨b8, j8, h8o, h8s, h8z⟩ := lkBuf_push_cut b7 jAtF j7 (reachForm V env D (.atom p)) _ _
        ⟨.atom p :: (seqENDTToReach V env D S).ant, (seqENDTToReach V env D S).suc⟩
        (h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ h3s)))) h7s
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_cons_self)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => mem_cons_or_swap h) (fun _ h => h)
      -- Cut `.atom p` between `j6` and `j8`:
      obtain ⟨b9, idx, h9o, h9s, h9z⟩ := lkBuf_push_cut b8 j6 j8 (.atom p) _ _
        (seqENDTToReach V env D S) (h8o _ _ (h7o _ _ h6s)) h8s
        (fun _ h => h) (fun Z hZ => List.mem_cons.mp hZ)
        (fun Z hZ => List.mem_cons.mp hZ) (fun _ h => h)
      have hsAt := reachForm_size_le V env D (.atom p)
      refine ⟨b9, idx, fun _ _ hm =>
        h9o _ _ (h8o _ _ (h7o _ _ (h6o _ _ (h5o _ _ (h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm)))))))),
        h9s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons, BDKLKForm.size] at h5z h6z h7z h8z
      have hSsz'' : ((seqENDTToReach V env D S).ant.map BDKLKForm.size).sum +
          ((seqENDTToReach V env D S).suc.map BDKLKForm.size).sum + 1 ≤
          S.size ENDTForm.size * reachBase V.length ^ (2 * D + 3) := hSsz'
      rw [hSplit]; omega
  | orL i₁ i₂ A B S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hsV hSsz' hv ⊢
      cases h1 : prev[i₁]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases h2 : prev[i₂]? with | none => rw [h1, h2] at hv; cases hv | some S₂ =>
      rw [h1, h2] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hAB : .or A B ∈ V := hsV _ (List.mem_append_left _ hv.1.1.1.1)
      have hA : A ∈ V := hsub _ hAB _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hB : B ∈ V := hsub _ hAB _ (by simp [endtSubforms, mem_endtSubforms_self])
      obtain ⟨_, _, ⟨b1, jE, h1o, h1s, h1z⟩⟩ := lk_reach_or V env D hVD hnd hp hAB hA hB b
      obtain ⟨b2, j2, h2o, h2s, h2z⟩ := lkBuf_push_cut b1 jE (idxMap i₁) (reachForm V env D A) _ _
        ⟨(seqENDTToReach V env D S).ant, reachForm V env D B :: (seqENDTToReach V env D S).suc⟩
        h1s (h1o _ _ (hMap i₁ S₁ h1))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1.1.1)
        (fun Z hZ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
                        rcases hZ with rfl | rfl; exact Or.inl rfl; exact Or.inr List.mem_cons_self)
        (hms1 hv.1.1.1.2) (fun Z hZ => List.mem_cons_of_mem _ (hms hv.1.1.2 Z hZ))
      obtain ⟨b3, idx, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 j2 (idxMap i₂) (reachForm V env D B) _ _
        (seqENDTToReach V env D S) h2s (h2o _ _ (h1o _ _ (hMap i₂ S₂ h2)))
        (fun _ h => h) (fun Z hZ => List.mem_cons.mp hZ) (hms1 hv.1.2) (hms hv.2)
      have hsB := reachForm_size_le V env D B
      refine ⟨b3, idx, fun _ _ hm => h3o _ _ (h2o _ _ (h1o _ _ hm)), h3s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons] at h2z
      have hSsz'' : ((seqENDTToReach V env D S).ant.map BDKLKForm.size).sum +
          ((seqENDTToReach V env D S).suc.map BDKLKForm.size).sum + 1 ≤
          S.size ENDTForm.size * reachBase V.length ^ (2 * D + 3) := hSsz'
      rw [hSplit]; omega
  | orR i A B S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hsV hSsz' hv ⊢
      cases h1 : prev[i]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      rw [h1] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hAB : .or A B ∈ V := hsV _ (List.mem_append_right _ hv.1.1)
      have hA : A ∈ V := hsub _ hAB _ (by simp [endtSubforms, mem_endtSubforms_self])
      have hB : B ∈ V := hsub _ hAB _ (by simp [endtSubforms, mem_endtSubforms_self])
      obtain ⟨⟨b1, j1, h1o, h1s, h1z⟩, _⟩ := lk_reach_or V env D hVD hnd hp hAB hA hB b
      obtain ⟨_, ⟨b2, j2, h2o, h2s, h2z⟩, _⟩ := lk_reach_or V env D hVD hnd hp hAB hA hB b1
      obtain ⟨b3, j3, h3o, h3s, h3z⟩ := lkBuf_push_cut b2 (idxMap i) j1 (reachForm V env D A) _ _
        ⟨(seqENDTToReach V env D S).ant, reachForm V env D B :: (seqENDTToReach V env D S).suc⟩
        (h2o _ _ (h1o _ _ (hMap i S₁ h1))) (h2o _ _ h1s) (hms hv.1.2) (hms2 hv.2)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h
                       exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1))
      obtain ⟨b4, idx, h4o, h4s, h4z⟩ := lkBuf_push_cut b3 j3 j2 (reachForm V env D B) _ _
        (seqENDTToReach V env D S) h3s (h3o _ _ h2s) (fun _ h => h)
        (fun Z hZ => List.mem_cons.mp hZ) (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1)
      have hsB := reachForm_size_le V env D B
      refine ⟨b4, idx, fun _ _ hm => h4o _ _ (h3o _ _ (h2o _ _ (h1o _ _ hm))), h4s, ?_⟩
      simp only [BDKSeq.size, List.map_cons, List.sum_cons] at h3z
      have hSsz'' : ((seqENDTToReach V env D S).ant.map BDKLKForm.size).sum +
          ((seqENDTToReach V env D S).suc.map BDKLKForm.size).sum + 1 ≤
          S.size ENDTForm.size * reachBase V.length ^ (2 * D + 3) := hSsz'
      rw [hSplit]; omega
  | extL k i S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hsV hSsz' hv ⊢
      cases h1 : prev[k]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases hdef : env.defs[i]? with | none => rw [h1, hdef] at hv; cases hv | some A =>
      rw [h1, hdef] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hext : .ext i ∈ V := hsV _ (List.mem_append_left _ hv.1.1)
      have hA : A ∈ V := hextV i A hdef
      obtain ⟨_, ⟨b1, jE, h1o, h1s, h1z⟩⟩ := lk_reach_ext V env D hVD hnd hp hdef hext hA b
      obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_cut b1 jE (idxMap k) (reachForm V env D A) _ _
        (seqENDTToReach V env D S) h1s (h1o _ _ (hMap k S₁ h1))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1)
        (fun _ h => Or.inl (List.mem_singleton.mp h)) (hms1 hv.1.2) (hms hv.2)
      exact ⟨b2, idx, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, by rw [hSplit]; omega⟩
  | extR k i S =>
      dsimp only [ELNDTStep.sequent, ELNDTStep.isValid] at hsV hSsz' hv ⊢
      cases h1 : prev[k]? with | none => rw [h1] at hv; cases hv | some S₁ =>
      cases hdef : env.defs[i]? with | none => rw [h1, hdef] at hv; cases hv | some A =>
      rw [h1, hdef] at hv; simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
      have hext : .ext i ∈ V := hsV _ (List.mem_append_right _ hv.1.1)
      have hA : A ∈ V := hextV i A hdef
      obtain ⟨⟨b1, jI, h1o, h1s, h1z⟩, _⟩ := lk_reach_ext V env D hVD hnd hp hdef hext hA b
      obtain ⟨b2, idx, h2o, h2s, h2z⟩ := lkBuf_push_cut b1 (idxMap k) jI (reachForm V env D A) _ _
        (seqENDTToReach V env D S) (h1o _ _ (hMap k S₁ h1)) h1s (hms hv.1.2) (hms1 hv.2)
        (fun _ h => Or.inl (List.mem_singleton.mp h))
        (fun _ h => by obtain rfl := List.mem_singleton.mp h; exact List.mem_map_of_mem hv.1.1)
      exact ⟨b2, idx, fun _ _ hm => h2o _ _ (h1o _ _ hm), h2s, by rw [hSplit]; omega⟩

/-- **Theorem 6.2 (Buss–Das–Knop 2020 — `LK` quasipolynomially simulates `eLNDT`):**
Every DAG `ELNDTProof (cnfENDTSeq cnf)` translates via Savitch / Buss '15 dyadic midpoint
reachability into an unrestricted `BDKSepLKProof (cnfLKSeq cnf)` of quasipolynomial size
`2 ^ (O((log |π|) ^ 2))`. -/
theorem lk_qp_simulates_eLNDT : QPSimulates lkCNFSystem eLNDTCNFSystem := by
  refine ⟨1, 100, 2, by omega, fun {n cnf} π => ?_⟩
  set Z := π.size + cnfSize cnf + n + 2
  set L := ceilLog2 Z + 2
  set D := ceilLog2 Z + 2
  let V := subDAG π.env π.steps
  have hnd : V.Nodup := dedupSort_nodup (endtNodeRank π.env.defs) _
  have hp : V.Pairwise (fun a b => endtNodeRank π.env.defs a ≤ endtNodeRank π.env.defs b) :=
    dedupSort_pairwise (endtNodeRank π.env.defs) _
  have hmemV : ∀ X, X ∈ V ↔ X ∈ subDAGRaw π.env π.steps := fun X =>
    mem_dedupSort (endtNodeRank π.env.defs) X _
  have ht : .const true ∈ V := (hmemV _).mpr (by simp [subDAGRaw])
  have hsub : ∀ X ∈ V, ∀ Y ∈ endtSubforms X, Y ∈ V := by
    intro X hX Y hY; rw [hmemV] at hX ⊢
    simp only [subDAGRaw, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_flatMap] at hX ⊢
    rcases hX with rfl | (⟨k, hk, rfl⟩ | ⟨A, hA, hXA⟩) | ⟨s, hs, A, hAs, hXA⟩
    · obtain rfl := List.mem_singleton.mp hY; exact Or.inl rfl
    · obtain rfl := List.mem_singleton.mp hY; exact Or.inr (Or.inl (Or.inl ⟨k, hk, rfl⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨A, hA, endtSubforms_trans hXA hY⟩))
    · exact Or.inr (Or.inr ⟨s, hs, A, hAs, endtSubforms_trans hXA hY⟩)
  have hextV : ∀ (i : Nat) (A : ENDTForm n), π.env.defs[i]? = some A → A ∈ V := fun i A hdef =>
    (hmemV A).mpr (by
      simp only [subDAGRaw, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inl (Or.inr ⟨A, List.mem_of_getElem? hdef, mem_endtSubforms_self A⟩)))
  have hVlen : V.length ≤ 4 * π.size + 2 := subDAG_length_le π.env π.steps
  have hZpow : Z ≤ 2 ^ ceilLog2 Z := le_two_pow_ceilLog2 Z (by dsimp [Z]; omega)
  have hπZ : π.size + 2 ≤ Z := by dsimp [Z]; omega
  have hVD : V.length ≤ 2 ^ D := by
    have h4 : 4 * 2 ^ ceilLog2 Z = 2 ^ D := by dsimp [D]; rw [Nat.pow_add]; ring
    omega
  have hRpow : reachBase V.length ^ D ≤ reachBase V.length ^ (2 * D + 3) :=
    reachBase_pow_mono V.length (by omega)
  have hRpos : 1 ≤ reachBase V.length ^ (2 * D + 3) := reachBase_pow_pos V.length (2 * D + 3)
  -- Simulate every step of `π`
  have hSim : ∀ (prev : List (BDKSeq (ENDTForm n))) (ss : List (ELNDTStep n)),
      elndtStepsValid π.env prev ss = true → (∀ s ∈ ss, s ∈ π.steps) →
      ∀ (b : LKBuf n (fun _ => true)) (idxMap : Nat → Nat),
        (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqENDTToReach V π.env D S)) →
        ∃ (b' : LKBuf n (fun _ => true)) (idxMap' : Nat → Nat),
          (∀ i S, getElem? (prev ++ ss.map ELNDTStep.sequent) i = some S →
            b'.seqAt (idxMap' i) = some (seqENDTToReach V π.env D S)) ∧
          b'.size ≤ b.size + 40 * (ss.map (fun s => s.sequent.size ENDTForm.size)).sum *
            reachBase V.length ^ (2 * D + 3) := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro _ _ b idxMap hM; exact ⟨b, idxMap, by simpa using hM, by simp⟩
    | cons s rest ih =>
        intro hv hss b idxMap hM; simp only [elndtStepsValid, Bool.and_eq_true] at hv
        have hsV : ∀ X ∈ s.sequent.ant ++ s.sequent.suc, X ∈ V := fun X hX =>
          (hmemV X).mpr (by
            simp only [subDAGRaw, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]
            exact Or.inr (Or.inr ⟨s, hss s List.mem_cons_self, X, List.mem_append.mp hX,
              mem_endtSubforms_self X⟩))
        obtain ⟨b1, idx1, h1o, h1s, h1z⟩ := sim_elndt_step_to_lk V π.env D hVD hnd hp ht hsub
          hextV prev s hv.1 hsV b idxMap hM
        let idxMap1 : Nat → Nat := fun i => if i = prev.length then idx1 else idxMap i
        have hM1 : ∀ i S, getElem? (prev ++ [s.sequent]) i = some S →
            b1.seqAt (idxMap1 i) = some (seqENDTToReach V π.env D S) := by
          intro i S hi; by_cases heq : i = prev.length
          · subst heq; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi; cases hi
            simpa [idxMap1] using h1s
          · have hlt : i < prev.length := by
              by_contra hge
              rw [List.getElem?_append_right (by omega),
                List.getElem?_eq_none (show [s.sequent].length ≤ i - prev.length by simp; omega)] at hi
              cases hi
            rw [List.getElem?_append_left hlt] at hi
            simpa [idxMap1, heq] using h1o _ _ (hM i S hi)
        obtain ⟨b2, idxMap2, hM2, h2z⟩ := ih (prev ++ [s.sequent]) hv.2
          (fun t ht' => hss t (List.mem_cons_of_mem _ ht')) b1 idxMap1 hM1
        refine ⟨b2, idxMap2,
          by simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hM2, ?_⟩
        have hspos : 1 ≤ s.sequent.size ENDTForm.size := by simp [BDKSeq.size]
        have h20 : 20 * (s.sequent.size ENDTForm.size + 1) ≤ 40 * s.sequent.size ENDTForm.size := by omega
        have hmul := Nat.mul_le_mul_right (reachBase V.length ^ (2 * D + 3)) h20
        simp only [List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]; omega
  let bEmpty : LKBuf n (fun _ => true) := { steps := [], valid := rfl, allP := rfl }
  obtain ⟨b1, idxMap, hMap, hb1z⟩ := hSim [] π.steps π.valid (fun _ h => h) bEmpty (fun _ => 0)
    (fun _ _ h => by simp at h)
  have hpos := list_length_pos_of_ne_nil π.nonempty
  have hlast : b1.seqAt (idxMap (π.steps.length - 1)) =
      some (seqENDTToReach V π.env D (cnfENDTSeq cnf)) := by
    have hg : getElem? (π.steps.map ELNDTStep.sequent) (π.steps.length - 1) =
        some (cnfENDTSeq cnf) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
        ← List.getLast_eq_getElem π.nonempty, π.last_eq]
    exact hMap (π.steps.length - 1) (cnfENDTSeq cnf) (by simpa using hg)
  -- Cut every translated clause `reachForm (dtToEDT (dtDisj C)).toENDT` against `clauseToBDKLK C`
  have hCnfInV : ∀ C ∈ cnf, (dtToEDT (dtDisj C)).toENDT ∈ V := by
    intro C hC
    have hlm := List.getLast_mem π.nonempty
    have hmemA : (dtToEDT (dtDisj C)).toENDT ∈ (π.steps.getLast π.nonempty).sequent.ant := by
      rw [π.last_eq]; simp only [cnfENDTSeq, seqEDTToENDT, cnfEDTSeq, List.map_map]
      exact List.mem_map.mpr ⟨C, hC, rfl⟩
    exact (hmemV _).mpr (by
      simp only [subDAGRaw, List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap]
      exact Or.inr (Or.inr ⟨π.steps.getLast π.nonempty, hlm, _, Or.inl hmemA,
        mem_endtSubforms_self _⟩))
  let Γ_lk : List (BDKLKForm n) := cnf.map clauseToBDKLK
  have hΓlkSz : (Γ_lk.map BDKLKForm.size).sum ≤ 2 * cnfSize cnf := by
    have := cnfLKSeq_size_le cnf
    simp only [cnfLKSeq, BDKSeq.size, List.map_nil, List.sum_nil] at this; dsimp only [Γ_lk]; omega
  have hCutCl : ∀ (cs : List (Clause n)) (b : LKBuf n (fun _ => true)) (idx : Nat),
      (∀ C ∈ cs, C ∈ cnf) →
      b.seqAt idx = some ⟨cs.map (fun C => reachForm V π.env D (dtToEDT (dtDisj C)).toENDT) ++ Γ_lk, []⟩ →
      ∃ (b' : LKBuf n (fun _ => true)) (idx' : Nat),
        b'.seqAt idx' = some (cnfLKSeq cnf) ∧
        b'.size ≤ b.size + (cs.length + cnfSize cs) * (15 * reachBase V.length ^ (2 * D + 3) +
          2 * cnfSize cnf + cs.length * reachBase V.length ^ D + 2) := by
    intro cs; induction cs with
    | nil => intro b idx _ hidx; exact ⟨b, idx, by simpa [cnfLKSeq, Γ_lk] using hidx, by simp⟩
    | cons C rest ih =>
        intro b idx hsubC hidx
        have hC := hsubC C List.mem_cons_self
        obtain ⟨b1, jBr, h1o, h1s, h1z⟩ := lk_reach_cnf_bridge V π.env D hVD hnd hp ht hsub C
          (hCnfInV C hC) b
        obtain ⟨b2, jC, h2o, h2s, h2z⟩ := lkBuf_push_cut b1 jBr idx
          (reachForm V π.env D (dtToEDT (dtDisj C)).toENDT) _ _
          ⟨rest.map (fun E => reachForm V π.env D (dtToEDT (dtDisj E)).toENDT) ++ Γ_lk, []⟩
          h1s (h1o _ _ hidx)
          (fun _ h => by obtain rfl := List.mem_singleton.mp h
                         exact List.mem_append_right _ (List.mem_map_of_mem hC))
          (fun _ h => Or.inl (List.mem_singleton.mp h))
          (fun X hX => by simp only [List.map_cons, List.cons_append, List.mem_cons] at hX
                          rcases hX with rfl | h'; exact Or.inl rfl; exact Or.inr h')
          (fun _ h => by cases h)
        obtain ⟨b3, idx', h3s, h3z⟩ := ih b2 jC (fun E hE => hsubC E (List.mem_cons_of_mem _ hE)) h2s
        refine ⟨b3, idx', h3s, ?_⟩
        have hrestSz : ((rest.map (fun E => reachForm V π.env D (dtToEDT (dtDisj E)).toENDT)).map
            BDKLKForm.size).sum ≤ rest.length * reachBase V.length ^ D := by
          have : ∀ xs : List (Clause n),
              ((xs.map (fun E => reachForm V π.env D (dtToEDT (dtDisj E)).toENDT)).map
                BDKLKForm.size).sum ≤ xs.length * reachBase V.length ^ D := by
            intro xs; induction xs with
            | nil => simp
            | cons E Es ihE =>
                have h1 := reachForm_size_le V π.env D (dtToEDT (dtDisj E)).toENDT
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
                omega
          exact this rest
        set W1 := 15 * reachBase V.length ^ (2 * D + 3) + 2 * cnfSize cnf +
          (rest.length + 1) * reachBase V.length ^ D + 2
        have h3' := Nat.le_trans h3z (Nat.add_le_add_left (Nat.mul_le_mul_left _
          (show 15 * reachBase V.length ^ (2 * D + 3) + 2 * cnfSize cnf +
              rest.length * reachBase V.length ^ D + 2 ≤ W1 by
            dsimp [W1]; simp only [Nat.add_mul, Nat.one_mul]; omega)) _)
        have hCterm : (C.length + 1) * (10 * reachBase V.length ^ (2 * D + 3)) +
            ((rest.map (fun E => reachForm V π.env D (dtToEDT (dtDisj E)).toENDT)).map
              BDKLKForm.size).sum + (Γ_lk.map BDKLKForm.size).sum + 1 ≤
            (C.length + 2) * W1 := by
          have h1 := Nat.mul_le_mul_left (C.length + 1)
            (show 10 * reachBase V.length ^ (2 * D + 3) ≤ W1 by dsimp [W1]; omega)
          have h2 : rest.length * reachBase V.length ^ D + (Γ_lk.map BDKLKForm.size).sum + 1 ≤ W1 := by
            dsimp [W1]; simp only [Nat.add_mul, Nat.one_mul]; omega
          have hr : (C.length + 2) * W1 = (C.length + 1) * W1 + W1 := by ring
          omega
        simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_nil, List.sum_nil,
          Nat.add_zero] at h2z
        have hlenEq : (C :: rest).length + cnfSize (C :: rest) =
            (C.length + 2) + (rest.length + cnfSize rest) := by
          simp only [List.length_cons, cnfSize]; omega
        rw [hlenEq, Nat.add_mul]; simp only [List.length_cons]; dsimp only [W1] at h3' hCterm ⊢; omega
  obtain ⟨b2, iW, _, h2s, h2z⟩ := lkBuf_push_struct b1 (idxMap (π.steps.length - 1)) _
    ⟨cnf.map (fun C => reachForm V π.env D (dtToEDT (dtDisj C)).toENDT) ++ Γ_lk, []⟩ hlast
    (fun X hX => by
      simp only [seqENDTToReach, cnfENDTSeq, seqEDTToENDT, cnfEDTSeq, List.map_map] at hX
      exact List.mem_append_left _ (by simpa [Function.comp_def] using hX))
    (fun _ h => by simp [seqENDTToReach, cnfENDTSeq, seqEDTToENDT, cnfEDTSeq] at h)
  obtain ⟨b3, idx3, h3s, h3z⟩ := hCutCl cnf b2 iW (fun _ h => h) h2s
  refine ⟨lkBuf_toProof b3 h3s, ?_⟩
  dsimp only [lkCNFSystem, eLNDTCNFSystem]; rw [lkBuf_toProof_size b3 h3s]
  -- Final quasipolynomial size bound `≤ 1 * 2 ^ (100 * L ^ 2)`
  have hCnfLen := cnf_length_le_cnfSize cnf
  have hStepsLe : (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum ≤ π.size := by
    dsimp only [ELNDTProof.size]; omega
  have hB1 : b1.size ≤ 40 * Z * reachBase V.length ^ (2 * D + 3) := by
    have h0 : bEmpty.size = 0 := rfl; rw [h0, Nat.zero_add] at hb1z
    have hle : 40 * (π.steps.map (fun s => s.sequent.size ENDTForm.size)).sum ≤ 40 * Z := by
      dsimp [Z]; omega
    have := Nat.mul_le_mul_right (reachBase V.length ^ (2 * D + 3)) hle; omega
  have hB2 : b2.size ≤ b1.size + Z * reachBase V.length ^ D + 2 * Z + 1 := by
    have hmap : ((cnf.map (fun C => reachForm V π.env D (dtToEDT (dtDisj C)).toENDT)).map
        BDKLKForm.size).sum ≤ cnf.length * reachBase V.length ^ D := by
      have : ∀ xs : List (Clause n),
          ((xs.map (fun E => reachForm V π.env D (dtToEDT (dtDisj E)).toENDT)).map
            BDKLKForm.size).sum ≤ xs.length * reachBase V.length ^ D := by
        intro xs; induction xs with
        | nil => simp
        | cons E Es ihE =>
            have h1 := reachForm_size_le V π.env D (dtToEDT (dtDisj E)).toENDT
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      exact this cnf
    have h1 := Nat.mul_le_mul_right (reachBase V.length ^ D) (show cnf.length ≤ Z by dsimp [Z]; omega)
    have hcsZ : cnfSize cnf ≤ Z := by dsimp [Z]; omega
    simp only [BDKSeq.size, List.map_append, List.sum_append, List.map_nil, List.sum_nil,
      Nat.add_zero] at h2z; omega
  have hB3 : b3.size ≤ b2.size + 40 * Z ^ 2 * reachBase V.length ^ (2 * D + 3) := by
    have h1 : cnf.length + cnfSize cnf ≤ 2 * Z := by dsimp [Z]; omega
    have h2 : 15 * reachBase V.length ^ (2 * D + 3) + 2 * cnfSize cnf +
        cnf.length * reachBase V.length ^ D + 2 ≤ 20 * Z * reachBase V.length ^ (2 * D + 3) := by
      have ha : cnf.length * reachBase V.length ^ D ≤ Z * reachBase V.length ^ (2 * D + 3) :=
        Nat.mul_le_mul (by dsimp [Z]; omega) hRpow
      have hb : 2 * cnfSize cnf + 2 ≤ 2 * Z * reachBase V.length ^ (2 * D + 3) := by
        have : 2 * cnfSize cnf + 2 ≤ 2 * Z := by dsimp [Z]; omega
        exact Nat.le_trans this (Nat.le_mul_of_pos_right _ (by omega))
      have hc : 15 * reachBase V.length ^ (2 * D + 3) ≤ 15 * Z * reachBase V.length ^ (2 * D + 3) := by
        have : 15 ≤ 15 * Z := by dsimp [Z]; omega
        exact Nat.mul_le_mul_right _ this
      simp only [Nat.mul_assoc] at ha hb hc ⊢; omega
    have h3 := Nat.mul_le_mul h1 h2
    have hr : 2 * Z * (20 * Z * reachBase V.length ^ (2 * D + 3)) =
        40 * Z ^ 2 * reachBase V.length ^ (2 * D + 3) := by ring
    omega
  have hFin : b3.size + (cnfLKSeq cnf).size BDKLKForm.size ≤
      100 * Z ^ 2 * reachBase V.length ^ (2 * D + 3) := by
    have hΓ := cnfLKSeq_size_le cnf
    have hZ1 : Z ≤ Z ^ 2 := by nlinarith
    have h1 : 40 * Z * reachBase V.length ^ (2 * D + 3) ≤
        40 * Z ^ 2 * reachBase V.length ^ (2 * D + 3) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : Z * reachBase V.length ^ D ≤ Z ^ 2 * reachBase V.length ^ (2 * D + 3) :=
      Nat.mul_le_mul hZ1 hRpow
    have h3 : 2 * Z + 1 + (2 * cnfSize cnf + 1) ≤ 6 * Z ^ 2 * reachBase V.length ^ (2 * D + 3) := by
      have hcsZ : cnfSize cnf ≤ Z := by dsimp [Z]; omega
      have hZ2 : 2 ≤ Z := by dsimp [Z]; omega
      have ha : 2 * Z + 1 + (2 * cnfSize cnf + 1) ≤ 6 * Z ^ 2 := by nlinarith only [hcsZ, hZ2, hZ1]
      exact Nat.le_trans ha (Nat.le_mul_of_pos_right _ (by omega))
    simp only [Nat.mul_assoc] at h1 h2 h3 hB1 hB3 ⊢; omega
  -- Convert `100 * Z ^ 2 * reachBase V.length ^ (2 * D + 3)` to `1 * 2 ^ (100 * L ^ 2)`
  have hZL : Z ≤ 2 ^ L := Nat.le_trans hZpow (Nat.pow_le_pow_right (by omega) (by dsimp [L]; omega))
  have hRle : reachBase V.length ≤ 2 ^ (4 * L + 16) := by
    have hV2 : V.length + 2 ≤ 2 ^ (L + 2) := by
      have : 2 ^ (L + 2) = 16 * 2 ^ ceilLog2 Z := by dsimp [L]; rw [Nat.pow_add, Nat.pow_add]; ring
      omega
    calc reachBase V.length = 100 * (V.length + 2) ^ 4 := rfl
      _ ≤ 2 ^ 8 * (2 ^ (L + 2)) ^ 4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hV2 4)
      _ = 2 ^ (4 * L + 16) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
  have hPowBound : 100 * Z ^ 2 * reachBase V.length ^ (2 * D + 3) ≤ 2 ^ (100 * L ^ 2) := by
    calc 100 * Z ^ 2 * reachBase V.length ^ (2 * D + 3)
        ≤ 2 ^ 8 * (2 ^ L) ^ 2 * (2 ^ (4 * L + 16)) ^ (2 * L + 3) := by
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hZL 2)
          · exact Nat.pow_le_pow_left hRle (2 * L + 3)
      _ = 2 ^ (8 + 2 * L + (4 * L + 16) * (2 * L + 3)) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
      _ ≤ 2 ^ (100 * L ^ 2) := Nat.pow_le_pow_right (by omega) (by
          have hL2 : 2 ≤ L := by dsimp [L]; omega
          nlinarith only [hL2])
  simp only [Nat.one_mul]; exact Nat.le_trans hFin hPowBound

/-- **Theorem 6.2 (`eLDT` / `LK` form):** Unrestricted `LK` quasipolynomially simulates `eLDT`. -/
theorem lk_qp_simulates_eLDT : QPSimulates lkCNFSystem eLDTCNFSystem :=
  qpsimulates_of_qpsim_psim lk_qp_simulates_eLNDT eLNDT_p_simulates_eLDT

/-- **Theorem 6.2 (`eLNDT` / DAG Frege form):** Live `DAGFrege` quasipolynomially simulates
`eLNDT`. -/
theorem dagFrege_qp_simulates_eLNDT : QPSimulates dagFregeCNFSystem eLNDTCNFSystem :=
  qpsimulates_of_psim_qpsim dagFrege_p_simulates_lk lk_qp_simulates_eLNDT

/-- **Theorem 6.2 (`eLDT` / DAG Frege form):** Live `DAGFrege` quasipolynomially simulates
`eLDT`. -/
theorem dagFrege_qp_simulates_eLDT : QPSimulates dagFregeCNFSystem eLDTCNFSystem :=
  qpsimulates_of_psim_qpsim dagFrege_p_simulates_lk lk_qp_simulates_eLDT

/-! ## Section 3: Master Synthesis (BDK20 §§5–6) -/

/-- **Master synthesis of Buss–Das–Knop (2020, §§5–6):** bundles unconditional soundness of `eLDT`
and `eLNDT`, the `LDT ≤_p eLDT ≤_p eLNDT` hierarchy, Example 5.5 (`AtLeast2of4`), Lemmas 5.10 and
5.11, the `LK ≡_p DAGFrege` equivalence, Theorem 6.1 (`eLDT`/`eLNDT ≤_p LK`/`DAGFrege`), and
Theorem 6.2 (`LK`/`DAGFrege ≤_{qp} eLNDT`/`eLDT`). -/
theorem bdk20_extended_bp_frege_synthesis :
    (∀ {n : Nat} {goal : BDKSeq (EDTForm n)} (π : ELDTProof goal), goal.Valid (EDTForm.eval π.env)) ∧
    (∀ {n : Nat} {goal : BDKSeq (ENDTForm n)} (π : ELNDTProof goal), goal.Valid (ENDTForm.eval π.env)) ∧
    PSimulates eLNDTCNFSystem eLDTCNFSystem ∧
    PSimulates eLDTCNFSystem ldtCNFSystem ∧
    (∀ α : Assignment 4,
      atLeast2of4EDT.eval atLeast2of4Env α = atLeast2of4Spec α) ∧
    atLeast2of4BP.isOrdered = true ∧
    PSimulates lkCNFSystem dagFregeCNFSystem ∧
    PSimulates dagFregeCNFSystem lkCNFSystem ∧
    PSimulates eLDTCNFSystem lkCNFSystem ∧
    PSimulates eLNDTCNFSystem lkCNFSystem ∧
    PSimulates eLDTCNFSystem dagFregeCNFSystem ∧
    PSimulates eLNDTCNFSystem dagFregeCNFSystem ∧
    QPSimulates lkCNFSystem eLNDTCNFSystem ∧
    QPSimulates lkCNFSystem eLDTCNFSystem ∧
    QPSimulates dagFregeCNFSystem eLNDTCNFSystem ∧
    QPSimulates dagFregeCNFSystem eLDTCNFSystem :=
  ⟨fun π => eldt_sound π, fun π => elndt_sound π,
   eLNDT_p_simulates_eLDT, eLDT_p_simulates_ldt,
   atLeast2of4_edt_eval_eq, atLeast2of4_obdd_ordered,
   lk_p_simulates_dagFrege, dagFrege_p_simulates_lk,
   eLDT_p_simulates_lk, eLNDT_p_simulates_lk,
   eLDT_p_simulates_dagFrege, eLNDT_p_simulates_dagFrege,
   lk_qp_simulates_eLNDT, lk_qp_simulates_eLDT,
   dagFrege_qp_simulates_eLNDT, dagFrege_qp_simulates_eLDT⟩

end PNP.BDK20ExtendedBPFregeSimulation
