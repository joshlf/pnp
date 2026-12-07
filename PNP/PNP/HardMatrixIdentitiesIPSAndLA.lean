/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HardMatrixIdentitiesER
import PNP.AC0FregeTseitinCore
import PNP.TreeCPCommunicationCore

/-!
# Polynomial-Size `EF`/`ER` Refutations of `AB = I → BA = I` & Exponential `AC⁰`-Frege / `DAGRes` Lower Bounds

Completes the Soltys–Cook (*APAL* 2004), Hrubeš–Tzameret (*SICOMP* 2015), and Tzameret–Cook
(*JACM* 2021) proof-complexity bridge over `𝔽₂` (`ZMod 2`), building on `HardMatrixIdentitiesER`,
`HardMatrixIdentitiesF2IPS`, `HardMatrixIdentitiesIPS`, `AC0FregeTseitinCore`, and
`TreeCPCommunicationCore` (crediting Mathlib's `Matrix` / `Adjugate` / `Charpoly` library and
`cslib`'s `ZMod` linear algebra):

1. **Rank-1 Augmentation Reduction `matInvF2CNF n i₀ j₀ →_ER rectMatInvF2CNF n` & Poly-Size `ER`/`EF`
   Refutations of `AB = I → BA = I` (`Section 1`):**
   - Given `A · B = I_n` and `(B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}`, defines the nonzero defect row
     `v_k := (B · A)_{i₀, k} ⊕ δ_{i₀, k}` (`v_{j₀} = 1`), proves `(v · B)_q = 0` for every `q` via
     `O(n^3)` 2D prefix-XOR associativity inside Tseitin Extended Resolution, and augments `(A, B)`
     to rectangular `(A⁺, B⁺)` of dimensions `(n + 1) × n` and `n × (n + 1)` satisfying
     `A⁺ · B⁺ = I_{n+1}` (`rankAugmentReduction`).
   - Pulls back `erRefuteRectMatInv n` via `ERReduction.pullback` to construct explicit `O(n^4)`-size
     `ERProof` (`er_refutes_hard_matrix_identity_poly`) and polynomial-size `EFProof`
     (`extendedFrege_refutes_hard_matrix_identity_poly`) refutations of `matInvF2CNF n i₀ j₀`.

2. **Depth-`1` Embedding of Functional-Onto `PHP_n^{n+1}` into Rectangular `A_{(n+1)×n} B_{n×(n+1)} = I_{n+1}`
   (`Section 2`):**
   - Defines the XOR-free depth-`1` substitution `rectPhpSubst n` mapping `A_{i, k} ↦ x_{i, k}`,
     `B_{k, j} ↦ x_{j, k}`, and `S_{i, j, r} ↦ (if i = j then ⋁_{t < r} x_{i, t} else ⊥)`.
   - Derives every substituted clause of `rectMatInvF2CNF n` from `fOntoPhpCNF n` in depth `≤ 2` and
     symbol size `O(n^2)` (`rectMatInv_hyps_derived`), and applies `ac0Frege_cnf_pullback`,
     `ac0Frege_fOntoPhp_exponential_lower_bound`, and `dagRes_to_ac0Frege_depth1` to prove
     **`rectMatrixInverse_embeds_php`**: unconditional `2^{n^{Ω(1)}}` lower bounds on
     `rectMatInvF2CNF n` for `AC⁰`-Frege of every constant depth `d` and for `DAGRes`, contrasted
     with polynomial-size `IPS_{𝔽₂}` and `EF` refutations.
-/

namespace PNP.HardMatrixIdentitiesIPSAndLA

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word RawLit
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause liftFormula
open PNP.ExtendedAndSubstitutionFrege
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.AC02FregeWRPBarrier
open PNP.AC0FregeTseitinCore
open PNP.TreeCPCommunicationCore
open PNP.IdealProofSystem
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS
open PNP.HardMatrixIdentitiesERCore
open PNP.HardMatrixIdentitiesER

private def letBind {α β : Type} (a : α) (f : α → β) : β := f a

private def rEval {N : Nat} (l : RawLit) (α : Assignment N) : Bool :=
  if h : l.var < N then (l.toLit h).eval α else false

@[simp] private theorem toLit_eval_rEval {N : Nat} (l : RawLit) (h : l.var < N)
    (α : Assignment N) : (l.toLit h).eval α = rEval l α := by
  simp only [rEval, h, ↓reduceDIte]

private theorem rEval_neg {N : Nat} (l : RawLit) (h : l.var < N) (α : Assignment N) :
    rEval l.neg α = !(rEval l α) := by
  have hn : l.neg.var < N := h
  rw [← toLit_eval_rEval l.neg hn α, ← toLit_eval_rEval l h α]
  exact toLit_eval_neg l hn h α

private theorem rEval_ofBase {n : Nat} {st : RawER n} (v : Fin n)
    (α : Assignment (n + st.defs.length)) :
    rEval (RawLit.ofBase v) α = α (Fin.castAdd st.defs.length v) := by
  rw [← toLit_eval_rEval _ (WireLt.ofBase st v) α]
  exact ofBase_toLit_eval v (WireLt.ofBase st v) α

private theorem unit_rEval {N : Nat} {l : RawLit} {h : l.var < N} {α : Assignment N}
    (H : (l.toLit h).eval α = true) : rEval l α = true := by
  rwa [toLit_eval_rEval] at H

private theorem unitNeg_rEval {N : Nat} {l : RawLit} {h : l.neg.var < N} {α : Assignment N}
    (H : (l.neg.toLit h).eval α = true) : rEval l α = false := by
  have h1 : rEval l.neg α = true := by rwa [toLit_eval_rEval] at H
  rw [rEval_neg l h α] at h1
  cases hr : rEval l α <;> simp_all

private theorem andNegR_rEval {N : Nat} {z a : RawLit} {hz : z.var < N}
    {ha : a.var < N} {han : a.neg.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α = ((a.toLit ha).eval α && (a.neg.toLit han).eval α)) :
    rEval z α = false := by
  rw [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, rEval_neg a han α] at H
  cases hr : rEval a α <;> simp_all

private theorem xor_rEval {N : Nat} {z a b : RawLit} {hz : z.var < N} {ha : a.var < N}
    {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α = ((a.toLit ha).eval α ^^ (b.toLit hb).eval α)) :
    rEval z α = (rEval a α ^^ rEval b α) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem xorProd_rEval {N : Nat} {z s a b : RawLit} {hz : z.var < N} {hs : s.var < N}
    {ha : a.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (z.toLit hz).eval α =
      ((s.toLit hs).eval α ^^ (a.toLit ha).eval α && (b.toLit hb).eval α)) :
    rEval z α = (rEval s α ^^ rEval a α && rEval b α) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem stepEq_rEval {N : Nat} {e s' s a b : RawLit} {he : e.var < N} {hs' : s'.var < N}
    {hs : s.var < N} {ha : a.var < N} {hb : b.var < N} {α : Assignment N}
    (H : (e.toLit he).eval α =
      ((s'.toLit hs').eval α ==
        ((s.toLit hs).eval α ^^ (a.toLit ha).eval α && (b.toLit hb).eval α))) :
    rEval e α = (rEval s' α == (rEval s α ^^ rEval a α && rEval b α)) := by
  rwa [toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval, toLit_eval_rEval] at H

private theorem goal_rEval {N : Nat} {l : RawLit} {h : l.var < N} {α : Assignment N}
    (H : rEval l α = true) : Clause.eval [l.toLit h] α = true := by
  simp only [Clause.eval, List.any, Bool.or_false]
  rwa [toLit_eval_rEval]

private theorem goalNeg_rEval {N : Nat} {l : RawLit} {h : l.neg.var < N} {α : Assignment N}
    (H : rEval l α = false) : Clause.eval [l.neg.toLit h] α = true := by
  simp only [Clause.eval, List.any, Bool.or_false]
  rw [toLit_eval_rEval, rEval_neg l h α, H]; rfl

/-! ## Section 1: Rank-1 Augmentation `ERReduction` & Poly-Size `ER`/`EF` Refutations of `AB = I → BA = I` -/

private def aBase {n : Nat} (p k : Fin n) : Fin (hm1F2Vars n) :=
  Fin.castAdd (n + 1) (genVarA p k)

private def bBase {n : Nat} (k q : Fin n) : Fin (hm1F2Vars n) :=
  Fin.castAdd (n + 1) (genVarB k q)

private def sBase {n : Nat} (p q : Fin n) (r : Fin (n + 1)) : Fin (hm1F2Vars n) :=
  Fin.castAdd (n + 1) (genVarS p q r)

private def tBase {n : Nat} (r : Fin (n + 1)) : Fin (hm1F2Vars n) :=
  hm1F2VarT r

private theorem hm1Base_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n))
    {c : Clause (genMatInvVars n n)} (hc : c ∈ genMatInvF2CNF n n) :
    liftClause st.defs.length (liftClause (n + 1) c) ∈
      erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  have hm : liftClause (n + 1) c ∈ matInvF2CNF n i₀ j₀ :=
    List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

private theorem hm1Bad_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n))
    {c : Clause (hm1F2Vars n)} (hc : c ∈ hm1BadEntryClauses n i₀ j₀) :
    liftClause st.defs.length c ∈
      erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  have hm : c ∈ matInvF2CNF n i₀ j₀ := List.mem_append_right _ hc
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩)

private theorem mem_genMatInv_cell {n : Nat} (p q : Fin n) {c : Clause (genMatInvVars n n)}
    (hc : c ∈ genCellClauses n n p q) : c ∈ genMatInvF2CNF n n := by
  dsimp only [genMatInvF2CNF]
  refine List.mem_flatMap.mpr ⟨rectFlat p q, List.mem_finRange _, ?_⟩
  rw [unflatSq_rectFlat]
  exact hc

private theorem hm1InitS_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n))
    (p q : Fin n) :
    [((RawLit.ofBase (sBase p q ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase st _)] ∈
      erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  have hbase : [⟨genVarS p q ⟨0, Nat.zero_lt_succ n⟩, false⟩] ∈ genMatInvF2CNF n n := by
    refine mem_genMatInv_cell p q ?_
    dsimp only [genCellClauses]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hmem := hm1Base_mem_erExt i₀ j₀ st hbase
  have heq : liftClause st.defs.length
      (liftClause (n + 1) [⟨genVarS p q ⟨0, Nat.zero_lt_succ n⟩, false⟩]) =
      [((RawLit.ofBase (sBase p q ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase st _)] := by
    dsimp only [liftClause, List.map, liftLit, RawLit.toLit, RawLit.ofBase, RawLit.neg, sBase]
    congr 1
  rwa [heq] at hmem

private theorem hm1LastS_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n))
    (p q : Fin n) :
    [(if p = q then RawLit.ofBase (sBase p q (Fin.last n))
      else (RawLit.ofBase (sBase p q (Fin.last n))).neg).toLit
      (by split_ifs <;> exact WireLt.ofBase st _)] ∈
      erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  have hbase : [⟨genVarS p q (Fin.last n), decide (p = q)⟩] ∈ genMatInvF2CNF n n := by
    refine mem_genMatInv_cell p q ?_
    dsimp only [genCellClauses]
    exact List.mem_append_right _ List.mem_cons_self
  have hmem := hm1Base_mem_erExt i₀ j₀ st hbase
  have heq : liftClause st.defs.length (liftClause (n + 1) [⟨genVarS p q (Fin.last n), decide (p = q)⟩]) =
      [(if p = q then RawLit.ofBase (sBase p q (Fin.last n))
        else (RawLit.ofBase (sBase p q (Fin.last n))).neg).toLit
        (by split_ifs <;> exact WireLt.ofBase st _)] := by
    dsimp only [liftClause, List.map, liftLit, RawLit.toLit, RawLit.ofBase, RawLit.neg, sBase]
    congr 1
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte, decide_true, Lit.mk.injEq, and_true]; exact Fin.ext rfl
    · simp only [hpq, ↓reduceIte, decide_false, Lit.mk.injEq]; exact ⟨Fin.ext rfl, rfl⟩
  rwa [heq] at hmem

private theorem hm1StepS_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n))
    (p q k : Fin n) :
    ∀ c ∈ xorProdStepClauses
      (Fin.castAdd st.defs.length (sBase p q k.succ))
      (Fin.castAdd st.defs.length (sBase p q k.castSucc))
      (Fin.castAdd st.defs.length (aBase p k))
      (Fin.castAdd st.defs.length (bBase k q)),
      c ∈ erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  intro c hc
  have hcell : ∀ c0 ∈ xorProdStepClauses (genVarS p q k.succ) (genVarS p q k.castSucc)
      (genVarA p k) (genVarB k q), c0 ∈ genMatInvF2CNF n n := fun c0 hc0 => by
    refine mem_genMatInv_cell p q ?_
    dsimp only [genCellClauses]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc0⟩))
  have hmap : (xorProdStepClauses (genVarS p q k.succ) (genVarS p q k.castSucc)
      (genVarA p k) (genVarB k q)).map (fun c0 => liftClause st.defs.length (liftClause (n + 1) c0)) =
      xorProdStepClauses
        (Fin.castAdd st.defs.length (sBase p q k.succ))
        (Fin.castAdd st.defs.length (sBase p q k.castSucc))
        (Fin.castAdd st.defs.length (aBase p k))
        (Fin.castAdd st.defs.length (bBase k q)) := rfl
  rw [← hmap] at hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact hm1Base_mem_erExt i₀ j₀ st (hcell c0 hc0)

private theorem hm1InitT_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n)) :
    [((RawLit.ofBase (tBase ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase st _)] ∈
      erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  have hbad : [⟨hm1F2VarT ⟨0, Nat.zero_lt_succ n⟩, false⟩] ∈ hm1BadEntryClauses n i₀ j₀ := by
    dsimp only [hm1BadEntryClauses]
    exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have hmem := hm1Bad_mem_erExt i₀ j₀ st hbad
  have heq : liftClause st.defs.length [⟨hm1F2VarT ⟨0, Nat.zero_lt_succ n⟩, false⟩] =
      [((RawLit.ofBase (tBase ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase st _)] := by
    dsimp only [liftClause, List.map, liftLit, RawLit.toLit, RawLit.ofBase, RawLit.neg, tBase]
    congr 1
  rwa [heq] at hmem

private theorem hm1LastT_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n)) :
    [(if i₀ ≠ j₀ then RawLit.ofBase (tBase (Fin.last n))
      else (RawLit.ofBase (tBase (Fin.last n))).neg).toLit
      (by split_ifs <;> exact WireLt.ofBase st _)] ∈
      erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  have hbad : [⟨hm1F2VarT (Fin.last n), decide (i₀ ≠ j₀)⟩] ∈ hm1BadEntryClauses n i₀ j₀ := by
    dsimp only [hm1BadEntryClauses]
    exact List.mem_append_right _ List.mem_cons_self
  have hmem := hm1Bad_mem_erExt i₀ j₀ st hbad
  have heq : liftClause st.defs.length [⟨hm1F2VarT (Fin.last n), decide (i₀ ≠ j₀)⟩] =
      [(if i₀ ≠ j₀ then RawLit.ofBase (tBase (Fin.last n))
        else (RawLit.ofBase (tBase (Fin.last n))).neg).toLit
        (by split_ifs <;> exact WireLt.ofBase st _)] := by
    dsimp only [liftClause, List.map, liftLit, RawLit.toLit, RawLit.ofBase, RawLit.neg, tBase]
    congr 1
    by_cases hij : i₀ = j₀
    · have hne : ¬ (i₀ ≠ j₀) := fun h => h hij
      simp only [hne, ↓reduceIte, decide_false, Lit.mk.injEq]; exact ⟨Fin.ext rfl, rfl⟩
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, decide_true, Lit.mk.injEq, and_true]
      exact Fin.ext rfl
  rwa [heq] at hmem

private theorem hm1StepT_mem_erExt {n : Nat} (i₀ j₀ : Fin n) (st : RawER (hm1F2Vars n))
    (k : Fin n) :
    ∀ c ∈ xorProdStepClauses
      (Fin.castAdd st.defs.length (tBase k.succ))
      (Fin.castAdd st.defs.length (tBase k.castSucc))
      (Fin.castAdd st.defs.length (bBase i₀ k))
      (Fin.castAdd st.defs.length (aBase k j₀)),
      c ∈ erExtendedCNF (matInvF2CNF n i₀ j₀) st.toERExtDefs := by
  intro c hc
  have hbad : ∀ c0 ∈ xorProdStepClauses (hm1F2VarT k.succ) (hm1F2VarT k.castSucc)
      (Fin.castAdd (n + 1) (genVarB i₀ k)) (Fin.castAdd (n + 1) (genVarA k j₀)),
      c0 ∈ hm1BadEntryClauses n i₀ j₀ := fun c0 hc0 => by
    dsimp only [hm1BadEntryClauses]
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, hc0⟩))
  have hmap : (xorProdStepClauses (hm1F2VarT k.succ) (hm1F2VarT k.castSucc)
      (Fin.castAdd (n + 1) (genVarB i₀ k)) (Fin.castAdd (n + 1) (genVarA k j₀))).map
      (liftClause st.defs.length) =
      xorProdStepClauses
        (Fin.castAdd st.defs.length (tBase k.succ))
        (Fin.castAdd st.defs.length (tBase k.castSucc))
        (Fin.castAdd st.defs.length (bBase i₀ k))
        (Fin.castAdd st.defs.length (aBase k j₀)) := rfl
  rw [← hmap] at hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
  exact hm1Bad_mem_erExt i₀ j₀ st (hbad c0 hc0)

private structure XorProdChain {N : Nat} (st : RawER N) (K : Nat)
    (init : RawLit) (fa fb : Fin K → RawLit) where
  w : Fin (K + 1) → RawLit
  hw : ∀ r, WireLt st (w r)
  w_zero : w ⟨0, Nat.zero_lt_succ K⟩ = init
  gStep : ∀ t : Fin K, HasXorProdGate st (w t.succ) (w t.castSucc) (fa t) (fb t)

private def XorProdChain.mono {N K : Nat} {st₁ st₂ : RawER N} {init : RawLit}
    {fa fb : Fin K → RawLit} (hp : st₁.IsPrefix st₂) (c : XorProdChain st₁ K init fa fb) :
    XorProdChain st₂ K init fa fb :=
  { w := c.w
    hw := fun r => (c.hw r).mono hp
    w_zero := c.w_zero
    gStep := fun t => (c.gStep t).mono hp }

private def castXorProd {N : Nat} {st : RawER N} {z₁ z₂ s₁ s₂ a b : RawLit}
    (hz : z₁ = z₂) (hs : s₁ = s₂) (g : HasXorProdGate st z₁ s₁ a b) :
    HasXorProdGate st z₂ s₂ a b := by
  subst hz; subst hs; exact g

private def allocXorProdChain {N : Nat} (st₀ : RawER N) (init : RawLit) (hInit : WireLt st₀ init) :
    ∀ (K : Nat) (fa fb : Fin K → RawLit)
      (_hfa : ∀ t, WireLt st₀ (fa t)) (_hfb : ∀ t, WireLt st₀ (fb t)),
      FoldRawStep st₀ (K * 4) (fun st' => XorProdChain st' K init fa fb)
  | 0, _, _, _, _ =>
      ⟨st₀, .refl _, by simp,
       { w := fun _ => init
         hw := fun _ => hInit
         w_zero := rfl
         gStep := fun t => Fin.elim0 t }⟩
  | K + 1, fa, fb, hfa, hfb =>
      letBind (allocXorProdChain st₀ init hInit K (fun t => fa t.castSucc) (fun t => fb t.castSucc)
        (fun t => hfa t.castSucc) (fun t => hfb t.castSucc)) fun prev =>
      let lastK : Fin (K + 1) := Fin.last K
      letBind (prev.stOut.emitXorProd (prev.val.w lastK) (fa lastK) (fb lastK)
        (prev.val.hw lastK) ((hfa lastK).mono prev.pref) ((hfb lastK).mono prev.pref)) fun sx =>
      let wNext : Fin (K + 2) → RawLit := fun r =>
        if hr : r.val < K + 1 then prev.val.w ⟨r.val, hr⟩ else sx.z
      have hwNext : ∀ r, WireLt sx.stOut (wNext r) := fun r => by
        dsimp only [wNext]
        split_ifs
        · exact (prev.val.hw _).mono sx.pref
        · exact sx.wlt
      have hwZero : wNext ⟨0, Nat.zero_lt_succ (K + 1)⟩ = init := by
        dsimp only [wNext]
        simp only [Nat.zero_lt_succ, ↓reduceDIte]
        exact prev.val.w_zero
      have hgNext : ∀ t : Fin (K + 1),
          HasXorProdGate sx.stOut (wNext t.succ) (wNext t.castSucc) (fa t) (fb t) := fun t => by
        by_cases ht : t.val < K
        · have ht1 : t.succ.val < K + 1 := by simp only [Fin.val_succ]; omega
          have ht0 : t.castSucc.val < K + 1 := by simp only [Fin.val_castSucc]; omega
          have hz : prev.val.w (⟨t.val, ht⟩ : Fin K).succ = wNext t.succ := by
            dsimp only [wNext]; simp only [ht1, ↓reduceDIte]; rfl
          have hs : prev.val.w (⟨t.val, ht⟩ : Fin K).castSucc = wNext t.castSucc := by
            dsimp only [wNext]; simp only [ht0, ↓reduceDIte]; rfl
          have hft : (⟨t.val, ht⟩ : Fin K).castSucc = t := Fin.ext rfl
          have g0 := (prev.val.gStep ⟨t.val, ht⟩).mono sx.pref
          rw [hft] at g0
          exact castXorProd hz hs g0
        · have hteq : t = lastK := Fin.ext (by have := t.isLt; dsimp only [lastK, Fin.last]; omega)
          subst hteq
          have hn1 : ¬ (lastK.succ.val < K + 1) := by simp only [lastK, Fin.last, Fin.val_succ]; omega
          have ht0 : lastK.castSucc.val < K + 1 := by simp only [lastK, Fin.last, Fin.val_castSucc]; omega
          have hz : sx.z = wNext lastK.succ := by dsimp only [wNext]; simp only [hn1, ↓reduceDIte]
          have hs : prev.val.w lastK = wNext lastK.castSucc := by
            dsimp only [wNext]; simp only [ht0, ↓reduceDIte]; rfl
          exact castXorProd hz hs sx.gate
      ⟨sx.stOut, prev.pref.trans sx.pref,
       by have h1 := prev.len_le; have h2 := sx.len; rw [Nat.succ_mul]; omega,
       ⟨wNext, hwNext, hwZero, hgNext⟩⟩

private structure XorCellOut {N : Nat} (st : RawER N) (a b : RawLit) where
  z : RawLit
  wlt : WireLt st z
  gate : HasXorGate st z a b

private structure Xor2CellOut {N : Nat} (st : RawER N) (a b c : RawLit) where
  mid : RawLit
  z : RawLit
  wMid : WireLt st mid
  wlt : WireLt st z
  g1 : HasXorGate st mid a b
  g2 : HasXorGate st z mid c

private structure StepEqCellOut {N : Nat} (st : RawER N) (s' s a b : RawLit) where
  eqLit : RawLit
  wlt : WireLt st eqLit
  wit : StepEqWitness st eqLit s' s a b

private structure XorProdCellOut {N : Nat} (st : RawER N) (s a b : RawLit) where
  z : RawLit
  wlt : WireLt st z
  gate : HasXorProdGate st z s a b

private structure RankAugAlloc (n : Nat) (i₀ j₀ : Fin n) where
  stPre : RawER (hm1F2Vars n)
  srcA : Fin (n + 1) → Fin n → RawLit
  srcB : Fin n → Fin (n + 1) → RawLit
  srcS : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → RawLit
  cp : GenMatInvCopiesOut stPre (n + 1) n srcA srcB srcS
  ext_le : cp.stOut.defs.length ≤ 50 * (n + 2) ^ 3
  bot : RawLit
  hBot : WireLt cp.stOut bot
  gBot : HasAndGate cp.stOut bot (RawLit.ofBase (aBase i₀ j₀)) (RawLit.ofBase (aBase i₀ j₀)).neg
  V : Fin n → Fin (n + 1) → RawLit
  hV : ∀ k t, WireLt cp.stOut (V k t)
  V_zero : ∀ k, V k ⟨0, Nat.zero_lt_succ n⟩ = bot
  gV : ∀ k t, HasXorProdGate cp.stOut (V k t.succ) (V k t.castSucc)
    (RawLit.ofBase (bBase i₀ t)) (RawLit.ofBase (aBase t k))
  vLit : Fin n → RawLit
  vLit_eq : ∀ k, vLit k = if k = i₀ then (V k (Fin.last n)).neg else V k (Fin.last n)
  hvLit : ∀ k, WireLt cp.stOut (vLit k)
  U : Fin n → Fin (n + 1) → RawLit
  hU : ∀ q k, WireLt cp.stOut (U q k)
  U_zero : ∀ q, U q ⟨0, Nat.zero_lt_succ n⟩ = bot
  gU : ∀ q k, HasXorProdGate cp.stOut (U q k.succ) (U q k.castSucc)
    (vLit k) (RawLit.ofBase (bBase k q))
  W : Fin n → Fin (n + 1) → Fin (n + 1) → RawLit
  hW : ∀ q k t, WireLt cp.stOut (W q k t)
  W_zero : ∀ q k, W q k ⟨0, Nat.zero_lt_succ n⟩ = bot
  gW : ∀ q k t, HasXorProdGate cp.stOut (W q k t.succ) (W q k t.castSucc)
    (RawLit.ofBase (bBase i₀ t)) (RawLit.ofBase (sBase t q k))
  dVT : Fin (n + 1) → RawLit
  hdVT : ∀ t, WireLt cp.stOut (dVT t)
  gdVT : ∀ t, HasXorGate cp.stOut (dVT t) (V j₀ t) (RawLit.ofBase (tBase t))
  hEq : Fin n → Fin (n + 1) → Fin n → RawLit
  hhEq : ∀ q t k, WireLt cp.stOut (hEq q t k)
  whEq : ∀ q t k, StepEqWitness cp.stOut (hEq q t k)
    (W q k.succ t) (W q k.castSucc t) (V k t) (RawLit.ofBase (bBase k q))
  dWRight : Fin n → Fin (n + 1) → RawLit
  hdWRight : ∀ q t, WireLt cp.stOut (dWRight q t)
  gdWRight : ∀ q t, HasXorGate cp.stOut (dWRight q t) (W q (Fin.last n) t)
    (if q.val < t.val then RawLit.ofBase (bBase i₀ q) else bot)
  dUW1 : Fin n → Fin (n + 1) → RawLit
  dUW : Fin n → Fin (n + 1) → RawLit
  hdUW : ∀ q k, WireLt cp.stOut (dUW q k)
  gdUW1 : ∀ q k, HasXorGate cp.stOut (dUW1 q k) (U q k) (W q k (Fin.last n))
  gdUW2 : ∀ q k, HasXorGate cp.stOut (dUW q k) (dUW1 q k)
    (if i₀.val < k.val then RawLit.ofBase (bBase i₀ q) else bot)
  aPlusIn : Fin n → Fin n → RawLit
  gAPlusIn : ∀ p k, HasXorProdGate cp.stOut (aPlusIn p k)
    (RawLit.ofBase (aBase p k)) (RawLit.ofBase (aBase p j₀)) (vLit k)
  sPlusIn : Fin n → Fin n → Fin (n + 1) → RawLit
  gSPlusIn : ∀ p q r, HasXorProdGate cp.stOut (sPlusIn p q r)
    (RawLit.ofBase (sBase p q r)) (RawLit.ofBase (aBase p j₀)) (U q r)
  srcA_lt : ∀ (p : Fin (n + 1)) (hp : p.val < n) (k : Fin n),
    srcA p k = aPlusIn ⟨p.val, hp⟩ k
  srcA_last : ∀ (p : Fin (n + 1)), ¬ p.val < n → ∀ k, srcA p k = vLit k
  srcB_lt : ∀ (k : Fin n) (q : Fin (n + 1)) (hq : q.val < n),
    srcB k q = RawLit.ofBase (bBase k ⟨q.val, hq⟩)
  srcB_last : ∀ (k : Fin n) (q : Fin (n + 1)), ¬ q.val < n →
    srcB k q = if k = j₀ then bot.neg else bot
  srcS_ll : ∀ (p q : Fin (n + 1)) (hp : p.val < n) (hq : q.val < n) (r : Fin (n + 1)),
    srcS p q r = sPlusIn ⟨p.val, hp⟩ ⟨q.val, hq⟩ r
  srcS_lr : ∀ (p q : Fin (n + 1)), p.val < n → ¬ q.val < n → ∀ r, srcS p q r = bot
  srcS_rl : ∀ (p q : Fin (n + 1)), ¬ p.val < n → (hq : q.val < n) → ∀ r,
    srcS p q r = U ⟨q.val, hq⟩ r
  srcS_rr : ∀ (p q : Fin (n + 1)), ¬ p.val < n → ¬ q.val < n → ∀ r,
    srcS p q r = if j₀.val < r.val then bot.neg else bot
  hSrcS : ∀ p q r, WireLt cp.stOut (srcS p q r)
  outEq : Fin (n + 1) → Fin (n + 1) → Fin n → RawLit
  hOutEq : ∀ p q k, WireLt cp.stOut (outEq p q k)
  stepOut : ∀ p q k, StepEqWitness cp.stOut (outEq p q k)
    (srcS p q k.succ) (srcS p q k.castSucc) (srcA p k) (srcB k q)

private theorem mul3_le_cube {a b c D : Nat} (ha : a ≤ D) (hb : b ≤ D) (hc : c ≤ D) :
    a * (b * c) ≤ D ^ 3 := by
  calc a * (b * c) ≤ D * (D * D) := Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)
    _ = D ^ 3 := by ring

private theorem mul2_le_cube {a b D : Nat} (ha : a ≤ D) (hb : b ≤ D) (h1 : 1 ≤ D) :
    a * b ≤ D ^ 3 := by
  have hab : a * b ≤ 1 * (D * D) := by simpa using Nat.mul_le_mul ha hb
  exact Nat.le_trans hab (mul3_le_cube h1 (Nat.le_refl D) (Nat.le_refl D))

private def allocRankAug (n : Nat) (i₀ j₀ : Fin n) : RankAugAlloc n i₀ j₀ :=
  let st0 := RawER.empty (hm1F2Vars n)
  let bA : Fin n → Fin n → RawLit := fun p k => RawLit.ofBase (aBase p k)
  let bB : Fin n → Fin n → RawLit := fun k q => RawLit.ofBase (bBase k q)
  let bS : Fin n → Fin n → Fin (n + 1) → RawLit := fun p q r => RawLit.ofBase (sBase p q r)
  let bT : Fin (n + 1) → RawLit := fun r => RawLit.ofBase (tBase r)
  letBind (st0.emitAnd (bA i₀ j₀) (bA i₀ j₀).neg
    (WireLt.ofBase st0 _) (WireLt.ofBase st0 _).neg) fun sBot =>
  let bot := sBot.1.2
  have hBot0 : WireLt sBot.1.1 bot := sBot.2.2.2.2.2
  letBind (foldRawFin (n * 4) n
    (fun st k => XorProdChain st n bot (fun t => bB i₀ t) (fun t => bA t k))
    (fun hp x => x.mono hp)
    sBot.1.1
    (fun k st hp =>
      allocXorProdChain st bot (hBot0.mono hp) n (fun t => bB i₀ t) (fun t => bA t k)
        (fun _ => WireLt.ofBase st _) (fun _ => WireLt.ofBase st _))) fun fV =>
  let V : Fin n → Fin (n + 1) → RawLit := fun k t => (fV.vals k).w t
  let vLit : Fin n → RawLit := fun k =>
    if k = i₀ then (V k (Fin.last n)).neg else V k (Fin.last n)
  have hvLit_fV : ∀ k, WireLt fV.stOut (vLit k) := fun k => by
    dsimp only [vLit]; split_ifs
    · exact ((fV.vals k).hw (Fin.last n)).neg
    · exact (fV.vals k).hw (Fin.last n)
  letBind (foldRawFin (n * 4) n
    (fun st q => XorProdChain st n bot vLit (fun k => bB k q))
    (fun hp x => x.mono hp)
    fV.stOut
    (fun q st hp =>
      allocXorProdChain st bot (hBot0.mono (fV.pref.trans hp)) n vLit (fun k => bB k q)
        (fun k => (hvLit_fV k).mono hp) (fun _ => WireLt.ofBase st _))) fun fU =>
  let U : Fin n → Fin (n + 1) → RawLit := fun q k => (fU.vals q).w k
  have hpBU : sBot.1.1.IsPrefix fU.stOut := fV.pref.trans fU.pref
  letBind (foldRawFin2 (n * 4) n (n + 1)
    (fun st q k => XorProdChain st n bot (fun t => bB i₀ t) (fun t => bS t q k))
    (fun hp x => x.mono hp)
    fU.stOut
    (fun q k st hp =>
      allocXorProdChain st bot (hBot0.mono (hpBU.trans hp)) n (fun t => bB i₀ t) (fun t => bS t q k)
        (fun _ => WireLt.ofBase st _) (fun _ => WireLt.ofBase st _))) fun fW =>
  let W : Fin n → Fin (n + 1) → Fin (n + 1) → RawLit := fun q k t => (fW.vals q k).w t
  have hpVW : fV.stOut.IsPrefix fW.stOut := fU.pref.trans fW.pref
  have hpBW : sBot.1.1.IsPrefix fW.stOut := fV.pref.trans hpVW
  letBind (foldRawFin 3 (n + 1)
    (fun st t => XorCellOut st (V j₀ t) (bT t))
    (fun hp x => ⟨x.z, x.wlt.mono hp, x.gate.mono hp⟩)
    fW.stOut
    (fun t st hp =>
      letBind (st.emitXor (V j₀ t) (bT t)
        (((fV.vals j₀).hw t).mono (hpVW.trans hp)) (WireLt.ofBase st _)) fun sx =>
      ⟨sx.stOut, sx.pref, Nat.le_of_eq sx.len, ⟨sx.z, sx.wlt, sx.gate⟩⟩)) fun fVT =>
  letBind (foldRawFin3 7 n (n + 1) n
    (fun st q t k => StepEqCellOut st (W q k.succ t) (W q k.castSucc t) (V k t) (bB k q))
    (fun hp x => ⟨x.eqLit, x.wlt.mono hp, x.wit.mono hp⟩)
    fVT.stOut
    (fun q t k st hp =>
      have hpW : fW.stOut.IsPrefix st := fVT.pref.trans hp
      letBind (st.emitStepEq (W q k.succ t) (W q k.castSucc t) (V k t) (bB k q)
        (((fW.vals q k.succ).hw t).mono hpW) (((fW.vals q k.castSucc).hw t).mono hpW)
        (((fV.vals k).hw t).mono (hpVW.trans hpW)) (WireLt.ofBase st _)) fun se =>
      ⟨se.stOut, se.pref, Nat.le_of_eq se.len, ⟨se.eqLit, se.wlt, se.wit⟩⟩)) fun fH =>
  have hpWH : fW.stOut.IsPrefix fH.stOut := fVT.pref.trans fH.pref
  have hpBH : sBot.1.1.IsPrefix fH.stOut := hpBW.trans hpWH
  letBind (foldRawFin2 3 n (n + 1)
    (fun st q t => XorCellOut st (W q (Fin.last n) t) (if q.val < t.val then bB i₀ q else bot))
    (fun hp x => ⟨x.z, x.wlt.mono hp, x.gate.mono hp⟩)
    fH.stOut
    (fun q t st hp =>
      have hR : WireLt st (if q.val < t.val then bB i₀ q else bot) := by
        split_ifs
        · exact WireLt.ofBase st _
        · exact hBot0.mono (hpBH.trans hp)
      letBind (st.emitXor (W q (Fin.last n) t) (if q.val < t.val then bB i₀ q else bot)
        (((fW.vals q (Fin.last n)).hw t).mono (hpWH.trans hp)) hR) fun sx =>
      ⟨sx.stOut, sx.pref, Nat.le_of_eq sx.len, ⟨sx.z, sx.wlt, sx.gate⟩⟩)) fun fWR =>
  have hpWR_W : fW.stOut.IsPrefix fWR.stOut := hpWH.trans fWR.pref
  have hpWR_U : fU.stOut.IsPrefix fWR.stOut := fW.pref.trans hpWR_W
  have hpWR_B : sBot.1.1.IsPrefix fWR.stOut := hpBW.trans hpWR_W
  letBind (foldRawFin2 6 n (n + 1)
    (fun st q k => Xor2CellOut st (U q k) (W q k (Fin.last n))
      (if i₀.val < k.val then bB i₀ q else bot))
    (fun hp x => ⟨x.mid, x.z, x.wMid.mono hp, x.wlt.mono hp, x.g1.mono hp, x.g2.mono hp⟩)
    fWR.stOut
    (fun q k st hp =>
      letBind (st.emitXor (U q k) (W q k (Fin.last n))
        (((fU.vals q).hw k).mono (hpWR_U.trans hp))
        (((fW.vals q k).hw (Fin.last n)).mono (hpWR_W.trans hp))) fun s1 =>
      have hR : WireLt s1.stOut (if i₀.val < k.val then bB i₀ q else bot) := by
        split_ifs
        · exact WireLt.ofBase s1.stOut _
        · exact hBot0.mono ((hpWR_B.trans hp).trans s1.pref)
      letBind (s1.stOut.emitXor s1.z (if i₀.val < k.val then bB i₀ q else bot) s1.wlt hR) fun s2 =>
      ⟨s2.stOut, s1.pref.trans s2.pref, by have := s1.len; have := s2.len; omega,
       ⟨s1.z, s2.z, s1.wlt.mono s2.pref, s2.wlt, s1.gate.mono s2.pref, s2.gate⟩⟩)) fun fUW =>
  have hpUW_W : fW.stOut.IsPrefix fUW.stOut := hpWR_W.trans fUW.pref
  have hpUW_U : fU.stOut.IsPrefix fUW.stOut := fW.pref.trans hpUW_W
  have hpUW_V : fV.stOut.IsPrefix fUW.stOut := fU.pref.trans hpUW_U
  letBind (foldRawFin2 4 n n
    (fun st p k => XorProdCellOut st (bA p k) (bA p j₀) (vLit k))
    (fun hp x => ⟨x.z, x.wlt.mono hp, x.gate.mono hp⟩)
    fUW.stOut
    (fun p k st hp =>
      letBind (st.emitXorProd (bA p k) (bA p j₀) (vLit k)
        (WireLt.ofBase st _) (WireLt.ofBase st _) ((hvLit_fV k).mono (hpUW_V.trans hp))) fun sx =>
      ⟨sx.stOut, sx.pref, Nat.le_of_eq sx.len, ⟨sx.z, sx.wlt, sx.gate⟩⟩)) fun fAIn =>
  letBind (foldRawFin3 4 n n (n + 1)
    (fun st p q r => XorProdCellOut st (bS p q r) (bA p j₀) (U q r))
    (fun hp x => ⟨x.z, x.wlt.mono hp, x.gate.mono hp⟩)
    fAIn.stOut
    (fun p q r st hp =>
      letBind (st.emitXorProd (bS p q r) (bA p j₀) (U q r)
        (WireLt.ofBase st _) (WireLt.ofBase st _)
        (((fU.vals q).hw r).mono (hpUW_U.trans (fAIn.pref.trans hp)))) fun sx =>
      ⟨sx.stOut, sx.pref, Nat.le_of_eq sx.len, ⟨sx.z, sx.wlt, sx.gate⟩⟩)) fun fSIn =>
  have hpSIn_UW : fUW.stOut.IsPrefix fSIn.stOut := fAIn.pref.trans fSIn.pref
  have hpSIn_U : fU.stOut.IsPrefix fSIn.stOut := hpUW_U.trans hpSIn_UW
  have hpSIn_V : fV.stOut.IsPrefix fSIn.stOut := fU.pref.trans hpSIn_U
  have hpSIn_B : sBot.1.1.IsPrefix fSIn.stOut := fV.pref.trans hpSIn_V
  let srcA : Fin (n + 1) → Fin n → RawLit := fun p k =>
    if hp : p.val < n then (fAIn.vals ⟨p.val, hp⟩ k).z else vLit k
  let srcB : Fin n → Fin (n + 1) → RawLit := fun k q =>
    if hq : q.val < n then bB k ⟨q.val, hq⟩ else if k = j₀ then bot.neg else bot
  let srcS : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → RawLit := fun p q r =>
    if hp : p.val < n then
      if hq : q.val < n then (fSIn.vals ⟨p.val, hp⟩ ⟨q.val, hq⟩ r).z else bot
    else
      if hq : q.val < n then U ⟨q.val, hq⟩ r else if j₀.val < r.val then bot.neg else bot
  have hSrcA_SIn : ∀ p k, WireLt fSIn.stOut (srcA p k) := fun p k => by
    dsimp only [srcA]; split_ifs
    · exact (fAIn.vals _ k).wlt.mono fSIn.pref
    · exact (hvLit_fV k).mono hpSIn_V
  have hSrcB_SIn : ∀ k q, WireLt fSIn.stOut (srcB k q) := fun k q => by
    dsimp only [srcB]; split_ifs
    · exact WireLt.ofBase _ _
    · exact (hBot0.mono hpSIn_B).neg
    · exact hBot0.mono hpSIn_B
  have hSrcS_SIn : ∀ p q r, WireLt fSIn.stOut (srcS p q r) := fun p q r => by
    dsimp only [srcS]; split_ifs
    · exact (fSIn.vals _ _ r).wlt
    · exact hBot0.mono hpSIn_B
    · exact ((fU.vals _).hw r).mono hpSIn_U
    · exact (hBot0.mono hpSIn_B).neg
    · exact hBot0.mono hpSIn_B
  letBind (foldRawFin3 7 (n + 1) (n + 1) n
    (fun st p q k => StepEqCellOut st (srcS p q k.succ) (srcS p q k.castSucc) (srcA p k) (srcB k q))
    (fun hp x => ⟨x.eqLit, x.wlt.mono hp, x.wit.mono hp⟩)
    fSIn.stOut
    (fun p q k st hp =>
      letBind (st.emitStepEq (srcS p q k.succ) (srcS p q k.castSucc) (srcA p k) (srcB k q)
        ((hSrcS_SIn p q k.succ).mono hp) ((hSrcS_SIn p q k.castSucc).mono hp)
        ((hSrcA_SIn p k).mono hp) ((hSrcB_SIn k q).mono hp)) fun se =>
      ⟨se.stOut, se.pref, Nat.le_of_eq se.len, ⟨se.eqLit, se.wlt, se.wit⟩⟩)) fun fOE =>
  letBind (appendGenMatInvCopies fOE.stOut srcA srcB srcS
    (fun p k => (hSrcA_SIn p k).mono fOE.pref)
    (fun k q => (hSrcB_SIn k q).mono fOE.pref)
    (fun p q r => (hSrcS_SIn p q r).mono fOE.pref)) fun cp =>
  have hpSIn_C : fSIn.stOut.IsPrefix cp.stOut := fOE.pref.trans cp.pref
  have hpAIn_C : fAIn.stOut.IsPrefix cp.stOut := fSIn.pref.trans hpSIn_C
  have hpUW_C : fUW.stOut.IsPrefix cp.stOut := fAIn.pref.trans hpAIn_C
  have hpWR_C : fWR.stOut.IsPrefix cp.stOut := fUW.pref.trans hpUW_C
  have hpH_C : fH.stOut.IsPrefix cp.stOut := fWR.pref.trans hpWR_C
  have hpVT_C : fVT.stOut.IsPrefix cp.stOut := fH.pref.trans hpH_C
  have hpW_C : fW.stOut.IsPrefix cp.stOut := fVT.pref.trans hpVT_C
  have hpU_C : fU.stOut.IsPrefix cp.stOut := fW.pref.trans hpW_C
  have hpV_C : fV.stOut.IsPrefix cp.stOut := fU.pref.trans hpU_C
  have hpB_C : sBot.1.1.IsPrefix cp.stOut := fV.pref.trans hpV_C
  { stPre := fOE.stOut
    srcA := srcA
    srcB := srcB
    srcS := srcS
    cp := cp
    ext_le := by
      let D := n + 2
      have hD1 : 1 ≤ D := by dsimp only [D]; omega
      have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD1
      have hnD : n ≤ D := by dsimp only [D]; omega
      have hn1D : n + 1 ≤ D := by dsimp only [D]; omega
      have lBot := sBot.2.2.1
      dsimp only [st0, RawER.empty, List.length_nil] at lBot
      have lV := fV.len_le; have lU := fU.len_le; have lW := fW.len_le
      have lVT := fVT.len_le; have lH := fH.len_le; have lWR := fWR.len_le
      have lUW := fUW.len_le; have lAIn := fAIn.len_le; have lSIn := fSIn.len_le
      have lOE := fOE.len_le; have lCp := cp.len_eq
      have b1 : n * (n * 4) ≤ 4 * D ^ 3 := by
        calc n * (n * 4) = 4 * (n * n) := by ring
          _ ≤ 4 * D ^ 3 := Nat.mul_le_mul_left 4 (mul2_le_cube hnD hnD hD1)
      have b2 : n * ((n + 1) * (n * 4)) ≤ 4 * D ^ 3 := by
        calc n * ((n + 1) * (n * 4)) = 4 * (n * ((n + 1) * n)) := by ring
          _ ≤ 4 * D ^ 3 := Nat.mul_le_mul_left 4 (mul3_le_cube hnD hn1D hnD)
      have b3 : (n + 1) * 3 ≤ 3 * D ^ 3 := by
        calc (n + 1) * 3 = 3 * ((n + 1) * 1) := by ring
          _ ≤ 3 * D ^ 3 := Nat.mul_le_mul_left 3 (mul2_le_cube hn1D hD1 hD1)
      have b3' : 3 * n + 3 ≤ 3 * D ^ 3 := by
        have : 3 * n + 3 = (n + 1) * 3 := by ring
        omega
      have b4 : n * ((n + 1) * (n * 7)) ≤ 7 * D ^ 3 := by
        calc n * ((n + 1) * (n * 7)) = 7 * (n * ((n + 1) * n)) := by ring
          _ ≤ 7 * D ^ 3 := Nat.mul_le_mul_left 7 (mul3_le_cube hnD hn1D hnD)
      have b5 : n * ((n + 1) * 3) ≤ 3 * D ^ 3 := by
        calc n * ((n + 1) * 3) = 3 * (n * (n + 1)) := by ring
          _ ≤ 3 * D ^ 3 := Nat.mul_le_mul_left 3 (mul2_le_cube hnD hn1D hD1)
      have b6 : n * ((n + 1) * 6) ≤ 6 * D ^ 3 := by
        calc n * ((n + 1) * 6) = 6 * (n * (n + 1)) := by ring
          _ ≤ 6 * D ^ 3 := Nat.mul_le_mul_left 6 (mul2_le_cube hnD hn1D hD1)
      have b7 : n * (n * ((n + 1) * 4)) ≤ 4 * D ^ 3 := by
        calc n * (n * ((n + 1) * 4)) = 4 * (n * (n * (n + 1))) := by ring
          _ ≤ 4 * D ^ 3 := Nat.mul_le_mul_left 4 (mul3_le_cube hnD hnD hn1D)
      have b8 : (n + 1) * ((n + 1) * (n * 7)) ≤ 7 * D ^ 3 := by
        calc (n + 1) * ((n + 1) * (n * 7)) = 7 * ((n + 1) * ((n + 1) * n)) := by ring
          _ ≤ 7 * D ^ 3 := Nat.mul_le_mul_left 7 (mul3_le_cube hn1D hn1D hnD)
      have b9 : genMatInvVars (n + 1) n ≤ 3 * D ^ 3 := by
        have u1 := mul2_le_cube hn1D hnD hD1
        have u2 := mul2_le_cube hnD hn1D hD1
        have u3 : ((n + 1) * (n + 1)) * (n + 1) ≤ D ^ 3 := by
          rw [Nat.mul_assoc]; exact mul3_le_cube hn1D hn1D hn1D
        dsimp only [genMatInvVars]; omega
      change cp.stOut.defs.length ≤ 50 * D ^ 3
      omega
    bot := bot
    hBot := hBot0.mono hpB_C
    gBot := sBot.2.2.2.2.1.mono hpB_C
    V := V
    hV := fun k t => ((fV.vals k).hw t).mono hpV_C
    V_zero := fun k => (fV.vals k).w_zero
    gV := fun k t => ((fV.vals k).gStep t).mono hpV_C
    vLit := vLit
    vLit_eq := fun _ => rfl
    hvLit := fun k => (hvLit_fV k).mono hpV_C
    U := U
    hU := fun q k => ((fU.vals q).hw k).mono hpU_C
    U_zero := fun q => (fU.vals q).w_zero
    gU := fun q k => ((fU.vals q).gStep k).mono hpU_C
    W := W
    hW := fun q k t => ((fW.vals q k).hw t).mono hpW_C
    W_zero := fun q k => (fW.vals q k).w_zero
    gW := fun q k t => ((fW.vals q k).gStep t).mono hpW_C
    dVT := fun t => (fVT.vals t).z
    hdVT := fun t => (fVT.vals t).wlt.mono hpVT_C
    gdVT := fun t => (fVT.vals t).gate.mono hpVT_C
    hEq := fun q t k => (fH.vals q t k).eqLit
    hhEq := fun q t k => (fH.vals q t k).wlt.mono hpH_C
    whEq := fun q t k => (fH.vals q t k).wit.mono hpH_C
    dWRight := fun q t => (fWR.vals q t).z
    hdWRight := fun q t => (fWR.vals q t).wlt.mono hpWR_C
    gdWRight := fun q t => (fWR.vals q t).gate.mono hpWR_C
    dUW1 := fun q k => (fUW.vals q k).mid
    dUW := fun q k => (fUW.vals q k).z
    hdUW := fun q k => (fUW.vals q k).wlt.mono hpUW_C
    gdUW1 := fun q k => (fUW.vals q k).g1.mono hpUW_C
    gdUW2 := fun q k => (fUW.vals q k).g2.mono hpUW_C
    aPlusIn := fun p k => (fAIn.vals p k).z
    gAPlusIn := fun p k => (fAIn.vals p k).gate.mono hpAIn_C
    sPlusIn := fun p q r => (fSIn.vals p q r).z
    gSPlusIn := fun p q r => (fSIn.vals p q r).gate.mono hpSIn_C
    srcA_lt := fun p hp k => by dsimp only [srcA]; simp only [hp, ↓reduceDIte]
    srcA_last := fun p hp k => by dsimp only [srcA]; simp only [hp, ↓reduceDIte]
    srcB_lt := fun k q hq => by dsimp only [srcB, bB]; simp only [hq, ↓reduceDIte]
    srcB_last := fun k q hq => by dsimp only [srcB]; simp only [hq, ↓reduceDIte]
    srcS_ll := fun p q hp hq r => by dsimp only [srcS]; simp only [hp, hq, ↓reduceDIte]
    srcS_lr := fun p q hp hq r => by dsimp only [srcS]; simp only [hp, hq, ↓reduceDIte]
    srcS_rl := fun p q hp hq r => by dsimp only [srcS]; simp only [hp, hq, ↓reduceDIte]
    srcS_rr := fun p q hp hq r => by dsimp only [srcS]; simp only [hp, hq, ↓reduceDIte]
    hSrcS := fun p q r => (hSrcS_SIn p q r).mono hpSIn_C
    outEq := fun p q k => (fOE.vals p q k).eqLit
    hOutEq := fun p q k => (fOE.vals p q k).wlt.mono cp.pref
    stepOut := fun p q k => (fOE.vals p q k).wit.mono cp.pref }

private theorem hasClause_congr {N : Nat} {F : CNF N} {b : DAGResBuilder F}
    {idx : Nat} {X Y : Clause N} (h : X = Y) (hc : b.HasClause idx X) :
    b.HasClause idx Y := h ▸ hc

private structure ChainDagRes {N : Nat} {extCNF : CNF N}
    (b₀ : DAGResBuilder extCNF) (K C₀ Cstep : Nat) (goal : Fin (K + 1) → Clause N) where
  out : DAGResBuilder extCNF
  lt : b₀.steps.length < out.steps.length
  up : out.steps.length ≤ b₀.steps.length + (C₀ + K * Cstep)
  mono : ∀ i X, b₀.HasClause i X → out.HasClause i X
  idxs : (r : Fin (K + 1)) → { idx : Nat // out.HasClause idx (goal r) }
  lastEq : ∀ hne : out.steps ≠ [], (out.steps.getLast hne).clause = goal (Fin.last K)

private def foldDagChain {N : Nat} {extCNF : CNF N} (C₀ Cstep : Nat) :
    ∀ (K : Nat) (goal : Fin (K + 1) → Clause N) (b₀ : DAGResBuilder extCNF)
      (_hZero : DAGResStepOut b₀ C₀ (goal ⟨0, Nat.zero_lt_succ K⟩))
      (_hStep : (t : Fin K) → (b : DAGResBuilder extCNF) →
        (∀ i X, b₀.HasClause i X → b.HasClause i X) →
        (iPrev : Nat) → b.HasClause iPrev (goal t.castSucc) →
        DAGResStepOut b Cstep (goal t.succ)),
      ChainDagRes b₀ K C₀ Cstep goal
  | 0, goal, b₀, hZero, _ =>
      { out := hZero.out
        lt := hZero.lt
        up := by have := hZero.up; omega
        mono := hZero.mono
        idxs := fun r =>
          have hr : goal ⟨0, Nat.zero_lt_succ 0⟩ = goal r :=
            congrArg goal (Fin.ext (by have := r.isLt; omega))
          ⟨hZero.idx, hasClause_congr hr hZero.hasC⟩
        lastEq := hZero.lastEq }
  | K + 1, goal, b₀, hZero, hStep =>
      let prev := foldDagChain C₀ Cstep K (fun r => goal r.castSucc) b₀ hZero
        (fun t b hm iP hP => hStep t.castSucc b hm iP hP)
      let lastK : Fin (K + 1) := Fin.last K
      let pPrev := prev.idxs lastK
      let cur := hStep lastK prev.out prev.mono pPrev.1 pPrev.2
      { out := cur.out
        lt := Nat.lt_trans prev.lt cur.lt
        up := by have h1 := prev.up; have h2 := cur.up; rw [Nat.succ_mul]; omega
        mono := fun i X h => cur.mono _ _ (prev.mono _ _ h)
        idxs := fun r =>
          if hr : r.val < K + 1 then
            let p := prev.idxs ⟨r.val, hr⟩
            have hcast : goal (⟨r.val, hr⟩ : Fin (K + 1)).castSucc = goal r :=
              congrArg goal (Fin.ext rfl)
            ⟨p.1, hasClause_congr hcast (cur.mono _ _ p.2)⟩
          else
            have hlast : goal lastK.succ = goal r :=
              congrArg goal (Fin.ext (by have := r.isLt; dsimp only [lastK, Fin.last, Fin.val_succ]; omega))
            ⟨cur.idx, hasClause_congr hlast cur.hasC⟩
        lastEq := fun hne =>
          (cur.lastEq hne).trans (congrArg goal (Fin.ext (by simp [lastK, Fin.last]))) }

private theorem hasClause_unit_congr {N : Nat} {F : CNF N} {b : DAGResBuilder F}
    {idx : Nat} {l₁ l₂ : RawLit} {h₁ : l₁.var < N} {h₂ : l₂.var < N}
    (heq : l₁ = l₂) (hc : b.HasClause idx [l₁.toLit h₁]) :
    b.HasClause idx [l₂.toLit h₂] := by
  subst heq; exact hc

private def botDerBound : Nat := 3 + 2 * 2 ^ 3
private def vtBaseBound : Nat := 9 + 2 * 2 ^ 7
private def vtStepBound : Nat := 38 + 2 * 2 ^ 22
private def vj0Bound : Nat := vtBaseBound
private def wZeroStepBound : Nat := 12 + 2 * 2 ^ 9
private def hEqBaseBound : Nat := 21 + 2 * 2 ^ 13
private def hEqStepBound : Nat := 86 + 2 * 2 ^ 50
private def wRightBaseBound : Nat := 9 + 2 * 2 ^ 6
private def wRightStepBound : Nat := 30 + 2 * 2 ^ 20
private def uwBaseBound : Nat := 18 + 2 * 2 ^ 12
private def uwStepBound : Nat := 69 + 2 * 2 ^ 42
private def uLastBound : Nat := 27 + 2 * 2 ^ 17
private def outInitQBound : Nat := wZeroStepBound
private def outStepQBound : Nat := 77 + 2 * 2 ^ 44
private def outLastQBound : Nat := 12 + 2 * 2 ^ 10

private def deriveBotNeg {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs)) :
    DAGResStepOut b0 botDerBound [(A.bot.neg).toLit A.hBot] := by
  let H := (LocalHyps.empty b0).withAnd A.gBot
  refine H.derive [(A.bot.neg).toLit A.hBot] (unit_nonTaut _) ?_
  rintro α ⟨_, hbot⟩
  exact goalNeg_rEval (andNegR_rEval hbot)

private def deriveVTChain {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (iT0 : Nat) (hT0 : b0.HasClause iT0
      [((RawLit.ofBase (tBase ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase _ _)]) :
    ChainDagRes b0 n vtBaseBound vtStepBound (fun t => [((A.dVT t).neg).toLit (A.hdVT t)]) :=
  foldDagChain vtBaseBound vtStepBound n (fun t => [((A.dVT t).neg).toLit (A.hdVT t)]) b0
    (by
      let H := (((LocalHyps.empty b0).withUnit iBot _ hBot).withUnit iT0 _ hT0).withXor
        (A.gdVT ⟨0, Nat.zero_lt_succ n⟩)
      refine H.derive [((A.dVT ⟨0, Nat.zero_lt_succ n⟩).neg).toLit (A.hdVT _)] (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨_, uB⟩, uT⟩, eD⟩
      have uB' := unitNeg_rEval uB
      have uT' := unitNeg_rEval uT
      have eD' := xor_rEval eD
      apply goalNeg_rEval
      rw [eD', A.V_zero j₀, uB', uT', Bool.false_xor])
    (fun t b hm iP hP => by
      let H := (((((LocalHyps.empty b).withUnit iP _ hP).withXor (A.gdVT t.castSucc)).withXor
        (A.gdVT t.succ)).withXorProd (A.gV j₀ t)).withAxXorStep
          (Fin.castAdd A.cp.stOut.defs.length (tBase t.succ))
          (Fin.castAdd A.cp.stOut.defs.length (tBase t.castSucc))
          (Fin.castAdd A.cp.stOut.defs.length (bBase i₀ t))
          (Fin.castAdd A.cp.stOut.defs.length (aBase t j₀))
          (hm1StepT_mem_erExt i₀ j₀ A.cp.stOut t)
      refine H.derive [((A.dVT t.succ).neg).toLit (A.hdVT t.succ)] (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨⟨⟨_, uP⟩, eD0⟩, eD1⟩, eV⟩, hax⟩
      have uP' := unitNeg_rEval uP
      have eD0' := xor_rEval eD0
      have eD1' := xor_rEval eD1
      have eV' := xorProd_rEval eV
      apply goalNeg_rEval
      rw [rEval_ofBase (st := A.cp.stOut)] at eD0' eD1'
      rw [rEval_ofBase (st := A.cp.stOut), rEval_ofBase (st := A.cp.stOut)] at eV'
      rw [eD0'] at uP'
      rw [eD1', eV', hax]
      generalize rEval (A.V j₀ t.castSucc) α = v0 at uP' ⊢
      generalize α (Fin.castAdd A.cp.stOut.defs.length (tBase t.castSucc)) = t0 at uP' ⊢
      generalize α (Fin.castAdd A.cp.stOut.defs.length (bBase i₀ t)) = vb
      generalize α (Fin.castAdd A.cp.stOut.defs.length (aBase t j₀)) = va
      revert v0 t0 vb va uP'
      decide)

private def deriveVLitJ0 {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iDLast : Nat) (hDLast : b0.HasClause iDLast [((A.dVT (Fin.last n)).neg).toLit (A.hdVT _)])
    (iTLast : Nat) (hTLast : b0.HasClause iTLast
      [(if i₀ ≠ j₀ then RawLit.ofBase (tBase (Fin.last n))
        else (RawLit.ofBase (tBase (Fin.last n))).neg).toLit
        (by split_ifs <;> exact WireLt.ofBase _ _)]) :
    DAGResStepOut b0 vj0Bound [(A.vLit j₀).toLit (A.hvLit j₀)] := by
  let H := (((LocalHyps.empty b0).withUnit iDLast _ hDLast).withUnit iTLast _ hTLast).withXor
    (A.gdVT (Fin.last n))
  refine H.derive [(A.vLit j₀).toLit (A.hvLit j₀)] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨_, uD⟩, uT⟩, eD⟩
  have uD' := unitNeg_rEval uD
  have eD' := xor_rEval eD
  rw [eD'] at uD'
  apply goal_rEval
  rw [A.vLit_eq j₀]
  by_cases hji : j₀ = i₀
  · have hne : ¬ (i₀ ≠ j₀) := fun h => h hji.symm
    have uT' : rEval (RawLit.ofBase (tBase (Fin.last n))) α = false := by
      have hcongr : (if i₀ ≠ j₀ then RawLit.ofBase (tBase (Fin.last n))
          else (RawLit.ofBase (tBase (Fin.last n))).neg) =
          (RawLit.ofBase (tBase (Fin.last n))).neg := by simp only [hne, ↓reduceIte]
      rw [toLit_congr hcongr _ (WireLt.ofBase A.cp.stOut _)] at uT
      exact unitNeg_rEval uT
    simp only [hji, ↓reduceIte]
    have hVj : rEval (A.V j₀ (Fin.last n)) α = rEval (A.V i₀ (Fin.last n)) α :=
      congrArg (fun x => rEval (A.V x (Fin.last n)) α) hji
    rw [rEval_neg _ (A.hV i₀ (Fin.last n)) α]
    rw [hVj, uT', Bool.xor_false] at uD'
    rw [uD']; rfl
  · have hne : i₀ ≠ j₀ := fun h => hji h.symm
    have uT' : rEval (RawLit.ofBase (tBase (Fin.last n))) α = true := by
      have hcongr : (if i₀ ≠ j₀ then RawLit.ofBase (tBase (Fin.last n))
          else (RawLit.ofBase (tBase (Fin.last n))).neg) =
          RawLit.ofBase (tBase (Fin.last n)) := ite_eq_left_iff.mpr fun h => absurd hne h
      rw [toLit_congr hcongr _ (WireLt.ofBase A.cp.stOut _)] at uT
      exact unit_rEval uT
    rw [ite_eq_right_iff.mpr fun h => absurd h hji]
    rw [uT'] at uD'
    revert uD'
    cases rEval (A.V j₀ (Fin.last n)) α <;> decide

private def deriveWZeroChain {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (hasInitS : ∀ p q : Fin n, { idx : Nat // b0.HasClause idx
      [((RawLit.ofBase (sBase p q ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase _ _)] })
    (q : Fin n) :
    ChainDagRes b0 n 1 wZeroStepBound
      (fun t => [((A.W q ⟨0, Nat.zero_lt_succ n⟩ t).neg).toLit (A.hW q _ t)]) :=
  foldDagChain 1 wZeroStepBound n
    (fun t => [((A.W q ⟨0, Nat.zero_lt_succ n⟩ t).neg).toLit (A.hW q _ t)]) b0
    (dagPushWeaken b0 iBot _ _
      (hasClause_unit_congr (congrArg RawLit.neg (A.W_zero q ⟨0, Nat.zero_lt_succ n⟩).symm) hBot)
      (fun _ h => h))
    (fun t b hm iP hP => by
      let pS0 := hasInitS t q
      have hS0 : b.HasClause pS0.1 _ := hm _ _ pS0.2
      let H := (((LocalHyps.empty b).withUnit iP _ hP).withUnit pS0.1 _ hS0).withXorProd
        (A.gW q ⟨0, Nat.zero_lt_succ n⟩ t)
      refine H.derive [((A.W q ⟨0, Nat.zero_lt_succ n⟩ t.succ).neg).toLit (A.hW q _ t.succ)]
        (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨_, uP⟩, uS⟩, eW⟩
      have uP' := unitNeg_rEval uP
      have uS' := unitNeg_rEval uS
      have eW' := xorProd_rEval eW
      apply goalNeg_rEval
      rw [eW', uP', uS', Bool.and_false, Bool.false_xor])

private def deriveHEqChain {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (q k : Fin n) :
    ChainDagRes b0 n hEqBaseBound hEqStepBound
      (fun t => [(A.hEq q t k).toLit (A.hhEq q t k)]) :=
  foldDagChain hEqBaseBound hEqStepBound n (fun t => [(A.hEq q t k).toLit (A.hhEq q t k)]) b0
    (by
      let H := ((LocalHyps.empty b0).withUnit iBot _ hBot).withStepEq
        (A.whEq q ⟨0, Nat.zero_lt_succ n⟩ k)
      refine H.derive [(A.hEq q ⟨0, Nat.zero_lt_succ n⟩ k).toLit (A.hhEq q _ k)] (unit_nonTaut _) ?_
      rintro α ⟨⟨_, uB⟩, eH⟩
      have uB' := unitNeg_rEval uB
      have eH' := stepEq_rEval eH
      apply goal_rEval
      rw [A.W_zero q k.succ, A.W_zero q k.castSucc, A.V_zero k, uB', Bool.false_and, Bool.false_xor] at eH'
      exact eH')
    (fun t b _ iP hP => by
      let H := ((((((LocalHyps.empty b).withUnit iP _ hP).withStepEq
        (A.whEq q t.castSucc k)).withXorProd (A.gW q k.succ t)).withXorProd
        (A.gW q k.castSucc t)).withXorProd (A.gV k t)).withAxXorStep
          (Fin.castAdd A.cp.stOut.defs.length (sBase t q k.succ))
          (Fin.castAdd A.cp.stOut.defs.length (sBase t q k.castSucc))
          (Fin.castAdd A.cp.stOut.defs.length (aBase t k))
          (Fin.castAdd A.cp.stOut.defs.length (bBase k q))
          (hm1StepS_mem_erExt i₀ j₀ A.cp.stOut t q k)
      let H2 := H.withStepEq (A.whEq q t.succ k)
      refine H2.derive [(A.hEq q t.succ k).toLit (A.hhEq q t.succ k)] (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨⟨⟨⟨⟨_, uP⟩, eH0⟩, eW1⟩, eW0⟩, eV⟩, hax⟩, eH1⟩
      have uP' := unit_rEval uP
      have eH0' := stepEq_rEval eH0
      have eW1' := xorProd_rEval eW1
      have eW0' := xorProd_rEval eW0
      have eV' := xorProd_rEval eV
      have eH1' := stepEq_rEval eH1
      apply goal_rEval
      rw [uP'] at eH0'
      rw [rEval_ofBase (st := A.cp.stOut)] at eH0' eH1'
      rw [rEval_ofBase (st := A.cp.stOut), rEval_ofBase (st := A.cp.stOut)] at eW1' eW0' eV'
      rw [eH1', eW1', eW0', eV', hax]
      generalize rEval (A.W q k.succ t.castSucc) α = vw1 at eH0' ⊢
      generalize rEval (A.W q k.castSucc t.castSucc) α = vw0 at eH0' ⊢
      generalize rEval (A.V k t.castSucc) α = vv at eH0' ⊢
      generalize α (Fin.castAdd A.cp.stOut.defs.length (bBase i₀ t)) = vbi
      generalize α (Fin.castAdd A.cp.stOut.defs.length (sBase t q k.castSucc)) = vs0
      generalize α (Fin.castAdd A.cp.stOut.defs.length (aBase t k)) = va
      generalize α (Fin.castAdd A.cp.stOut.defs.length (bBase k q)) = vb at eH0' ⊢
      revert vw1 vw0 vv vbi vs0 va vb eH0'
      decide)

private def deriveWRightChain {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (hasLastS : ∀ p q : Fin n, { idx : Nat // b0.HasClause idx
      [(if p = q then RawLit.ofBase (sBase p q (Fin.last n))
        else (RawLit.ofBase (sBase p q (Fin.last n))).neg).toLit
        (by split_ifs <;> exact WireLt.ofBase _ _)] })
    (q : Fin n) :
    ChainDagRes b0 n wRightBaseBound wRightStepBound
      (fun t => [((A.dWRight q t).neg).toLit (A.hdWRight q t)]) :=
  foldDagChain wRightBaseBound wRightStepBound n
    (fun t => [((A.dWRight q t).neg).toLit (A.hdWRight q t)]) b0
    (by
      let H := ((LocalHyps.empty b0).withUnit iBot _ hBot).withXor
        (A.gdWRight q ⟨0, Nat.zero_lt_succ n⟩)
      refine H.derive [((A.dWRight q ⟨0, Nat.zero_lt_succ n⟩).neg).toLit (A.hdWRight q _)]
        (unit_nonTaut _) ?_
      rintro α ⟨⟨_, uB⟩, eD⟩
      have uB' := unitNeg_rEval uB
      have eD' := xor_rEval eD
      apply goalNeg_rEval
      have hlt : ¬ (q.val < (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val) := Nat.not_lt_zero _
      rw [A.W_zero q (Fin.last n), ite_eq_right_iff.mpr fun h => absurd h hlt, uB', Bool.false_xor] at eD'
      exact eD')
    (fun t b hm iP hP => by
      let pLS := hasLastS t q
      have hLS : b.HasClause pLS.1 _ := hm _ _ pLS.2
      have hB : b.HasClause iBot _ := hm _ _ hBot
      let H := ((((((LocalHyps.empty b).withUnit iP _ hP).withUnit pLS.1 _ hLS).withUnit
        iBot _ hB).withXor (A.gdWRight q t.castSucc)).withXor (A.gdWRight q t.succ)).withXorProd
        (A.gW q (Fin.last n) t)
      refine H.derive [((A.dWRight q t.succ).neg).toLit (A.hdWRight q t.succ)] (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨⟨⟨⟨_, uP⟩, uLS⟩, uB⟩, eD0⟩, eD1⟩, eW⟩
      have uP' := unitNeg_rEval uP
      have uB' := unitNeg_rEval uB
      have eD0' := xor_rEval eD0
      have eD1' := xor_rEval eD1
      have eW' := xorProd_rEval eW
      rw [eD0'] at uP'
      apply goalNeg_rEval
      rw [eD1', eW']
      by_cases htq : t = q
      · subst htq
        have hlt0 : ¬ (t.val < t.castSucc.val) := by simp only [Fin.val_castSucc]; omega
        have hlt1 : t.val < t.succ.val := by simp only [Fin.val_succ]; omega
        have hcongr : (if t = t then RawLit.ofBase (sBase t t (Fin.last n))
            else (RawLit.ofBase (sBase t t (Fin.last n))).neg) =
            RawLit.ofBase (sBase t t (Fin.last n)) := by simp only [↓reduceIte]
        rw [toLit_congr hcongr _ (WireLt.ofBase A.cp.stOut _)] at uLS
        have uLS' := unit_rEval uLS
        rw [ite_eq_right_iff.mpr fun h => absurd h hlt0, uB', Bool.xor_false] at uP'
        rw [ite_eq_left_iff.mpr fun h => absurd hlt1 h, uP', uLS', Bool.and_true, Bool.false_xor,
          Bool.xor_self]
      · have hcongr : (if t = q then RawLit.ofBase (sBase t q (Fin.last n))
            else (RawLit.ofBase (sBase t q (Fin.last n))).neg) =
            (RawLit.ofBase (sBase t q (Fin.last n))).neg := by simp only [htq, ↓reduceIte]
        rw [toLit_congr hcongr _ (WireLt.ofBase A.cp.stOut _)] at uLS
        have uLS' := unitNeg_rEval uLS
        have hiff : (q.val < t.succ.val) ↔ (q.val < t.castSucc.val) := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hne : t.val ≠ q.val := fun h => htq (Fin.ext h)
          omega
        rw [uLS', Bool.and_false, Bool.xor_false]
        by_cases hqlt : q.val < t.castSucc.val
        · have hqlt1 : q.val < t.succ.val := hiff.mpr hqlt
          rw [ite_eq_left_iff.mpr fun h => absurd hqlt h] at uP'
          rw [ite_eq_left_iff.mpr fun h => absurd hqlt1 h]
          exact uP'
        · have hqlt1 : ¬ (q.val < t.succ.val) := fun h => hqlt (hiff.mp h)
          rw [ite_eq_right_iff.mpr fun h => absurd h hqlt] at uP'
          rw [ite_eq_right_iff.mpr fun h => absurd h hqlt1]
          exact uP')

private def deriveUWChain {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (q : Fin n)
    (iW0 : Nat) (hW0 : b0.HasClause iW0
      [((A.W q ⟨0, Nat.zero_lt_succ n⟩ (Fin.last n)).neg).toLit (A.hW q _ _)])
    (hasHEq : ∀ k : Fin n, { idx : Nat // b0.HasClause idx
      [(A.hEq q (Fin.last n) k).toLit (A.hhEq q (Fin.last n) k)] }) :
    ChainDagRes b0 n uwBaseBound uwStepBound
      (fun k => [((A.dUW q k).neg).toLit (A.hdUW q k)]) :=
  foldDagChain uwBaseBound uwStepBound n
    (fun k => [((A.dUW q k).neg).toLit (A.hdUW q k)]) b0
    (by
      let H := ((((LocalHyps.empty b0).withUnit iBot _ hBot).withUnit iW0 _ hW0).withXor
        (A.gdUW1 q ⟨0, Nat.zero_lt_succ n⟩)).withXor (A.gdUW2 q ⟨0, Nat.zero_lt_succ n⟩)
      refine H.derive [((A.dUW q ⟨0, Nat.zero_lt_succ n⟩).neg).toLit (A.hdUW q _)]
        (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨⟨_, uB⟩, uW0⟩, e1⟩, e2⟩
      have uB' := unitNeg_rEval uB
      have uW0' := unitNeg_rEval uW0
      have e1' := xor_rEval e1
      have e2' := xor_rEval e2
      apply goalNeg_rEval
      have hlt : ¬ (i₀.val < (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val) := Nat.not_lt_zero _
      rw [e2', e1', A.U_zero q, uB', uW0', ite_eq_right_iff.mpr fun h => absurd h hlt, uB',
        Bool.false_xor, Bool.false_xor])
    (fun k b hm iP hP => by
      let pH := hasHEq k
      have hH : b.HasClause pH.1 _ := hm _ _ pH.2
      have hB : b.HasClause iBot _ := hm _ _ hBot
      let H := ((((((((LocalHyps.empty b).withUnit iP _ hP).withUnit pH.1 _ hH).withUnit
        iBot _ hB).withXor (A.gdUW1 q k.castSucc)).withXor (A.gdUW2 q k.castSucc)).withXor
        (A.gdUW1 q k.succ)).withXor (A.gdUW2 q k.succ)).withXorProd (A.gU q k)
      let H2 := H.withStepEq (A.whEq q (Fin.last n) k)
      refine H2.derive [((A.dUW q k.succ).neg).toLit (A.hdUW q k.succ)] (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, uP⟩, uH⟩, uB⟩, e10⟩, e20⟩, e11⟩, e21⟩, eU⟩, eStep⟩
      have uP' := unitNeg_rEval uP
      have uH' := unit_rEval uH
      have uB' := unitNeg_rEval uB
      have e10' := xor_rEval e10
      have e20' := xor_rEval e20
      have e11' := xor_rEval e11
      have e21' := xor_rEval e21
      have eU' := xorProd_rEval eU
      have eStep' := stepEq_rEval eStep
      rw [e20', e10'] at uP'
      rw [uH'] at eStep'
      apply goalNeg_rEval
      rw [e21', e11', eU', A.vLit_eq k]
      by_cases hki : k = i₀
      · subst hki
        have hlt0 : ¬ (k.val < k.castSucc.val) := by simp only [Fin.val_castSucc]; omega
        have hlt1 : k.val < k.succ.val := by simp only [Fin.val_succ]; omega
        simp only [↓reduceIte]
        rw [rEval_neg _ (A.hV k (Fin.last n)) α]
        rw [ite_eq_right_iff.mpr fun h => absurd h hlt0, uB', Bool.xor_false] at uP'
        rw [ite_eq_left_iff.mpr fun h => absurd hlt1 h]
        generalize rEval (A.U q k.castSucc) α = vu at uP' ⊢
        generalize rEval (A.W q k.castSucc (Fin.last n)) α = vw0 at uP' eStep'
        generalize rEval (A.W q k.succ (Fin.last n)) α = vw1 at eStep' ⊢
        generalize rEval (A.V k (Fin.last n)) α = vv at eStep' ⊢
        generalize rEval (RawLit.ofBase (bBase k q)) α = vb at eStep' ⊢
        revert vu vw0 vw1 vv vb uP' eStep'
        decide
      · simp only [hki, ↓reduceIte]
        have hiff : (i₀.val < k.succ.val) ↔ (i₀.val < k.castSucc.val) := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hne : k.val ≠ i₀.val := fun h => hki (Fin.ext h)
          omega
        by_cases hilt : i₀.val < k.castSucc.val
        · have hilt1 : i₀.val < k.succ.val := hiff.mpr hilt
          rw [ite_eq_left_iff.mpr fun h => absurd hilt h] at uP'
          rw [ite_eq_left_iff.mpr fun h => absurd hilt1 h]
          generalize rEval (A.U q k.castSucc) α = vu at uP' ⊢
          generalize rEval (A.W q k.castSucc (Fin.last n)) α = vw0 at uP' eStep'
          generalize rEval (A.W q k.succ (Fin.last n)) α = vw1 at eStep' ⊢
          generalize rEval (A.V k (Fin.last n)) α = vv at eStep' ⊢
          generalize rEval (RawLit.ofBase (bBase k q)) α = vb at eStep' ⊢
          generalize rEval (RawLit.ofBase (bBase i₀ q)) α = vbi at uP' ⊢
          revert vu vw0 vw1 vv vb vbi uP' eStep'
          decide
        · have hilt1 : ¬ (i₀.val < k.succ.val) := fun h => hilt (hiff.mp h)
          rw [ite_eq_right_iff.mpr fun h => absurd h hilt, uB'] at uP'
          rw [ite_eq_right_iff.mpr fun h => absurd h hilt1, uB']
          generalize rEval (A.U q k.castSucc) α = vu at uP' ⊢
          generalize rEval (A.W q k.castSucc (Fin.last n)) α = vw0 at uP' eStep'
          generalize rEval (A.W q k.succ (Fin.last n)) α = vw1 at eStep' ⊢
          generalize rEval (A.V k (Fin.last n)) α = vv at eStep' ⊢
          generalize rEval (RawLit.ofBase (bBase k q)) α = vb at eStep' ⊢
          revert vu vw0 vw1 vv vb uP' eStep'
          decide)

private def deriveULastNeg {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (q : Fin n)
    (iUW : Nat) (hUW : b0.HasClause iUW [((A.dUW q (Fin.last n)).neg).toLit (A.hdUW q _)])
    (iWR : Nat) (hWR : b0.HasClause iWR [((A.dWRight q (Fin.last n)).neg).toLit (A.hdWRight q _)]) :
    DAGResStepOut b0 uLastBound [((A.U q (Fin.last n)).neg).toLit (A.hU q _)] := by
  let H := (((((LocalHyps.empty b0).withUnit iUW _ hUW).withUnit iWR _ hWR).withXor
    (A.gdUW1 q (Fin.last n))).withXor (A.gdUW2 q (Fin.last n))).withXor (A.gdWRight q (Fin.last n))
  refine H.derive [((A.U q (Fin.last n)).neg).toLit (A.hU q _)] (unit_nonTaut _) ?_
  rintro α ⟨⟨⟨⟨⟨_, uUW⟩, uWR⟩, e1⟩, e2⟩, eWR⟩
  have uUW' := unitNeg_rEval uUW
  have uWR' := unitNeg_rEval uWR
  have e1' := xor_rEval e1
  have e2' := xor_rEval e2
  have eWR' := xor_rEval eWR
  have hqi : q.val < (Fin.last n).val := q.isLt
  have hii : i₀.val < (Fin.last n).val := i₀.isLt
  rw [e2', e1', ite_eq_left_iff.mpr fun h => absurd hii h] at uUW'
  rw [eWR', ite_eq_left_iff.mpr fun h => absurd hqi h] at uWR'
  apply goalNeg_rEval
  generalize rEval (A.U q (Fin.last n)) α = vu at uUW' ⊢
  generalize rEval (A.W q (Fin.last n) (Fin.last n)) α = vw at uUW' uWR'
  generalize rEval (RawLit.ofBase (bBase i₀ q)) α = vbi at uUW' uWR'
  revert vu vw vbi uUW' uWR'
  decide

private def deriveOutInit {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (hasInitS : ∀ p q : Fin n, { idx : Nat // b0.HasClause idx
      [((RawLit.ofBase (sBase p q ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit (WireLt.ofBase _ _)] })
    (p q : Fin (n + 1)) :
    DAGResStepOut b0 outInitQBound
      [((A.srcS p q ⟨0, Nat.zero_lt_succ n⟩).neg).toLit (A.hSrcS p q _)] := by
  by_cases hp : p.val < n
  · by_cases hq : q.val < n
    · let p' : Fin n := ⟨p.val, hp⟩
      let q' : Fin n := ⟨q.val, hq⟩
      let pS0 := hasInitS p' q'
      let H := (((LocalHyps.empty b0).withUnit iBot _ hBot).withUnit pS0.1 _ pS0.2).withXorProd
        (A.gSPlusIn p' q' ⟨0, Nat.zero_lt_succ n⟩)
      refine H.derive [((A.srcS p q ⟨0, Nat.zero_lt_succ n⟩).neg).toLit (A.hSrcS p q _)]
        (unit_nonTaut _) ?_
      rintro α ⟨⟨⟨_, uB⟩, uS⟩, eSP⟩
      have uB' := unitNeg_rEval uB
      have uS' := unitNeg_rEval uS
      have eSP' := xorProd_rEval eSP
      apply goalNeg_rEval
      rw [A.srcS_ll p q hp hq ⟨0, Nat.zero_lt_succ n⟩, eSP', uS', A.U_zero q', uB',
        Bool.and_false, Bool.false_xor]
    · have heq : (A.srcS p q ⟨0, Nat.zero_lt_succ n⟩).neg = A.bot.neg :=
        congrArg RawLit.neg (A.srcS_lr p q hp hq _)
      refine dagStepWeakenBound
        (dagPushWeaken b0 iBot _ _ (hasClause_unit_congr heq.symm hBot) (fun _ h => h))
        (by dsimp only [outInitQBound, wZeroStepBound]; omega)
  · by_cases hq : q.val < n
    · have heq : (A.srcS p q ⟨0, Nat.zero_lt_succ n⟩).neg = A.bot.neg := by
        rw [A.srcS_rl p q hp hq, A.U_zero ⟨q.val, hq⟩]
      refine dagStepWeakenBound
        (dagPushWeaken b0 iBot _ _ (hasClause_unit_congr heq.symm hBot) (fun _ h => h))
        (by dsimp only [outInitQBound, wZeroStepBound]; omega)
    · have hlt0 : ¬ (j₀.val < (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)).val) := Nat.not_lt_zero _
      have heq : (A.srcS p q ⟨0, Nat.zero_lt_succ n⟩).neg = A.bot.neg := by
        rw [A.srcS_rr p q hp hq, ite_eq_right_iff.mpr fun h => absurd h hlt0]
      refine dagStepWeakenBound
        (dagPushWeaken b0 iBot _ _ (hasClause_unit_congr heq.symm hBot) (fun _ h => h))
        (by dsimp only [outInitQBound, wZeroStepBound]; omega)

private def deriveOutStep {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (iVJ0 : Nat) (hVJ0 : b0.HasClause iVJ0 [(A.vLit j₀).toLit (A.hvLit j₀)])
    (p q : Fin (n + 1)) (k : Fin n) :
    DAGResStepOut b0 outStepQBound [(A.outEq p q k).toLit (A.hOutEq p q k)] := by
  by_cases hp : p.val < n
  · by_cases hq : q.val < n
    · let p' : Fin n := ⟨p.val, hp⟩
      let q' : Fin n := ⟨q.val, hq⟩
      let H := ((((((LocalHyps.empty b0).withXorProd (A.gSPlusIn p' q' k.castSucc)).withXorProd
        (A.gSPlusIn p' q' k.succ)).withXorProd (A.gAPlusIn p' k)).withXorProd (A.gU q' k)).withAxXorStep
          (Fin.castAdd A.cp.stOut.defs.length (sBase p' q' k.succ))
          (Fin.castAdd A.cp.stOut.defs.length (sBase p' q' k.castSucc))
          (Fin.castAdd A.cp.stOut.defs.length (aBase p' k))
          (Fin.castAdd A.cp.stOut.defs.length (bBase k q'))
          (hm1StepS_mem_erExt i₀ j₀ A.cp.stOut p' q' k)).withStepEq (A.stepOut p q k)
      refine dagStepWeakenBound
        (H.derive [(A.outEq p q k).toLit (A.hOutEq p q k)] (unit_nonTaut _) ?_)
        (by dsimp only [outStepQBound]; omega)
      rintro α ⟨⟨⟨⟨⟨⟨_, eS0⟩, eS1⟩, eA⟩, eU⟩, hax⟩, eOut⟩
      have eS0' := xorProd_rEval eS0
      have eS1' := xorProd_rEval eS1
      have eA' := xorProd_rEval eA
      have eU' := xorProd_rEval eU
      have eOut' := stepEq_rEval eOut
      apply goal_rEval
      rw [A.srcS_ll p q hp hq k.succ, A.srcS_ll p q hp hq k.castSucc,
        A.srcA_lt p hp k, A.srcB_lt k q hq] at eOut'
      rw [rEval_ofBase (st := A.cp.stOut), rEval_ofBase (st := A.cp.stOut)] at eS0' eS1' eA'
      rw [rEval_ofBase (st := A.cp.stOut)] at eU' eOut'
      rw [eOut', eS1', eS0', eA', eU', hax]
      generalize α (Fin.castAdd A.cp.stOut.defs.length (sBase p' q' k.castSucc)) = vs
      generalize α (Fin.castAdd A.cp.stOut.defs.length (aBase p' k)) = va
      generalize α (Fin.castAdd A.cp.stOut.defs.length (bBase k q')) = vb
      generalize α (Fin.castAdd A.cp.stOut.defs.length (aBase p' j₀)) = vaj
      generalize rEval (A.U q' k.castSucc) α = vu
      generalize rEval (A.vLit k) α = vv
      revert vs va vb vaj vu vv
      decide
    · let p' : Fin n := ⟨p.val, hp⟩
      let H := ((((LocalHyps.empty b0).withUnit iBot _ hBot).withUnit iVJ0 _ hVJ0).withXorProd
        (A.gAPlusIn p' k)).withStepEq (A.stepOut p q k)
      refine dagStepWeakenBound
        (H.derive [(A.outEq p q k).toLit (A.hOutEq p q k)] (unit_nonTaut _) ?_)
        (by dsimp only [outStepQBound]; omega)
      rintro α ⟨⟨⟨⟨_, uB⟩, uV⟩, eA⟩, eOut⟩
      have uB' := unitNeg_rEval uB
      have uV' := unit_rEval uV
      have eA' := xorProd_rEval eA
      have eOut' := stepEq_rEval eOut
      apply goal_rEval
      rw [A.srcS_lr p q hp hq k.succ, A.srcS_lr p q hp hq k.castSucc,
        A.srcA_lt p hp k, A.srcB_last k q hq] at eOut'
      rw [eOut', uB']
      by_cases hkj : k = j₀
      · subst hkj
        simp only [↓reduceIte]
        rw [rEval_neg _ A.hBot α, uB', eA', uV', Bool.and_true, Bool.xor_self]
        rfl
      · simp only [hkj, ↓reduceIte, uB', Bool.and_false, Bool.false_xor]
        rfl
  · by_cases hq : q.val < n
    · let q' : Fin n := ⟨q.val, hq⟩
      let H := ((LocalHyps.empty b0).withXorProd (A.gU q' k)).withStepEq (A.stepOut p q k)
      refine dagStepWeakenBound
        (H.derive [(A.outEq p q k).toLit (A.hOutEq p q k)] (unit_nonTaut _) ?_)
        (by dsimp only [outStepQBound]; omega)
      rintro α ⟨⟨_, eU⟩, eOut⟩
      have eU' := xorProd_rEval eU
      have eOut' := stepEq_rEval eOut
      apply goal_rEval
      rw [A.srcS_rl p q hp hq k.succ, A.srcS_rl p q hp hq k.castSucc,
        A.srcA_last p hp k, A.srcB_lt k q hq] at eOut'
      rw [eOut', eU', beq_self_eq_true]
    · let H := (((LocalHyps.empty b0).withUnit iBot _ hBot).withUnit iVJ0 _ hVJ0).withStepEq
        (A.stepOut p q k)
      refine dagStepWeakenBound
        (H.derive [(A.outEq p q k).toLit (A.hOutEq p q k)] (unit_nonTaut _) ?_)
        (by dsimp only [outStepQBound]; omega)
      rintro α ⟨⟨⟨_, uB⟩, uV⟩, eOut⟩
      have uB' := unitNeg_rEval uB
      have uV' := unit_rEval uV
      have eOut' := stepEq_rEval eOut
      apply goal_rEval
      rw [A.srcS_rr p q hp hq k.succ, A.srcS_rr p q hp hq k.castSucc,
        A.srcA_last p hp k, A.srcB_last k q hq] at eOut'
      rw [eOut']
      by_cases hkj : k = j₀
      · subst hkj
        have hlt0 : ¬ (k.val < k.castSucc.val) := by simp only [Fin.val_castSucc]; omega
        have hlt1 : k.val < k.succ.val := by simp only [Fin.val_succ]; omega
        simp only [↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h => absurd hlt1 h,
          ite_eq_right_iff.mpr fun h => absurd h hlt0,
          rEval_neg _ A.hBot α, uB', uV']
        rfl
      · simp only [hkj, ↓reduceIte, uB', Bool.and_false, Bool.xor_false]
        have hiff : (j₀.val < k.succ.val) ↔ (j₀.val < k.castSucc.val) := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          have hne : k.val ≠ j₀.val := fun h => hkj (Fin.ext h)
          omega
        by_cases hjlt : j₀.val < k.castSucc.val
        · have hjlt1 : j₀.val < k.succ.val := hiff.mpr hjlt
          rw [ite_eq_left_iff.mpr fun h => absurd hjlt h,
            ite_eq_left_iff.mpr fun h => absurd hjlt1 h, beq_self_eq_true]
        · have hjlt1 : ¬ (j₀.val < k.succ.val) := fun h => hjlt (hiff.mp h)
          rw [ite_eq_right_iff.mpr fun h => absurd h hjlt,
            ite_eq_right_iff.mpr fun h => absurd h hjlt1, beq_self_eq_true]

private def deriveOutLast {n : Nat} {i₀ j₀ : Fin n} (A : RankAugAlloc n i₀ j₀)
    (b0 : DAGResBuilder (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs))
    (iBot : Nat) (hBot : b0.HasClause iBot [(A.bot.neg).toLit A.hBot])
    (hasLastS : ∀ p q : Fin n, { idx : Nat // b0.HasClause idx
      [(if p = q then RawLit.ofBase (sBase p q (Fin.last n))
        else (RawLit.ofBase (sBase p q (Fin.last n))).neg).toLit
        (by split_ifs <;> exact WireLt.ofBase _ _)] })
    (hasULast : ∀ q : Fin n, { idx : Nat // b0.HasClause idx
      [((A.U q (Fin.last n)).neg).toLit (A.hU q _)] })
    (p q : Fin (n + 1)) :
    DAGResStepOut b0 outLastQBound
      [(if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg).toLit
        (by split_ifs <;> exact A.hSrcS p q _)] := by
  by_cases hp : p.val < n
  · by_cases hq : q.val < n
    · let p' : Fin n := ⟨p.val, hp⟩
      let q' : Fin n := ⟨q.val, hq⟩
      let pLS := hasLastS p' q'
      let pUL := hasULast q'
      let H := (((LocalHyps.empty b0).withUnit pLS.1 _ pLS.2).withUnit pUL.1 _ pUL.2).withXorProd
        (A.gSPlusIn p' q' (Fin.last n))
      refine dagStepWeakenBound
        (H.derive
          [(if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg).toLit
            (by split_ifs <;> exact A.hSrcS p q _)] (unit_nonTaut _) ?_)
        (by dsimp only [outLastQBound]; omega)
      rintro α ⟨⟨⟨_, uLS⟩, uUL⟩, eSP⟩
      have uUL' := unitNeg_rEval uUL
      have eSP' := xorProd_rEval eSP
      by_cases hpq : p = q
      · have hpq' : p' = q' := Fin.ext (by change p.val = q.val; exact congrArg Fin.val hpq)
        have hcongr : (if p' = q' then RawLit.ofBase (sBase p' q' (Fin.last n))
            else (RawLit.ofBase (sBase p' q' (Fin.last n))).neg) =
            RawLit.ofBase (sBase p' q' (Fin.last n)) := by simp only [hpq', ↓reduceIte]
        rw [toLit_congr hcongr _ (WireLt.ofBase A.cp.stOut _)] at uLS
        have uLS' := unit_rEval uLS
        have hS_eq : A.srcS p q (Fin.last n) = A.sPlusIn p' q' (Fin.last n) :=
          A.srcS_ll p q hp hq (Fin.last n)
        have hG : (if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg) =
            A.sPlusIn p' q' (Fin.last n) := by
          rw [ite_eq_left_iff.mpr fun h => absurd hpq h]; exact hS_eq
        have hws : WireLt A.cp.stOut (A.sPlusIn p' q' (Fin.last n)) := hS_eq ▸ A.hSrcS p q (Fin.last n)
        rw [toLit_congr hG _ hws]
        apply goal_rEval
        rw [eSP', uLS', uUL', Bool.and_false, Bool.xor_false]
      · have hpq' : p' ≠ q' := fun h =>
          hpq (Fin.ext (by change p'.val = q'.val; exact congrArg Fin.val h))
        have hcongr : (if p' = q' then RawLit.ofBase (sBase p' q' (Fin.last n))
            else (RawLit.ofBase (sBase p' q' (Fin.last n))).neg) =
            (RawLit.ofBase (sBase p' q' (Fin.last n))).neg := by simp only [hpq', ↓reduceIte]
        rw [toLit_congr hcongr _ (WireLt.ofBase A.cp.stOut _)] at uLS
        have uLS' := unitNeg_rEval uLS
        have hS_eq : A.srcS p q (Fin.last n) = A.sPlusIn p' q' (Fin.last n) :=
          A.srcS_ll p q hp hq (Fin.last n)
        have hG : (if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg) =
            (A.sPlusIn p' q' (Fin.last n)).neg := by
          simp only [hpq, ↓reduceIte]; exact congrArg RawLit.neg hS_eq
        have hws : WireLt A.cp.stOut (A.sPlusIn p' q' (Fin.last n)).neg :=
          (hS_eq ▸ A.hSrcS p q (Fin.last n)).neg
        rw [toLit_congr hG _ hws]
        apply goalNeg_rEval
        rw [eSP', uLS', uUL', Bool.and_false, Bool.false_xor]
    · have hpq : p ≠ q := fun h => hq (h ▸ hp)
      have hG : (if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg) =
          A.bot.neg := by simp only [hpq, ↓reduceIte, A.srcS_lr p q hp hq]
      refine dagStepWeakenBound
        (dagPushWeaken b0 iBot _ _ (hasClause_unit_congr hG.symm hBot) (fun _ h => h))
        (by dsimp only [outLastQBound]; omega)
  · by_cases hq : q.val < n
    · have hpq : p ≠ q := fun h => hp (h.symm ▸ hq)
      let pUL := hasULast ⟨q.val, hq⟩
      have hG : (if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg) =
          (A.U ⟨q.val, hq⟩ (Fin.last n)).neg := by
        simp only [hpq, ↓reduceIte, A.srcS_rl p q hp hq]
      refine dagStepWeakenBound
        (dagPushWeaken b0 pUL.1 _ _ (hasClause_unit_congr hG.symm pUL.2) (fun _ h => h))
        (by dsimp only [outLastQBound]; omega)
    · have hpq : p = q := Fin.ext (by have := p.isLt; have := q.isLt; omega)
      have hjlt : j₀.val < (Fin.last n).val := j₀.isLt
      have hG : (if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg) =
          A.bot.neg := by
        rw [ite_eq_left_iff.mpr fun h => absurd hpq h, A.srcS_rr p q hp hq]
        exact ite_eq_left_iff.mpr fun h => absurd hjlt h
      refine dagStepWeakenBound
        (dagPushWeaken b0 iBot _ _ (hasClause_unit_congr hG.symm hBot) (fun _ h => h))
        (by dsimp only [outLastQBound]; omega)

/-- Explicit universal cubic constant for `rankAugmentReduction`. -/
def rankAugConst : Nat :=
  50 + (botDerBound + 4 + vtBaseBound + vtStepBound + vj0Bound + (1 + wZeroStepBound) +
    hEqBaseBound + hEqStepBound + wRightBaseBound + wRightStepBound +
    uwBaseBound + uwStepBound + uLastBound + outInitQBound + outStepQBound + outLastQBound +
    8 * (33 + 2 * 2 ^ 25))

private theorem rankAug_size_bound (n extLen l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 rSteps : Nat)
    (hExtB : extLen ≤ 50 * (n + 2) ^ 3)
    (u0 : l0 ≤ botDerBound)
    (u1 : l1 ≤ l0 + 1)
    (u2 : l2 ≤ l1 + 1)
    (u3 : l3 ≤ l2 + n * (n * 1))
    (u4 : l4 ≤ l3 + n * (n * 1))
    (u5 : l5 ≤ l4 + (vtBaseBound + n * vtStepBound))
    (u6 : l6 ≤ l5 + vj0Bound)
    (u7 : l7 ≤ l6 + n * (1 + n * wZeroStepBound))
    (u8 : l8 ≤ l7 + n * (n * (hEqBaseBound + n * hEqStepBound)))
    (u9 : l9 ≤ l8 + n * (wRightBaseBound + n * wRightStepBound))
    (u10 : l10 ≤ l9 + n * (uwBaseBound + n * uwStepBound))
    (u11 : l11 ≤ l10 + n * uLastBound)
    (u12 : l12 ≤ l11 + (n + 1) * ((n + 1) * outInitQBound))
    (u13 : l13 ≤ l12 + (n + 1) * ((n + 1) * (n * outStepQBound)))
    (u14 : l14 ≤ l13 + (n + 1) * ((n + 1) * outLastQBound))
    (hSteps : rSteps ≤ l14 + (((n + 1) * (n + 1)) * (8 * n + 2)) * (33 + 2 * 2 ^ 25)) :
    extLen + rSteps ≤ rankAugConst * (n + 2) ^ 3 := by
  let D := n + 2
  have hD1 : 1 ≤ D := by dsimp only [D]; omega
  have hD3 : 1 ≤ D ^ 3 := Nat.one_le_pow 3 D hD1
  have hnD : n ≤ D := by dsimp only [D]; omega
  have hn1D : n + 1 ≤ D := by dsimp only [D]; omega
  have hExtD : extLen ≤ 50 * D ^ 3 := hExtB
  have qBot : botDerBound ≤ botDerBound * D ^ 3 := by
    simpa using Nat.mul_le_mul_left botDerBound hD3
  have qAx : 1 + 1 + n * (n * 1) + n * (n * 1) ≤ 4 * D ^ 3 := by
    have hnn := mul2_le_cube hnD hnD hD1
    have hnn1 : n * (n * 1) = n * n := by ring
    omega
  have qVT : vtBaseBound + n * vtStepBound ≤ (vtBaseBound + vtStepBound) * D ^ 3 := by
    have h1 : vtBaseBound ≤ vtBaseBound * D ^ 3 := by simpa using Nat.mul_le_mul_left _ hD3
    have h2 : n * vtStepBound ≤ vtStepBound * D ^ 3 := by
      calc n * vtStepBound = vtStepBound * (n * 1) := by ring
        _ ≤ vtStepBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hD1 hD1)
    calc vtBaseBound + n * vtStepBound ≤ vtBaseBound * D ^ 3 + vtStepBound * D ^ 3 := by omega
      _ = (vtBaseBound + vtStepBound) * D ^ 3 := by ring
  have qVJ : vj0Bound ≤ vj0Bound * D ^ 3 := by simpa using Nat.mul_le_mul_left _ hD3
  have qWZ : n * (1 + n * wZeroStepBound) ≤ (1 + wZeroStepBound) * D ^ 3 := by
    have h1 : n ≤ D ^ 3 := by simpa using mul2_le_cube hnD hD1 hD1
    have h2 : n * (n * wZeroStepBound) ≤ wZeroStepBound * D ^ 3 := by
      calc n * (n * wZeroStepBound) = wZeroStepBound * (n * n) := by ring
        _ ≤ wZeroStepBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hnD hD1)
    calc n * (1 + n * wZeroStepBound) = n + n * (n * wZeroStepBound) := by ring
      _ ≤ D ^ 3 + wZeroStepBound * D ^ 3 := by omega
      _ = (1 + wZeroStepBound) * D ^ 3 := by ring
  have qHE : n * (n * (hEqBaseBound + n * hEqStepBound)) ≤
      (hEqBaseBound + hEqStepBound) * D ^ 3 := by
    have h1 : n * (n * hEqBaseBound) ≤ hEqBaseBound * D ^ 3 := by
      calc n * (n * hEqBaseBound) = hEqBaseBound * (n * n) := by ring
        _ ≤ hEqBaseBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hnD hD1)
    have h2 : n * (n * (n * hEqStepBound)) ≤ hEqStepBound * D ^ 3 := by
      calc n * (n * (n * hEqStepBound)) = hEqStepBound * (n * (n * n)) := by ring
        _ ≤ hEqStepBound * D ^ 3 := Nat.mul_le_mul_left _ (mul3_le_cube hnD hnD hnD)
    calc n * (n * (hEqBaseBound + n * hEqStepBound))
        = n * (n * hEqBaseBound) + n * (n * (n * hEqStepBound)) := by ring
      _ ≤ hEqBaseBound * D ^ 3 + hEqStepBound * D ^ 3 := by omega
      _ = (hEqBaseBound + hEqStepBound) * D ^ 3 := by ring
  have qWR : n * (wRightBaseBound + n * wRightStepBound) ≤
      (wRightBaseBound + wRightStepBound) * D ^ 3 := by
    have h1 : n * wRightBaseBound ≤ wRightBaseBound * D ^ 3 := by
      calc n * wRightBaseBound = wRightBaseBound * (n * 1) := by ring
        _ ≤ wRightBaseBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hD1 hD1)
    have h2 : n * (n * wRightStepBound) ≤ wRightStepBound * D ^ 3 := by
      calc n * (n * wRightStepBound) = wRightStepBound * (n * n) := by ring
        _ ≤ wRightStepBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hnD hD1)
    calc n * (wRightBaseBound + n * wRightStepBound)
        = n * wRightBaseBound + n * (n * wRightStepBound) := by ring
      _ ≤ wRightBaseBound * D ^ 3 + wRightStepBound * D ^ 3 := by omega
      _ = (wRightBaseBound + wRightStepBound) * D ^ 3 := by ring
  have qUW : n * (uwBaseBound + n * uwStepBound) ≤ (uwBaseBound + uwStepBound) * D ^ 3 := by
    have h1 : n * uwBaseBound ≤ uwBaseBound * D ^ 3 := by
      calc n * uwBaseBound = uwBaseBound * (n * 1) := by ring
        _ ≤ uwBaseBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hD1 hD1)
    have h2 : n * (n * uwStepBound) ≤ uwStepBound * D ^ 3 := by
      calc n * (n * uwStepBound) = uwStepBound * (n * n) := by ring
        _ ≤ uwStepBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hnD hD1)
    calc n * (uwBaseBound + n * uwStepBound)
        = n * uwBaseBound + n * (n * uwStepBound) := by ring
      _ ≤ uwBaseBound * D ^ 3 + uwStepBound * D ^ 3 := by omega
      _ = (uwBaseBound + uwStepBound) * D ^ 3 := by ring
  have qUL : n * uLastBound ≤ uLastBound * D ^ 3 := by
    calc n * uLastBound = uLastBound * (n * 1) := by ring
      _ ≤ uLastBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hnD hD1 hD1)
  have qOI : (n + 1) * ((n + 1) * outInitQBound) ≤ outInitQBound * D ^ 3 := by
    calc (n + 1) * ((n + 1) * outInitQBound) = outInitQBound * ((n + 1) * (n + 1)) := by ring
      _ ≤ outInitQBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hn1D hn1D hD1)
  have qOS : (n + 1) * ((n + 1) * (n * outStepQBound)) ≤ outStepQBound * D ^ 3 := by
    calc (n + 1) * ((n + 1) * (n * outStepQBound)) =
        outStepQBound * ((n + 1) * ((n + 1) * n)) := by ring
      _ ≤ outStepQBound * D ^ 3 := Nat.mul_le_mul_left _ (mul3_le_cube hn1D hn1D hnD)
  have qOL : (n + 1) * ((n + 1) * outLastQBound) ≤ outLastQBound * D ^ 3 := by
    calc (n + 1) * ((n + 1) * outLastQBound) = outLastQBound * ((n + 1) * (n + 1)) := by ring
      _ ≤ outLastQBound * D ^ 3 := Nat.mul_le_mul_left _ (mul2_le_cube hn1D hn1D hD1)
  have qFin : (((n + 1) * (n + 1)) * (8 * n + 2)) * (33 + 2 * 2 ^ 25) ≤
      (8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by
    have h8 : 8 * n + 2 ≤ 8 * D := by dsimp only [D]; omega
    have hrr8 : ((n + 1) * (n + 1)) * (8 * n + 2) ≤ 8 * D ^ 3 := by
      calc ((n + 1) * (n + 1)) * (8 * n + 2)
          ≤ ((n + 1) * (n + 1)) * (8 * D) := Nat.mul_le_mul_left _ h8
        _ = 8 * ((n + 1) * ((n + 1) * D)) := by ring
        _ ≤ 8 * D ^ 3 := Nat.mul_le_mul_left 8 (mul3_le_cube hn1D hn1D (Nat.le_refl D))
    calc (((n + 1) * (n + 1)) * (8 * n + 2)) * (33 + 2 * 2 ^ 25)
        ≤ (8 * D ^ 3) * (33 + 2 * 2 ^ 25) := Nat.mul_le_mul_right _ hrr8
      _ = (8 * (33 + 2 * 2 ^ 25)) * D ^ 3 := by ring
  dsimp only [rankAugConst]
  calc extLen + rSteps
      ≤ 50 * D ^ 3 +
        (botDerBound * D ^ 3 + 4 * D ^ 3 + (vtBaseBound + vtStepBound) * D ^ 3 +
         vj0Bound * D ^ 3 + (1 + wZeroStepBound) * D ^ 3 + (hEqBaseBound + hEqStepBound) * D ^ 3 +
         (wRightBaseBound + wRightStepBound) * D ^ 3 + (uwBaseBound + uwStepBound) * D ^ 3 +
         uLastBound * D ^ 3 + outInitQBound * D ^ 3 + outStepQBound * D ^ 3 +
         outLastQBound * D ^ 3 + (8 * (33 + 2 * 2 ^ 25)) * D ^ 3) := by omega
    _ = (50 + (botDerBound + 4 + vtBaseBound + vtStepBound + vj0Bound + (1 + wZeroStepBound) +
         hEqBaseBound + hEqStepBound + wRightBaseBound + wRightStepBound +
         uwBaseBound + uwStepBound + uLastBound + outInitQBound + outStepQBound +
         outLastQBound + 8 * (33 + 2 * 2 ^ 25))) * D ^ 3 := by ring

/-- **Rank-1 Augmentation `ERReduction` (`rankAugmentReduction`):**
Constructively reduces `matInvF2CNF n i₀ j₀` (`A · B = I_n ∧ (B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}`) to the
rectangular contradiction `rectMatInvF2CNF n` (`A⁺_{(n+1)×n} · B⁺_{n×(n+1)} = I_{n+1}`) in size
`≤ rankAugConst * (n + 2) ^ 3`. -/
def rankAugmentReduction (n : Nat) (i₀ j₀ : Fin n) :
    { R : ERReduction (matInvF2CNF n i₀ j₀) (rectMatInvF2CNF n) //
      R.size ≤ rankAugConst * (n + 2) ^ 3 } :=
  letBind (allocRankAug n i₀ j₀) fun A =>
  let b0 := DAGResBuilder.empty (erExtendedCNF (matInvF2CNF n i₀ j₀) A.cp.stOut.toERExtDefs)
  letBind (deriveBotNeg A b0) fun sBot =>
  letBind (dagPushAx sBot.out _ (hm1InitT_mem_erExt i₀ j₀ A.cp.stOut)) fun sT0 =>
  letBind (dagPushAx sT0.out _ (hm1LastT_mem_erExt i₀ j₀ A.cp.stOut)) fun sTLast =>
  letBind (foldDagFin2 1 n n
    (fun p q => [((RawLit.ofBase (sBase p q ⟨0, Nat.zero_lt_succ n⟩)).neg).toLit
      (WireLt.ofBase _ _)])
    sTLast.out (fun p q b _ => dagPushAx b _ (hm1InitS_mem_erExt i₀ j₀ A.cp.stOut p q)))
    fun fInitS =>
  letBind (foldDagFin2 1 n n
    (fun p q => [(if p = q then RawLit.ofBase (sBase p q (Fin.last n))
      else (RawLit.ofBase (sBase p q (Fin.last n))).neg).toLit
      (by split_ifs <;> exact WireLt.ofBase _ _)])
    fInitS.out (fun p q b _ => dagPushAx b _ (hm1LastS_mem_erExt i₀ j₀ A.cp.stOut p q)))
    fun fLastS =>
  have hBot_L : fLastS.out.HasClause sBot.idx _ :=
    fLastS.mono _ _ (fInitS.mono _ _ (sTLast.mono _ _ (sT0.mono _ _ sBot.hasC)))
  have hT0_L : fLastS.out.HasClause sT0.idx _ :=
    fLastS.mono _ _ (fInitS.mono _ _ (sTLast.mono _ _ sT0.hasC))
  letBind (deriveVTChain A fLastS.out sBot.idx hBot_L sT0.idx hT0_L) fun cVT =>
  have hTLast_VT : cVT.out.HasClause sTLast.idx _ :=
    cVT.mono _ _ (fLastS.mono _ _ (fInitS.mono _ _ sTLast.hasC))
  letBind (deriveVLitJ0 A cVT.out (cVT.idxs (Fin.last n)).1 (cVT.idxs (Fin.last n)).2
    sTLast.idx hTLast_VT) fun sVJ0 =>
  have hBot_VJ : sVJ0.out.HasClause sBot.idx _ := sVJ0.mono _ _ (cVT.mono _ _ hBot_L)
  letBind (foldDagFin (1 + n * wZeroStepBound) n
    (fun q => [((A.W q ⟨0, Nat.zero_lt_succ n⟩ (Fin.last n)).neg).toLit (A.hW q _ _)])
    sVJ0.out
    (fun q b hm =>
      let c := deriveWZeroChain A b sBot.idx (hm _ _ hBot_VJ)
        (fun p' q' =>
          let x := fInitS.idxs p' q'
          ⟨x.1, hm _ _ (sVJ0.mono _ _ (cVT.mono _ _ (fLastS.mono _ _ x.2)))⟩)
        q
      { out := c.out
        lt := c.lt
        up := c.up
        idx := (c.idxs (Fin.last n)).1
        hasC := (c.idxs (Fin.last n)).2
        mono := c.mono
        lastEq := c.lastEq })) fun fWZero =>
  letBind (foldDagFin2 (hEqBaseBound + n * hEqStepBound) n n
    (fun q k => [(A.hEq q (Fin.last n) k).toLit (A.hhEq q (Fin.last n) k)])
    fWZero.out
    (fun q k b hm =>
      let c := deriveHEqChain A b sBot.idx (hm _ _ (fWZero.mono _ _ hBot_VJ)) q k
      { out := c.out
        lt := c.lt
        up := c.up
        idx := (c.idxs (Fin.last n)).1
        hasC := (c.idxs (Fin.last n)).2
        mono := c.mono
        lastEq := c.lastEq })) fun fHEq =>
  letBind (foldDagFin (wRightBaseBound + n * wRightStepBound) n
    (fun q => [((A.dWRight q (Fin.last n)).neg).toLit (A.hdWRight q _)])
    fHEq.out
    (fun q b hm =>
      let c := deriveWRightChain A b sBot.idx
        (hm _ _ (fHEq.mono _ _ (fWZero.mono _ _ hBot_VJ)))
        (fun p' q' =>
          let x := fLastS.idxs p' q'
          ⟨x.1, hm _ _ (fHEq.mono _ _ (fWZero.mono _ _ (sVJ0.mono _ _ (cVT.mono _ _ x.2))))⟩)
        q
      { out := c.out
        lt := c.lt
        up := c.up
        idx := (c.idxs (Fin.last n)).1
        hasC := (c.idxs (Fin.last n)).2
        mono := c.mono
        lastEq := c.lastEq })) fun fWRight =>
  letBind (foldDagFin (uwBaseBound + n * uwStepBound) n
    (fun q => [((A.dUW q (Fin.last n)).neg).toLit (A.hdUW q _)])
    fWRight.out
    (fun q b hm =>
      let c := deriveUWChain A b sBot.idx
        (hm _ _ (fWRight.mono _ _ (fHEq.mono _ _ (fWZero.mono _ _ hBot_VJ))))
        q (fWZero.idxs q).1 (hm _ _ (fWRight.mono _ _ (fHEq.mono _ _ (fWZero.idxs q).2)))
        (fun k =>
          let x := fHEq.idxs q k
          ⟨x.1, hm _ _ (fWRight.mono _ _ x.2)⟩)
      { out := c.out
        lt := c.lt
        up := c.up
        idx := (c.idxs (Fin.last n)).1
        hasC := (c.idxs (Fin.last n)).2
        mono := c.mono
        lastEq := c.lastEq })) fun fUW =>
  letBind (foldDagFin uLastBound n
    (fun q => [((A.U q (Fin.last n)).neg).toLit (A.hU q _)])
    fUW.out
    (fun q b hm =>
      deriveULastNeg A b q
        (fUW.idxs q).1 (hm _ _ (fUW.idxs q).2)
        (fWRight.idxs q).1 (hm _ _ (fUW.mono _ _ (fWRight.idxs q).2)))) fun fULast =>
  have hBot_UL : fULast.out.HasClause sBot.idx _ :=
    fULast.mono _ _ (fUW.mono _ _ (fWRight.mono _ _ (fHEq.mono _ _ (fWZero.mono _ _ hBot_VJ))))
  have hVJ0_UL : fULast.out.HasClause sVJ0.idx _ :=
    fULast.mono _ _ (fUW.mono _ _ (fWRight.mono _ _ (fHEq.mono _ _ (fWZero.mono _ _ sVJ0.hasC))))
  letBind (foldDagFin2 outInitQBound (n + 1) (n + 1)
    (fun p q => [((A.srcS p q ⟨0, Nat.zero_lt_succ n⟩).neg).toLit (A.hSrcS p q _)])
    fULast.out
    (fun p q b hm =>
      deriveOutInit A b sBot.idx (hm _ _ hBot_UL)
        (fun p' q' =>
          let x := fInitS.idxs p' q'
          ⟨x.1, hm _ _ (fULast.mono _ _ (fUW.mono _ _ (fWRight.mono _ _
            (fHEq.mono _ _ (fWZero.mono _ _ (sVJ0.mono _ _ (cVT.mono _ _ (fLastS.mono _ _ x.2))))))))⟩)
        p q)) fun fOutInit =>
  letBind (foldDagFin3 outStepQBound (n + 1) (n + 1) n
    (fun p q k => [(A.outEq p q k).toLit (A.hOutEq p q k)])
    fOutInit.out
    (fun p q k b hm =>
      deriveOutStep A b sBot.idx (hm _ _ (fOutInit.mono _ _ hBot_UL))
        sVJ0.idx (hm _ _ (fOutInit.mono _ _ hVJ0_UL)) p q k)) fun fOutStep =>
  letBind (foldDagFin2 outLastQBound (n + 1) (n + 1)
    (fun p q => [(if p = q then A.srcS p q (Fin.last n) else (A.srcS p q (Fin.last n)).neg).toLit
      (by split_ifs <;> exact A.hSrcS p q _)])
    fOutStep.out
    (fun p q b hm =>
      deriveOutLast A b sBot.idx (hm _ _ (fOutStep.mono _ _ (fOutInit.mono _ _ hBot_UL)))
        (fun p' q' =>
          let x := fLastS.idxs p' q'
          ⟨x.1, hm _ _ (fOutStep.mono _ _ (fOutInit.mono _ _
            (fULast.mono _ _ (fUW.mono _ _ (fWRight.mono _ _
              (fHEq.mono _ _ (fWZero.mono _ _ (sVJ0.mono _ _ (cVT.mono _ _ x.2)))))))))⟩)
        (fun q' =>
          let x := fULast.idxs q'
          ⟨x.1, hm _ _ (fOutStep.mono _ _ (fOutInit.mono _ _ x.2))⟩)
        p q)) fun fOutLast =>
  letBind (finishGenMatInvERReduction A.cp A.hSrcS A.hOutEq A.stepOut
    fOutLast.out
    (fun p q =>
      let x := fOutInit.idxs p q
      ⟨x.1, fOutLast.mono _ _ (fOutStep.mono _ _ x.2)⟩)
    (fun p q k =>
      let x := fOutStep.idxs p q k
      ⟨x.1, fOutLast.mono _ _ x.2⟩)
    fOutLast.idxs) fun fin =>
  ⟨fin.1, rankAug_size_bound n fin.1.extCount sBot.out.steps.length sT0.out.steps.length
    sTLast.out.steps.length fInitS.out.steps.length fLastS.out.steps.length cVT.out.steps.length
    sVJ0.out.steps.length fWZero.out.steps.length fHEq.out.steps.length fWRight.out.steps.length
    fUW.out.steps.length fULast.out.steps.length fOutInit.out.steps.length
    fOutStep.out.steps.length fOutLast.out.steps.length fin.1.builder.steps.length
    (fin.2.1 ▸ A.ext_le)
    (by simpa only [b0, DAGResBuilder.empty, List.length_nil, Nat.zero_add] using sBot.up)
    sT0.up sTLast.up fInitS.up fLastS.up cVT.up sVJ0.up fWZero.up fHEq.up fWRight.up fUW.up
    fULast.up fOutInit.up fOutStep.up fOutLast.up fin.2.2⟩

/-- Explicit `O(n^4)` size constant for `erRefuteMatInv`. -/
def matInvERConst : Nat := rankAugConst + rectERConst

/-- Constructive `O(n^4)`-size Extended Resolution refutation of `matInvF2CNF n i₀ j₀`
(`A · B = I_n ∧ (B · A)_{i₀, j₀} ≠ δ_{i₀, j₀}` over `𝔽₂`). -/
def erRefuteMatInv (n : Nat) (i₀ j₀ : Fin n) :
    { π : ERProof (matInvF2CNF n i₀ j₀) // π.size ≤ matInvERConst * (n + 2) ^ 4 } :=
  let ⟨R, hR⟩ := rankAugmentReduction n i₀ j₀
  let ⟨πRect, hRect⟩ := erRefuteRectMatInv n
  let ⟨πOut, hEq⟩ := R.pullback πRect
  ⟨πOut, by
    have h34 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have hR4 : R.size ≤ rankAugConst * (n + 2) ^ 4 :=
      Nat.le_trans hR (Nat.mul_le_mul_left _ h34)
    rw [hEq]
    calc R.size + πRect.size
        ≤ rankAugConst * (n + 2) ^ 4 + rectERConst * (n + 2) ^ 4 := Nat.add_le_add hR4 hRect
      _ = matInvERConst * (n + 2) ^ 4 := by dsimp only [matInvERConst]; ring⟩

/-- **Polynomial-Size `ER` Refutations of `AB = I → BA = I` (`er_refutes_hard_matrix_identity_poly`):**
Every square matrix-inverse contradiction `matInvF2CNF n i₀ j₀` over `𝔽₂` admits an explicit
Extended Resolution refutation of size `O(n^4)`. -/
theorem er_refutes_hard_matrix_identity_poly :
    ∃ C : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
      ∃ π : ERProof (matInvF2CNF n i₀ j₀), π.size ≤ C * (n + 2) ^ 4 :=
  ⟨matInvERConst, fun n i₀ j₀ => let ⟨π, hπ⟩ := erRefuteMatInv n i₀ j₀; ⟨π, hπ⟩⟩

/-- **Polynomial-Size Extended Frege Refutations of `AB = I → BA = I`
(`extendedFrege_refutes_hard_matrix_identity_poly`):**
Every square matrix-inverse contradiction `matInvF2CNF n i₀ j₀` over `𝔽₂` admits constructive
Cook–Reckhow Extended Frege refutations with simultaneous polynomial step-size and symbol-size
bounds. -/
theorem extendedFrege_refutes_hard_matrix_identity_poly :
    ∃ C k : Nat, ∀ (n : Nat) (i₀ j₀ : Fin n),
      ∃ π : EFProof (matInvF2CNF n i₀ j₀),
        π.size ≤ C * (n + 2) ^ k ∧
        π.symbolSize ≤ C * (n + 2) ^ k := by
  let idxType := Σ n : Nat, Fin n × Fin n
  obtain ⟨C, k, hEF⟩ := efProof_of_erProof_poly
    (α := idxType)
    (fun x => hm1F2Vars x.1)
    (fun x => matInvF2CNF x.1 x.2.1 x.2.2)
    (fun x => x.1)
    matInvERConst 10 4 4
    (fun x c hc => (matInvF2CNF_len_width x.1 x.2.1 x.2.2).2 c hc)
    (fun x => by
      rw [(matInvF2CNF_len_width x.1 x.2.1 x.2.2).1]
      let n := x.1
      have h1 : n * n + 1 ≤ (n + 2) * (n + 2) := by
        have hx : (n + 2) * (n + 2) = n * n + 4 * n + 4 := by ring
        omega
      have h2 : 8 * n + 2 ≤ 10 * (n + 2) := by omega
      have h3 : 1 ≤ n + 2 := by omega
      calc (n * n + 1) * (8 * n + 2)
          ≤ ((n + 2) * (n + 2)) * (10 * (n + 2)) := Nat.mul_le_mul h1 h2
        _ = 10 * ((n + 2) ^ 3 * 1) := by ring
        _ ≤ 10 * ((n + 2) ^ 3 * (n + 2)) := Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ h3)
        _ = 10 * (n + 2) ^ 4 := by ring)
    (fun x => by
      let n := x.1
      dsimp only [hm1F2Vars, genMatInvVars]
      have h1 : n ≤ n + 2 := by omega
      have h2 : n + 1 ≤ n + 2 := by omega
      have h3 : 1 ≤ n + 2 := by omega
      have p1 : n * n ≤ (n + 2) ^ 4 := by
        calc n * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul h1 h1
          _ = (n + 2) ^ 2 * 1 * 1 := by ring
          _ ≤ (n + 2) ^ 2 * (n + 2) * (n + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h3
          _ = (n + 2) ^ 4 := by ring
      have p3 : (n * n) * (n + 1) ≤ (n + 2) ^ 4 := by
        calc (n * n) * (n + 1) ≤ ((n + 2) * (n + 2)) * (n + 2) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
          _ = (n + 2) ^ 3 * 1 := by ring
          _ ≤ (n + 2) ^ 3 * (n + 2) := Nat.mul_le_mul_left _ h3
          _ = (n + 2) ^ 4 := by ring
      have p4 : n + 1 ≤ (n + 2) ^ 4 := by
        calc n + 1 ≤ n + 2 := h2
          _ = (n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right h3 (by omega)
      calc n * n + n * n + (n * n) * (n + 1) + (n + 1)
          ≤ (n + 2) ^ 4 + (n + 2) ^ 4 + (n + 2) ^ 4 + (n + 2) ^ 4 := by omega
        _ = 4 * (n + 2) ^ 4 := by ring)
    (fun x => let ⟨π, hπ⟩ := erRefuteMatInv x.1 x.2.1 x.2.2; ⟨π, hπ⟩)
  exact ⟨C, k, fun n i₀ j₀ => hEF ⟨n, i₀, j₀⟩⟩

/-! ## Section 2: `PHP_n^{n+1}` Embedding into Rectangular `A_{(n+1)×n} B_{n×(n+1)} = I_{n+1}`
& Unconditional `AC⁰`-Frege / `DAGRes` Exponential Lower Bounds -/

/-- Depth-`1` XOR-free substitution embedding `fOntoPhpCNF n` into `rectMatInvF2CNF n`:
`A_{i, k} ↦ x_{i, k}`, `B_{k, j} ↦ x_{j, k}`, and
`S_{i, j, r} ↦ (if i = j then ⋁_{t < r} x_{i, t} else ⊥)`. -/
def rectPhpSubst (n : Nat) (v : Fin (genMatInvVars (n + 1) n)) : AC02Formula ((n + 1) * n) :=
  match decodeGenMatInvVar v with
  | .varA i k => .var (phpVar n i k)
  | .varB k j => .var (phpVar n j k)
  | .varS i j r =>
      if i = j then
        .orList (((pigeonRowVars n i).take r.val).map AC02Formula.var)
      else
        .orList []

/-- Substitution image of `genVarA i k` under `rectPhpSubst n`. -/
theorem rectPhpSubst_varA (n : Nat) (i : Fin (n + 1)) (k : Fin n) :
    rectPhpSubst n (genVarA i k) = .var (phpVar n i k) := by
  dsimp only [rectPhpSubst]; rw [decodeGenMatInvVar_genVarA]

/-- Substitution image of `genVarB k j` under `rectPhpSubst n`. -/
theorem rectPhpSubst_varB (n : Nat) (k : Fin n) (j : Fin (n + 1)) :
    rectPhpSubst n (genVarB k j) = .var (phpVar n j k) := by
  dsimp only [rectPhpSubst]; rw [decodeGenMatInvVar_genVarB]

/-- Substitution image of `genVarS i j r` under `rectPhpSubst n`. -/
theorem rectPhpSubst_varS (n : Nat) (i j : Fin (n + 1)) (r : Fin (n + 1)) :
    rectPhpSubst n (genVarS i j r) =
      if i = j then .orList (((pigeonRowVars n i).take r.val).map AC02Formula.var)
      else .orList [] := by
  dsimp only [rectPhpSubst]; rw [decodeGenMatInvVar_genVarS]

/-- Every formula produced by `rectPhpSubst n` is XOR-free. -/
theorem rectPhpSubst_hasNoXor (n : Nat) (v : Fin (genMatInvVars (n + 1) n)) :
    (rectPhpSubst n v).hasNoXor = true := by
  dsimp only [rectPhpSubst]
  cases decodeGenMatInvVar v with
  | varA _ _ => rfl
  | varB _ _ => rfl
  | varS i j r =>
      dsimp only
      split_ifs
      · change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
      · rfl

/-- Every formula produced by `rectPhpSubst n` has alternation depth `≤ 1`. -/
theorem rectPhpSubst_depth_le (n : Nat) (v : Fin (genMatInvVars (n + 1) n)) :
    (rectPhpSubst n v).depth ≤ 1 := by
  dsimp only [rectPhpSubst]
  cases decodeGenMatInvVar v with
  | varA _ _ => exact Nat.zero_le 1
  | varB _ _ => exact Nat.zero_le 1
  | varS i j r =>
      dsimp only
      split_ifs
      · change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
      · exact Nat.le_refl 1

/-- Every formula produced by `rectPhpSubst n` has symbol size `≤ n + 2`. -/
theorem rectPhpSubst_size_le (n : Nat) (v : Fin (genMatInvVars (n + 1) n)) :
    (rectPhpSubst n v).size ≤ n + 2 := by
  dsimp only [rectPhpSubst]
  cases decodeGenMatInvVar v with
  | varA _ _ => change 1 ≤ n + 2; omega
  | varB _ _ => change 1 ≤ n + 2; omega
  | varS i j r =>
      dsimp only
      split_ifs
      · change 1 + AC02Formula.size.sumSize _ ≤ n + 2
        rw [sumSize_varMap, List.length_take, pigeonRowVars_length]
        omega
      · change 1 + 0 ≤ n + 2; omega

private theorem pigeonRowVars_take_get {n : Nat} (i : Fin (n + 1)) (k : Nat) (hk : k < n) :
    (pigeonRowVars n i).take (k + 1) = (pigeonRowVars n i).take k ++ [phpVar n i ⟨k, hk⟩] := by
  dsimp only [pigeonRowVars]
  rw [← List.map_take, ← List.map_take]
  have hlt : k < (List.finRange n).length := by rw [List.length_finRange]; exact hk
  rw [List.take_add_one, List.getElem?_eq_getElem hlt]
  simp

private theorem mem_pigeonRowVars_take_lt {n : Nat} (i : Fin (n + 1)) (k : Nat)
    {a : Fin ((n + 1) * n)} (ha : a ∈ (pigeonRowVars n i).take k) :
    ∃ r : Fin n, r.val < k ∧ a = phpVar n i r := by
  dsimp only [pigeonRowVars] at ha
  rw [← List.map_take] at ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
  obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [List.length_take, List.length_finRange] at hidx_lt
  have hidx_n : idx < n := by omega
  let tk := (List.finRange n).take k
  have hget : tk[idx] = ⟨idx, hidx_n⟩ := by simp [tk]
  exact ⟨⟨idx, hidx_n⟩, Nat.lt_of_lt_of_le hidx_lt (Nat.min_le_left _ _), by rw [hget]⟩

private theorem pigeonFuncClause_mem_fOnto {n : Nat} (i : Fin (n + 1)) (j₁ j₂ : Fin n)
    (hlt : j₁.val < j₂.val) :
    pigeonFuncClause n i j₁ j₂ ∈ fOntoPhpCNF n := by
  dsimp only [fOntoPhpCNF, pigeonFuncCNF]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩)
  refine List.mem_flatMap.mpr ⟨j₁, List.mem_finRange j₁, List.mem_map.mpr ⟨j₂, ?_, rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_finRange j₂, decide_eq_true hlt⟩

private theorem phpInjectivityClause_mem_fOnto {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (hlt : i₁.val < i₂.val) :
    phpInjectivityClause n i₁ i₂ j ∈ fOntoPhpCNF n := by
  dsimp only [fOntoPhpCNF, phpCNF]
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩
  refine List.mem_flatMap.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private theorem phpTotalityClause_mem_fOnto {n : Nat} (i : Fin (n + 1)) :
    phpTotalityClause n i ∈ fOntoPhpCNF n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))

private def deriveNegPairAC0 {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (a₀ b₀ : Fin m)
    (hc : [⟨a₀, false⟩, ⟨b₀, false⟩] ∈ cnf) (hsz : 16 ≤ maxSz) :
    StRes b ⟨[.var a₀, .var b₀], []⟩ 10 := by
  let c : Clause m := [⟨a₀, false⟩, ⟨b₀, false⟩]
  let A := AC02Formula.var a₀
  let B := AC02Formula.var b₀
  let C := AC02Formula.orList [.neg A, .neg B]
  have hC : clauseToAC02 c = C := rfl
  have h1 := pushSt b (.hyp c) (decide_eq_true hc)
    (by change (⟨[], [clauseToAC02 c]⟩ : AC0Sequent m).depth ≤ 2
        rw [hC]
        exact seqDepth_le_of_all [] [C] 2 (fun _ h => by cases h)
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; change 1 ≤ 2; omega))
    (by change (⟨[], [clauseToAC02 c]⟩ : AC0Sequent m).size ≤ maxSz
        rw [hC]
        dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, C, AC02Formula.size, A, B]; omega)
  have h1' : ac0FregeGet (ac0FregeRun [] h1.builder.steps) h1.idx = some ⟨[], [C]⟩ := by
    have hg := h1.get_eq
    change ac0FregeGet (ac0FregeRun [] h1.builder.steps) h1.idx = some ⟨[], [clauseToAC02 c]⟩ at hg
    rwa [← hC]
  have h2 := pushSt h1.builder (.ax A) rfl
    (seqDepth_le_of_all [A] [A] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A]
        omega)
  have h3 := pushNegL h2.builder h2.idx A [A] [] h2.get_eq
    (seqDepth_le_of_all [.neg A, A] [] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A]; omega)
  have h4 := pushStruct h3.builder h3.idx [.neg A, A] [] [.neg A, A, B] [] h3.get_eq
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hx2 with rfl
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun _ h => by cases h) rfl rfl
    (seqDepth_le_of_all [.neg A, A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  have h5 := pushSt h4.builder (.ax B) rfl
    (seqDepth_le_of_all [B] [B] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, B]
        omega)
  have h6 := pushNegL h5.builder h5.idx B [B] [] h5.get_eq
    (seqDepth_le_of_all [.neg B, B] [] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, B]; omega)
  have h7 := pushStruct h6.builder h6.idx [.neg B, B] [] [.neg B, A, B] [] h6.get_eq
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx2
      · exact List.mem_cons_self
      · rcases List.mem_singleton.mp hx2 with rfl
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun _ h => by cases h) rfl rfl
    (seqDepth_le_of_all [.neg B, A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  have h4m : ac0FregeGet (ac0FregeRun [] h7.builder.steps) h4.idx = some ⟨[.neg A, A, B], []⟩ :=
    h7.mono _ _ (h6.mono _ _ (h5.mono _ _ h4.get_eq))
  have h8 := pushOrL h7.builder [h4.idx, h7.idx] [.neg A, .neg B] [A, B] [] rfl rfl rfl
    (fun q hq => by
      simp only [List.zip_cons_cons, List.zip_nil_right] at hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact h4m
      · rcases List.mem_cons.mp hq' with rfl | hnil
        · exact h7.get_eq
        · cases hnil)
    (seqDepth_le_of_all [C, A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · change 1 ≤ 2; omega
      rcases List.mem_cons.mp h1' with rfl | h2'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h2' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  have h1m : ac0FregeGet (ac0FregeRun [] h8.builder.steps) h1.idx = some ⟨[], [C]⟩ :=
    h8.mono _ _ (h7.mono _ _ (h6.mono _ _ (h5.mono _ _ (h4.mono _ _ (h3.mono _ _ (h2.mono _ _ h1'))))))
  have h9 := pushStruct h8.builder h1.idx [] [C] [A, B] [C] h1m (fun _ h => by cases h)
    (fun x hx => hx) rfl
    (by change (AC02Formula.orList [.neg A, .neg B]).hasNoXor && true = true; rfl)
    (seqDepth_le_of_all [A, B] [C] 2
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; change 1 ≤ 2; omega))
    (by simp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B, C]; omega)
  have h8m : ac0FregeGet (ac0FregeRun [] h9.builder.steps) h8.idx = some ⟨[C, A, B], []⟩ :=
    h9.mono _ _ h8.get_eq
  have h10 := pushCut h9.builder h9.idx h8.idx C [A, B] [] h9.get_eq h8m
    (seqDepth_le_of_all [A, B] [] 2 (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h1'; · exact Nat.zero_le 2
      rcases List.mem_singleton.mp h1' with rfl; exact Nat.zero_le 2) (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, B]; omega)
  refine
    { builder := h10.builder
      idx := h10.idx
      mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono
        (monoExt_trans h4.mono (monoExt_trans h5.mono (monoExt_trans h6.mono
          (monoExt_trans h7.mono (monoExt_trans h8.mono (monoExt_trans h9.mono h10.mono))))))))
      idx_eq := by
        rw [h10.idx_eq, h9.len_eq, h8.len_eq, h7.len_eq, h6.len_eq, h5.len_eq,
          h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq]
      get_eq := h10.get_eq
      len_eq := by
        rw [h10.len_eq, h9.len_eq, h8.len_eq, h7.len_eq, h6.len_eq, h5.len_eq,
          h4.len_eq, h3.len_eq, h2.len_eq, h1.len_eq] }

private def derivePrefixPairBranchesAC0 {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (x : Fin m) (hsz : 16 ≤ maxSz) :
    ∀ (ps : List (Fin m)),
      (∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ cnf) →
      BrRes b (ps.map fun a => ⟨[.var a, .var x], []⟩) (10 * ps.length)
  | [], _ =>
      { builder := b, idxs := [], mono := fun _ _ h => h, len_idxs := rfl,
        get_all := fun _ h => by simp at h, len_eq := rfl }
  | a :: as, hall => by
      have hfirst := deriveNegPairAC0 b a x (hall a List.mem_cons_self) hsz
      have hrest := derivePrefixPairBranchesAC0 hfirst.builder x hsz as
        (fun u hu => hall u (List.mem_cons_of_mem a hu))
      refine
        { builder := hrest.builder
          idxs := hfirst.idx :: hrest.idxs
          mono := monoExt_trans hfirst.mono hrest.mono
          len_idxs := by simp [hrest.len_idxs]
          get_all := fun q hq => by
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
            rcases hq with rfl | hqrest
            · exact hrest.mono _ _ hfirst.get_eq
            · exact hrest.get_all q hqrest
          len_eq := by rw [hrest.len_eq, hfirst.len_eq, List.length_cons, Nat.mul_succ]; omega }

private theorem zip_br_map_eq_ac0 {m : Nat} (idxs : List Nat) (ps : List (Fin m))
    (seq : List (AC0Sequent m)) (f : AC02Formula m → AC0Sequent m)
    (hl : idxs.length = ps.length)
    (hall : ∀ q ∈ idxs.zip (ps.map fun v => f (.var v)),
      ac0FregeGet seq q.1 = some q.2) :
    ∀ q ∈ idxs.zip (ps.map AC02Formula.var), ac0FregeGet seq q.1 = some (f q.2) := by
  intro q hq
  have hzip_map : idxs.zip (ps.map fun v => f (.var v)) =
      (idxs.zip (ps.map AC02Formula.var)).map fun p => (p.1, f p.2) := by
    clear * - hl
    induction idxs generalizing ps with
    | nil => cases ps with | nil => rfl | cons _ _ => simp at hl
    | cons ix ixs ih =>
      cases ps with
      | nil => simp at hl
      | cons a as =>
        simp only [List.map_cons, List.zip_cons_cons, List.cons.injEq]
        exact ⟨trivial, ih as (by simpa using hl)⟩
  exact hall _ (by rw [hzip_map, List.mem_map]; exact ⟨q, hq, rfl⟩)

private def derivePrefixOrRSubAC0 {m : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (fs : List (Fin m)) (Δ : List (AC02Formula m))
    (hnxΔ : Δ.all AC02Formula.hasNoXor = true) (hdΔ : ∀ φ ∈ Δ, φ.depth ≤ 2)
    (hsz : fs.length + AC02Formula.size.sumSize Δ + 8 ≤ maxSz) :
    ∀ (k : Nat) (rem : List (Fin m)),
      (∀ t (ht : t < rem.length),
        (fs.map AC02Formula.var).getD (k + t) (.const false) = .var (rem[t]'ht)) →
      k + rem.length ≤ fs.length →
      BrRes b (rem.map fun v => ⟨[.var v], .orList (fs.map AC02Formula.var) :: Δ⟩) (3 * rem.length)
  | _, [], _, _ =>
      { builder := b, idxs := [], mono := fun _ _ h => h, len_idxs := rfl,
        get_all := fun _ h => by simp at h, len_eq := rfl }
  | k, v :: vs, hmatch, hlen => by
      let F := AC02Formula.orList (fs.map AC02Formula.var)
      let V := AC02Formula.var v
      have hnxF : F.hasNoXor = true := by
        change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
      have hdF : F.depth ≤ 1 := by
        change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
      have hsF : F.size = 1 + fs.length := by
        change 1 + AC02Formula.size.sumSize _ = 1 + fs.length; rw [sumSize_varMap]
      have hget : (fs.map AC02Formula.var).getD k (.const false) = V := by
        have hm := hmatch 0 (by simp); rwa [Nat.add_zero] at hm
      have h1 := pushSt b (.ax V) rfl
        (seqDepth_le_of_all [V] [V] 2
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
        (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
              AC02Formula.size, V]; omega)
      have h2 := pushOrR h1.builder h1.idx k (fs.map AC02Formula.var) [V] []
        (by rw [List.length_map]; simp only [List.length_cons] at hlen; omega)
        (all_hasNoXor_of_varMap _) (by rw [hget]; exact h1.get_eq)
        (seqDepth_le_of_all [V] [F] 2
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
          (fun φ hφ => by
            rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_trans hdF (Nat.le_succ 1)))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, V]
            rw [sumSize_varMap]; omega)
      have h3 := pushStruct h2.builder h2.idx [V] [F] [V] (F :: Δ) h2.get_eq
        (fun x hx => hx) (fun x hx => by
          rcases List.mem_singleton.mp hx with rfl; exact List.mem_cons_self)
        rfl (by simp [hnxF, hnxΔ])
        (seqDepth_le_of_all [V] (F :: Δ) 2
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | hrest
            · exact Nat.le_trans hdF (Nat.le_succ 1)
            · exact hdΔ φ hrest))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, V]; omega)
      have hrec := derivePrefixOrRSubAC0 h3.builder fs Δ hnxΔ hdΔ hsz (k + 1) vs
        (fun t ht => by
          have hm := hmatch (t + 1) (by simp only [List.length_cons]; omega)
          have hidx : k + (t + 1) = k + 1 + t := by omega
          rw [hidx] at hm; exact hm)
        (by simp only [List.length_cons] at hlen; omega)
      refine
        { builder := hrec.builder
          idxs := h3.idx :: hrec.idxs
          mono := monoExt_trans h1.mono (monoExt_trans h2.mono (monoExt_trans h3.mono hrec.mono))
          len_idxs := by simp [hrec.len_idxs]
          get_all := fun q hq => by
            simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hq
            rcases hq with rfl | hqrest
            · exact hrec.mono _ _ h3.get_eq
            · exact hrec.get_all q hqrest
          len_eq := by rw [hrec.len_eq, h3.len_eq, h2.len_eq, h1.len_eq, List.length_cons,
            Nat.mul_succ]; omega }

private def castSubstDerivAC0 {m d B : Nat} {cnf : CNF m} {φ ψ : AC02Formula m} (h : φ = ψ)
    (res : { πc : AC0FregeDerivation cnf d ⟨[], [φ]⟩ // πc.symbolSize ≤ B }) :
    { πc : AC0FregeDerivation cnf d ⟨[], [ψ]⟩ // πc.symbolSize ≤ B } := by
  subst h; exact res

private def packTargetFromSub {m B : Nat} {cnf : CNF m} {maxSz : Nat}
    (b : AC0FregeBuilder cnf 2 maxSz) (i : Nat) (sub fs : List (AC02Formula m))
    (hi : ac0FregeGet (ac0FregeRun [] b.steps) i = some ⟨[], sub⟩)
    (hsub : ∀ φ ∈ sub, φ ∈ fs)
    (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1)
    (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (b.steps.length + 2 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } := by
  have h1 := pushStruct b i [] sub [] fs hi (fun _ h => by cases h) hsub rfl hnx
    (seqDepth_le_of_all [] fs 2 (fun _ h => by cases h)
      (fun φ hφ => Nat.le_trans (hd φ hφ) (Nat.le_succ 1)))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize]; omega)
  exact packOrFinish h1.builder h1.idx fs h1.get_eq hnx hd hsz (by rw [h1.len_eq]; omega)

private def deriveBotTarget {m B : Nat} {cnf : CNF m} {maxSz : Nat}
    (fs : List (AC02Formula m)) (hmem : AC02Formula.neg (.orList []) ∈ fs)
    (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1)
    (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (4 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } := by
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  have h1 := pushOrL b0 [] [] [] [] rfl rfl rfl (fun _ h => by cases h)
    (seqDepth_le_of_all [.orList []] [] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; change 1 ≤ 2; omega)
      (fun _ h => by cases h))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  have h2 := pushNegR h1.builder h1.idx (.orList []) [] [] h1.get_eq
    (seqDepth_le_of_all [] [.neg (.orList [])] 2 (fun _ h => by cases h)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; change 1 ≤ 2; omega))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size]; omega)
  exact packTargetFromSub h2.builder h2.idx [.neg (.orList [])] fs h2.get_eq
    (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hmem) hnx hd hsz
    (by rw [h2.len_eq, h1.len_eq]; dsimp only [b0, AC0FregeBuilder.empty, List.length_nil]; omega)

private def deriveTautTarget {m B : Nat} {cnf : CNF m} {maxSz : Nat}
    (x : Fin m) (fs : List (AC02Formula m))
    (hp : AC02Formula.var x ∈ fs) (hn : AC02Formula.neg (.var x) ∈ fs)
    (hnx : fs.all AC02Formula.hasNoXor = true)
    (hd : ∀ φ ∈ fs, φ.depth ≤ 1)
    (hsz : 3 * AC02Formula.size.sumSize fs + 6 ≤ maxSz)
    (hB : (4 + 2 * fs.length) * maxSz + 1 ≤ B) :
    { πc : AC0FregeDerivation cnf 2 ⟨[], [.orList fs]⟩ // πc.symbolSize ≤ B } := by
  let b0 := AC0FregeBuilder.empty cnf 2 maxSz
  let X := AC02Formula.var x
  have h1 := pushSt b0 (.ax X) rfl
    (seqDepth_le_of_all [X] [X] 2
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size, X]; omega)
  have h2 := pushNegR h1.builder h1.idx X [] [X] h1.get_eq
    (seqDepth_le_of_all [] [.neg X, X] 2 (fun _ h => by cases h)
      (fun φ hφ => by
        rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.zero_le 2
        rcases List.mem_singleton.mp h' with rfl; exact Nat.zero_le 2))
    (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X]; omega)
  exact packTargetFromSub h2.builder h2.idx [.neg X, X] fs h2.get_eq
    (fun φ hφ => by
      rcases List.mem_cons.mp hφ with rfl | h'; · exact hn
      rcases List.mem_singleton.mp h' with rfl; exact hp) hnx hd hsz
    (by rw [h2.len_eq, h1.len_eq]; dsimp only [b0, AC0FregeBuilder.empty, List.length_nil]; omega)

private def deriveRectStepDiag {n : Nat} (i : Fin (n + 1)) (k : Fin n)
    (c : Clause (genMatInvVars (n + 1) n))
    (hc : c ∈ xorProdStepClauses (genVarS i i k.succ) (genVarS i i k.castSucc)
      (genVarA i k) (genVarB k i)) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (rectPhpSubst n) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1 } := by
  let ps := (pigeonRowVars n i).take k.val
  let x := phpVar n i k
  let X := AC02Formula.var x
  let S := AC02Formula.orList (ps.map AC02Formula.var)
  let S' := AC02Formula.orList ((ps ++ [x]).map AC02Formula.var)
  let maxSz := 12 * (n + 1) + 40
  let B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1
  have hplen : ps.length ≤ n := by
    dsimp only [ps]; rw [List.length_take, pigeonRowVars_length]; exact Nat.min_le_right _ _
  have htake : (pigeonRowVars n i).take k.succ.val = ps ++ [x] := by
    simpa only [Fin.val_succ, ps, x] using pigeonRowVars_take_get i k.val k.isLt
  have hsS' : rectPhpSubst n (genVarS i i k.succ) = S' := by
    rw [rectPhpSubst_varS]; simp only [↓reduceIte, htake]; rfl
  have hsS : rectPhpSubst n (genVarS i i k.castSucc) = S := by
    rw [rectPhpSubst_varS]; simp only [↓reduceIte]; rfl
  have hsA : rectPhpSubst n (genVarA i k) = X := rectPhpSubst_varA n i k
  have hsB : rectPhpSubst n (genVarB k i) = X := rectPhpSubst_varB n k i
  have hnxS : S.hasNoXor = true := by
    change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
  have hnxS' : S'.hasNoXor = true := by
    change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
  have hdS : S.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
  have hdS' : S'.depth ≤ 1 := by
    change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
  have hszS : S.size = 1 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 1 + ps.length; rw [sumSize_varMap]
  have hszS' : S'.size = 2 + ps.length := by
    change 1 + AC02Formula.size.sumSize _ = 2 + ps.length
    rw [sumSize_varMap, List.length_append, List.length_singleton]; omega
  have hszX : X.size ≤ 2 := Nat.le_succ 1
  have hszNX : (AC02Formula.neg X).size ≤ 2 := Nat.le_refl 2
  have h4ok : ∀ (a0 a1 a2 a3 : AC02Formula ((n + 1) * n)),
      a0.hasNoXor = true → a1.hasNoXor = true → a2.hasNoXor = true → a3.hasNoXor = true →
      a0.depth ≤ 1 → a1.depth ≤ 1 → a2.depth ≤ 1 → a3.depth ≤ 1 →
      a0.size ≤ ps.length + 3 → a1.size ≤ ps.length + 3 → a2.size ≤ 2 → a3.size ≤ 2 →
      ([a0, a1, a2, a3].all AC02Formula.hasNoXor = true ∧
       (∀ φ ∈ [a0, a1, a2, a3], φ.depth ≤ 1) ∧
       3 * AC02Formula.size.sumSize [a0, a1, a2, a3] + 6 ≤ maxSz) := by
    intro a0 a1 a2 a3 nx0 nx1 nx2 nx3 d0 d1 d2 d3 s0 s1 s2 s3
    refine ⟨by simp [nx0, nx1, nx2, nx3], fun φ hφ => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> assumption
    · dsimp only [AC02Formula.size.sumSize, maxSz]; omega
  let vs' := genVarS i i k.succ
  let vs := genVarS i i k.castSucc
  let va := genVarA i k
  let vb := genVarB k i
  if h1 : c = [⟨vs', false⟩, ⟨vs, true⟩, ⟨va, true⟩, ⟨vb, true⟩] then
    have heq : .orList [.neg S', S, X, X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h1, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok (.neg S') S X X hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by dsimp only [AC02Formula.size]; omega) (by omega)
      hszX hszX
    let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
    let hL := derivePrefixOrRSubAC0 b0 ps [X] (by simp [X, AC02Formula.hasNoXor])
      (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
      (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]; omega) 0 ps
      (fun t ht => by
        rw [Nat.zero_add]; dsimp only [List.getD]
        rw [List.getElem?_map, List.getElem?_eq_getElem ht]; rfl)
      (by omega)
    have hLlen : hL.idxs.length = ps.length := by simpa using hL.len_idxs
    have hLvars := zip_br_map_eq_ac0 hL.idxs ps (ac0FregeRun [] hL.builder.steps)
      (fun φ => ⟨[φ], [S, X]⟩) hLlen hL.get_all
    let hx1 := pushSt hL.builder (.ax X) rfl
      (seqDepth_le_of_all [X] [X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size, X, maxSz]; omega)
    let hx2 := pushStruct hx1.builder hx1.idx [X] [X] [X] [S, X] hx1.get_eq (fun u hu => hu)
      (fun u hu => by rcases List.mem_singleton.mp hu with rfl; exact List.mem_cons_of_mem S List.mem_cons_self)
      rfl (by simp [hnxS, X, AC02Formula.hasNoXor])
      (seqDepth_le_of_all [X] [S, X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · omega
          rcases List.mem_singleton.mp h' with rfl; exact Nat.zero_le 2))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]; omega)
    have hzip : (hL.idxs ++ [hx2.idx]).zip ((ps ++ [x]).map AC02Formula.var) =
        (hL.idxs.zip (ps.map AC02Formula.var)) ++ [(hx2.idx, X)] := by
      rw [List.map_append, List.map_singleton]
      exact List.zip_append (by rw [hLlen, List.length_map])
    let hor := pushOrL hx2.builder (hL.idxs ++ [hx2.idx]) ((ps ++ [x]).map AC02Formula.var) [] [S, X]
      (by rw [List.length_append, List.length_singleton, hLlen, List.length_map,
            List.length_append, List.length_singleton])
      rfl (by simp [hnxS, X, AC02Formula.hasNoXor])
      (fun q hq => by
        rw [hzip, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq1 | rfl
        · exact hx2.mono _ _ (hx1.mono _ _ (hLvars q hq1))
        · exact hx2.get_eq)
      (seqDepth_le_of_all [S'] [S, X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; omega)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · omega
          rcases List.mem_singleton.mp h' with rfl; exact Nat.zero_le 2))
      (by change S'.size + 0 + (S.size + (X.size + 0)) + 1 ≤ maxSz
          have : X.size = 1 := rfl; dsimp only [maxSz]; omega)
    let hnr := pushNegR hor.builder hor.idx S' [] [S, X] hor.get_eq
      (seqDepth_le_of_all [] [.neg S', S, X] 2 (fun _ h => by cases h)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.le_trans hdS' (Nat.le_succ 1)
          rcases List.mem_cons.mp h' with rfl | h''; · exact Nat.le_trans hdS (Nat.le_succ 1)
          rcases List.mem_singleton.mp h'' with rfl; exact Nat.zero_le 2))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]; omega)
    exact castSubstDerivAC0 heq (packTargetFromSub hnr.builder hnr.idx [.neg S', S, X] [.neg S', S, X, X]
      hnr.get_eq (fun φ hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
        rcases hφ with rfl | rfl | rfl <;> simp) hnx4 hd4 hsz4
      (by rw [hnr.len_eq, hor.len_eq, hx2.len_eq, hx1.len_eq, hL.len_eq]
          dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
          simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h2 : c = [⟨vs', false⟩, ⟨vs, true⟩, ⟨va, true⟩, ⟨vb, false⟩] then
    have heq : .orList [.neg S', S, X, .neg X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h2, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok (.neg S') S X (.neg X) hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by dsimp only [AC02Formula.size]; omega) (by omega)
      hszX hszNX
    exact castSubstDerivAC0 heq (deriveTautTarget (maxSz := maxSz) (B := B) x [.neg S', S, X, .neg X]
      (by simp [X]) (by simp [X]) hnx4 hd4 hsz4
      (by dsimp only [B, maxSz]; simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h3 : c = [⟨vs', false⟩, ⟨vs, true⟩, ⟨va, false⟩, ⟨vb, true⟩] then
    have heq : .orList [.neg S', S, .neg X, X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h3, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok (.neg S') S (.neg X) X hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by dsimp only [AC02Formula.size]; omega) (by omega)
      hszNX hszX
    exact castSubstDerivAC0 heq (deriveTautTarget (maxSz := maxSz) (B := B) x [.neg S', S, .neg X, X]
      (by simp [X]) (by simp [X]) hnx4 hd4 hsz4
      (by dsimp only [B, maxSz]; simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h4 : c = [⟨vs', true⟩, ⟨vs, true⟩, ⟨va, false⟩, ⟨vb, false⟩] then
    have heq : .orList [S', S, .neg X, .neg X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h4, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok S' S (.neg X) (.neg X) hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by omega) (by omega) hszNX hszNX
    let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
    let hx := pushSt b0 (.ax X) rfl
      (seqDepth_le_of_all [X] [X] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
      (by dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
            AC02Formula.size, X, maxSz]; omega)
    have hget : ((ps ++ [x]).map AC02Formula.var).getD ps.length (.const false) = X := by
      dsimp only [List.getD]
      rw [List.getElem?_map, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero]; rfl
    let hor := pushOrR hx.builder hx.idx ps.length ((ps ++ [x]).map AC02Formula.var) [X] []
      (by rw [List.length_map, List.length_append, List.length_singleton]; omega)
      (all_hasNoXor_of_varMap _) (by rw [hget]; exact hx.get_eq)
      (seqDepth_le_of_all [X] [S'] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; omega))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]
          rw [sumSize_varMap, List.length_append, List.length_singleton]; omega)
    let hnr := pushNegR hor.builder hor.idx X [] [S'] hor.get_eq
      (seqDepth_le_of_all [] [.neg X, S'] 2 (fun _ h => by cases h)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.zero_le 2
          rcases List.mem_singleton.mp h' with rfl; omega))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]; omega)
    exact castSubstDerivAC0 heq (packTargetFromSub hnr.builder hnr.idx [.neg X, S'] [S', S, .neg X, .neg X]
      hnr.get_eq (fun φ hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
        rcases hφ with rfl | rfl <;> simp) hnx4 hd4 hsz4
      (by rw [hnr.len_eq, hor.len_eq, hx.len_eq]
          dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
          simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h5 : c = [⟨vs', true⟩, ⟨vs, false⟩, ⟨va, true⟩, ⟨vb, true⟩] then
    have heq : .orList [S', .neg S, X, X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h5, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok S' (.neg S) X X hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by omega) (by dsimp only [AC02Formula.size]; omega)
      hszX hszX
    let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
    let hbr := derivePrefixOrRSubAC0 b0 (ps ++ [x]) [] rfl (fun _ h => by cases h)
      (by dsimp only [AC02Formula.size.sumSize, maxSz]; rw [List.length_append, List.length_singleton]; omega)
      0 ps
      (fun t ht => by
        rw [Nat.zero_add]; dsimp only [List.getD]
        rw [List.getElem?_map, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]; rfl)
      (by rw [List.length_append, List.length_singleton]; omega)
    have hbr_len : hbr.idxs.length = ps.length := by simpa using hbr.len_idxs
    have hbr_vars := zip_br_map_eq_ac0 hbr.idxs ps (ac0FregeRun [] hbr.builder.steps)
      (fun φ => ⟨[φ], [S']⟩) hbr_len hbr.get_all
    let hor := pushOrL hbr.builder hbr.idxs (ps.map AC02Formula.var) [] [S']
      (by rw [hbr_len, List.length_map]) rfl (by simp [hnxS']) hbr_vars
      (seqDepth_le_of_all [S] [S'] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; omega)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; omega))
      (by change S.size + 0 + (S'.size + 0) + 1 ≤ maxSz; dsimp only [maxSz]; omega)
    let hnr := pushNegR hor.builder hor.idx S [] [S'] hor.get_eq
      (seqDepth_le_of_all [] [.neg S, S'] 2 (fun _ h => by cases h)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.le_trans hdS (Nat.le_succ 1)
          rcases List.mem_singleton.mp h' with rfl; omega))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, maxSz]; omega)
    exact castSubstDerivAC0 heq (packTargetFromSub hnr.builder hnr.idx [.neg S, S'] [S', .neg S, X, X]
      hnr.get_eq (fun φ hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
        rcases hφ with rfl | rfl <;> simp) hnx4 hd4 hsz4
      (by rw [hnr.len_eq, hor.len_eq, hbr.len_eq]
          dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
          simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h6 : c = [⟨vs', true⟩, ⟨vs, false⟩, ⟨va, true⟩, ⟨vb, false⟩] then
    have heq : .orList [S', .neg S, X, .neg X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h6, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok S' (.neg S) X (.neg X) hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by omega) (by dsimp only [AC02Formula.size]; omega)
      hszX hszNX
    exact castSubstDerivAC0 heq (deriveTautTarget (maxSz := maxSz) (B := B) x [S', .neg S, X, .neg X]
      (by simp [X]) (by simp [X]) hnx4 hd4 hsz4
      (by dsimp only [B, maxSz]; simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h7 : c = [⟨vs', true⟩, ⟨vs, false⟩, ⟨va, false⟩, ⟨vb, true⟩] then
    have heq : .orList [S', .neg S, .neg X, X] = substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h7, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok S' (.neg S) (.neg X) X hnxS' hnxS rfl rfl hdS' hdS
      (Nat.zero_le 1) (Nat.zero_le 1) (by omega) (by dsimp only [AC02Formula.size]; omega)
      hszNX hszX
    exact castSubstDerivAC0 heq (deriveTautTarget (maxSz := maxSz) (B := B) x [S', .neg S, .neg X, X]
      (by simp [X]) (by simp [X]) hnx4 hd4 hsz4
      (by dsimp only [B, maxSz]; simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else if h8 : c = [⟨vs', false⟩, ⟨vs, false⟩, ⟨va, false⟩, ⟨vb, false⟩] then
    have heq : .orList [.neg S', .neg S, .neg X, .neg X] =
        substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h8, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4ok (.neg S') (.neg S) (.neg X) (.neg X) hnxS' hnxS rfl rfl
      hdS' hdS (Nat.zero_le 1) (Nat.zero_le 1)
      (by dsimp only [AC02Formula.size]; omega) (by dsimp only [AC02Formula.size]; omega)
      hszNX hszNX
    have hpairs : ∀ a ∈ ps, [⟨a, false⟩, ⟨x, false⟩] ∈ fOntoPhpCNF n := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := mem_pigeonRowVars_take_lt i k.val ha
      exact pigeonFuncClause_mem_fOnto i r k hr
    let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
    let hbr := derivePrefixPairBranchesAC0 b0 x (by dsimp only [maxSz]; omega) ps hpairs
    have hbr_len : hbr.idxs.length = ps.length := by simpa using hbr.len_idxs
    have hbr_vars := zip_br_map_eq_ac0 hbr.idxs ps (ac0FregeRun [] hbr.builder.steps)
      (fun φ => ⟨[φ, X], []⟩) hbr_len hbr.get_all
    let hor := pushOrL hbr.builder hbr.idxs (ps.map AC02Formula.var) [X] []
      (by rw [hbr_len, List.length_map]) rfl rfl hbr_vars
      (seqDepth_le_of_all [S, X] [] 2
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · omega
          rcases List.mem_singleton.mp h' with rfl; exact Nat.zero_le 2)
        (fun _ h => by cases h))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, S, maxSz]
          rw [sumSize_varMap]; omega)
    let hn1 := pushNegR hor.builder hor.idx S [X] [] hor.get_eq
      (seqDepth_le_of_all [X] [.neg S] 2
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
        (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_trans hdS (Nat.le_succ 1)))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]; omega)
    let hn2 := pushNegR hn1.builder hn1.idx X [] [.neg S] hn1.get_eq
      (seqDepth_le_of_all [] [.neg X, .neg S] 2 (fun _ h => by cases h)
        (fun φ hφ => by
          rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.zero_le 2
          rcases List.mem_singleton.mp h' with rfl; exact Nat.le_trans hdS (Nat.le_succ 1)))
      (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, X, maxSz]; omega)
    exact castSubstDerivAC0 heq (packTargetFromSub hn2.builder hn2.idx [.neg X, .neg S]
      [.neg S', .neg S, .neg X, .neg X] hn2.get_eq
      (fun φ hφ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
        rcases hφ with rfl | rfl <;> simp) hnx4 hd4 hsz4
      (by rw [hn2.len_eq, hn1.len_eq, hor.len_eq, hbr.len_eq]
          dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
          simp only [List.length_cons, List.length_nil]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else
    exact False.elim (by
      simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1 rfl
      · exact h2 rfl
      · exact h3 rfl
      · exact h4 rfl
      · exact h5 rfl
      · exact h6 rfl
      · exact h7 rfl
      · exact h8 rfl)

private def deriveRectStepOffDiag {n : Nat} (i j : Fin (n + 1)) (hij : i ≠ j) (k : Fin n)
    (c : Clause (genMatInvVars (n + 1) n))
    (hc : c ∈ xorProdStepClauses (genVarS i j k.succ) (genVarS i j k.castSucc)
      (genVarA i k) (genVarB k j)) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (rectPhpSubst n) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1 } := by
  let Bot : AC02Formula ((n + 1) * n) := .orList []
  let A := AC02Formula.var (phpVar n i k)
  let Bv := AC02Formula.var (phpVar n j k)
  let maxSz := 12 * (n + 1) + 40
  let B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1
  have hsS' : rectPhpSubst n (genVarS i j k.succ) = Bot := by
    rw [rectPhpSubst_varS]; simp only [hij, ↓reduceIte]; rfl
  have hsS : rectPhpSubst n (genVarS i j k.castSucc) = Bot := by
    rw [rectPhpSubst_varS]; simp only [hij, ↓reduceIte]; rfl
  have hsA : rectPhpSubst n (genVarA i k) = A := rectPhpSubst_varA n i k
  have hsB : rectPhpSubst n (genVarB k j) = Bv := rectPhpSubst_varB n k j
  let vs' := genVarS i j k.succ
  let vs := genVarS i j k.castSucc
  let va := genVarA i k
  let vb := genVarB k j
  have h4bot : ∀ (a0 a1 a2 a3 : AC02Formula ((n + 1) * n)),
      a0.hasNoXor = true → a1.hasNoXor = true → a2.hasNoXor = true → a3.hasNoXor = true →
      a0.depth ≤ 1 → a1.depth ≤ 1 → a2.depth ≤ 1 → a3.depth ≤ 1 →
      a0.size ≤ 2 → a1.size ≤ 2 → a2.size ≤ 2 → a3.size ≤ 2 →
      ([a0, a1, a2, a3].all AC02Formula.hasNoXor = true ∧
       (∀ φ ∈ [a0, a1, a2, a3], φ.depth ≤ 1) ∧
       3 * AC02Formula.size.sumSize [a0, a1, a2, a3] + 6 ≤ maxSz) := by
    intro a0 a1 a2 a3 nx0 nx1 nx2 nx3 d0 d1 d2 d3 s0 s1 s2 s3
    refine ⟨by simp [nx0, nx1, nx2, nx3], fun φ hφ => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
      rcases hφ with rfl | rfl | rfl | rfl <;> assumption
    · dsimp only [AC02Formula.size.sumSize, maxSz]; omega
  if h4 : c = [⟨vs', true⟩, ⟨vs, true⟩, ⟨va, false⟩, ⟨vb, false⟩] then
    have heq : .orList [Bot, Bot, .neg A, .neg Bv] =
        substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
      rw [h4, substAC02_clauseToAC02]; dsimp only [vs', vs, va, vb]
      simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte,
        hsS', hsS, hsA, hsB]
    obtain ⟨hnx4, hd4, hsz4⟩ := h4bot Bot Bot (.neg A) (.neg Bv) rfl rfl rfl rfl
      (Nat.le_refl 1) (Nat.le_refl 1) (Nat.zero_le 1) (Nat.zero_le 1)
      (Nat.le_succ 1) (Nat.le_succ 1) (Nat.le_refl 2) (Nat.le_refl 2)
    let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
    if hlt : i.val < j.val then
      let hp := deriveNegPairAC0 b0 (phpVar n i k) (phpVar n j k)
        (phpInjectivityClause_mem_fOnto i j k hlt) (by dsimp only [maxSz]; omega)
      let hn1 := pushNegR hp.builder hp.idx A [Bv] [] hp.get_eq
        (seqDepth_le_of_all [Bv] [.neg A] 2
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, Bv, maxSz]; omega)
      let hn2 := pushNegR hn1.builder hn1.idx Bv [] [.neg A] hn1.get_eq
        (seqDepth_le_of_all [] [.neg Bv, .neg A] 2 (fun _ h => by cases h)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.zero_le 2
            rcases List.mem_singleton.mp h' with rfl; exact Nat.zero_le 2))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, Bv, maxSz]; omega)
      exact castSubstDerivAC0 heq (packTargetFromSub hn2.builder hn2.idx [.neg Bv, .neg A]
        [Bot, Bot, .neg A, .neg Bv] hn2.get_eq
        (fun φ hφ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
          rcases hφ with rfl | rfl <;> simp) hnx4 hd4 hsz4
        (by rw [hn2.len_eq, hn1.len_eq, hp.len_eq]
            dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
            simp only [List.length_cons, List.length_nil]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
    else
      have hgt : j.val < i.val := by
        have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
        omega
      let hp := deriveNegPairAC0 b0 (phpVar n j k) (phpVar n i k)
        (phpInjectivityClause_mem_fOnto j i k hgt) (by dsimp only [maxSz]; omega)
      let hn1 := pushNegR hp.builder hp.idx Bv [A] [] hp.get_eq
        (seqDepth_le_of_all [A] [.neg Bv] 2
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2)
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.zero_le 2))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, Bv, maxSz]; omega)
      let hn2 := pushNegR hn1.builder hn1.idx A [] [.neg Bv] hn1.get_eq
        (seqDepth_le_of_all [] [.neg A, .neg Bv] 2 (fun _ h => by cases h)
          (fun φ hφ => by
            rcases List.mem_cons.mp hφ with rfl | h'; · exact Nat.zero_le 2
            rcases List.mem_singleton.mp h' with rfl; exact Nat.zero_le 2))
        (by dsimp only [AC0Sequent.size, AC02Formula.size.sumSize, AC02Formula.size, A, Bv, maxSz]; omega)
      exact castSubstDerivAC0 heq (packTargetFromSub hn2.builder hn2.idx [.neg A, .neg Bv]
        [Bot, Bot, .neg A, .neg Bv] hn2.get_eq
        (fun φ hφ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ ⊢
          rcases hφ with rfl | rfl <;> simp) hnx4 hd4 hsz4
        (by rw [hn2.len_eq, hn1.len_eq, hp.len_eq]
            dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
            simp only [List.length_cons, List.length_nil]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  else
    have hmemBot : AC02Formula.neg (.orList []) ∈ c.map (substLit (rectPhpSubst n)) := by
      simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [substLit, hsS', Bot]
      · simp [substLit, hsS', Bot]
      · simp [substLit, hsS', Bot]
      · exact absurd rfl h4
      · simp [substLit, hsS, Bot]
      · simp [substLit, hsS, Bot]
      · simp [substLit, hsS, Bot]
      · simp [substLit, hsS', Bot]
    have hlen4 : (c.map (substLit (rectPhpSubst n))).length = 4 := by
      rw [List.length_map]; exact (xorProdStepClauses_len_width _ _ _ _).2 c hc
    have hnxL : (c.map (substLit (rectPhpSubst n))).all AC02Formula.hasNoXor = true := by
      rw [List.all_eq_true]; intro φ hφ
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
      dsimp only [substLit]; split_ifs
      · exact rectPhpSubst_hasNoXor n l.var
      · exact rectPhpSubst_hasNoXor n l.var
    have hdL : ∀ φ ∈ c.map (substLit (rectPhpSubst n)), φ.depth ≤ 1 := by
      intro φ hφ; obtain ⟨l, _, rfl⟩ := List.mem_map.mp hφ
      dsimp only [substLit]; split_ifs
      · exact rectPhpSubst_depth_le n l.var
      · exact rectPhpSubst_depth_le n l.var
    have hszL : 3 * AC02Formula.size.sumSize (c.map (substLit (rectPhpSubst n))) + 6 ≤ maxSz := by
      have hsum : AC02Formula.size.sumSize (c.map (substLit (rectPhpSubst n))) ≤ 8 := by
        simp only [xorProdStepClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [substLit, hsS', hsS, hsA, hsB, Bot, A, Bv, AC02Formula.size.sumSize,
            AC02Formula.size]
      dsimp only [maxSz]; omega
    exact castSubstDerivAC0 (substAC02_clauseToAC02 (rectPhpSubst n) c).symm
      (deriveBotTarget (maxSz := maxSz) (B := B) (c.map (substLit (rectPhpSubst n)))
        hmemBot hnxL hdL hszL
        (by rw [hlen4]; dsimp only [B, maxSz]
            exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))

/-- Every substituted clause of `rectMatInvF2CNF n` under `rectPhpSubst n` is derivable from
`fOntoPhpCNF n` in depth `≤ 2` and symbol size `≤ (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1`. -/
def rectMatInv_hyps_derived (n : Nat) (c : Clause (genMatInvVars (n + 1) n))
    (hc : c ∈ rectMatInvF2CNF n) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (rectPhpSubst n) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1 } := by
  let maxSz := 12 * (n + 1) + 40
  let B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1
  cases classifyGenMatInvClause c hc with
  | init i j =>
      have hs0 : rectPhpSubst n (genVarS i j ⟨0, Nat.zero_lt_succ n⟩) = .orList [] := by
        rw [rectPhpSubst_varS]; split_ifs <;> simp
      have heq : .orList [.neg (.orList [])] =
          substAC02 (rectPhpSubst n) (clauseToAC02 [⟨genVarS i j ⟨0, Nat.zero_lt_succ n⟩, false⟩]) := by
        rw [substAC02_clauseToAC02]
        simp only [List.map_cons, List.map_nil, substLit, Bool.false_eq_true, ↓reduceIte, hs0]
      exact castSubstDerivAC0 heq
        (deriveBotTarget (maxSz := maxSz) (B := B) [.neg (.orList [])] List.mem_cons_self
          rfl (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_refl 1)
          (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size, maxSz]; omega)
          (by dsimp only [B, maxSz]; simp only [List.length_cons, List.length_nil]
              exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  | last i j =>
      by_cases hij : i = j
      · subst hij
        let F := AC02Formula.orList ((pigeonRowVars n i).map AC02Formula.var)
        have hsL : rectPhpSubst n (genVarS i i (Fin.last n)) = F := by
          rw [rectPhpSubst_varS]; simp only [↓reduceIte, Fin.last]
          dsimp only [F]; rw [List.take_of_length_le (by rw [pigeonRowVars_length])]
        have heq : .orList [F] =
            substAC02 (rectPhpSubst n) (clauseToAC02 [⟨genVarS i i (Fin.last n), decide (i = i)⟩]) := by
          rw [substAC02_clauseToAC02]
          simp only [List.map_cons, List.map_nil, substLit, decide_true, ↓reduceIte, hsL]
        have htot_eq : clauseToAC02 (phpTotalityClause n i) = F := by
          dsimp only [clauseToAC02, phpTotalityClause, pigeonRowVars, F]
          congr 1; rw [List.map_map, List.map_map]; rfl
        have hnxF : F.hasNoXor = true := by
          change AC02Formula.hasNoXor.allNoXor _ = true; exact allNoXor_varMap _
        have hdF : F.depth ≤ 1 := by
          change 1 + AC02Formula.depth.maxDepth _ ≤ 1; rw [maxDepth_varMap]
        have hszF : F.size = 1 + n := by
          change 1 + AC02Formula.size.sumSize _ = 1 + n
          rw [sumSize_varMap, pigeonRowVars_length]
        let b0 := AC0FregeBuilder.empty (fOntoPhpCNF n) 2 maxSz
        let h1 := pushSt b0 (.hyp (phpTotalityClause n i))
          (decide_eq_true (phpTotalityClause_mem_fOnto i))
          (by dsimp only [AC0FregeStep.sequent]; rw [htot_eq]
              exact seqDepth_le_of_all [] [F] 2 (fun _ h => by cases h)
                (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; omega))
          (by dsimp only [AC0FregeStep.sequent]; rw [htot_eq]
              change 0 + (F.size + 0) + 1 ≤ maxSz; dsimp only [maxSz]; omega)
        have h1' : ac0FregeGet (ac0FregeRun [] h1.builder.steps) h1.idx = some ⟨[], [F]⟩ := by
          have hg := h1.get_eq; dsimp only [AC0FregeStep.sequent] at hg; rwa [← htot_eq]
        exact castSubstDerivAC0 heq (packOrFinish h1.builder h1.idx [F] h1'
          (by simp [hnxF])
          (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact hdF)
          (by dsimp only [AC02Formula.size.sumSize, maxSz]; omega)
          (by rw [h1.len_eq]; dsimp only [b0, AC0FregeBuilder.empty, List.length_nil, B, maxSz]
              simp only [List.length_cons, List.length_nil]
              exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
      · have hsL : rectPhpSubst n (genVarS i j (Fin.last n)) = .orList [] := by
          rw [rectPhpSubst_varS]; simp only [hij, ↓reduceIte]
        have heq : .orList [.neg (.orList [])] =
            substAC02 (rectPhpSubst n) (clauseToAC02 [⟨genVarS i j (Fin.last n), decide (i = j)⟩]) := by
          rw [substAC02_clauseToAC02]
          simp only [List.map_cons, List.map_nil, substLit, hij, decide_false,
            Bool.false_eq_true, ↓reduceIte, hsL]
        exact castSubstDerivAC0 heq
          (deriveBotTarget (maxSz := maxSz) (B := B) [.neg (.orList [])] List.mem_cons_self
            rfl (fun φ hφ => by rcases List.mem_singleton.mp hφ with rfl; exact Nat.le_refl 1)
            (by dsimp only [AC02Formula.size.sumSize, AC02Formula.size, maxSz]; omega)
            (by dsimp only [B, maxSz]; simp only [List.length_cons, List.length_nil]
                exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1))
  | step i j k hc0 =>
      by_cases hij : i = j
      · subst hij; exact deriveRectStepDiag i k _ hc0
      · exact deriveRectStepOffDiag i j hij k _ hc0

private theorem eight_sq_le_two_pow : ∀ u : Nat, 10 ≤ u → 8 * u ^ 2 ≤ 2 ^ u
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h => by omega
  | 10, _ => by decide
  | u + 11, _ => by
      have ih := eight_sq_le_two_pow (u + 10) (by omega)
      have hsq1 : (u + 11) ^ 2 = (u + 10) ^ 2 + 2 * (u + 10) + 1 := by ring
      have hsq2 : 16 * (u + 10) + 8 ≤ 8 * (u + 10) ^ 2 := by
        rw [Nat.pow_two]
        have hm : 10 * (u + 10) ≤ (u + 10) * (u + 10) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [Nat.pow_succ 2 (u + 10)]
      omega

private theorem exp_absorb_poly_factor (E₀ E n K deg S : Nat)
    (hE₀ : 25 ≤ E₀) (hEeq : E = 5 * E₀) (hdeg : deg ≤ 4) (hK : K ≤ 1024)
    (hn : (200 * E₀ ^ 2) ^ E ≤ n)
    (hlb : 2 ^ (natRoot E₀ n) ≤ S * (K * (n + 2) ^ deg)) :
    4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ S := by
  have hE₀pos : 1 ≤ E₀ := by omega
  have hEpos : 1 ≤ E := by omega
  let m₂ := natRoot E n
  let m₁ := natRoot E₀ n
  have hm2_ge : 200 * E₀ ^ 2 ≤ m₂ := natRoot_ge_of_pow_le hEpos hn
  have hm2_4 : 4 ≤ m₂ := by
    have h1 : 1 ≤ E₀ ^ 2 := Nat.pow_pos hE₀pos
    omega
  have hm2_pow : m₂ ^ E ≤ n := natRoot_pow_le E n hEpos
  have hm1_pow5 : m₂ ^ 5 ≤ m₁ := by
    refine natRoot_ge_of_pow_le hE₀pos ?_
    rw [← Nat.pow_mul, ← hEeq]; exact hm2_pow
  have hm1_ge_m2 : 2 * m₂ ≤ m₁ := by
    have h2 : 2 ≤ m₂ ^ 4 := by
      calc 2 ≤ 4 ^ 4 := by decide
        _ ≤ m₂ ^ 4 := Nat.pow_le_pow_left hm2_4 4
    have hm2_5 : m₂ ^ 5 = m₂ ^ 4 * m₂ := by rw [Nat.pow_succ]
    have hmul : 2 * m₂ ≤ m₂ ^ 4 * m₂ := Nat.mul_le_mul_right m₂ h2
    omega
  have hm1_ge : 200 * E₀ ^ 2 ≤ m₁ := by omega
  have hn_lt : n < (m₁ + 1) ^ E₀ := lt_succ_natRoot_pow E₀ n hE₀pos
  let u := m₁ / (16 * E₀)
  have hu_ge : 2 * E₀ + 20 ≤ u := by
    have hE₀sq : 25 * E₀ ≤ E₀ ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right E₀ hE₀
    have hprod : 16 * E₀ * (2 * E₀ + 20) ≤ 200 * E₀ ^ 2 := by
      have hlin : 16 * E₀ * (2 * E₀ + 20) = 32 * E₀ ^ 2 + 320 * E₀ := by rw [Nat.pow_two]; ring
      have h13 : 320 * E₀ ≤ 168 * E₀ ^ 2 := by
        calc 320 * E₀ ≤ 168 * (25 * E₀) := by omega
          _ ≤ 168 * E₀ ^ 2 := Nat.mul_le_mul_left 168 hE₀sq
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans hprod hm1_ge)
  have hu10 : 10 ≤ u := by omega
  have hm1_mod : m₁ < 16 * E₀ * (u + 1) := by
    have hdiv := Nat.div_add_mod m₁ (16 * E₀)
    have hmod := Nat.mod_lt m₁ (by omega : 0 < 16 * E₀)
    have hu_def : u = m₁ / (16 * E₀) := rfl
    rw [← hu_def] at hdiv
    have hmul : 16 * E₀ * (u + 1) = 16 * E₀ * u + 16 * E₀ := by ring
    omega
  have hm1_bound : m₁ + 2 ≤ 2 ^ u := by
    have h1 : m₁ + 2 ≤ 8 * u ^ 2 := by
      have hm1_step : 16 * E₀ * (u + 1) + 2 ≤ 16 * E₀ * (2 * u) := by
        have hstep : u + 1 + 1 ≤ 2 * u := by omega
        have hmul_step := Nat.mul_le_mul_left (16 * E₀) hstep
        have hrew : 16 * E₀ * (u + 1 + 1) = 16 * E₀ * (u + 1) + 16 * E₀ := by ring
        omega
      have hmul1 : 16 * E₀ * (2 * u) ≤ 16 * (u / 4) * (2 * u) := by
        have hE : 4 * E₀ ≤ u := by
          have hE₀sq : 25 * E₀ ≤ E₀ ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right E₀ hE₀
          have hprod : 16 * E₀ * (4 * E₀) ≤ 200 * E₀ ^ 2 := by
            have hlin : 16 * E₀ * (4 * E₀) = 64 * E₀ ^ 2 := by rw [Nat.pow_two]; ring
            omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr
            (by rw [Nat.mul_comm]; exact Nat.le_trans hprod hm1_ge)
        exact Nat.mul_le_mul_right (2 * u) (Nat.mul_le_mul_left 16 (by omega))
      have hmul2 : 16 * (u / 4) * (2 * u) ≤ 8 * u ^ 2 := by
        have h4u : 4 * (u / 4) ≤ u := by omega
        calc 16 * (u / 4) * (2 * u) = 8 * (4 * (u / 4)) * u := by ring
          _ ≤ 8 * u * u := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 8 h4u)
          _ = 8 * u ^ 2 := by ring
      omega
    exact Nat.le_trans h1 (eight_sq_le_two_pow u hu10)
  have hfac_le : K * (n + 2) ^ deg ≤ 2 ^ (m₁ / 2) := by
    have hn2_le : n + 2 ≤ (m₁ + 2) ^ E₀ := by
      have hbase : ∀ k a : Nat, 1 ≤ a → a ^ k + k ≤ (a + 1) ^ k := by
        intro k a ha
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [Nat.pow_succ, Nat.pow_succ]
            have hge1 : 1 ≤ (a + 1) ^ k := Nat.pow_pos (by omega)
            have hdist : (a ^ k + k) * a = a ^ k * a + k * a := by ring
            have hka : k ≤ k * a := Nat.le_mul_of_pos_right k ha
            have hm := Nat.mul_le_mul_right a ihk
            have hstep : (a + 1) ^ k * (a + 1) = (a + 1) ^ k * a + (a + 1) ^ k := by ring
            omega
      have hbi := hbase E₀ (m₁ + 1) (by omega)
      have h2eq : m₁ + 1 + 1 = m₁ + 2 := rfl
      rw [h2eq] at hbi
      omega
    have hnpow : (n + 2) ^ deg ≤ (m₁ + 2) ^ (4 * E₀) := by
      calc (n + 2) ^ deg
          ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) hdeg
        _ ≤ ((m₁ + 2) ^ E₀) ^ 4 := Nat.pow_le_pow_left hn2_le 4
        _ = (m₁ + 2) ^ (E₀ * 4) := (Nat.pow_mul _ _ _).symm
        _ = (m₁ + 2) ^ (4 * E₀) := by rw [Nat.mul_comm]
    have hpow_le : (m₁ + 2) ^ (4 * E₀) ≤ 2 ^ (4 * E₀ * u) := by
      calc (m₁ + 2) ^ (4 * E₀) ≤ (2 ^ u) ^ (4 * E₀) := Nat.pow_le_pow_left hm1_bound _
        _ = 2 ^ (u * (4 * E₀)) := (Nat.pow_mul 2 u (4 * E₀)).symm
        _ = 2 ^ (4 * E₀ * u) := by rw [Nat.mul_comm]
    have hmulK : K * (n + 2) ^ deg ≤ 2 ^ (10 + 4 * E₀ * u) := by
      have h10 : K ≤ 2 ^ 10 := by change K ≤ 1024; exact hK
      rw [Nat.pow_add]
      exact Nat.mul_le_mul h10 (Nat.le_trans hnpow hpow_le)
    have hexp : 10 + 4 * E₀ * u ≤ m₁ / 2 := by
      have h16 : 16 * E₀ * u ≤ m₁ := Nat.mul_div_le m₁ (16 * E₀)
      have hEu : 10 ≤ E₀ * u := Nat.le_trans hu10 (Nat.le_mul_of_pos_left u hE₀pos)
      have h2x_eq : (10 + 4 * E₀ * u) * 2 = 20 + 8 * E₀ * u := by ring
      have h2x : (10 + 4 * E₀ * u) * 2 ≤ m₁ := by
        have h816 : 8 * E₀ * u + 8 * E₀ * u = 16 * E₀ * u := by ring
        have h8e : 8 * E₀ * u = 8 * (E₀ * u) := by ring
        omega
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr h2x
    exact Nat.le_trans hmulK (Nat.pow_le_pow_right (by omega) hexp)
  have hmul_lb : 2 ^ m₂ * (K * (n + 2) ^ deg) ≤ S * (K * (n + 2) ^ deg) := by
    have h2prod : 2 ^ m₂ * (K * (n + 2) ^ deg) ≤ 2 ^ m₁ := by
      calc 2 ^ m₂ * (K * (n + 2) ^ deg)
          ≤ 2 ^ m₂ * 2 ^ (m₁ / 2) := Nat.mul_le_mul_left _ hfac_le
        _ = 2 ^ (m₂ + m₁ / 2) := (Nat.pow_add 2 m₂ (m₁ / 2)).symm
        _ ≤ 2 ^ m₁ := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.le_trans h2prod hlb
  by_cases hK0 : K = 0
  · subst hK0; simp only [Nat.zero_mul] at hlb
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hlb))
  · have hpos : 0 < K * (n + 2) ^ deg := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact ⟨hm2_4, Nat.le_of_mul_le_mul_right hmul_lb hpos⟩

/-- **Unconditional Exponential `AC⁰`-Frege Lower Bound on `rectMatInvF2CNF n`:**
For every constant depth `d`, setting `E₀ := 5 ^ (d + 4)`, `E := 5 ^ (d + 5)`, and
`N₀ := (200 * E₀ ^ 2) ^ E`, every depth-`d` `AC⁰`-Frege refutation of `rectMatInvF2CNF n`
(`n ≥ N₀`) has symbol size at least `2 ^ (natRoot E n)`. -/
theorem ac0Frege_rectMatInv_exponential_lower_bound (d : Nat) :
    let E₀ := 5 ^ (d + 4)
    let E := 5 ^ (d + 5)
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (rectMatInvF2CNF n) d),
      4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize := by
  intro E₀ E N₀ n hn π
  have hE₀25 : 25 ≤ E₀ := by
    dsimp only [E₀]; calc 25 = 5 ^ 2 := rfl
      _ ≤ 5 ^ (d + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have hEeq : E = 5 * E₀ := by dsimp only [E, E₀]; rw [Nat.mul_comm, ← Nat.pow_succ]
  let B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1
  obtain ⟨π', hsz'⟩ := ac0Frege_cnf_pullback (d := d) (d₀ := 1) (s₀ := n + 2) (d_hyp := 2) (B := B)
    (rectPhpSubst n) (rectPhpSubst_hasNoXor n) (rectPhpSubst_depth_le n)
    (by omega) (rectPhpSubst_size_le n) (by dsimp only [B]; omega) (rectMatInv_hyps_derived n) π
  let π'' : AC0FregeRefutation (fOntoPhpCNF n) (d + 2) :=
    { steps := π'.steps
      valid := π'.valid
      nonempty := π'.nonempty
      last_eq := π'.last_eq
      depth_le := Nat.le_trans π'.depth_le (by omega)
      no_xor := π'.no_xor }
  have hB_le : max (n + 2) B ≤ 1024 * (n + 2) ^ 2 := by
    have h1 : 15 * (n + 1) + 31 ≤ 32 * (n + 2) := by omega
    have h2 : 12 * (n + 1) + 40 ≤ 32 * (n + 2) := by omega
    have hm : B ≤ 1024 * (n + 2) ^ 2 := by
      have hmul := Nat.mul_le_mul h1 h2
      have hstep : B ≤ (15 * (n + 1) + 31) * (12 * (n + 1) + 40) := by
        dsimp only [B]
        have hadd : (15 * (n + 1) + 31) * (12 * (n + 1) + 40) =
            (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + (12 * (n + 1) + 40) := by ring
        omega
      have hrew : 32 * (n + 2) * (32 * (n + 2)) = 1024 * (n + 2) ^ 2 := by ring
      omega
    have hs : n + 2 ≤ 1024 * (n + 2) ^ 2 := by
      rw [Nat.pow_two]
      have hmul := Nat.mul_le_mul_left (n + 2) (show 1 ≤ n + 2 by omega)
      omega
    exact Nat.max_le.mpr ⟨hs, hm⟩
  have hE₀pos : 1 ≤ E₀ := by omega
  have hEpos : 1 ≤ E := by omega
  have hm2_ge : 200 * E₀ ^ 2 ≤ natRoot E n := natRoot_ge_of_pow_le hEpos hn
  have hm2_4 : 4 ≤ natRoot E n := by have : 1 ≤ E₀ ^ 2 := Nat.pow_pos hE₀pos; omega
  have hm1_ge : 4 ≤ natRoot E₀ n := by
    have hm2_pow := natRoot_pow_le E n hEpos
    have hpow5 : (natRoot E n) ^ 5 ≤ natRoot E₀ n := by
      refine natRoot_ge_of_pow_le hE₀pos ?_
      rw [← Nat.pow_mul, ← hEeq]; exact hm2_pow
    have hle : natRoot E n ≤ (natRoot E n) ^ 5 :=
      Nat.le_trans (by omega) (Nat.le_self_pow (by decide : 5 ≠ 0) _)
    omega
  have hlb0 : 2 ^ (natRoot E₀ n) ≤ π''.symbolSize :=
    ac0Frege_fOntoPhp_exp_lower_bound_of_pow (d + 2) n (natRoot E₀ n) hm1_ge
      (natRoot_pow_le E₀ n hE₀pos) π''
  have hlb : 2 ^ (natRoot E₀ n) ≤ π.symbolSize * (1024 * (n + 2) ^ 2) := by
    have hsym : π''.symbolSize ≤ π.symbolSize * (1024 * (n + 2) ^ 2) :=
      Nat.le_trans hsz' (Nat.mul_le_mul_left π.symbolSize hB_le)
    exact Nat.le_trans hlb0 hsym
  exact exp_absorb_poly_factor E₀ E n 1024 2 π.symbolSize hE₀25 hEeq (by omega) (Nat.le_refl _) hn hlb

/-- **Unconditional Exponential `DAGRes` Lower Bound on `rectMatInvF2CNF n`:**
Compiling `DAGResProof (rectMatInvF2CNF n)` into depth-`1` `AC⁰`-Frege via
`dagRes_to_ac0Frege_depth1` and applying `ac0Frege_rectMatInv_exponential_lower_bound 1` yields an
unconditional `2 ^ (natRoot (5 ^ 7) n)` lower bound on DAG Resolution size. -/
theorem dagRes_rectMatInv_exponential_lower_bound :
    let E₀ := 5 ^ 6
    let E := 5 ^ 7
    let N₀ := (200 * E₀ ^ 2) ^ E
    ∀ (n : Nat), N₀ ≤ n → ∀ (π : DAGResProof (rectMatInvF2CNF n)),
      4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.size := by
  intro E₀ E N₀ n hn π
  have hE₀25 : 25 ≤ E₀ := by decide
  have hEeq : E = 5 * E₀ := by decide
  have hE₀pos : 1 ≤ E₀ := by decide
  have hEpos : 1 ≤ E := by decide
  let ⟨π1, hπ1⟩ := dagRes_to_ac0Frege_depth1 π 4
    (fun c hc => (genMatInvF2CNF_len_width (n + 1) n).2 c hc)
  have hN1 : (200 * (5 ^ 5) ^ 2) ^ E₀ ≤ n := by
    have hm2_ge : 200 * E₀ ^ 2 ≤ natRoot E n := natRoot_ge_of_pow_le hEpos hn
    have hpow := natRoot_pow_le E n hEpos
    have hbase : 200 * (5 ^ 5) ^ 2 ≤ 200 * E₀ ^ 2 := by decide
    have hexp : E₀ ≤ E := by decide
    calc (200 * (5 ^ 5) ^ 2) ^ E₀
        ≤ (200 * E₀ ^ 2) ^ E₀ := Nat.pow_le_pow_left hbase _
      _ ≤ (200 * E₀ ^ 2) ^ E := Nat.pow_le_pow_right (by decide) hexp
      _ ≤ n := hn
  have hlb1 := (ac0Frege_rectMatInv_exponential_lower_bound 1 n hN1 π1).2
  have hvar_le : genMatInvVars (n + 1) n ≤ 3 * (n + 2) ^ 3 := by
    dsimp only [genMatInvVars]
    have h1 : n + 1 ≤ n + 2 := by omega
    have h0 : n ≤ n + 2 := by omega
    have h3 : 1 ≤ n + 2 := by omega
    have p1 : (n + 1) * n ≤ (n + 2) ^ 3 := by
      calc (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul h1 h0
        _ = (n + 2) ^ 2 * 1 := by ring
        _ ≤ (n + 2) ^ 2 * (n + 2) := Nat.mul_le_mul_left _ h3
        _ = (n + 2) ^ 3 := by ring
    have p2 : n * (n + 1) ≤ (n + 2) ^ 3 := by rw [Nat.mul_comm]; exact p1
    have p3 : ((n + 1) * (n + 1)) * (n + 1) ≤ (n + 2) ^ 3 := by
      calc ((n + 1) * (n + 1)) * (n + 1)
          ≤ ((n + 2) * (n + 2)) * (n + 2) := Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1
        _ = (n + 2) ^ 3 := by ring
    omega
  have hpos_pi : 1 ≤ π.size := List.length_pos_of_ne_nil π.nonempty
  have hsz_poly : π1.symbolSize ≤ π.size * (512 * (n + 2) ^ 3) := by
    have h17 : π.size * (3 * 4 + 4) + 1 ≤ 17 * π.size := by omega
    have hlin : 2 * genMatInvVars (n + 1) n + 2 * 4 + 5 ≤ 19 * (n + 2) ^ 3 := by
      have h13 : 13 ≤ 13 * (n + 2) ^ 3 := by
        have : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow 3 (n + 2) (by omega); omega
      omega
    have hmul : (π.size * (3 * 4 + 4) + 1) * (2 * genMatInvVars (n + 1) n + 2 * 4 + 5) ≤
        (17 * π.size) * (19 * (n + 2) ^ 3) := Nat.mul_le_mul h17 hlin
    have h1 : 1 ≤ π.size * (n + 2) ^ 3 := Nat.mul_pos hpos_pi (Nat.pow_pos (by omega))
    have hrew : (17 * π.size) * (19 * (n + 2) ^ 3) = 323 * (π.size * (n + 2) ^ 3) := by ring
    have hrew2 : π.size * (512 * (n + 2) ^ 3) = 512 * (π.size * (n + 2) ^ 3) := by ring
    omega
  exact exp_absorb_poly_factor E₀ E n 512 3 π.size hE₀25 hEeq (by omega) (by decide) hn
    (Nat.le_trans hlb1 hsz_poly)

/-- **Rectangular Matrix-Inverse `PHP_n^{n+1}` Embedding & Exponential Separation
(`rectMatrixInverse_embeds_php`):**
`rectMatInvF2CNF n` (`A_{(n+1)×n} · B_{n×(n+1)} = I_{n+1}` over `𝔽₂`) embeds `fOntoPhpCNF n` via
the XOR-free depth-`1` substitution `rectPhpSubst n`, yielding simultaneously:
1. Unconditional exponential `2 ^ (natRoot (5 ^ (d + 5)) n)` lower bounds for `AC⁰`-Frege of every
   constant depth `d`,
2. An unconditional exponential `2 ^ (natRoot (5 ^ 7) n)` lower bound for `DAGRes`,
3. Explicit polynomial-size, `O(log² n)`-depth `IPSProof (ZMod 2)` refutations, and
4. Explicit polynomial-size Extended Frege (`EFProof`) refutations. -/
theorem rectMatrixInverse_embeds_php :
    (∀ d : Nat,
      let E₀ := 5 ^ (d + 4)
      let E := 5 ^ (d + 5)
      let N₀ := (200 * E₀ ^ 2) ^ E
      ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (rectMatInvF2CNF n) d),
        4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
    (let E₀ := 5 ^ 6
     let E := 5 ^ 7
     let N₀ := (200 * E₀ ^ 2) ^ E
     ∀ (n : Nat), N₀ ≤ n → ∀ (π : DAGResProof (rectMatInvF2CNF n)),
       4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.size) ∧
    (∀ n : Nat,
      ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (rectMatInvF2CNF n)),
        π.size ≤ 36 * (n + 3) ^ 5 ∧
        π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
        π.formalDegree ≤ 8 * (n + 3) ^ 2) ∧
    (∃ C k : Nat, ∀ n : Nat,
      ∃ π : EFProof (rectMatInvF2CNF n),
        π.size ≤ C * (n + 2) ^ k ∧
        π.symbolSize ≤ C * (n + 2) ^ k) :=
  ⟨ac0Frege_rectMatInv_exponential_lower_bound,
   dagRes_rectMatInv_exponential_lower_bound,
   ips_refutes_rectMatInvF2CNF_poly,
   extendedFrege_refutes_rect_matrix_identity_poly⟩

end PNP.HardMatrixIdentitiesIPSAndLA
