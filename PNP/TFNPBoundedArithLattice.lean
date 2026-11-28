/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.TFNPSubclassesCore
import PNP.RelativizedBoundedArithmeticSeparations

/-!
# Exact Bounded-Arithmetic Witnessing Equivalences & Syntactic `TFNP` Theory Lattice

This module establishes the Buss–Johnson (2012) exact bidirectional witnessing equivalences
between syntactic `TFNP` subclasses (`PLS`, `PPAD`, `PPA`, `PPP`, `PWPP`, `CLS`/`EOPL`) and
bounded-arithmetic sequent theories (`T¹₂`, `PV₁ + EoL`, `PV₁ + Lonely`, `PV₁ + PHP`,
`PV₁ + WPHP`, `PV₁ + EOPL`), together with syntactic theory inclusions and unconditional
relativized strict extensions over `S¹₂(α)`.

## Main Results

1. **Section 1 — Syntactic Sequent Calculus `PV1PlusAxProof` & Soundness:**
   - Defines `PV1PlusAxProof semAx ax Γ Δ`, extending Gentzen `Σᵇ₁` sequent calculus over `PV₁`
     with the totality schema `.axPrinciple I` for any `ax : TFNPPrinciple` (`none`, `pls`,
     `eol`, `lonely`, `php`, `wphp`, `eopl`). When `semAx = false`, only finitary `T12BasicAx`
     axioms are permitted; when `semAx = true`, true universal `PV₁` axioms (`PV₁(Th_∀) + Ax`,
     Buss–Johnson 2012) are also permitted.
   - Defines `PV1PlusAxProof.maxAxDepth` (counting nested axiom cuts along any proof path: `≤ 1`
     captures the single-use many-one fragment `PV₁ + 1·Ax`, while arbitrary depth captures
     constant-round Turing closure `PV₁ + Ax`).
   - Proves standard-model soundness `pv1PlusAx_sound` for all `semAx` and `ax`.

2. **Section 2 — Uniform Constructive Witnessing Extraction & Query-Tree Collapsing:**
   - Defines `OracleQueryTree.maxQueries`, proves zero-query collapsing (`collapseZero`) and
     single-query collapsing (`collapseOne`, turning any `maxQueries ≤ 1` tree into a direct
     `ManyOneReduces` compiling to clocked `BinaryMachine` transducers `BMPolyTimeFn`).
   - Proves `pv1PlusAx_sequent_witnessing` by structural induction on `PV1PlusAxProof`: extracts
     a single unary `AxInstance ax 1` and an `OracleQueryTree 1 (ctx + 1)` with
     `maxQueries ≤ π.maxAxDepth` witnessing `listConj Γ → listDisj Δ`.
   - Extracts `pv1PlusAx_witnessing` (`BoundedTuringReduces` + `TuringReduces`) for any proof
     of `R.toSigma1b`, and `pv1Plus1Ax_manyOne_witnessing` (`ManyOneReduces` + `BMPolyTimeFn`)
     for any single-use proof (`maxAxDepth ≤ 1`).

3. **Section 3 — Converse Completeness & All Exact Bidirectional Equivalences:**
   - Proves `boundedTuring_to_pv1PlusAx` (any `BoundedTuringReduces R I.toSearchProblem` yields
     a concrete `PV1PlusAxProof true ax [] [R.toSigma1b]` with `maxAxDepth ≤ tree.maxQueries`)
     and `manyOne_to_pv1Plus1Ax` (any `ManyOneReduces` yields a proof with `maxAxDepth ≤ 1`).
   - Establishes all six exact bidirectional witnessing equivalences (both multi-use Turing and
     single-use many-one):
     * `t12_iff_pls_bridge` (unifying `KPTStudentTeacherAndT12PLS.t12_iff_pls_witnessing` with
       `PV1SearchProblem` and `ManyOneReduces`),
     * `pv1_plus_eol_iff_ppad`,
     * `pv1_plus_lonely_iff_ppa`,
     * `pv1_plus_php_iff_ppp`,
     * `pv1_plus_wphp_iff_pwpp` (plus `rwphp_provable_in_pv1_plus_wphp` bridging to `APC₁`),
     * `pv1_plus_eopl_iff_cls`.

4. **Section 4 — Syntactic Theory Inclusions Directly from the Reduction Lattice:**
   - `pv1_wphp_subseteq_php` (`PV₁ + WPHP ⊆ PV₁ + PHP`),
   - `pv1_eol_subseteq_lonely` (`PV₁ + EoL ⊆ PV₁ + Lonely`),
   - `pv1_eol_subseteq_php` (`PV₁ + EoL ⊆ PV₁ + PHP`),
   - `pv1_eopl_subseteq_eol_and_pls` (`PV₁ + EOPL ⊆ (PV₁ + EoL) ∩ (PV₁ + PLS)`),
   - `pv1_eopl_totality_in_t12` (`EOPL` totality inside `T¹₂` via `pls_totality_provable_in_t12`).

5. **Section 5 — Relativized Strict Extensions over `S¹₂(α)` & Master Synthesis:**
   - Defines `RelS12PlusAxProof` extending `S12AlphaProof` (`RelProof .s12`) with relativized
     `EndOfLine(α)`, `PHP(α)`, or `WPHP(α)`, proves all-oracle standard-model soundness
     `relS12PlusAx_sound` and consistency `relS12PlusAx_consistent`.
   - Composes with `PNP.RelativizedBoundedArithmeticSeparations` to prove unconditionally that
     all four relativized theories strictly extend `S¹₂(α)`:
     `S¹₂(α) ⊊ {T¹₂(α), S¹₂(α) + EoL, S¹₂(α) + PHP, S¹₂(α) + WPHP}`.
   - Bundles the entire lattice into `tfnp_bounded_arith_lattice_synthesis`.

*Honest scope note:* All witnessing equivalences and theory inclusions hold inside the explicit
Gentzen sequent calculi formalized here; all strict theory separations are relativized over
uninterpreted oracles `α` (or relative to `PV₁`/`APX₁` vs `APC₁`), and no unrelativized
complexity-class separation (`FP ≠ PPAD`, `P ≠ NP`, etc.) is claimed.

## References

- S. R. Buss and A. S. Johnson, *Propositional Proofs and Reductions between NP Search Problems*,
  Annals of Pure and Applied Logic 163(9), 1163–1182 (2012).
- S. R. Buss and J. Krajíček, *An application of Boolean complexity to separation problems in
  bounded arithmetic*, Proc. LMS 69(1), 1–21 (1994).
- C. H. Papadimitriou, *On the complexity of the parity argument and other inefficient proofs of
  existence*, JCSS 48(3), 498–532 (1994).
-/

namespace PNP.TFNPBoundedArithLattice

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.RelativizedBoundedArithmetic

/-- Pure-evaluation form of `evalTerm_bitLenTerm`. -/
@[simp] private theorem evalTermPure_bitLenTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (t : PV1Term false ctx) :
    evalTermPure ρ (bitLenTerm t) = bitLen (evalTermPure ρ t) :=
  evalTerm_bitLenTerm defaultOracleFamily ρ t

/-! ## Section 1: Syntactic Sequent Calculus `PV1PlusAxProof` & Standard-Model Soundness -/

/-- Gentzen `Σᵇ₁` sequent calculus `PV1PlusAxProof semAx ax Γ Δ` for `PV₁ + Ax` (`semAx = false`,
finitary `T12BasicAx` only) and `PV₁(Th_∀) + Ax` (`semAx = true`, allowing true universal `PV₁`
sharply bounded axioms, Buss–Johnson 2012), parameterized by `ax : TFNPPrinciple`. -/
inductive PV1PlusAxProof (semAx : Bool) (ax : TFNPPrinciple) :
    {ctx : Nat} → List (Sigma1bFormula ctx) → List (Sigma1bFormula ctx) → Type
  | ax {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx} :
      PV1PlusAxProof semAx ax (φ :: Γ) (φ :: Δ)
  | basicAx {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (h : T12BasicAx q) : PV1PlusAxProof semAx ax Γ (.sharp q :: Δ)
  | trueSharpAx {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (hsem : semAx = true) (h : ∀ ρ : Fin ctx → Nat, evalSharp ρ q = true) :
      PV1PlusAxProof semAx ax Γ (.sharp q :: Δ)
  | botL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} :
      PV1PlusAxProof semAx ax (.sharp .bot :: Γ) Δ
  | topR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} :
      PV1PlusAxProof semAx ax Γ (.sharp .top :: Δ)
  | eqRefl {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (t : PV1Term false ctx) :
      PV1PlusAxProof semAx ax Γ (.sharp (.eq t t) :: Δ)
  | eqSubst {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : Sigma1bFormula (ctx + 1)) :
      PV1PlusAxProof semAx ax
        (.sharp (.eq t₁ t₂) :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | weakenL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ Δ) : PV1PlusAxProof semAx ax (φ :: Γ) Δ
  | weakenR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ Δ) : PV1PlusAxProof semAx ax Γ (φ :: Δ)
  | contractL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax (φ :: φ :: Γ) Δ) : PV1PlusAxProof semAx ax (φ :: Γ) Δ
  | contractR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ (φ :: φ :: Δ)) : PV1PlusAxProof semAx ax Γ (φ :: Δ)
  | exchangeL {ctx : Nat} {Γ₁ Γ₂ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax (Γ₁ ++ φ :: ψ :: Γ₂) Δ) :
      PV1PlusAxProof semAx ax (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchangeR {ctx : Nat} {Γ Δ₁ Δ₂ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ (Δ₁ ++ φ :: ψ :: Δ₂)) :
      PV1PlusAxProof semAx ax Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | sharpNegL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ (.sharp q :: Δ)) :
      PV1PlusAxProof semAx ax (.sharp (.neg q) :: Γ) Δ
  | sharpNegR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : PV1PlusAxProof semAx ax (.sharp q :: Γ) Δ) :
      PV1PlusAxProof semAx ax Γ (.sharp (.neg q) :: Δ)
  | sharpConjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : PV1PlusAxProof semAx ax (.sharp q₁ :: .sharp q₂ :: Γ) Δ) :
      PV1PlusAxProof semAx ax (.sharp (.conj q₁ q₂) :: Γ) Δ
  | sharpConjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : PV1PlusAxProof semAx ax Γ (.sharp q₁ :: Δ))
      (d₂ : PV1PlusAxProof semAx ax Γ (.sharp q₂ :: Δ)) :
      PV1PlusAxProof semAx ax Γ (.sharp (.conj q₁ q₂) :: Δ)
  | sharpDisjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : PV1PlusAxProof semAx ax (.sharp q₁ :: Γ) Δ)
      (d₂ : PV1PlusAxProof semAx ax (.sharp q₂ :: Γ) Δ) :
      PV1PlusAxProof semAx ax (.sharp (.disj q₁ q₂) :: Γ) Δ
  | sharpDisjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ (.sharp q₁ :: .sharp q₂ :: Δ)) :
      PV1PlusAxProof semAx ax Γ (.sharp (.disj q₁ q₂) :: Δ)
  | sharpImplL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : PV1PlusAxProof semAx ax Γ (.sharp q₁ :: Δ))
      (d₂ : PV1PlusAxProof semAx ax (.sharp q₂ :: Γ) Δ) :
      PV1PlusAxProof semAx ax (.sharp (.impl q₁ q₂) :: Γ) Δ
  | sharpImplR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : PV1PlusAxProof semAx ax (.sharp q₁ :: Γ) (.sharp q₂ :: Δ)) :
      PV1PlusAxProof semAx ax Γ (.sharp (.impl q₁ q₂) :: Δ)
  | sAllL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : PV1PlusAxProof semAx ax (.sharp (q.subst (substOne t)) :: Γ) Δ) :
      PV1PlusAxProof semAx ax (.sharp (.le t (bitLenTerm b)) :: .sharp (.sAll b q) :: Γ) Δ
  | sAllR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : PV1PlusAxProof semAx ax
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (.sharp q :: Δ.map (Sigma1bFormula.rename Fin.succ))) :
      PV1PlusAxProof semAx ax Γ (.sharp (.sAll b q) :: Δ)
  | sExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : PV1PlusAxProof semAx ax
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      PV1PlusAxProof semAx ax (.sharp (.sEx b q) :: Γ) Δ
  | sExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : PV1PlusAxProof semAx ax Γ (.sharp (q.subst (substOne t)) :: Δ)) :
      PV1PlusAxProof semAx ax (.sharp (.le t (bitLenTerm b)) :: Γ) (.sharp (.sEx b q) :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax (φ :: ψ :: Γ) Δ) :
      PV1PlusAxProof semAx ax (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : PV1PlusAxProof semAx ax Γ (φ :: Δ)) (d₂ : PV1PlusAxProof semAx ax Γ (ψ :: Δ)) :
      PV1PlusAxProof semAx ax Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : PV1PlusAxProof semAx ax (φ :: Γ) Δ) (d₂ : PV1PlusAxProof semAx ax (ψ :: Γ) Δ) :
      PV1PlusAxProof semAx ax (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : PV1PlusAxProof semAx ax Γ (φ :: ψ :: Δ)) :
      PV1PlusAxProof semAx ax Γ (.disj φ ψ :: Δ)
  | bExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)}
      (π : PV1PlusAxProof semAx ax
        (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ :: Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      PV1PlusAxProof semAx ax (.bEx b φ :: Γ) Δ
  | bExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)} (t : PV1Term false ctx)
      (d₁ : PV1PlusAxProof semAx ax Γ (.sharp (.le t b) :: Δ))
      (d₂ : PV1PlusAxProof semAx ax Γ (φ.subst (substOne t) :: Δ)) :
      PV1PlusAxProof semAx ax Γ (.bEx b φ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (A : Sigma1bFormula ctx)
      (d₁ : PV1PlusAxProof semAx ax Γ (A :: Δ)) (d₂ : PV1PlusAxProof semAx ax (A :: Γ) Δ) :
      PV1PlusAxProof semAx ax Γ Δ
  | axPrinciple {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (I : AxInstance ax ctx) :
      PV1PlusAxProof semAx ax Γ (I.totalityFormula :: Δ)

/-- Sequential axiom-nesting depth `maxAxDepth` of a `PV1PlusAxProof`:
parallel case-splits (`conjR`, `disjL`, `sharpConjR`, `sharpDisjL`, `sharpImplL`, `bExR`) take
`Nat.max`, sequential `cut` takes `+`, and `.axPrinciple` contributes `1`. Thus `maxAxDepth ≤ 1`
characterizes the single-use many-one fragment `PV₁ + 1·Ax`. -/
def PV1PlusAxProof.maxAxDepth {semAx : Bool} {ax : TFNPPrinciple} :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof semAx ax Γ Δ → Nat
  | _, _, _, .ax => 0
  | _, _, _, .basicAx _ => 0
  | _, _, _, .trueSharpAx _ _ => 0
  | _, _, _, .botL => 0
  | _, _, _, .topR => 0
  | _, _, _, .eqRefl _ => 0
  | _, _, _, .eqSubst _ _ _ => 0
  | _, _, _, .weakenL π => π.maxAxDepth
  | _, _, _, .weakenR π => π.maxAxDepth
  | _, _, _, .contractL π => π.maxAxDepth
  | _, _, _, .contractR π => π.maxAxDepth
  | _, _, _, .exchangeL π => π.maxAxDepth
  | _, _, _, .exchangeR π => π.maxAxDepth
  | _, _, _, .sharpNegL π => π.maxAxDepth
  | _, _, _, .sharpNegR π => π.maxAxDepth
  | _, _, _, .sharpConjL π => π.maxAxDepth
  | _, _, _, .sharpConjR d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .sharpDisjL d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .sharpDisjR π => π.maxAxDepth
  | _, _, _, .sharpImplL d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .sharpImplR π => π.maxAxDepth
  | _, _, _, .sAllL _ π => π.maxAxDepth
  | _, _, _, .sAllR π => π.maxAxDepth
  | _, _, _, .sExL π => π.maxAxDepth
  | _, _, _, .sExR _ π => π.maxAxDepth
  | _, _, _, .conjL π => π.maxAxDepth
  | _, _, _, .conjR d₁ d₂ => d₁.maxAxDepth + d₂.maxAxDepth
  | _, _, _, .disjL d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .disjR π => π.maxAxDepth
  | _, _, _, .bExL π => π.maxAxDepth
  | _, _, _, .bExR _ d₁ d₂ => d₁.maxAxDepth + d₂.maxAxDepth
  | _, _, _, .cut _ d₁ d₂ => d₁.maxAxDepth + d₂.maxAxDepth
  | _, _, _, .axPrinciple _ => 1

/-- Lift any finitary `PV1PlusAxProof false ax Γ Δ` into `PV1PlusAxProof true ax Γ Δ`, preserving
`maxAxDepth`. -/
def PV1PlusAxProof.liftSem {ax : TFNPPrinciple} :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof false ax Γ Δ → PV1PlusAxProof true ax Γ Δ
  | _, _, _, .ax => .ax
  | _, _, _, .basicAx h => .basicAx h
  | _, _, _, .trueSharpAx hsem _ => nomatch hsem
  | _, _, _, .botL => .botL
  | _, _, _, .topR => .topR
  | _, _, _, .eqRefl t => .eqRefl t
  | _, _, _, .eqSubst t₁ t₂ φ => .eqSubst t₁ t₂ φ
  | _, _, _, .weakenL π => .weakenL π.liftSem
  | _, _, _, .weakenR π => .weakenR π.liftSem
  | _, _, _, .contractL π => .contractL π.liftSem
  | _, _, _, .contractR π => .contractR π.liftSem
  | _, _, _, .exchangeL π => .exchangeL π.liftSem
  | _, _, _, .exchangeR π => .exchangeR π.liftSem
  | _, _, _, .sharpNegL π => .sharpNegL π.liftSem
  | _, _, _, .sharpNegR π => .sharpNegR π.liftSem
  | _, _, _, .sharpConjL π => .sharpConjL π.liftSem
  | _, _, _, .sharpConjR d₁ d₂ => .sharpConjR d₁.liftSem d₂.liftSem
  | _, _, _, .sharpDisjL d₁ d₂ => .sharpDisjL d₁.liftSem d₂.liftSem
  | _, _, _, .sharpDisjR π => .sharpDisjR π.liftSem
  | _, _, _, .sharpImplL d₁ d₂ => .sharpImplL d₁.liftSem d₂.liftSem
  | _, _, _, .sharpImplR π => .sharpImplR π.liftSem
  | _, _, _, .sAllL t π => .sAllL t π.liftSem
  | _, _, _, .sAllR π => .sAllR π.liftSem
  | _, _, _, .sExL π => .sExL π.liftSem
  | _, _, _, .sExR t π => .sExR t π.liftSem
  | _, _, _, .conjL π => .conjL π.liftSem
  | _, _, _, .conjR d₁ d₂ => .conjR d₁.liftSem d₂.liftSem
  | _, _, _, .disjL d₁ d₂ => .disjL d₁.liftSem d₂.liftSem
  | _, _, _, .disjR π => .disjR π.liftSem
  | _, _, _, .bExL π => .bExL π.liftSem
  | _, _, _, .bExR t d₁ d₂ => .bExR t d₁.liftSem d₂.liftSem
  | _, _, _, .cut A d₁ d₂ => .cut A d₁.liftSem d₂.liftSem
  | _, _, _, .axPrinciple I => .axPrinciple I

/-- Every `AxInstance ax ctx` satisfies its `Σᵇ₁` totality formula in the standard model `ℕ`. -/
theorem AxInstance.eval_totalityFormula {ax : TFNPPrinciple} {ctx : Nat}
    (I : AxInstance ax ctx) (ρ : Fin ctx → Nat) :
    evalSigma1b ρ I.totalityFormula := by
  rw [I.totalityFormula_eq]
  obtain ⟨y, hy⟩ := I.toSearchProblem.total ρ
  have hsol : I.toSearchProblem.IsSolution ρ y := hy
  have ⟨hyB, hsh⟩ := (I.isSolution_iff_sharp ρ y).mp hsol
  exact ⟨y, hyB, hsh⟩

/-- Helper: weaken a `PV1PlusAxProof` on the left by prepending an arbitrary list `Γ₀`. -/
def PV1PlusAxProof.weakenLList {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat} :
    (Γ₀ : List (Sigma1bFormula ctx)) → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof semAx ax Γ Δ → PV1PlusAxProof semAx ax (Γ₀ ++ Γ) Δ
  | [], _, _, π => π
  | _ :: Γ₀, _, _, π => .weakenL (weakenLList Γ₀ π)

/-- Helper: weaken a `PV1PlusAxProof` on the right by prepending an arbitrary list `Δ₀`. -/
def PV1PlusAxProof.weakenRList {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat} :
    (Δ₀ : List (Sigma1bFormula ctx)) → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof semAx ax Γ Δ → PV1PlusAxProof semAx ax Γ (Δ₀ ++ Δ)
  | [], _, _, π => π
  | _ :: Δ₀, _, _, π => .weakenR (weakenRList Δ₀ π)

/-- `weakenLList` preserves `maxAxDepth`. -/
theorem PV1PlusAxProof.maxAxDepth_weakenLList {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat} :
    ∀ (Γ₀ : List (Sigma1bFormula ctx)) {Γ Δ : List (Sigma1bFormula ctx)}
      (π : PV1PlusAxProof semAx ax Γ Δ), (weakenLList Γ₀ π).maxAxDepth = π.maxAxDepth
  | [], _, _, _ => rfl
  | _ :: Γ₀, _, _, π => maxAxDepth_weakenLList Γ₀ π

/-- `weakenRList` preserves `maxAxDepth`. -/
theorem PV1PlusAxProof.maxAxDepth_weakenRList {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat} :
    ∀ (Δ₀ : List (Sigma1bFormula ctx)) {Γ Δ : List (Sigma1bFormula ctx)}
      (π : PV1PlusAxProof semAx ax Γ Δ), (weakenRList Δ₀ π).maxAxDepth = π.maxAxDepth
  | [], _, _, _ => rfl
  | _ :: Δ₀, _, _, π => maxAxDepth_weakenRList Δ₀ π

/-- Helper: weaken on the right by appending an arbitrary list `Δ₀` after a single formula `φ`. -/
def PV1PlusAxProof.weakenRSingle {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    {Γ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx} :
    (Δ : List (Sigma1bFormula ctx)) →
    PV1PlusAxProof semAx ax Γ [φ] → PV1PlusAxProof semAx ax Γ (φ :: Δ)
  | [], π => π
  | _ :: Δ, π => .exchangeR (Δ₁ := []) (.weakenR (weakenRSingle Δ π))

/-- **Standard-Model Soundness of `PV1PlusAxProof` (`pv1PlusAx_sound`):**
Every derivable sequent `Γ ⊢ Δ` in `PV₁ + Ax` or `PV₁(Th_∀) + Ax` is semantically valid in `ℕ`. -/
theorem pv1PlusAx_sound {semAx : Bool} {ax : TFNPPrinciple} :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)},
      PV1PlusAxProof semAx ax Γ Δ →
      ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, evalSigma1b ρ γ) → ∃ δ ∈ Δ, evalSigma1b ρ δ
  | _, _, _, .ax, ρ, hΓ => ⟨_, List.mem_cons_self, hΓ _ List.mem_cons_self⟩
  | _, _, _, .basicAx h, ρ, _ => ⟨_, List.mem_cons_self, t12BasicAx_sound ρ h⟩
  | _, _, _, .trueSharpAx _ h, ρ, _ => ⟨_, List.mem_cons_self, h ρ⟩
  | _, _, _, .botL, ρ, hΓ => by
      have h := hΓ _ List.mem_cons_self; simp only [evalSigma1b, evalSharp] at h; cases h
  | _, _, _, .topR, _, _ => ⟨_, List.mem_cons_self, rfl⟩
  | _, _, _, .eqRefl t, ρ, _ => ⟨_, List.mem_cons_self, by simp [evalSigma1b, evalSharp]⟩
  | _, _, _, .eqSubst t₁ t₂ φ, ρ, hΓ => by
      have heq := hΓ _ List.mem_cons_self
      have hφ := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [evalSigma1b, evalSharp, decide_eq_true_eq] at heq
      rw [evalSigma1b_substOne] at hφ
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [evalSigma1b_substOne, ← heq]; exact hφ
  | _, _, _, .weakenL π, ρ, hΓ =>
      pv1PlusAx_sound π ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
  | _, _, _, .weakenR π, ρ, hΓ =>
      let ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ hΓ
      ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .contractL π, ρ, hΓ =>
      pv1PlusAx_sound π ρ fun γ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hΓ _ List.mem_cons_self
        · exact hΓ γ h
  | _, _, _, .contractR π, ρ, hΓ => by
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | hδ
      · exact ⟨_, List.mem_cons_self, hs⟩
      · exact ⟨δ, hδ, hs⟩
  | _, _, _, .exchangeL (Γ₁ := Γ₁) π, ρ, hΓ =>
      pv1PlusAx_sound π ρ fun γ h => by
        rcases List.mem_append.mp h with h1 | h2
        · exact hΓ γ (List.mem_append.mpr (Or.inl h1))
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact hΓ _ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
          · rcases List.mem_cons.mp h2 with rfl | h2
            · exact hΓ _ (List.mem_append.mpr (Or.inr List.mem_cons_self))
            · exact hΓ γ (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))))
  | _, _, _, .exchangeR (Δ₁ := Δ₁) π, ρ, hΓ => by
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ hΓ
      rcases List.mem_append.mp hδ with h1 | h2
      · exact ⟨δ, List.mem_append.mpr (Or.inl h1), hs⟩
      · rcases List.mem_cons.mp h2 with rfl | h2
        · exact ⟨_, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)), hs⟩
        · rcases List.mem_cons.mp h2 with rfl | h2
          · exact ⟨_, List.mem_append.mpr (Or.inr List.mem_cons_self), hs⟩
          · exact ⟨δ, List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2))), hs⟩
  | _, _, _, .sharpNegL π, ρ, hΓ => by
      have hneg := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.not_eq_true'] at hneg
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hδ with rfl | hδ
      · simp only [evalSigma1b] at hs; rw [hneg] at hs; cases hs
      · exact ⟨δ, hδ, hs⟩
  | _, _, _, .sharpNegR (q := q) π, ρ, hΓ => by
      cases hq : evalSharp ρ q with
      | false =>
          exact ⟨_, List.mem_cons_self, by simp [evalSigma1b, evalSharp, hq]⟩
      | true =>
          obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ fun γ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact hq
            · exact hΓ γ h
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .sharpConjL π, ρ, hΓ => by
      have hc := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.and_eq_true] at hc
      exact pv1PlusAx_sound π ρ fun γ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hc.1
        · rcases List.mem_cons.mp h with rfl | h
          · exact hc.2
          · exact hΓ γ (List.mem_cons_of_mem _ h)
  | _, _, _, .sharpConjR d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hδ₁, hs₁⟩ := pv1PlusAx_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := pv1PlusAx_sound d₂ ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂
        · simp only [evalSigma1b] at hs₁ hs₂
          exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.and_eq_true]; exact ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁, hs₁⟩
  | _, _, _, .sharpDisjL d₁ d₂, ρ, hΓ => by
      have hd := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.or_eq_true] at hd
      rcases hd with h1 | h2
      · exact pv1PlusAx_sound d₁ ρ fun γ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact h1
          · exact hΓ γ (List.mem_cons_of_mem _ h)
      · exact pv1PlusAx_sound d₂ ρ fun γ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact h2
          · exact hΓ γ (List.mem_cons_of_mem _ h)
  | _, _, _, .sharpDisjR π, ρ, hΓ => by
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | hδ
      · simp only [evalSigma1b] at hs
        exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.or_eq_true]; exact Or.inl hs⟩
      · rcases List.mem_cons.mp hδ with rfl | hδ
        · simp only [evalSigma1b] at hs
          exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.or_eq_true]; exact Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .sharpImplL d₁ d₂, ρ, hΓ => by
      have hi := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.or_eq_true, Bool.not_eq_true'] at hi
      obtain ⟨δ₁, hδ₁, hs₁⟩ := pv1PlusAx_sound d₁ ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁
      · rcases hi with h1 | h2
        · simp only [evalSigma1b] at hs₁; rw [h1] at hs₁; cases hs₁
        · exact pv1PlusAx_sound d₂ ρ fun γ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact h2
            · exact hΓ γ (List.mem_cons_of_mem _ h)
      · exact ⟨δ₁, hδ₁, hs₁⟩
  | _, _, _, .sharpImplR (q₁ := q₁) π, ρ, hΓ => by
      cases hq₁ : evalSharp ρ q₁ with
      | false =>
          exact ⟨_, List.mem_cons_self, by simp [evalSigma1b, evalSharp, hq₁]⟩
      | true =>
          obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ fun γ h => by
            rcases List.mem_cons.mp h with rfl | h
            · exact hq₁
            · exact hΓ γ h
          rcases List.mem_cons.mp hδ with rfl | hδ
          · simp only [evalSigma1b] at hs
            exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.or_eq_true]; exact Or.inr hs⟩
          · exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .sAllL (q := q) t π, ρ, hΓ => by
      have hle := hΓ _ List.mem_cons_self
      have hall := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm] at hle
      simp only [evalSigma1b] at hall
      rw [evalSharp_sAll_iff] at hall
      have hqt : evalSharp ρ (q.subst (substOne t)) = true := by
        rw [evalSharp_substOne]; exact hall _ hle
      exact pv1PlusAx_sound π ρ fun γ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hqt
        · exact hΓ γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  | _, _, _, .sAllR (b := b) (q := q) π, ρ, hΓ => by
      cases hsall : evalSharp ρ (.sAll b q) with
      | true => exact ⟨_, List.mem_cons_self, hsall⟩
      | false =>
          have hnot : ¬ ∀ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = true := by
            intro hall; rw [(evalSharp_sAll_iff ρ b q).mpr hall] at hsall; cases hsall
          have hfind : ∃ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = false := by
            let L := List.range (bitLen (evalTermPure ρ b) + 1)
            cases hf : L.find? (fun y => !evalSharp (consEnv y ρ) q) with
            | some y =>
                have hy := List.mem_range.mp (List.mem_of_find?_eq_some hf)
                have hqf : evalSharp (consEnv y ρ) q = false := by
                  have hs := List.find?_some hf; simpa [Bool.not_eq_true'] using hs
                exact ⟨y, by omega, hqf⟩
            | none =>
                exfalso; apply hnot; intro y hy
                have hn := List.find?_eq_none.mp hf y (List.mem_range.mpr (by omega))
                cases h : evalSharp (consEnv y ρ) q with
                | true => rfl
                | false => exfalso; exact hn (by simp [h])
          obtain ⟨y, hy, hqf⟩ := hfind
          obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π (consEnv y ρ) fun γ h => by
            rcases List.mem_cons.mp h with rfl | h
            · simp only [evalSigma1b, evalSharp, decide_eq_true_eq]
              simp only [evalTermPure_var, evalTermPure_bitLenTerm, evalTermPure_weaken, consEnv_zero]
              exact hy
            · rcases List.mem_map.mp h with ⟨γ₀, hγ₀, rfl⟩
              rw [evalSigma1b_weaken]; exact hΓ γ₀ hγ₀
          rcases List.mem_cons.mp hδ with rfl | hδ
          · simp only [evalSigma1b] at hs; rw [hqf] at hs; cases hs
          · rcases List.mem_map.mp hδ with ⟨δ₀, hδ₀, rfl⟩
            rw [evalSigma1b_weaken] at hs
            exact ⟨δ₀, List.mem_cons_of_mem _ hδ₀, hs⟩
  | _, _, _, .sExL (b := b) (q := q) π, ρ, hΓ => by
      have hex := hΓ _ List.mem_cons_self
      simp only [evalSigma1b] at hex
      obtain ⟨y, hy, hqy⟩ := (evalSharp_sEx_iff ρ b q).mp hex
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π (consEnv y ρ) fun γ h => by
        rcases List.mem_cons.mp h with rfl | h
        · simp only [evalSigma1b, evalSharp, decide_eq_true_eq]
          simp only [evalTermPure_var, evalTermPure_bitLenTerm, evalTermPure_weaken, consEnv_zero]
          exact hy
        · rcases List.mem_cons.mp h with rfl | h
          · exact hqy
          · rcases List.mem_map.mp h with ⟨γ₀, hγ₀, rfl⟩
            rw [evalSigma1b_weaken]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀)
      rcases List.mem_map.mp hδ with ⟨δ₀, hδ₀, rfl⟩
      rw [evalSigma1b_weaken] at hs
      exact ⟨δ₀, hδ₀, hs⟩
  | _, _, _, .sExR (b := b) (q := q) t π, ρ, hΓ => by
      have hle := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, decide_eq_true_eq] at hle
      rw [evalTermPure_bitLenTerm] at hle
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
      rcases List.mem_cons.mp hδ with rfl | hδ
      · simp only [evalSigma1b] at hs ⊢
        rw [evalSharp_substOne] at hs
        exact ⟨_, List.mem_cons_self, (evalSharp_sEx_iff ρ b q).mpr ⟨evalTermPure ρ t, hle, hs⟩⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .conjL π, ρ, hΓ => by
      have hc := hΓ _ List.mem_cons_self
      exact pv1PlusAx_sound π ρ fun γ h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hc.1
        · rcases List.mem_cons.mp h with rfl | h
          · exact hc.2
          · exact hΓ γ (List.mem_cons_of_mem _ h)
  | _, _, _, .conjR d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hδ₁, hs₁⟩ := pv1PlusAx_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := pv1PlusAx_sound d₂ ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂
        · exact ⟨_, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁, hs₁⟩
  | _, _, _, .disjL d₁ d₂, ρ, hΓ => by
      rcases hΓ _ List.mem_cons_self with h1 | h2
      · exact pv1PlusAx_sound d₁ ρ fun γ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact h1
          · exact hΓ γ (List.mem_cons_of_mem _ h)
      · exact pv1PlusAx_sound d₂ ρ fun γ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact h2
          · exact hΓ γ (List.mem_cons_of_mem _ h)
  | _, _, _, .disjR π, ρ, hΓ => by
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π ρ hΓ
      rcases List.mem_cons.mp hδ with rfl | hδ
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hδ with rfl | hδ
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .bExL π, ρ, hΓ => by
      obtain ⟨y, hy, hφ⟩ := hΓ _ List.mem_cons_self
      obtain ⟨δ, hδ, hs⟩ := pv1PlusAx_sound π (consEnv y ρ) fun γ h => by
        rcases List.mem_cons.mp h with rfl | h
        · simp only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var,
            evalTermPure_weaken, consEnv_zero]
          exact hy
        · rcases List.mem_cons.mp h with rfl | h
          · exact hφ
          · rcases List.mem_map.mp h with ⟨γ₀, hγ₀, rfl⟩
            rw [evalSigma1b_weaken]; exact hΓ γ₀ (List.mem_cons_of_mem _ hγ₀)
      rcases List.mem_map.mp hδ with ⟨δ₀, hδ₀, rfl⟩
      rw [evalSigma1b_weaken] at hs
      exact ⟨δ₀, hδ₀, hs⟩
  | _, _, _, .bExR t d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hδ₁, hs₁⟩ := pv1PlusAx_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hδ₁ with rfl | hδ₁
      · obtain ⟨δ₂, hδ₂, hs₂⟩ := pv1PlusAx_sound d₂ ρ hΓ
        rcases List.mem_cons.mp hδ₂ with rfl | hδ₂
        · simp only [evalSigma1b, evalSharp, decide_eq_true_eq] at hs₁
          rw [evalSigma1b_substOne] at hs₂
          exact ⟨_, List.mem_cons_self, ⟨evalTermPure ρ t, hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hδ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hδ₁, hs₁⟩
  | _, _, _, .cut _ d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hδ₁, hs₁⟩ := pv1PlusAx_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hδ₁ with heq | hδ₁
      · exact pv1PlusAx_sound d₂ ρ fun γ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact heq ▸ hs₁
          · exact hΓ γ h
      · exact ⟨δ₁, hδ₁, hs₁⟩
  | _, _, _, .axPrinciple I, ρ, _ => ⟨_, List.mem_cons_self, I.eval_totalityFormula ρ⟩

/-! ## Section 2: Query-Tree Collapsing & Uniform Constructive Witnessing Extraction -/

/-- Maximum number of sequential oracle queries along any branch of an `OracleQueryTree`. -/
def OracleQueryTree.maxQueries {ctxQ : Nat} : {ctx : Nat} → OracleQueryTree ctxQ ctx → Nat
  | _, .leaf _ => 0
  | _, .branch _ t e => Nat.max t.maxQueries e.maxQueries
  | _, .ask _ cont => 1 + cont.maxQueries

/-- `OracleQueryTree.rename` preserves `maxQueries`. -/
theorem OracleQueryTree.maxQueries_rename {ctxQ : Nat} :
    ∀ {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (T : OracleQueryTree ctxQ ctx₁),
      (T.rename r).maxQueries = T.maxQueries
  | _, _, _, .leaf _ => rfl
  | _, _, r, .branch _ t e => by
      simp only [OracleQueryTree.rename, OracleQueryTree.maxQueries,
        maxQueries_rename r t, maxQueries_rename r e]
  | _, _, r, .ask _ cont => by
      simp only [OracleQueryTree.rename, OracleQueryTree.maxQueries,
        maxQueries_rename (liftRen r) cont]

/-- `OracleQueryTree.subst` preserves `maxQueries`. -/
theorem OracleQueryTree.maxQueries_subst {ctxQ : Nat} :
    ∀ {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (T : OracleQueryTree ctxQ ctx₁),
      (T.subst σ).maxQueries = T.maxQueries
  | _, _, _, .leaf _ => rfl
  | _, _, σ, .branch _ t e => by
      simp only [OracleQueryTree.subst, OracleQueryTree.maxQueries,
        maxQueries_subst σ t, maxQueries_subst σ e]
  | _, _, σ, .ask _ cont => by
      simp only [OracleQueryTree.subst, OracleQueryTree.maxQueries,
        maxQueries_subst (liftSubst σ) cont]

/-- `OracleQueryTree.mapOut` preserves `maxQueries`. -/
theorem OracleQueryTree.maxQueries_mapOut {ctxQ : Nat} :
    ∀ {ctx : Nat} (f : PV1Term false (ctx + 1)) (T : OracleQueryTree ctxQ ctx),
      (T.mapOut f).maxQueries = T.maxQueries
  | _, _, .leaf _ => rfl
  | _, f, .branch _ t e => by
      simp only [OracleQueryTree.mapOut, OracleQueryTree.maxQueries,
        maxQueries_mapOut f t, maxQueries_mapOut f e]
  | _, f, .ask _ cont => by
      simp only [OracleQueryTree.mapOut, OracleQueryTree.maxQueries,
        maxQueries_mapOut (f.rename (Fin.cases 0 (fun i => i.succ.succ))) cont]

/-- `OracleQueryTree.tagQueries` preserves `maxQueries`. -/
theorem OracleQueryTree.maxQueries_tagQueries (tagTerm : PV1Term false 0) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx),
      (T.tagQueries tagTerm).maxQueries = T.maxQueries
  | _, .leaf _ => rfl
  | _, .branch _ t e => by
      simp only [OracleQueryTree.tagQueries, OracleQueryTree.maxQueries,
        maxQueries_tagQueries tagTerm t, maxQueries_tagQueries tagTerm e]
  | _, .ask _ cont => by
      simp only [OracleQueryTree.tagQueries, OracleQueryTree.maxQueries,
        maxQueries_tagQueries tagTerm cont]

/-- Sequential grafting `OracleQueryTree.bind` adds `maxQueries`. -/
theorem OracleQueryTree.maxQueries_bind {ctxQ : Nat} :
    ∀ {ctx : Nat} (T₁ : OracleQueryTree ctxQ ctx) (T₂ : OracleQueryTree ctxQ (ctx + 1)),
      (T₁.bind T₂).maxQueries ≤ T₁.maxQueries + T₂.maxQueries
  | _, .leaf out, T₂ => by
      simp only [OracleQueryTree.bind, OracleQueryTree.maxQueries, maxQueries_subst, Nat.zero_add]
      exact Nat.le_refl _
  | _, .branch c t e, T₂ => by
      simp only [OracleQueryTree.bind, OracleQueryTree.maxQueries]
      have ht := maxQueries_bind t T₂
      have he := maxQueries_bind e T₂
      exact Nat.max_le.mpr
        ⟨Nat.le_trans ht (Nat.add_le_add_right (Nat.le_max_left _ _) _),
         Nat.le_trans he (Nat.add_le_add_right (Nat.le_max_right _ _) _)⟩
  | _, .ask q cont, T₂ => by
      simp only [OracleQueryTree.bind, OracleQueryTree.maxQueries]
      have hc := maxQueries_bind cont (T₂.rename (Fin.cases 0 (fun i => i.succ.succ)))
      rw [maxQueries_rename] at hc
      omega

/-- Collapse a zero-query (`maxQueries = 0`) `OracleQueryTree` into a single pure `PV₁` term. -/
def OracleQueryTree.collapseZero {ctxQ : Nat} :
    {ctx : Nat} → (T : OracleQueryTree ctxQ ctx) → T.maxQueries = 0 → PV1Term false ctx
  | _, .leaf out, _ => out
  | _, .branch c t e, h =>
      have ht : t.maxQueries = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_eq h))
      have he : e.maxQueries = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_eq h))
      condSharp c (t.collapseZero ht) (e.collapseZero he)
  | _, .ask _ _, h => by simp only [OracleQueryTree.maxQueries] at h; omega

/-- Semantic soundness of `OracleQueryTree.collapseZero`: evaluating the collapsed term always
produces a valid `RelEval` output. -/
theorem OracleQueryTree.relEval_collapseZero {ctxQ : Nat} (Q : PV1SearchProblem ctxQ) :
    ∀ {ctx : Nat} (T : OracleQueryTree ctxQ ctx) (h : T.maxQueries = 0) (ρ : Fin ctx → Nat),
      T.RelEval Q ρ (evalTermPure ρ (T.collapseZero h))
  | _, .leaf out, _, ρ => .leaf out ρ
  | _, .branch c t e, h, ρ => by
      simp only [OracleQueryTree.collapseZero, evalTermPure_condSharp]
      cases hc : evalSharp ρ c with
      | true =>
          simp only [↓reduceIte]
          exact .branchTrue hc (relEval_collapseZero Q t _ ρ)
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact .branchFalse hc (relEval_collapseZero Q e _ ρ)
  | _, .ask _ _, h, _ => by simp only [OracleQueryTree.maxQueries] at h; omega

/-- Collapse any single-query (`maxQueries ≤ 1`) unary `OracleQueryTree 1 ctx` into a single query
term `qTerm : PV1Term false ctx` and a single post-processing term `witTerm : PV1Term false (ctx + 1)`. -/
def OracleQueryTree.collapseOne :
    {ctx : Nat} → (T : OracleQueryTree 1 ctx) → T.maxQueries ≤ 1 →
    PV1Term false ctx × PV1Term false (ctx + 1)
  | _, .leaf out, _ => (zeroTerm, out.rename Fin.succ)
  | _, .branch c t e, h =>
      have ht : t.maxQueries ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) h
      have he : e.maxQueries ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) h
      let (qt, wt) := t.collapseOne ht
      let (qe, we) := e.collapseOne he
      (condSharp c qt qe, condSharp (c.rename Fin.succ) wt we)
  | _, .ask q cont, h =>
      have hc : cont.maxQueries = 0 := by simp only [OracleQueryTree.maxQueries] at h; omega
      (q 0, cont.collapseZero hc)

/-- Semantic soundness of `OracleQueryTree.collapseOne`: for any valid oracle answer `a` to `qTerm`,
`witTerm(a, ρ)` is a valid `RelEval` output of `T`. -/
theorem OracleQueryTree.relEval_collapseOne (Q : PV1SearchProblem 1) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (h : T.maxQueries ≤ 1)
      (ρ : Fin ctx → Nat) (a : Nat),
      Q.IsSolution (fun _ => evalTermPure ρ (T.collapseOne h).1) a →
      T.RelEval Q ρ (evalTermPure (consEnv a ρ) (T.collapseOne h).2)
  | _, .leaf out, _, ρ, a, _ => by
      simp only [OracleQueryTree.collapseOne, evalTermPure_weaken]
      exact .leaf out ρ
  | _, .branch c t e, h, ρ, a, ha => by
      simp only [OracleQueryTree.collapseOne, evalTermPure_condSharp, evalSharp_weaken] at ha ⊢
      cases hc : evalSharp ρ c with
      | true =>
          simp only [hc, ↓reduceIte] at ha ⊢
          exact .branchTrue hc (relEval_collapseOne Q t _ ρ a ha)
      | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at ha ⊢
          exact .branchFalse hc (relEval_collapseOne Q e _ ρ a ha)
  | _, .ask q cont, h, ρ, a, ha => by
      simp only [OracleQueryTree.collapseOne] at ha ⊢
      have hq : (fun i : Fin 1 => evalTermPure ρ (q i)) =
          (fun _ => evalTermPure ρ (q 0)) := by
        funext i; fin_cases i; rfl
      rw [← hq] at ha
      exact .ask ha (relEval_collapseZero Q cont _ (consEnv a ρ))

/-- Any single-query (`maxQueries ≤ 1`) `BoundedTuringReduces` to a unary search problem collapses
directly to a polynomial-time `ManyOneReduces` (`≤_m`). -/
def BoundedTuringReduces.toManyOneOfLeOne {ctx : Nat}
    {P : PV1SearchProblem ctx} {Q : PV1SearchProblem 1}
    (r : BoundedTuringReduces P Q) (h1 : r.tree.maxQueries ≤ 1) :
    ManyOneReduces P Q where
  instMap _ := (r.tree.collapseOne h1).1.toFunc
  witMap := (r.tree.collapseOne h1).2.toFunc
  sound ρ a ha := by
    have hq : (fun _ : Fin 1 => evalPV1Pure (r.tree.collapseOne h1).1.toFunc ρ) =
        (fun _ => evalTermPure ρ (r.tree.collapseOne h1).1) := by
      funext _; exact evalPV1Pure_toFunc _ ρ
    rw [hq] at ha
    rw [evalPV1Pure_toFunc]
    exact r.sound ρ _ (r.tree.relEval_collapseOne Q h1 ρ a ha)

/-- Relational sequent-witnessing invariant for `PV1PlusAxProof`: an arity-`1` instance
`I : AxInstance ax 1` and adaptive `PV₁` query tree `T : OracleQueryTree 1 (ctx + 1)` witness
`Γ ⊢ Δ` whenever every valid `listConj Γ` witness `wIn` yields a valid `listDisj Δ` witness `wOut`
on every `RelEval` path against `I.toSearchProblem`. -/
def OracleWitnessesSequent {ctx : Nat} {ax : TFNPPrinciple} (I : AxInstance ax 1)
    (Γ Δ : List (Sigma1bFormula ctx)) (T : OracleQueryTree 1 (ctx + 1)) : Prop :=
  ∀ (ρ : Fin ctx → Nat) (wIn wOut : Nat),
    evalSharp (consEnv wIn ρ) (listConj Γ).checkWitForm = true →
    T.RelEval I.toSearchProblem (consEnv wIn ρ) wOut →
    evalSharp (consEnv wOut ρ) (listDisj Δ).checkWitForm = true

/-- Helper: `checkWitForm` of `listConj (φ :: Γ)` decomposes via `fstNat` and `sndNat`. -/
private theorem checkWit_listConj_cons_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : Sigma1bFormula ctx) (Γ : List (Sigma1bFormula ctx)) (w : Nat) :
    evalSharp (consEnv w ρ) (listConj (φ :: Γ)).checkWitForm = true ↔
      evalSharp (consEnv (fstNat w) ρ) φ.checkWitForm = true ∧
      evalSharp (consEnv (sndNat w) ρ) (listConj Γ).checkWitForm = true := by
  simp only [listConj, Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true,
    evalSharp_subst, env_substZero_fst, env_substZero_snd]

/-- Helper: `checkWitForm` of `listDisj (φ :: Δ)` decomposes via `fstNat` tag and `sndNat` payload. -/
private theorem checkWit_listDisj_cons_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ : Sigma1bFormula ctx) (Δ : List (Sigma1bFormula ctx)) (w : Nat) :
    evalSharp (consEnv w ρ) (listDisj (φ :: Δ)).checkWitForm = true ↔
      (fstNat w = 0 ∧ evalSharp (consEnv (sndNat w) ρ) φ.checkWitForm = true) ∨
      (fstNat w ≠ 0 ∧ evalSharp (consEnv (sndNat w) ρ) (listDisj Δ).checkWitForm = true) := by
  simp only [listDisj, Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne]
  simp only [decide_eq_true_eq, evalSharp_subst, env_substZero_snd]
  simp only [evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]

/-- Helper: `checkWitForm` of `.sharp q` ignores the witness slot. -/
private theorem checkWit_sharp_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (q : PV1SharpFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.sharp q).checkWitForm = true ↔
      evalSharp ρ q = true := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp_weaken]

/-- Helper: `checkWitForm` of `.conj φ ψ` decomposes via `fstNat` and `sndNat`. -/
private theorem checkWit_conj_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : Sigma1bFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.conj φ ψ).checkWitForm = true ↔
      evalSharp (consEnv (fstNat w) ρ) φ.checkWitForm = true ∧
      evalSharp (consEnv (sndNat w) ρ) ψ.checkWitForm = true := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true,
    evalSharp_subst, env_substZero_fst, env_substZero_snd]

/-- Helper: `checkWitForm` of `.disj φ ψ` decomposes via `fstNat` tag and `sndNat` payload. -/
private theorem checkWit_disj_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (φ ψ : Sigma1bFormula ctx) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.disj φ ψ).checkWitForm = true ↔
      (fstNat w = 0 ∧ evalSharp (consEnv (sndNat w) ρ) φ.checkWitForm = true) ∨
      (fstNat w ≠ 0 ∧ evalSharp (consEnv (sndNat w) ρ) ψ.checkWitForm = true) := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, Ne]
  simp only [decide_eq_true_eq, evalSharp_subst, env_substZero_snd]
  simp only [evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]

/-- Helper: `checkWitForm` of `.bEx b body` decomposes via `fstNat` witness and `sndNat` sub-witness. -/
private theorem checkWit_bEx_iff {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (body : Sigma1bFormula (ctx + 1)) (w : Nat) :
    evalSharp (consEnv w ρ) (Sigma1bFormula.bEx b body).checkWitForm = true ↔
      fstNat w ≤ evalTermPure ρ b ∧
      evalSharp (consEnv (sndNat w) (consEnv (fstNat w) ρ)) body.checkWitForm = true := by
  simp only [Sigma1bFormula.checkWitForm, evalSharp, Bool.and_eq_true, decide_eq_true_eq]
  simp only [evalTermPure_fstTerm, evalTermPure_var, evalTermPure_weaken, consEnv_zero,
    evalSharp_subst, env_substBEx]

/-- Helper: sharply bounded search over `y ∈ [0, |b(ρ)|]` finding the smallest counterexample
to `q(y, ρ)` (or returning `0` if none exists), encoded as a pure `PV₁` term. -/
private def sAllCounterexTerm {ctx : Nat} (b : PV1Term false ctx)
    (q : PV1SharpFormula (ctx + 1)) : PV1Term false ctx :=
  -- We use `PV1Func.lrn` via `evalSearch` built directly from `q.toFunc` on `2^(|b|+1)` steps,
  -- or simpler: a `PV1Term` searching `0..bitLen b` by bounded recursion on `b`!
  let boundFn : PV1Func false (ctx + 1) := (bitLenTerm (b.rename Fin.succ)).toFunc
  let stepFn : PV1Func false (ctx + 2) :=
    -- slot 0 = cur, slot 1 = prev, slots 2.. = ρ; if `q(|cur|, ρ) = false`, return `|cur|`, else `prev`
    let idx := bitLenTerm (.var 0)
    let qAtIdx := q.subst (Fin.cases idx (fun i => .var i.succ.succ))
    (condSharp qAtIdx (.var 1) idx).toFunc
  .app (.lrn (.zero ctx) stepFn stepFn boundFn) (Fin.cases b PV1Term.var)

/-- Helper: `sAllCounterexTerm b q` finds a `y ≤ bitLen(b(ρ))` with `evalSharp (consEnv y ρ) q = false`
whenever `evalSharp ρ (.sAll b q) = false`. -/
private theorem evalTermPure_sAllCounterexTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (q : PV1SharpFormula (ctx + 1))
    (hfalse : evalSharp ρ (.sAll b q) = false) :
    let y := evalTermPure ρ (sAllCounterexTerm b q)
    y ≤ bitLen (evalTermPure ρ b) ∧ evalSharp (consEnv y ρ) q = false := by
  have hstep_eval : ∀ cur prev : Nat,
      evalPV1 defaultOracleFamily
        (condSharp (q.subst (Fin.cases (bitLenTerm (.var 0)) (fun i => .var i.succ.succ)))
          (.var 1) (bitLenTerm (.var 0))).toFunc
        (consEnv cur (consEnv prev ρ)) =
        if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur := by
    intro cur prev
    rw [evalPV1_termToFunc]
    change evalTermPure (consEnv cur (consEnv prev ρ)) _ = _
    simp only [evalTermPure_condSharp, evalSharp_subst, evalTermPure_var, evalTermPure_bitLenTerm,
      consEnv_zero]
    have henv : (fun i => evalTermPure (consEnv cur (consEnv prev ρ))
        (Fin.cases (bitLenTerm (.var 0)) (fun j => .var j.succ.succ) i)) =
        consEnv (bitLen cur) ρ := by
      funext i; cases i using Fin.cases <;>
        simp [evalTermPure_bitLenTerm, evalTermPure_var, consEnv]
    rw [henv]; rfl
  have hlrn_bounded : ∀ m : Nat, bitLen m ≤ bitLen (evalTermPure ρ b) →
      let r := evalLRN 0
        (fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur)
        (fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur)
        (fun _ => bitLen (evalTermPure ρ b)) m
      r ≤ bitLen m ∧
      ((∃ k ≤ bitLen m, evalSharp (consEnv k ρ) q = false) → evalSharp (consEnv r ρ) q = false) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind n ih =>
        intro hbm
        cases n with
        | zero =>
            simp only [evalLRN, bitLen_zero]
            refine ⟨Nat.le_refl 0, fun ⟨k, hk, hqk⟩ => ?_⟩
            have : k = 0 := by omega
            subst this; exact hqk
        | succ k =>
            have hbl : bitLen (k + 1) = bitLen ((k + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero k)
            obtain ⟨hprev_le, hprev_f⟩ := ih ((k + 1) / 2) (by omega) (by omega)
            rw [evalLRN]; dsimp only
            set prev := evalLRN 0
              (fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur)
              (fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur)
              (fun _ => bitLen (evalTermPure ρ b)) ((k + 1) / 2)
            have hite : (if (k + 1) % 2 = 0 then
                if evalSharp (consEnv (bitLen (k + 1)) ρ) q = true then prev else bitLen (k + 1)
                else if evalSharp (consEnv (bitLen (k + 1)) ρ) q = true then prev else bitLen (k + 1)) =
                if evalSharp (consEnv (bitLen (k + 1)) ρ) q = true then prev else bitLen (k + 1) := by
              split <;> rfl
            rw [hite]
            cases hqtop : evalSharp (consEnv (bitLen (k + 1)) ρ) q with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_eq_left hbm]
                exact ⟨Nat.le_refl _, fun _ => hqtop⟩
            | true =>
                simp only [↓reduceIte]
                have hpf : prev ≤ bitLen (evalTermPure ρ b) := by omega
                rw [show prev.min (bitLen (evalTermPure ρ b)) = prev from Nat.min_eq_left hpf]
                refine ⟨by omega, fun ⟨j, hj, hqj⟩ => hprev_f ⟨j, ?_, hqj⟩⟩
                by_cases hjeq : j = bitLen (k + 1)
                · subst hjeq; rw [hqtop] at hqj; cases hqj
                · omega
  -- Connect `sAllCounterexTerm` to `evalLRN` above
  have heval : evalTermPure ρ (sAllCounterexTerm b q) =
      evalLRN 0
        (fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur)
        (fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur)
        (fun _ => bitLen (evalTermPure ρ b)) (evalTermPure ρ b) := by
    simp only [sAllCounterexTerm, evalTermPure, evalTerm, evalPV1]
    have htail : tailEnv (fun j => evalTerm defaultOracleFamily ρ (Fin.cases b PV1Term.var j)) = ρ := by
      funext i; rfl
    have hhead : evalTerm defaultOracleFamily ρ (Fin.cases b PV1Term.var 0) = evalTermPure ρ b := rfl
    rw [htail, hhead]
    have hbd : (fun cur => evalPV1 defaultOracleFamily (bitLenTerm (b.rename Fin.succ)).toFunc
        (consEnv cur ρ)) = fun _ => bitLen (evalTermPure ρ b) := by
      funext cur; rw [evalPV1_termToFunc]
      change evalTermPure (consEnv cur ρ) (bitLenTerm (b.rename Fin.succ)) = bitLen (evalTermPure ρ b)
      simp only [evalTermPure_bitLenTerm, evalTermPure_weaken]
    have hst : (fun cur prev => evalPV1 defaultOracleFamily
        (condSharp (q.subst (Fin.cases (bitLenTerm (.var 0)) (fun i => .var i.succ.succ)))
          (.var 1) (bitLenTerm (.var 0))).toFunc (consEnv cur (consEnv prev ρ))) =
        fun cur prev => if evalSharp (consEnv (bitLen cur) ρ) q = true then prev else bitLen cur := by
      funext cur prev; exact hstep_eval cur prev
    rw [hbd, hst]; rfl
  have hex : ∃ k ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv k ρ) q = false := by
    let L := List.range (bitLen (evalTermPure ρ b) + 1)
    cases hf : L.find? (fun y => !evalSharp (consEnv y ρ) q) with
    | some y =>
        have hy := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hqf : evalSharp (consEnv y ρ) q = false := by
          have hs := List.find?_some hf; simpa [Bool.not_eq_true'] using hs
        exact ⟨y, by omega, hqf⟩
    | none =>
        exfalso
        have hall : ∀ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = true := by
          intro y hy
          have hn := List.find?_eq_none.mp hf y (List.mem_range.mpr (by omega))
          cases h : evalSharp (consEnv y ρ) q with
          | true => rfl
          | false => exfalso; exact hn (by simp [h])
        rw [(evalSharp_sAll_iff ρ b q).mpr hall] at hfalse; cases hfalse
  obtain ⟨hrle, hrf⟩ := hlrn_bounded (evalTermPure ρ b) (Nat.le_refl _)
  rw [heval]
  exact ⟨hrle, hrf hex⟩

/-- Helper: sharply bounded search over `y ∈ [0, |b(ρ)|]` finding a witness satisfying `q(y, ρ)`
whenever `evalSharp ρ (.sEx b q) = true`. -/
private def sExWitnessTerm {ctx : Nat} (b : PV1Term false ctx)
    (q : PV1SharpFormula (ctx + 1)) : PV1Term false ctx :=
  sAllCounterexTerm b (.neg q)

/-- Helper: `sExWitnessTerm b q` finds `y ≤ bitLen(b(ρ))` with `evalSharp (consEnv y ρ) q = true`
whenever `evalSharp ρ (.sEx b q) = true`. -/
private theorem evalTermPure_sExWitnessTerm {ctx : Nat} (ρ : Fin ctx → Nat)
    (b : PV1Term false ctx) (q : PV1SharpFormula (ctx + 1))
    (htrue : evalSharp ρ (.sEx b q) = true) :
    let y := evalTermPure ρ (sExWitnessTerm b q)
    y ≤ bitLen (evalTermPure ρ b) ∧ evalSharp (consEnv y ρ) q = true := by
  have hfalse : evalSharp ρ (.sAll b (.neg q)) = false := by
    cases h : evalSharp ρ (.sAll b (.neg q)) with
    | false => rfl
    | true =>
        obtain ⟨y, hy, hqy⟩ := (evalSharp_sEx_iff ρ b q).mp htrue
        have hny := (evalSharp_sAll_iff ρ b (.neg q)).mp h y hy
        simp only [evalSharp, hqy] at hny; cases hny
  obtain ⟨hle, hnf⟩ := evalTermPure_sAllCounterexTerm ρ b (.neg q) hfalse
  refine ⟨hle, ?_⟩
  simp only [evalSharp, Bool.not_eq_false'] at hnf
  exact hnf

/-- **Uniform Constructive Sequent Witnessing (`pv1PlusAx_sequent_witnessing`):**
Every `PV1PlusAxProof semAx ax Γ Δ` constructively extracts a single unary `AxInstance ax 1` and
an adaptive `PV₁` query tree `T : OracleQueryTree 1 (ctx + 1)` witnessing `Γ ⊢ Δ` with
`T.maxQueries ≤ π.maxAxDepth`. -/
theorem pv1PlusAx_sequent_witnessing {semAx : Bool} {ax : TFNPPrinciple} :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (π : PV1PlusAxProof semAx ax Γ Δ),
      ∃ (I : AxInstance ax 1) (T : OracleQueryTree 1 (ctx + 1)),
        T.maxQueries ≤ π.maxAxDepth ∧ OracleWitnessesSequent I Γ Δ T
  | _, _, _, .ax =>
      ⟨AxInstance.default1 ax, .leaf (pairTerm zeroTerm (fstTerm (.var 0))), Nat.le_refl 0,
        fun ρ wIn wOut hw hrel => by
          cases hrel
          rw [checkWit_listConj_cons_iff] at hw
          rw [checkWit_listDisj_cons_iff]
          left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_fstTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          exact ⟨trivial, hw.1⟩⟩
  | _, _, _, .basicAx h =>
      ⟨AxInstance.default1 ax, .leaf (pairTerm zeroTerm zeroTerm), Nat.le_refl 0,
        fun ρ _ wOut _ hrel => by
          cases hrel
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, sndNat_pairNat,
            checkWit_sharp_iff]
          exact ⟨trivial, t12BasicAx_sound ρ h⟩⟩
  | _, _, _, .trueSharpAx _ h =>
      ⟨AxInstance.default1 ax, .leaf (pairTerm zeroTerm zeroTerm), Nat.le_refl 0,
        fun ρ _ wOut _ hrel => by
          cases hrel
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, sndNat_pairNat,
            checkWit_sharp_iff]
          exact ⟨trivial, h ρ⟩⟩
  | _, _, _, .botL =>
      ⟨AxInstance.default1 ax, .leaf zeroTerm, Nat.le_refl 0,
        fun ρ wIn _ hw _ => by
          rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hw
          simp only [evalSharp] at hw; cases hw.1⟩
  | _, _, _, .topR =>
      ⟨AxInstance.default1 ax, .leaf (pairTerm zeroTerm zeroTerm), Nat.le_refl 0,
        fun ρ _ wOut _ hrel => by
          cases hrel
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, sndNat_pairNat,
            checkWit_sharp_iff, evalSharp]
          exact ⟨trivial, trivial⟩⟩
  | _, _, _, .eqRefl t =>
      ⟨AxInstance.default1 ax, .leaf (pairTerm zeroTerm zeroTerm), Nat.le_refl 0,
        fun ρ _ wOut _ hrel => by
          cases hrel
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, sndNat_pairNat,
            checkWit_sharp_iff, evalSharp, decide_eq_true_eq]
          exact ⟨trivial, trivial⟩⟩
  | _, _, _, .eqSubst t₁ t₂ φ =>
      ⟨AxInstance.default1 ax, .leaf (pairTerm zeroTerm (fstTerm (sndTerm (.var 0)))), Nat.le_refl 0,
        fun ρ wIn wOut hw hrel => by
          cases hrel
          rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, checkWit_listConj_cons_iff] at hw
          simp only [evalSharp, decide_eq_true_eq] at hw
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_fstTerm,
            evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          refine ⟨trivial, ?_⟩
          have h1 := hw.2.1
          rw [evalSharp_checkWit_subst] at h1 ⊢
          have henv : (fun i => evalTermPure ρ (substOne t₂ i)) =
              (fun i => evalTermPure ρ (substOne t₁ i)) := by
            funext i; cases i using Fin.cases with
            | zero => exact hw.1.symm
            | succ j => rfl
          rw [henv]; exact h1⟩
  | _, _, _, .weakenL π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      refine ⟨I, T.subst (substZeroInPlace (sndTerm (.var 0))), by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff] at hIn
      have hrel' := T.relEval_subst I.toSearchProblem (substZeroInPlace (sndTerm (.var 0))) (consEnv wIn ρ) wOut hrel
      rw [env_substZero_snd] at hrel'
      exact hw ρ (sndNat wIn) wOut hIn.2 hrel'
  | _, _, _, .weakenR π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      refine ⟨I, T.mapOut (pairTerm oneTerm (.var 0)), by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut I.toSearchProblem (pairTerm oneTerm (.var 0)) (consEnv wIn ρ) wOut hrel
      rw [checkWit_listDisj_cons_iff]; right
      simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat]
      exact ⟨Nat.one_ne_zero, hw ρ wIn z hIn hz⟩
  | ctx, _, _, .contractL π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (fstTerm (.var 0)) (.var 0))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff] at hIn
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) = consEnv (pairNat (fstNat wIn) wIn) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_fstTerm]
        | succ j => rfl
      rw [henv] at hrel'
      refine hw ρ (pairNat (fstNat wIn) wIn) wOut ?_ hrel'
      rw [checkWit_listConj_cons_iff, fstNat_pairNat, sndNat_pairNat, checkWit_listConj_cons_iff]
      exact ⟨hIn.1, hIn.1, hIn.2⟩
  | ctx, _, _, .contractR π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (.var 0) (sndTerm (.var 0))
      refine ⟨I, T.mapOut post, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut I.toSearchProblem post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      rw [checkWit_listDisj_cons_iff] at hz'
      simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
        evalTermPure_sndTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      rcases hz' with ⟨h0, hφ⟩ | ⟨hne, hrest⟩
      · simp only [h0, ↓reduceIte]
        rw [checkWit_listDisj_cons_iff]; exact Or.inl ⟨h0, hφ⟩
      · simp only [hne, ↓reduceIte]; exact hrest
  | ctx, _, _, .exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (φ := φ) (ψ := ψ) π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (swapConjTerm Γ₁.length (.var 0))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      have hswap : evalSharp (consEnv (evalTermPure (consEnv wIn ρ)
          (swapConjTerm Γ₁.length (.var 0))) ρ)
          (listConj (Γ₁ ++ φ :: ψ :: Γ₂)).checkWitForm = true := by
        have hΓ' : evalSharp (consEnv (evalTermPure (consEnv wIn ρ) (.var 0)) (consEnv wIn ρ))
            (listConj ((Γ₁ ++ ψ :: φ :: Γ₂).map (Sigma1bFormula.rename Fin.succ))).checkWitForm = true := by
          rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn
        have hres := evalSharp_swapConjTerm (consEnv wIn ρ)
          (Γ₁.map (Sigma1bFormula.rename Fin.succ)) (Γ₂.map (Sigma1bFormula.rename Fin.succ))
          (φ.rename Fin.succ) (ψ.rename Fin.succ) (.var 0)
          (by simpa only [List.map_append, List.map_cons] using hΓ')
        simp only [List.length_map] at hres
        rw [← List.map_cons, ← List.map_cons, ← List.map_append, listConj_map_rename,
          evalSharp_checkWit_rename] at hres
        exact hres
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (evalTermPure (consEnv wIn ρ) (swapConjTerm Γ₁.length (.var 0))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [henv] at hrel'
      exact hw ρ _ wOut hswap hrel'
  | ctx, _, _, .exchangeR (Δ₁ := Δ₁) (Δ₂ := Δ₂) (φ := φ) (ψ := ψ) π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) := swapDisjTerm Δ₁.length (.var 0)
      refine ⟨I, T.mapOut post, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut I.toSearchProblem post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      have hout' : evalSharp (consEnv (evalTermPure (consEnv z (consEnv wIn ρ)) (.var 0))
          (consEnv z (consEnv wIn ρ)))
          (listDisj ((Δ₁ ++ φ :: ψ :: Δ₂).map (Sigma1bFormula.rename (fun i => i.succ.succ)))).checkWitForm =
          true := by
        rw [listDisj_map_rename, evalSharp_checkWit_rename]; exact hz'
      have hres := evalSharp_swapDisjTerm (consEnv z (consEnv wIn ρ))
        (Δ₁.map (Sigma1bFormula.rename (fun i => i.succ.succ)))
        (Δ₂.map (Sigma1bFormula.rename (fun i => i.succ.succ)))
        (φ.rename (fun i => i.succ.succ)) (ψ.rename (fun i => i.succ.succ)) (.var 0)
        (by simpa only [List.map_append, List.map_cons] using hout')
      simp only [List.length_map] at hres
      rw [← List.map_cons, ← List.map_cons, ← List.map_append, listDisj_map_rename,
        evalSharp_checkWit_rename] at hres
      exact hres
  | _, _, _, .sharpNegL π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let T' := (T.subst (substZeroInPlace (sndTerm (.var 0)))).mapOut (sndTerm (.var 0))
      refine ⟨I, T', by rw [OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hIn
      simp only [evalSharp, Bool.not_eq_true'] at hIn
      obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem _ _ (consEnv wIn ρ) wOut hrel
      have hz' := T.relEval_subst I.toSearchProblem (substZeroInPlace (sndTerm (.var 0))) (consEnv wIn ρ) z hz
      rw [env_substZero_snd] at hz'
      have hdisj := hw ρ (sndNat wIn) z hIn.2 hz'
      rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at hdisj
      rcases hdisj with ⟨_, hqt⟩ | ⟨_, hΔ⟩
      · rw [hIn.1] at hqt; cases hqt
      · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]; exact hΔ
  | ctx, _, _, .sharpNegR (q := q) π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let T' : OracleQueryTree 1 (ctx + 1) :=
        .branch (q.rename Fin.succ)
          ((T.subst (substZeroInPlace (pairTerm zeroTerm (.var 0)))).mapOut (pairTerm oneTerm (.var 0)))
          (.leaf (pairTerm zeroTerm zeroTerm))
      refine ⟨I, T', by
        simp only [T', OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_mapOut,
          OracleQueryTree.maxQueries_subst, Nat.max_zero, PV1PlusAxProof.maxAxDepth]
        exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T'] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem _ _ (consEnv wIn ρ) wOut ht
          have hz' := T.relEval_subst I.toSearchProblem
            (substZeroInPlace (pairTerm zeroTerm (.var 0))) (consEnv wIn ρ) z hz
          have henv : (fun i => evalTermPure (consEnv wIn ρ) (substZeroInPlace (pairTerm zeroTerm (.var 0)) i)) =
              consEnv (pairNat 0 wIn) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp [substZeroInPlace, evalTermPure_pairTerm]
            | succ j => rfl
          rw [henv] at hz'
          have hΔ := hw ρ (pairNat 0 wIn) z (by
            rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat]
            exact ⟨hc, hIn⟩) hz'
          rw [checkWit_listDisj_cons_iff]; right
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
            fstNat_pairNat, sndNat_pairNat]
          exact ⟨Nat.one_ne_zero, hΔ⟩
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          cases he
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, sndNat_pairNat,
            checkWit_sharp_iff, evalSharp, hc]
          exact ⟨trivial, rfl⟩
  | ctx, _, _, .sharpConjL π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hIn
      simp only [evalSharp, Bool.and_eq_true] at hIn
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat 0 (sndNat wIn))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      refine hw ρ _ wOut ?_ hrel'
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat,
        checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat]
      exact ⟨hIn.1.1, hIn.1.2, hIn.2⟩
  | ctx, _, _, .sharpConjR (q₁ := q₁) d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ) (T₂.tagQueries oneTerm) (T₁.tagQueries zeroTerm)
      refine ⟨I, T, by
        simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          PV1PlusAxProof.maxAxDepth]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hq₂ (Nat.le_max_right _ _), Nat.le_trans hq₁ (Nat.le_max_left _ _)⟩,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          have ht' := OracleQueryTree.relEval_tagRight I₁ I₂ T₂ (consEnv wIn ρ) wOut ht
          have h2 := hw₂ ρ wIn wOut hIn ht'
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at h2
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
          rcases h2 with ⟨h0, hq₂⟩ | ⟨hne, hΔ⟩
          · exact Or.inl ⟨h0, by simp [evalSharp, hc, hq₂]⟩
          · exact Or.inr ⟨hne, hΔ⟩
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          have he' := OracleQueryTree.relEval_tagLeft I₁ I₂ T₁ (consEnv wIn ρ) wOut he
          have h1 := hw₁ ρ wIn wOut hIn he'
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at h1
          rw [checkWit_listDisj_cons_iff]
          rcases h1 with ⟨_, hq₁⟩ | ⟨hne, hΔ⟩
          · rw [hc] at hq₁; cases hq₁
          · exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .sharpDisjL (q₁ := q₁) (q₂ := q₂) d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ) (T₁.tagQueries zeroTerm) (T₂.tagQueries oneTerm)
      refine ⟨I, T, by
        simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          PV1PlusAxProof.maxAxDepth]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hq₁ (Nat.le_max_left _ _), Nat.le_trans hq₂ (Nat.le_max_right _ _)⟩,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hIn
      simp only [evalSharp, Bool.or_eq_true] at hIn
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          have ht' := OracleQueryTree.relEval_tagLeft I₁ I₂ T₁ (consEnv wIn ρ) wOut ht
          exact hw₁ ρ wIn wOut (by
            rw [checkWit_listConj_cons_iff, checkWit_sharp_iff]; exact ⟨hc, hIn.2⟩) ht'
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          have hq₂ : evalSharp ρ q₂ = true := by
            rcases hIn.1 with h1 | h2
            · rw [hc] at h1; cases h1
            · exact h2
          have he' := OracleQueryTree.relEval_tagRight I₁ I₂ T₂ (consEnv wIn ρ) wOut he
          exact hw₂ ρ wIn wOut (by
            rw [checkWit_listConj_cons_iff, checkWit_sharp_iff]; exact ⟨hq₂, hIn.2⟩) he'
  | ctx, _, _, .sharpDisjR π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm)
          (condSharp (.eq (fstTerm (sndTerm (.var 0))) zeroTerm) (pairTerm zeroTerm zeroTerm)
            (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
      refine ⟨I, T.mapOut post, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut I.toSearchProblem post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at hz'
      simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
        evalTermPure_sndTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      rcases hz' with ⟨h0, hq1⟩ | ⟨hne0, hrest⟩
      · simp only [h0, ↓reduceIte]
        rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
        simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, evalSharp, hq1,
          Bool.true_or]
        exact Or.inl ⟨trivial, trivial⟩
      · simp only [hne0, ↓reduceIte]
        rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at hrest
        rcases hrest with ⟨h1, hq2⟩ | ⟨hne1, hΔ⟩
        · simp only [h1, ↓reduceIte]
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, evalSharp, hq2,
            Bool.or_true]
          exact Or.inl ⟨trivial, trivial⟩
        · simp only [hne1, ↓reduceIte]
          rw [checkWit_listDisj_cons_iff]
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          exact Or.inr ⟨Nat.one_ne_zero, hΔ⟩
  | ctx, _, _, .sharpImplL (q₁ := q₁) (q₂ := q₂) d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ)
          (T₂.tagQueries oneTerm)
          (((T₁.subst (substZeroInPlace (sndTerm (.var 0)))).mapOut (sndTerm (.var 0))).tagQueries zeroTerm)
      refine ⟨I, T, by
        simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_subst,
          PV1PlusAxProof.maxAxDepth]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hq₂ (Nat.le_max_right _ _), Nat.le_trans hq₁ (Nat.le_max_left _ _)⟩,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hIn
      simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true'] at hIn
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          have hq₂ : evalSharp ρ q₂ = true := by
            rcases hIn.1 with h1 | h2
            · rw [hc] at h1; cases h1
            · exact h2
          have ht' := OracleQueryTree.relEval_tagRight I₁ I₂ T₂ (consEnv wIn ρ) wOut ht
          exact hw₂ ρ wIn wOut (by
            rw [checkWit_listConj_cons_iff, checkWit_sharp_iff]; exact ⟨hq₂, hIn.2⟩) ht'
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          have he' := OracleQueryTree.relEval_tagLeft I₁ I₂ _ (consEnv wIn ρ) wOut he
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut I₁.toSearchProblem _ _ (consEnv wIn ρ) wOut he'
          have hz' := T₁.relEval_subst I₁.toSearchProblem (substZeroInPlace (sndTerm (.var 0))) (consEnv wIn ρ) z hz
          rw [env_substZero_snd] at hz'
          have h1 := hw₁ ρ (sndNat wIn) z hIn.2 hz'
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at h1
          rcases h1 with ⟨_, hq1⟩ | ⟨_, hΔ⟩
          · rw [hc] at hq1; cases hq1
          · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]; exact hΔ
  | ctx, _, _, .sharpImplR (q₁ := q₁) π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm) (.var 0)
      let T' : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ)
          ((T.subst (substZeroInPlace (pairTerm zeroTerm (.var 0)))).mapOut post)
          (.leaf (pairTerm zeroTerm zeroTerm))
      refine ⟨I, T', by
        simp only [T', OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_mapOut,
          OracleQueryTree.maxQueries_subst, Nat.max_zero, PV1PlusAxProof.maxAxDepth]
        exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T'] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem post _ (consEnv wIn ρ) wOut ht
          have hz' := T.relEval_subst I.toSearchProblem
            (substZeroInPlace (pairTerm zeroTerm (.var 0))) (consEnv wIn ρ) z hz
          have henv : (fun i => evalTermPure (consEnv wIn ρ) (substZeroInPlace (pairTerm zeroTerm (.var 0)) i)) =
              consEnv (pairNat 0 wIn) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp [substZeroInPlace, evalTermPure_pairTerm]
            | succ j => rfl
          rw [henv] at hz'
          have hres := hw ρ (pairNat 0 wIn) z (by
            rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat]
            exact ⟨hc, hIn⟩) hz'
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at hres
          simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
            evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
          rcases hres with ⟨h0, hq2⟩ | ⟨hne0, hΔ⟩
          · simp only [h0, ↓reduceIte]
            rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
            simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, evalSharp,
              hq2, Bool.or_true]
            exact Or.inl ⟨trivial, trivial⟩
          · simp only [hne0, ↓reduceIte]
            rw [checkWit_listDisj_cons_iff]; exact Or.inr ⟨hne0, hΔ⟩
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          cases he
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, evalSharp, hc]
          exact Or.inl ⟨trivial, rfl⟩
  | ctx, _, _, .sAllL (b := b) (q := q) t π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm zeroTerm (sndTerm (sndTerm (.var 0))))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, checkWit_listConj_cons_iff,
        checkWit_sharp_iff] at hIn
      have hle : evalTermPure ρ t ≤ bitLen (evalTermPure ρ b) := by
        have h1 := hIn.1
        simp only [evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm] at h1
        exact h1
      have hqt : evalSharp ρ (q.subst (substOne t)) = true := by
        rw [evalSharp_substOne]; exact (evalSharp_sAll_iff ρ b q).mp hIn.2.1 _ hle
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (sndNat (sndNat wIn))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      exact hw ρ _ wOut (by
        rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat]
        exact ⟨hqt, hIn.2.2⟩) hrel'
  | ctx, _, _, .sAllR (b := b) (q := q) π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let yTerm : PV1Term false (ctx + 1) := (sAllCounterexTerm b q).rename Fin.succ
      let σ : Fin (ctx + 1 + 1) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (.var 0)) (Fin.cases yTerm (fun i => .var i.succ))
      let T' : OracleQueryTree 1 (ctx + 1) :=
        .branch ((PV1SharpFormula.sAll b q).rename Fin.succ)
          (.leaf (pairTerm zeroTerm zeroTerm))
          ((T.subst σ).mapOut (pairTerm oneTerm (sndTerm (.var 0))))
      refine ⟨I, T', by
        simp only [T', OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_mapOut,
          OracleQueryTree.maxQueries_subst, Nat.zero_max, PV1PlusAxProof.maxAxDepth]
        exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T'] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          cases ht
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat]
          exact Or.inl ⟨trivial, hc⟩
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem _ _ (consEnv wIn ρ) wOut he
          have hz' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) z hz
          let y := evalTermPure ρ (sAllCounterexTerm b q)
          obtain ⟨hyLe, hyFalse⟩ := evalTermPure_sAllCounterexTerm ρ b q hc
          have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
              consEnv (pairNat 0 wIn) (consEnv y ρ) := by
            funext i; cases i using Fin.cases with
            | zero => simp [σ, evalTermPure_pairTerm]
            | succ j =>
                cases j using Fin.cases with
                | zero =>
                    change evalTermPure (consEnv wIn ρ) yTerm = y
                    exact evalTermPure_weaken wIn ρ (sAllCounterexTerm b q)
                | succ k => rfl
          rw [henv] at hz'
          have hres := hw (consEnv y ρ) (pairNat 0 wIn) z (by
            rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat]
            refine ⟨?_, ?_⟩
            · simp only [evalSharp, decide_eq_true_eq]
              simp only [evalTermPure_var, evalTermPure_bitLenTerm, evalTermPure_weaken, consEnv_zero]
              exact hyLe
            · rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn) hz'
          rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at hres
          rcases hres with ⟨_, hqt⟩ | ⟨_, hΔ⟩
          · rw [hyFalse] at hqt; cases hqt
          · rw [listDisj_map_rename, evalSharp_checkWit_rename] at hΔ
            rw [checkWit_listDisj_cons_iff]; right
            simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_sndTerm,
              evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
            exact ⟨Nat.one_ne_zero, hΔ⟩
  | ctx, _, _, .sExL (b := b) (q := q) π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let yTerm : PV1Term false (ctx + 1) := (sExWitnessTerm b q).rename Fin.succ
      let σ : Fin (ctx + 1 + 1) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (Fin.cases yTerm (fun i => .var i.succ))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hIn
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      let y := evalTermPure ρ (sExWitnessTerm b q)
      obtain ⟨hyLe, hyTrue⟩ := evalTermPure_sExWitnessTerm ρ b q hIn.1
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat 0 (sndNat wIn))) (consEnv y ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, evalTermPure_pairTerm, evalTermPure_sndTerm]
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                change evalTermPure (consEnv wIn ρ) yTerm = y
                exact evalTermPure_weaken wIn ρ (sExWitnessTerm b q)
            | succ k => rfl
      rw [henv] at hrel'
      have hres := hw (consEnv y ρ) _ wOut (by
        rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat,
          checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat]
        refine ⟨?_, hyTrue, ?_⟩
        · simp only [evalSharp, decide_eq_true_eq]
          simp only [evalTermPure_var, evalTermPure_bitLenTerm, evalTermPure_weaken, consEnv_zero]
          exact hyLe
        · rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn.2) hrel'
      rw [listDisj_map_rename, evalSharp_checkWit_rename] at hres
      exact hres
  | _, _, _, .sExR (b := b) (q := q) t π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      refine ⟨I, T.subst (substZeroInPlace (sndTerm (.var 0))),
        by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_sharp_iff] at hIn
      have hle : evalTermPure ρ t ≤ bitLen (evalTermPure ρ b) := by
        have h1 := hIn.1
        simp only [evalSharp, decide_eq_true_eq, evalTermPure_bitLenTerm] at h1
        exact h1
      have hrel' := T.relEval_subst I.toSearchProblem (substZeroInPlace (sndTerm (.var 0))) (consEnv wIn ρ) wOut hrel
      rw [env_substZero_snd] at hrel'
      have hres := hw ρ (sndNat wIn) wOut hIn.2 hrel'
      rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at hres
      rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff]
      rcases hres with ⟨h0, hqt⟩ | ⟨hne, hΔ⟩
      · rw [evalSharp_substOne] at hqt
        exact Or.inl ⟨h0, (evalSharp_sEx_iff ρ b q).mpr ⟨evalTermPure ρ t, hle, hqt⟩⟩
      · exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .conjL π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (fstTerm (fstTerm (.var 0)))
          (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0))))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_conj_iff] at hIn
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat (fstNat (fstNat wIn)) (pairNat (sndNat (fstNat wIn)) (sndNat wIn))) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_fstTerm,
            evalTermPure_sndTerm]
        | succ j => rfl
      rw [henv] at hrel'
      refine hw ρ _ wOut ?_ hrel'
      rw [checkWit_listConj_cons_iff, fstNat_pairNat, sndNat_pairNat, checkWit_listConj_cons_iff,
        fstNat_pairNat, sndNat_pairNat]
      exact ⟨hIn.1.1, hIn.1.2, hIn.2⟩
  | ctx, _, _, .conjR (φ := φ) (ψ := ψ) d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let post : OracleQueryTree 1 (ctx + 1 + 1) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          ((T₂.rename Fin.succ).tagQueries oneTerm |>.mapOut
            (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
              (pairTerm zeroTerm (pairTerm (sndTerm (.var 1)) (sndTerm (.var 0))))
              (.var 0)))
          (.leaf (.var 0))
      let T : OracleQueryTree 1 (ctx + 1) := (T₁.tagQueries zeroTerm).bind post
      refine ⟨I, T, ?_, fun ρ wIn wOut hIn hrel => ?_⟩
      · have hb := OracleQueryTree.maxQueries_bind (T₁.tagQueries zeroTerm) post
        simp only [OracleQueryTree.maxQueries_tagQueries, post, OracleQueryTree.maxQueries,
          OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_rename,
          Nat.max_zero] at hb
        simp only [T, PV1PlusAxProof.maxAxDepth]
        exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂)
      · obtain ⟨z₁, hz₁, hpost⟩ := OracleQueryTree.relEval_bind I.toSearchProblem _ _ (consEnv wIn ρ) wOut hrel
        have hz₁' := OracleQueryTree.relEval_tagLeft I₁ I₂ T₁ (consEnv wIn ρ) z₁ hz₁
        have h1 := hw₁ ρ wIn z₁ hIn hz₁'
        rw [checkWit_listDisj_cons_iff] at h1
        dsimp only [post] at hpost
        cases hpost with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hφ : evalSharp (consEnv (sndNat z₁) ρ) φ.checkWitForm = true := by
              rcases h1 with ⟨_, hφ⟩ | ⟨hne, _⟩
              · exact hφ
              · exact absurd hc hne
            obtain ⟨z₂, hz₂, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem _ _
              (consEnv z₁ (consEnv wIn ρ)) wOut ht
            have hz₂' := OracleQueryTree.relEval_tagRight I₁ I₂ (T₂.rename Fin.succ) (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂
            have hz₂'' := T₂.relEval_rename I₂.toSearchProblem Fin.succ (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂'
            have h2 := hw₂ ρ wIn z₂ hIn hz₂''
            rw [checkWit_listDisj_cons_iff] at h2
            simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
              evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
            rcases h2 with ⟨h0, hψ⟩ | ⟨hne, hΔ⟩
            · simp only [h0, ↓reduceIte]
              rw [checkWit_listDisj_cons_iff]; left
              simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
                evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_conj_iff]
              exact ⟨trivial, hφ, hψ⟩
            · simp only [hne, ↓reduceIte]
              rw [checkWit_listDisj_cons_iff]; exact Or.inr ⟨hne, hΔ⟩
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            cases he
            rw [checkWit_listDisj_cons_iff]
            rcases h1 with ⟨h0, _⟩ | ⟨hne, hΔ⟩
            · exact absurd h0 hc
            · simp only [evalTermPure_var, consEnv_zero]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .disjL (φ := φ) (ψ := ψ) d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let σ : Fin (ctx + 1) → PV1Term false (ctx + 1) :=
        substZeroInPlace (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0)))
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (.eq (fstTerm (fstTerm (.var 0))) zeroTerm)
          ((T₁.subst σ).tagQueries zeroTerm)
          ((T₂.subst σ).tagQueries oneTerm)
      refine ⟨I, T, by
        simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          OracleQueryTree.maxQueries_subst, PV1PlusAxProof.maxAxDepth]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans hq₁ (Nat.le_max_left _ _), Nat.le_trans hq₂ (Nat.le_max_right _ _)⟩,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_disj_iff] at hIn
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat (sndNat (fstNat wIn)) (sndNat wIn)) ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, substZeroInPlace, evalTermPure_pairTerm, evalTermPure_fstTerm,
            evalTermPure_sndTerm]
        | succ j => rfl
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hφ : evalSharp (consEnv (sndNat (fstNat wIn)) ρ) φ.checkWitForm = true := by
            rcases hIn.1 with ⟨_, hφ⟩ | ⟨hne, _⟩
            · exact hφ
            · exact absurd hc hne
          have ht' := OracleQueryTree.relEval_tagLeft I₁ I₂ (T₁.subst σ) (consEnv wIn ρ) wOut ht
          have ht'' := T₁.relEval_subst I₁.toSearchProblem σ (consEnv wIn ρ) wOut ht'
          rw [henv] at ht''
          exact hw₁ ρ _ wOut (by
            rw [checkWit_listConj_cons_iff, fstNat_pairNat, sndNat_pairNat]; exact ⟨hφ, hIn.2⟩) ht''
      | branchFalse hc he =>
          simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hψ : evalSharp (consEnv (sndNat (fstNat wIn)) ρ) ψ.checkWitForm = true := by
            rcases hIn.1 with ⟨h0, _⟩ | ⟨_, hψ⟩
            · exact absurd h0 hc
            · exact hψ
          have he' := OracleQueryTree.relEval_tagRight I₁ I₂ (T₂.subst σ) (consEnv wIn ρ) wOut he
          have he'' := T₂.relEval_subst I₂.toSearchProblem σ (consEnv wIn ρ) wOut he'
          rw [henv] at he''
          exact hw₂ ρ _ wOut (by
            rw [checkWit_listConj_cons_iff, fstNat_pairNat, sndNat_pairNat]; exact ⟨hψ, hIn.2⟩) he''
  | ctx, _, _, .disjR π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm)
          (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (condSharp (.eq (fstTerm (sndTerm (.var 0))) zeroTerm)
            (pairTerm zeroTerm (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
            (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
      refine ⟨I, T.mapOut post, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut I.toSearchProblem post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      rw [checkWit_listDisj_cons_iff] at hz'
      simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
        evalTermPure_sndTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      rcases hz' with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [h0, ↓reduceIte]
        rw [checkWit_listDisj_cons_iff]; left
        simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
          evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_disj_iff]
        exact ⟨trivial, Or.inl ⟨trivial, hφ⟩⟩
      · simp only [hne0, ↓reduceIte]
        rw [checkWit_listDisj_cons_iff] at hrest
        rcases hrest with ⟨h1, hψ⟩ | ⟨hne1, hΔ⟩
        · simp only [h1, ↓reduceIte]
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_oneTerm,
            evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat,
            checkWit_disj_iff]
          exact ⟨trivial, Or.inr ⟨Nat.one_ne_zero, hψ⟩⟩
        · simp only [hne1, ↓reduceIte]
          rw [checkWit_listDisj_cons_iff]; right
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          exact ⟨Nat.one_ne_zero, hΔ⟩
  | ctx, _, _, .bExL π => by
      obtain ⟨I, T, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
      let σ : Fin (ctx + 1 + 1) → PV1Term false (ctx + 1) :=
        Fin.cases (pairTerm zeroTerm (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0))))
          (Fin.cases (fstTerm (fstTerm (.var 0))) (fun i => .var i.succ))
      refine ⟨I, T.subst σ, by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons_iff, checkWit_bEx_iff] at hIn
      have hrel' := T.relEval_subst I.toSearchProblem σ (consEnv wIn ρ) wOut hrel
      let y := fstNat (fstNat wIn)
      let wb := sndNat (fstNat wIn)
      have henv : (fun i => evalTermPure (consEnv wIn ρ) (σ i)) =
          consEnv (pairNat 0 (pairNat wb (sndNat wIn))) (consEnv y ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp [σ, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm, wb]
        | succ j =>
            cases j using Fin.cases with
            | zero =>
                change evalTermPure (consEnv wIn ρ) (fstTerm (fstTerm (.var 0))) = y
                simp [evalTermPure_fstTerm, y]
            | succ k => rfl
      rw [henv] at hrel'
      have hres := hw (consEnv y ρ) _ wOut (by
        rw [checkWit_listConj_cons_iff, checkWit_sharp_iff, sndNat_pairNat,
          checkWit_listConj_cons_iff, fstNat_pairNat, sndNat_pairNat]
        refine ⟨?_, hIn.1.2, ?_⟩
        · simp only [evalSharp, decide_eq_true_eq]
          simp only [evalTermPure_var, evalTermPure_weaken, consEnv_zero]
          exact hIn.1.1
        · rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn.2) hrel'
      rw [listDisj_map_rename, evalSharp_checkWit_rename] at hres
      exact hres
  | ctx, _, _, .bExR (b := b) (φ := φ) t d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let tW : PV1Term false (ctx + 1 + 1) := (t.rename Fin.succ).rename Fin.succ
      let post : OracleQueryTree 1 (ctx + 1 + 1) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          ((T₂.rename Fin.succ).tagQueries oneTerm |>.mapOut
            (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
              (pairTerm zeroTerm (pairTerm (tW.rename Fin.succ) (sndTerm (.var 0))))
              (.var 0)))
          (.leaf (.var 0))
      let T : OracleQueryTree 1 (ctx + 1) := (T₁.tagQueries zeroTerm).bind post
      refine ⟨I, T, ?_, fun ρ wIn wOut hIn hrel => ?_⟩
      · have hb := OracleQueryTree.maxQueries_bind (T₁.tagQueries zeroTerm) post
        simp only [OracleQueryTree.maxQueries_tagQueries, post, OracleQueryTree.maxQueries,
          OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_rename,
          Nat.max_zero] at hb
        simp only [T, PV1PlusAxProof.maxAxDepth]
        exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂)
      · obtain ⟨z₁, hz₁, hpost⟩ := OracleQueryTree.relEval_bind I.toSearchProblem _ _ (consEnv wIn ρ) wOut hrel
        have hz₁' := OracleQueryTree.relEval_tagLeft I₁ I₂ T₁ (consEnv wIn ρ) z₁ hz₁
        have h1 := hw₁ ρ wIn z₁ hIn hz₁'
        rw [checkWit_listDisj_cons_iff, checkWit_sharp_iff] at h1
        dsimp only [post] at hpost
        cases hpost with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hle : evalTermPure ρ t ≤ evalTermPure ρ b := by
              rcases h1 with ⟨_, hle⟩ | ⟨hne, _⟩
              · simp only [evalSharp, decide_eq_true_eq] at hle; exact hle
              · exact absurd hc hne
            obtain ⟨z₂, hz₂, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem _ _
              (consEnv z₁ (consEnv wIn ρ)) wOut ht
            have hz₂' := OracleQueryTree.relEval_tagRight I₁ I₂ (T₂.rename Fin.succ) (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂
            have hz₂'' := T₂.relEval_rename I₂.toSearchProblem Fin.succ (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂'
            have h2 := hw₂ ρ wIn z₂ hIn hz₂''
            rw [checkWit_listDisj_cons_iff] at h2
            simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
              evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
            rcases h2 with ⟨h0, hφt⟩ | ⟨hne, hΔ⟩
            · simp only [h0, ↓reduceIte]
              rw [checkWit_listDisj_cons_iff]; left
              simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
                evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_bEx_iff,
                tW, evalTermPure_weaken]
              refine ⟨trivial, hle, ?_⟩
              rw [evalSharp_checkWit_subst] at hφt
              have henv : (fun i => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
                funext i; cases i using Fin.cases <;> rfl
              rw [henv] at hφt; exact hφt
            · simp only [hne, ↓reduceIte]
              rw [checkWit_listDisj_cons_iff]; exact Or.inr ⟨hne, hΔ⟩
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            cases he
            rw [checkWit_listDisj_cons_iff]
            rcases h1 with ⟨h0, _⟩ | ⟨hne, hΔ⟩
            · exact absurd h0 hc
            · simp only [evalTermPure_var, consEnv_zero]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .cut A d₁ d₂ => by
      obtain ⟨I₁, T₁, hq₁, hw₁⟩ := pv1PlusAx_sequent_witnessing d₁
      obtain ⟨I₂, T₂, hq₂, hw₂⟩ := pv1PlusAx_sequent_witnessing d₂
      let I := I₁.disjointUnion I₂
      let σ₂ : Fin (ctx + 1) → PV1Term false (ctx + 1 + 1) :=
        Fin.cases (pairTerm (sndTerm (.var 0)) (.var 1)) (fun i => .var i.succ.succ)
      let post : OracleQueryTree 1 (ctx + 1 + 1) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          ((T₂.subst σ₂).tagQueries oneTerm)
          (.leaf (sndTerm (.var 0)))
      let T : OracleQueryTree 1 (ctx + 1) := (T₁.tagQueries zeroTerm).bind post
      refine ⟨I, T, ?_, fun ρ wIn wOut hIn hrel => ?_⟩
      · have hb := OracleQueryTree.maxQueries_bind (T₁.tagQueries zeroTerm) post
        simp only [OracleQueryTree.maxQueries_tagQueries, post, OracleQueryTree.maxQueries,
          OracleQueryTree.maxQueries_subst, Nat.max_zero] at hb
        simp only [T, PV1PlusAxProof.maxAxDepth]
        exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂)
      · obtain ⟨z₁, hz₁, hpost⟩ := OracleQueryTree.relEval_bind I.toSearchProblem _ _ (consEnv wIn ρ) wOut hrel
        have hz₁' := OracleQueryTree.relEval_tagLeft I₁ I₂ T₁ (consEnv wIn ρ) z₁ hz₁
        have h1 := hw₁ ρ wIn z₁ hIn hz₁'
        rw [checkWit_listDisj_cons_iff] at h1
        dsimp only [post] at hpost
        cases hpost with
        | branchTrue hc ht =>
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            have hA : evalSharp (consEnv (sndNat z₁) ρ) A.checkWitForm = true := by
              rcases h1 with ⟨_, hA⟩ | ⟨hne, _⟩
              · exact hA
              · exact absurd hc hne
            have ht' := OracleQueryTree.relEval_tagRight I₁ I₂ (T₂.subst σ₂) (consEnv z₁ (consEnv wIn ρ)) wOut ht
            have ht'' := T₂.relEval_subst I₂.toSearchProblem σ₂ (consEnv z₁ (consEnv wIn ρ)) wOut ht'
            have henv : (fun i => evalTermPure (consEnv z₁ (consEnv wIn ρ)) (σ₂ i)) =
                consEnv (pairNat (sndNat z₁) wIn) ρ := by
              funext i; cases i using Fin.cases with
              | zero =>
                  simp only [σ₂, Fin.cases_zero, evalTermPure_pairTerm, evalTermPure_sndTerm,
                    evalTermPure_var, consEnv_zero]
                  rfl
              | succ j => rfl
            rw [henv] at ht''
            exact hw₂ ρ _ wOut (by
              rw [checkWit_listConj_cons_iff, fstNat_pairNat, sndNat_pairNat]; exact ⟨hA, hIn⟩) ht''
        | branchFalse hc he =>
            simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
              evalTermPure_zeroTerm, consEnv_zero] at hc
            cases he
            rcases h1 with ⟨h0, _⟩ | ⟨_, hΔ⟩
            · exact absurd h0 hc
            · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]; exact hΔ
  | ctx, _, _, .axPrinciple I => by
      let I1 : AxInstance ax 1 := I.packArity1
      let qVec : Fin 1 → PV1Term false (ctx + 1) := fun _ => packTermVec (fun i : Fin ctx => .var i.succ)
      let T : OracleQueryTree 1 (ctx + 1) :=
        .ask qVec (.leaf (pairTerm zeroTerm (pairTerm (.var 0) zeroTerm)))
      refine ⟨I1, T, Nat.le_refl 1, fun ρ wIn wOut _ hrel => ?_⟩
      dsimp only [T] at hrel
      cases hrel with
      | ask ha hleaf =>
          rename_i a
          cases hleaf
          have hq : (fun _ : Fin 1 => evalTermPure (consEnv wIn ρ) (qVec 0)) =
              (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) := by
            funext _
            have hgen : ∀ {k : Nat} (ts : Fin k → PV1Term false ctx),
                evalTermPure (consEnv wIn ρ) (packTermVec (fun i => (ts i).rename Fin.succ)) =
                  evalTermPure ρ (packTermVec ts) := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ m ih =>
                  intro ts
                  simp only [packTermVec, evalTermPure_pairTerm, evalTermPure_weaken]
                  congr 1; exact ih (fun i => ts i.succ)
            exact hgen PV1Term.var
          have ha' : I1.toSearchProblem.IsSolution (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) a := by
            have heq : (fun i : Fin 1 => evalTermPure (consEnv wIn ρ) (qVec i)) =
                (fun _ => evalTermPure (consEnv wIn ρ) (qVec 0)) := by funext i; fin_cases i; rfl
            rw [heq, hq] at ha; exact ha
          have hsol := (I.packArity1_isSolution_iff ρ a).mp ha'
          have ⟨haB, haSharp⟩ := (I.isSolution_iff_sharp ρ a).mp hsol
          rw [checkWit_listDisj_cons_iff]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero,
            fstNat_pairNat, sndNat_pairNat, I.totalityFormula_eq, checkWit_bEx_iff,
            checkWit_sharp_iff]
          exact ⟨trivial, haB, haSharp⟩

/-- **Multi-Use Bounded-Arithmetic Witnessing (`pv1PlusAx_witnessing`):**
Every `PV1PlusAxProof semAx ax [] [R.toSigma1b]` constructively extracts a single unary
`AxInstance ax 1` and a `BoundedTuringReduces R I.toSearchProblem` (compiling to a
polynomial-time `TuringReduces R I.toSearchProblem`) with `maxQueries ≤ π.maxAxDepth`. -/
theorem pv1PlusAx_witnessing {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    (R : PV1SearchProblem ctx) (π : PV1PlusAxProof semAx ax [] [R.toSigma1b]) :
    ∃ (I : AxInstance ax 1) (r : BoundedTuringReduces R I.toSearchProblem),
      r.tree.maxQueries ≤ π.maxAxDepth ∧ Nonempty (TuringReduces R I.toSearchProblem) := by
  obtain ⟨I, T₀, hq, hw⟩ := pv1PlusAx_sequent_witnessing π
  let T : OracleQueryTree 1 ctx :=
    (T₀.subst (Fin.cases zeroTerm PV1Term.var)).mapOut (fstTerm (sndTerm (.var 0)))
  have hT_q : T.maxQueries ≤ π.maxAxDepth := by
    simp only [T, OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_subst]
    exact hq
  let red : BoundedTuringReduces R I.toSearchProblem :=
    { tree := T
      sound := fun ρ y hy => by
        obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut I.toSearchProblem _ _ ρ y hy
        have hz' := T₀.relEval_subst I.toSearchProblem (Fin.cases zeroTerm PV1Term.var) ρ z hz
        have henv : (fun i => evalTermPure ρ (Fin.cases zeroTerm PV1Term.var i)) = consEnv 0 ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [henv] at hz'
        have hdisj := hw ρ 0 z (by
          simp [listConj, Sigma1bFormula.checkWitForm, PV1SharpFormula.rename, evalSharp]) hz'
        rw [checkWit_listDisj_cons_iff] at hdisj
        rcases hdisj with ⟨_, hbex⟩ | ⟨_, hbot⟩
        · rw [PV1SearchProblem.toSigma1b, checkWit_bEx_iff, checkWit_sharp_iff] at hbex
          simp only [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]
          refine ⟨hbex.1, ?_⟩
          have hv := hbex.2
          simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure,
            evalTerm, evalTerm_oneTerm] at hv
          exact of_decide_eq_true hv
        · simp only [listDisj, checkWit_sharp_iff, evalSharp] at hbot; cases hbot }
  exact ⟨I, red, hT_q, ⟨red.toTuring⟩⟩

/-- **Single-Use Many-One Witnessing (`pv1Plus1Ax_manyOne_witnessing`):**
Every single-use `PV1PlusAxProof semAx ax [] [R.toSigma1b]` with `π.maxAxDepth ≤ 1` constructively
extracts a single unary `AxInstance ax 1` and a direct polynomial-time `ManyOneReduces`
(`R ≤_m I.toSearchProblem`, compiling to clocked `BinaryMachine` transducers `BMPolyTimeFn`). -/
theorem pv1Plus1Ax_manyOne_witnessing {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    (R : PV1SearchProblem ctx) (π : PV1PlusAxProof semAx ax [] [R.toSigma1b])
    (h1 : π.maxAxDepth ≤ 1) :
    ∃ (I : AxInstance ax 1), Nonempty (ManyOneReduces R I.toSearchProblem) := by
  obtain ⟨I, r, hq, _⟩ := pv1PlusAx_witnessing R π
  exact ⟨I, ⟨r.toManyOneOfLeOne (Nat.le_trans hq h1)⟩⟩

/-! ## Section 3: Converse Completeness & All Exact Bidirectional Witnessing Equivalences -/

/-- Helper: excluded middle `.sharp (.disj c (.neg c))` in `PV1PlusAxProof` (`maxAxDepth = 0`). -/
private def pv1PlusAx_em {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    (Γ Δ : List (Sigma1bFormula ctx)) (c : PV1SharpFormula ctx) :
    PV1PlusAxProof semAx ax Γ (.sharp (.disj c (.neg c)) :: Δ) :=
  .sharpDisjR (.exchangeR (Δ₁ := []) (.sharpNegR (.ax)))

/-- Helper: `pv1PlusAx_em` has `maxAxDepth = 0`. -/
private theorem maxAxDepth_pv1PlusAx_em {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    (Γ Δ : List (Sigma1bFormula ctx)) (c : PV1SharpFormula ctx) :
    (pv1PlusAx_em (semAx := semAx) (ax := ax) Γ Δ c).maxAxDepth = 0 := rfl

/-- Helper: `Eq.rec` along a formula equality in `Δ` preserves `maxAxDepth`. -/
private theorem maxAxDepth_castR {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    {Γ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx} (h : φ = ψ)
    (π : PV1PlusAxProof semAx ax Γ [φ]) :
    (h ▸ π : PV1PlusAxProof semAx ax Γ [ψ]).maxAxDepth = π.maxAxDepth := by
  subst h; rfl

/-- Helper: `Eq.rec` along a formula equality in `Γ` preserves `maxAxDepth`. -/
private theorem maxAxDepth_castL {semAx : Bool} {ax : TFNPPrinciple} {ctx : Nat}
    {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx} (h : φ = ψ)
    (π : PV1PlusAxProof semAx ax (φ :: Γ) Δ) :
    (h ▸ π : PV1PlusAxProof semAx ax (ψ :: Γ) Δ).maxAxDepth = π.maxAxDepth := by
  subst h; rfl

/-- Helper: `PV1Term.rename id` is the identity. -/
private theorem pv1Term_rename_id {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]; congr 1; funext j; exact pv1Term_rename_id (args j)

/-- Helper: `PV1Term.rename` composes functorially. -/
private theorem pv1Term_rename_comp {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]; congr 1; funext j; exact pv1Term_rename_comp r₁ r₂ (args j)

/-- Helper: `PV1SharpFormula.rename id` is the identity. -/
private theorem pv1Sharp_rename_id :
    ∀ {ctx : Nat} (φ : PV1SharpFormula ctx), φ.rename id = φ
  | _, .top | _, .bot => rfl
  | _, .eq t₁ t₂ => by simp only [PV1SharpFormula.rename, pv1Term_rename_id]
  | _, .le t₁ t₂ => by simp only [PV1SharpFormula.rename, pv1Term_rename_id]
  | _, .neg φ => congrArg PV1SharpFormula.neg (pv1Sharp_rename_id φ)
  | _, .conj φ ψ => congrArg₂ PV1SharpFormula.conj (pv1Sharp_rename_id φ) (pv1Sharp_rename_id ψ)
  | _, .disj φ ψ => congrArg₂ PV1SharpFormula.disj (pv1Sharp_rename_id φ) (pv1Sharp_rename_id ψ)
  | _, .impl φ ψ => congrArg₂ PV1SharpFormula.impl (pv1Sharp_rename_id φ) (pv1Sharp_rename_id ψ)
  | ctx, .sAll b q => by
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [PV1SharpFormula.rename, pv1Term_rename_id, hl, pv1Sharp_rename_id]
  | ctx, .sEx b q => by
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [PV1SharpFormula.rename, pv1Term_rename_id, hl, pv1Sharp_rename_id]

/-- Helper: `PV1SharpFormula.rename` composes functorially. -/
private theorem pv1Sharp_rename_comp :
    ∀ {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (φ : PV1SharpFormula c₁),
      (φ.rename r₁).rename r₂ = φ.rename (r₂ ∘ r₁)
  | _, _, _, _, _, .top | _, _, _, _, _, .bot => rfl
  | _, _, _, r₁, r₂, .eq t₁ t₂ => by simp only [PV1SharpFormula.rename, pv1Term_rename_comp]
  | _, _, _, r₁, r₂, .le t₁ t₂ => by simp only [PV1SharpFormula.rename, pv1Term_rename_comp]
  | _, _, _, r₁, r₂, .neg φ => congrArg PV1SharpFormula.neg (pv1Sharp_rename_comp r₁ r₂ φ)
  | _, _, _, r₁, r₂, .conj φ ψ =>
      congrArg₂ PV1SharpFormula.conj (pv1Sharp_rename_comp r₁ r₂ φ) (pv1Sharp_rename_comp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .disj φ ψ =>
      congrArg₂ PV1SharpFormula.disj (pv1Sharp_rename_comp r₁ r₂ φ) (pv1Sharp_rename_comp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .impl φ ψ =>
      congrArg₂ PV1SharpFormula.impl (pv1Sharp_rename_comp r₁ r₂ φ) (pv1Sharp_rename_comp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .sAll b q => by
      have hl : liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [PV1SharpFormula.rename, pv1Term_rename_comp, pv1Sharp_rename_comp, hl]
  | _, _, _, r₁, r₂, .sEx b q => by
      have hl : liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [PV1SharpFormula.rename, pv1Term_rename_comp, pv1Sharp_rename_comp, hl]

/-- Helper: `Sigma1bFormula.rename id` is the identity. -/
private theorem sigma1b_rename_id :
    ∀ {ctx : Nat} (φ : Sigma1bFormula ctx), φ.rename id = φ
  | _, .sharp q => congrArg Sigma1bFormula.sharp (pv1Sharp_rename_id q)
  | _, .conj φ ψ => congrArg₂ Sigma1bFormula.conj (sigma1b_rename_id φ) (sigma1b_rename_id ψ)
  | _, .disj φ ψ => congrArg₂ Sigma1bFormula.disj (sigma1b_rename_id φ) (sigma1b_rename_id ψ)
  | ctx, .bEx b φ => by
      have hl : liftRen (id : Fin ctx → Fin ctx) = id := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [Sigma1bFormula.rename, pv1Term_rename_id, hl, sigma1b_rename_id]

/-- Helper: `Sigma1bFormula.rename` composes functorially. -/
private theorem sigma1b_rename_comp :
    ∀ {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (φ : Sigma1bFormula c₁),
      (φ.rename r₁).rename r₂ = φ.rename (r₂ ∘ r₁)
  | _, _, _, r₁, r₂, .sharp q => congrArg Sigma1bFormula.sharp (pv1Sharp_rename_comp r₁ r₂ q)
  | _, _, _, r₁, r₂, .conj φ ψ =>
      congrArg₂ Sigma1bFormula.conj (sigma1b_rename_comp r₁ r₂ φ) (sigma1b_rename_comp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .disj φ ψ =>
      congrArg₂ Sigma1bFormula.disj (sigma1b_rename_comp r₁ r₂ φ) (sigma1b_rename_comp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .bEx b φ => by
      have hl : liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [Sigma1bFormula.rename, pv1Term_rename_comp, sigma1b_rename_comp, hl]

/-- Helper: inductive proof construction from any `OracleQueryTree 1 ctx` solving `R` under
variable renaming `ren : Fin ctxR → Fin ctx` and sharply bounded path guard `guard`. -/
private def oracleTree_to_pv1PlusAx {ax : TFNPPrinciple} (I : AxInstance ax 1)
    {ctxR : Nat} (R : PV1SearchProblem ctxR) :
    {ctx : Nat} → (T : OracleQueryTree 1 ctx) → (ren : Fin ctxR → Fin ctx) →
    (guard : PV1SharpFormula ctx) →
    (∀ (ρ : Fin ctx → Nat) (y : Nat),
      evalSharp ρ guard = true → T.RelEval I.toSearchProblem ρ y →
      R.IsSolution (fun i => ρ (ren i)) y) →
    PV1PlusAxProof true ax [.sharp guard] [R.toSigma1b.rename ren]
  | _, .leaf out, ren, guard, hsound =>
      have hle : ∀ ρ, evalSharp ρ (.impl guard (.le out (R.witBound.rename ren))) = true := fun ρ => by
        simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
          evalTermPure_rename]
        cases hg : evalSharp ρ guard with
        | false => exact Or.inl rfl
        | true => exact Or.inr (hsound ρ _ hg (.leaf out ρ)).1
      have hver : ∀ ρ, evalSharp ρ
          (.impl guard ((R.verForm.rename (liftRen ren)).subst (substOne out))) = true := fun ρ => by
        simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true']
        cases hg : evalSharp ρ guard with
        | false => exact Or.inl rfl
        | true =>
            right
            rw [evalSharp_substOne, evalSharp_rename]
            have henv : (fun i => consEnv (evalTermPure ρ out) ρ (liftRen ren i)) =
                consEnv (evalTermPure ρ out) (fun j => ρ (ren j)) := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv]
            simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm]
            exact decide_eq_true (hsound ρ _ hg (.leaf out ρ)).2
      let dLe : PV1PlusAxProof true ax [.sharp guard] [.sharp (.le out (R.witBound.rename ren))] :=
        .cut (.sharp (.impl guard (.le out (R.witBound.rename ren))))
          (.trueSharpAx rfl hle)
          (.sharpImplL .ax (.exchangeL (Γ₁ := []) (.weakenL .ax)))
      let dVer : PV1PlusAxProof true ax [.sharp guard]
          [(Sigma1bFormula.sharp (R.verForm.rename (liftRen ren))).subst (substOne out)] :=
        .cut (.sharp (.impl guard ((R.verForm.rename (liftRen ren)).subst (substOne out))))
          (.trueSharpAx rfl hver)
          (.sharpImplL .ax (.exchangeL (Γ₁ := []) (.weakenL .ax)))
      .bExR out dLe dVer
  | _, .branch c t e, ren, guard, hsound =>
      let dt := oracleTree_to_pv1PlusAx I R t ren (.conj c guard) fun ρ y hg ht => by
        simp only [evalSharp, Bool.and_eq_true] at hg
        exact hsound ρ y hg.2 (.branchTrue hg.1 ht)
      let de := oracleTree_to_pv1PlusAx I R e ren (.conj (.neg c) guard) fun ρ y hg he => by
        simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true'] at hg
        exact hsound ρ y hg.2 (.branchFalse hg.1 he)
      let dt'' : PV1PlusAxProof true ax [.sharp c, .sharp guard] [R.toSigma1b.rename ren] :=
        .cut (.sharp (.conj c guard))
          (.sharpConjR .ax (.exchangeL (Γ₁ := []) .ax))
          (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) (.weakenL dt))))
      let de'' : PV1PlusAxProof true ax [.sharp (.neg c), .sharp guard] [R.toSigma1b.rename ren] :=
        .cut (.sharp (.conj (.neg c) guard))
          (.sharpConjR .ax (.exchangeL (Γ₁ := []) .ax))
          (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) (.weakenL de))))
      .cut (.sharp (.disj c (.neg c)))
        (pv1PlusAx_em [.sharp guard] [R.toSigma1b.rename ren] c)
        (.sharpDisjL dt'' de'')
  | ctx, .ask q cont, ren, guard, hsound =>
      let Iq : AxInstance ax ctx := I.subst q
      let guard' : PV1SharpFormula (ctx + 1) :=
        .conj (.le (.var 0) (Iq.witBound.rename Fin.succ))
          (.conj Iq.solForm (guard.rename Fin.succ))
      let ren' : Fin ctxR → Fin (ctx + 1) := fun i => (ren i).succ
      let dCont := oracleTree_to_pv1PlusAx I R cont ren' guard' fun ρ' y hg' hcont => by
        let a := ρ' 0
        let ρ : Fin ctx → Nat := fun i => ρ' i.succ
        have hρ' : ρ' = consEnv a ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hρ'] at hg' hcont ⊢
        simp only [guard', evalSharp, Bool.and_eq_true, decide_eq_true_eq] at hg'
        simp only [evalTermPure_var, evalTermPure_weaken, evalSharp_weaken, consEnv_zero] at hg'
        have haIq : Iq.toSearchProblem.IsSolution ρ a :=
          (Iq.isSolution_iff_sharp ρ a).mpr ⟨hg'.1, hg'.2.1⟩
        have haI : I.toSearchProblem.IsSolution (fun i => evalTermPure ρ (q i)) a :=
          (I.subst_isSolution_iff q ρ a).mp haIq
        have hren : (fun i => consEnv a ρ (ren' i)) = (fun i => ρ (ren i)) := by
          funext i; rfl
        rw [hren]
        exact hsound ρ y hg'.2.2 (.ask haI hcont)
      have hRenEq : R.toSigma1b.rename ren' = (R.toSigma1b.rename ren).rename Fin.succ :=
        (sigma1b_rename_comp ren Fin.succ R.toSigma1b).symm
      let dGuard : PV1PlusAxProof true ax
          [.sharp (.le (.var 0) (Iq.witBound.rename Fin.succ)), .sharp Iq.solForm,
            .sharp (guard.rename Fin.succ)]
          [.sharp guard', (R.toSigma1b.rename ren).rename Fin.succ] :=
        .sharpConjR .ax
          (.sharpConjR (.exchangeL (Γ₁ := []) .ax)
            (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) .ax))))
      let dBody : PV1PlusAxProof true ax
          [.sharp (.le (.var 0) (Iq.witBound.rename Fin.succ)), .sharp Iq.solForm,
            .sharp (guard.rename Fin.succ)]
          [(R.toSigma1b.rename ren).rename Fin.succ] :=
        .cut (.sharp guard') dGuard
          (.exchangeL (Γ₁ := []) (.weakenL
            (.exchangeL (Γ₁ := []) (.weakenL
              (.exchangeL (Γ₁ := []) (.weakenL (hRenEq ▸ dCont)))))))
      .cut Iq.totalityFormula
        (.axPrinciple Iq)
        (Iq.totalityFormula_eq.symm ▸ .bExL dBody)

/-- `oracleTree_to_pv1PlusAx` has `maxAxDepth ≤ T.maxQueries`! -/
private theorem maxAxDepth_oracleTree_to_pv1PlusAx {ax : TFNPPrinciple} (I : AxInstance ax 1)
    {ctxR : Nat} (R : PV1SearchProblem ctxR) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (ren : Fin ctxR → Fin ctx)
      (guard : PV1SharpFormula ctx)
      (hsound : ∀ (ρ : Fin ctx → Nat) (y : Nat),
        evalSharp ρ guard = true → T.RelEval I.toSearchProblem ρ y →
        R.IsSolution (fun i => ρ (ren i)) y),
      (oracleTree_to_pv1PlusAx I R T ren guard hsound).maxAxDepth ≤ T.maxQueries
  | _, .leaf out, _, _, _ => by
      simp only [oracleTree_to_pv1PlusAx, PV1PlusAxProof.maxAxDepth, OracleQueryTree.maxQueries]
      exact Nat.le_refl 0
  | _, .branch c t e, ren, guard, hsound => by
      have ht := maxAxDepth_oracleTree_to_pv1PlusAx I R t ren (.conj c guard) fun ρ y hg ht => by
        simp only [evalSharp, Bool.and_eq_true] at hg
        exact hsound ρ y hg.2 (.branchTrue hg.1 ht)
      have he := maxAxDepth_oracleTree_to_pv1PlusAx I R e ren (.conj (.neg c) guard) fun ρ y hg he => by
        simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true'] at hg
        exact hsound ρ y hg.2 (.branchFalse hg.1 he)
      simp only [oracleTree_to_pv1PlusAx, PV1PlusAxProof.maxAxDepth, maxAxDepth_pv1PlusAx_em,
        OracleQueryTree.maxQueries, Nat.zero_add, Nat.zero_max]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans ht (Nat.le_max_left _ _), Nat.le_trans he (Nat.le_max_right _ _)⟩
  | ctx, .ask q cont, ren, guard, hsound => by
      let Iq := I.subst q
      let guard' : PV1SharpFormula (ctx + 1) :=
        .conj (.le (.var 0) (Iq.witBound.rename Fin.succ))
          (.conj Iq.solForm (guard.rename Fin.succ))
      have hc := maxAxDepth_oracleTree_to_pv1PlusAx I R cont (fun i => (ren i).succ) guard'
        fun ρ' y hg' hcont => by
          let a := ρ' 0
          let ρ : Fin _ → Nat := fun i => ρ' i.succ
          have hρ' : ρ' = consEnv a ρ := by funext i; cases i using Fin.cases <;> rfl
          rw [hρ'] at hg' hcont ⊢
          simp only [guard', evalSharp, Bool.and_eq_true, decide_eq_true_eq] at hg'
          simp only [evalTermPure_var, evalTermPure_weaken, evalSharp_weaken, consEnv_zero] at hg'
          have haIq : Iq.toSearchProblem.IsSolution ρ a :=
            (Iq.isSolution_iff_sharp ρ a).mpr ⟨hg'.1, hg'.2.1⟩
          have haI : I.toSearchProblem.IsSolution (fun i => evalTermPure ρ (q i)) a :=
            (I.subst_isSolution_iff q ρ a).mp haIq
          have hren : (fun i => consEnv a ρ (ren i).succ) = (fun i => ρ (ren i)) := by
            funext i; rfl
          rw [hren]
          exact hsound ρ y hg'.2.2 (.ask haI hcont)
      dsimp only [guard', Iq] at hc
      simp only [oracleTree_to_pv1PlusAx, PV1PlusAxProof.maxAxDepth, OracleQueryTree.maxQueries,
        maxAxDepth_castL, maxAxDepth_castR, Nat.max_zero]
      omega

/-- **Converse Completeness (`boundedTuring_to_pv1PlusAx`):**
Every `BoundedTuringReduces R I.toSearchProblem` constructs a concrete `PV1PlusAxProof true ax`
proving `[] ⊢ [R.toSigma1b]` with `maxAxDepth ≤ r.tree.maxQueries`. -/
theorem boundedTuring_to_pv1PlusAx {ax : TFNPPrinciple} {ctx : Nat}
    {R : PV1SearchProblem ctx} {I : AxInstance ax 1}
    (r : BoundedTuringReduces R I.toSearchProblem) :
    ∃ π : PV1PlusAxProof true ax [] [R.toSigma1b], π.maxAxDepth ≤ r.tree.maxQueries := by
  let d0 := oracleTree_to_pv1PlusAx I R r.tree id .top fun ρ y _ hrel => r.sound ρ y hrel
  have hid : R.toSigma1b.rename id = R.toSigma1b := sigma1b_rename_id R.toSigma1b
  let π : PV1PlusAxProof true ax [] [R.toSigma1b] := .cut (.sharp .top) .topR (hid ▸ d0)
  refine ⟨π, ?_⟩
  have hd := maxAxDepth_oracleTree_to_pv1PlusAx I R r.tree id .top fun ρ y _ hrel => r.sound ρ y hrel
  simpa only [π, PV1PlusAxProof.maxAxDepth, maxAxDepth_castR, Nat.zero_add] using hd

/-- Helper: `packTermVec` commutes with evaluating `.app (fs i) PV1Term.var`. -/
private theorem evalTermPure_packTermVec_app {ctx : Nat} :
    ∀ {k : Nat} (fs : Fin k → PV1Func false ctx) (ρ : Fin ctx → Nat),
      evalTermPure ρ (packTermVec (fun i => .app (fs i) PV1Term.var)) =
        evalTermPure (fun i => evalPV1Pure (fs i) ρ) (packTermVec PV1Term.var)
  | 0, _, _ => rfl
  | m + 1, fs, ρ => by
      simp only [packTermVec, evalTermPure_pairTerm]
      congr 1
      have hsub : ∀ {n : Nat} (ρ₁ : Fin n → Nat) (ρ₂ : Fin (n + 1) → Nat),
          (∀ i : Fin n, ρ₁ i = ρ₂ i.succ) →
          evalTermPure ρ₁ (packTermVec PV1Term.var) =
            evalTermPure ρ₂ (packTermVec (fun i : Fin n => PV1Term.var i.succ)) := by
        intro n; induction n with
        | zero => intro _ _ _; rfl
        | succ r ih =>
            intro ρ₁ ρ₂ h
            simp only [packTermVec, evalTermPure_pairTerm, evalTermPure_var, h 0]
            congr 1
            -- Direct induction on `packTermVec` with arbitrary term maps:
            have hmap : ∀ {p a b : Nat} (ts₁ : Fin p → PV1Term false a) (ts₂ : Fin p → PV1Term false b)
                (e₁ : Fin a → Nat) (e₂ : Fin b → Nat),
                (∀ i, evalTermPure e₁ (ts₁ i) = evalTermPure e₂ (ts₂ i)) →
                evalTermPure e₁ (packTermVec ts₁) = evalTermPure e₂ (packTermVec ts₂) := by
              intro p; induction p with
              | zero => intro _ _ _ _ _ _ _; rfl
              | succ q ihp =>
                  intro _ _ ts₁ ts₂ e₁ e₂ he
                  simp only [packTermVec, evalTermPure_pairTerm, he 0]
                  congr 1; exact ihp (fun i => ts₁ i.succ) (fun i => ts₂ i.succ) e₁ e₂ (fun i => he i.succ)
            exact hmap _ _ _ _ fun i => by simp only [evalTermPure_var, h i.succ]
      rw [evalTermPure_packTermVec_app (fun i => fs i.succ) ρ]
      exact hsub _ _ fun _ => rfl

/-- **Single-Use Converse Completeness (`manyOne_to_pv1Plus1Ax`):**
Every `ManyOneReduces R I.toSearchProblem` (for ANY arity `ctxQ`) constructs a concrete single-use
`PV1PlusAxProof true ax [] [R.toSigma1b]` with `maxAxDepth ≤ 1`. -/
theorem manyOne_to_pv1Plus1Ax {ax : TFNPPrinciple} {ctx ctxQ : Nat}
    {R : PV1SearchProblem ctx} {I : AxInstance ax ctxQ}
    (r : ManyOneReduces R I.toSearchProblem) :
    ∃ π : PV1PlusAxProof true ax [] [R.toSigma1b], π.maxAxDepth ≤ 1 := by
  let I1 : AxInstance ax 1 := I.packArity1
  let r1 : ManyOneReduces R I1.toSearchProblem :=
    { instMap := fun _ => (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc
      witMap := r.witMap
      sound := fun ρ a ha => by
        have hpack : (fun _ : Fin 1 =>
            evalPV1Pure (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc ρ) =
            (fun _ => evalTermPure (fun i => evalPV1Pure (r.instMap i) ρ) (packTermVec PV1Term.var)) := by
          funext _
          rw [evalPV1Pure_toFunc]
          exact evalTermPure_packTermVec_app r.instMap ρ
        rw [hpack] at ha
        exact r.sound ρ a ((I.packArity1_isSolution_iff _ a).mp ha) }
  obtain ⟨π, hq⟩ := boundedTuring_to_pv1PlusAx r1.toBoundedTuring
  exact ⟨π, hq⟩

/-- **Unified Exact Bidirectional Witnessing Equivalence (`pv1_plus_ax_iff_subclass`):**
For EVERY combinatorial principle `ax : TFNPPrinciple` (`pls`, `eol`, `lonely`, `php`, `wphp`,
`eopl`) and EVERY `PV1SearchProblem R`:
1. **Multi-Use Turing Closure (`≤_T^{O(1)}`):** `R.toSigma1b` is provable in `PV₁(Th_∀) + Ax`
   **iff** there exists `I : AxInstance ax 1` with `BoundedTuringReduces R I.toSearchProblem`
   (which compiles to `TuringReduces R I.toSearchProblem`).
2. **Single-Use Many-One Closure (`≤_m`):** `R.toSigma1b` has a single-use proof (`maxAxDepth ≤ 1`)
   in `PV₁(Th_∀) + Ax` **iff** there exists `I : AxInstance ax 1` with
   `ManyOneReduces R I.toSearchProblem` (compiling to clocked `BinaryMachine` `BMPolyTimeFn`). -/
theorem pv1_plus_ax_iff_subclass (ax : TFNPPrinciple) {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (PV1PlusAxProof true ax [] [R.toSigma1b]) ↔
      ∃ I : AxInstance ax 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
    ((∃ π : PV1PlusAxProof true ax [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
      ∃ I : AxInstance ax 1, Nonempty (ManyOneReduces R I.toSearchProblem)) := by
  constructor
  · constructor
    · rintro ⟨π⟩
      obtain ⟨I, r, _, _⟩ := pv1PlusAx_witnessing R π
      exact ⟨I, ⟨r⟩⟩
    · rintro ⟨I, ⟨r⟩⟩
      obtain ⟨π, _⟩ := boundedTuring_to_pv1PlusAx r
      exact ⟨π⟩
  · constructor
    · rintro ⟨π, h1⟩
      exact pv1Plus1Ax_manyOne_witnessing R π h1
    · rintro ⟨I, ⟨r⟩⟩
      exact manyOne_to_pv1Plus1Ax r

/-! ### 3.1 Characterization 1: `T¹₂ ↔ PLS` (`t12_iff_pls_bridge`) -/

/-- **Characterization 1 (`t12_iff_pls_bridge`, Buss–Krajíček 1994):**
Bridges `KPTStudentTeacherAndT12PLS.t12_iff_pls_witnessing` directly into our uniform
`PV1SearchProblem` / `ManyOneReduces` / `PV1PlusAxProof` framework:
1. Every `PV1PLSInstance P` is provably total in `T¹₂` (`T12Proof [] [P.totalityFormula]`),
2. Every `T¹₂`-provable `PV1SearchProblem R` (`T12Proof [] [R.toSigma1b]`) many-one reduces
   in `PV₁` (`ManyOneReduces`, compiling to `BMPolyTimeFn`) to a `PV1PLSInstance P`,
3. Exact bidirectional equivalence for `PV₁(Th_∀) + PLS` (both multi-use `BoundedTuringReduces`
   and single-use `ManyOneReduces` to `PLS`). -/
theorem t12_iff_pls_bridge :
    (∀ {ctx : Nat} (P : PV1PLSInstance ctx), Nonempty (T12Proof [] [P.totalityFormula])) ∧
    (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
      T12Proof [] [R.toSigma1b] →
      ∃ P : PV1PLSInstance ctx, Nonempty (ManyOneReduces R (plsToSearchProblem P))) ∧
    (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
      (Nonempty (PV1PlusAxProof true .pls [] [R.toSigma1b]) ↔
        ∃ P : PV1PLSInstance 1, Nonempty (BoundedTuringReduces R (plsToSearchProblem P))) ∧
      ((∃ π : PV1PlusAxProof true .pls [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
        ∃ P : PV1PLSInstance 1, Nonempty (ManyOneReduces R (plsToSearchProblem P)))) := by
  refine ⟨fun P => ⟨pls_totality_provable_in_t12 P⟩, fun R π => ?_, fun R => pv1_plus_ax_iff_subclass .pls R⟩
  obtain ⟨P, hP⟩ := t12_sigma1b_witnessing_pls π
  refine ⟨P, ⟨{
    instMap := fun i => .proj i
    witMap := P.proj.toFunc
    sound := fun ρ s hs => by
      have hρ : (fun i => evalPV1Pure (.proj i) ρ) = ρ := funext fun _ => rfl
      rw [hρ, plsToSearchProblem_isSolution_iff] at hs
      obtain ⟨hle, hver⟩ := hP ρ s hs
      rw [evalPV1Pure_toFunc]
      refine ⟨hle, ?_⟩
      simp only [PV1SearchProblem.verForm, evalSigma1b, evalSharp,
        evalTermPure, evalTerm, evalTerm_oneTerm] at hver
      exact of_decide_eq_true hver }⟩⟩

/-! ### 3.2 Characterization 2: `PV₁ + EoL ↔ PPAD` (`pv1_plus_eol_iff_ppad`) -/

/-- **Characterization 2 (`pv1_plus_eol_iff_ppad`, Buss–Johnson 2012):**
A `PV1SearchProblem R` is provably total in `PV₁(Th_∀) + EoL` **iff** `R` reduces via a bounded
`PV₁` Turing reduction (compiling to `TuringReduces`) to `EndOfLine` (`PPAD`), and is provably
total in the single-use fragment `PV₁(Th_∀) + 1·EoL` **iff** `R` many-one reduces (`≤_m`,
compiling to `BMPolyTimeFn`) to `EndOfLine` (`PPAD`). -/
theorem pv1_plus_eol_iff_ppad {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (PV1PlusAxProof true .eol [] [R.toSigma1b]) ↔
      ∃ I : PV1EndOfLineInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
    ((∃ π : PV1PlusAxProof true .eol [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
      ∃ I : PV1EndOfLineInstance 1, Nonempty (ManyOneReduces R I.toSearchProblem)) :=
  pv1_plus_ax_iff_subclass .eol R

/-! ### 3.3 Characterization 3: `PV₁ + Lonely ↔ PPA` (`pv1_plus_lonely_iff_ppa`) -/

/-- **Characterization 3 (`pv1_plus_lonely_iff_ppa`, Buss–Johnson 2012):**
A `PV1SearchProblem R` is provably total in `PV₁(Th_∀) + Lonely` **iff** `R` reduces via a bounded
`PV₁` Turing reduction to `Lonely` (`PPA`), and is provably total in the single-use fragment
`PV₁(Th_∀) + 1·Lonely` **iff** `R` many-one reduces (`≤_m`) to `Lonely` (`PPA`). -/
theorem pv1_plus_lonely_iff_ppa {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (PV1PlusAxProof true .lonely [] [R.toSigma1b]) ↔
      ∃ I : PV1LonelyInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
    ((∃ π : PV1PlusAxProof true .lonely [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
      ∃ I : PV1LonelyInstance 1, Nonempty (ManyOneReduces R I.toSearchProblem)) :=
  pv1_plus_ax_iff_subclass .lonely R

/-! ### 3.4 Characterization 4: `PV₁ + PHP ↔ PPP` (`pv1_plus_php_iff_ppp`) -/

/-- **Characterization 4 (`pv1_plus_php_iff_ppp`, Buss–Johnson 2012):**
A `PV1SearchProblem R` is provably total in `PV₁(Th_∀) + PHP` **iff** `R` reduces via a bounded
`PV₁` Turing reduction to `Pigeon` (`PPP`), and is provably total in the single-use fragment
`PV₁(Th_∀) + 1·PHP` **iff** `R` many-one reduces (`≤_m`) to `Pigeon` (`PPP`). -/
theorem pv1_plus_php_iff_ppp {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (PV1PlusAxProof true .php [] [R.toSigma1b]) ↔
      ∃ I : PV1PigeonInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
    ((∃ π : PV1PlusAxProof true .php [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
      ∃ I : PV1PigeonInstance 1, Nonempty (ManyOneReduces R I.toSearchProblem)) :=
  pv1_plus_ax_iff_subclass .php R

/-! ### 3.5 Characterization 5: `PV₁ + WPHP ↔ PWPP` & `APC₁` Bridge (`pv1_plus_wphp_iff_pwpp`) -/

/-- **Characterization 5 (`pv1_plus_wphp_iff_pwpp`, Jeřábek / Buss–Johnson 2012):**
A `PV1SearchProblem R` is provably total in `PV₁(Th_∀) + WPHP` **iff** `R` reduces via a bounded
`PV₁` Turing reduction to `WeakPigeon` (`PWPP`), and is provably total in the single-use fragment
`PV₁(Th_∀) + 1·WPHP` **iff** `R` many-one reduces (`≤_m`) to `WeakPigeon` (`PWPP`). -/
theorem pv1_plus_wphp_iff_pwpp {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (PV1PlusAxProof true .wphp [] [R.toSigma1b]) ↔
      ∃ I : PV1WeakPigeonInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
    ((∃ π : PV1PlusAxProof true .wphp [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
      ∃ I : PV1WeakPigeonInstance 1, Nonempty (ManyOneReduces R I.toSearchProblem)) :=
  pv1_plus_ax_iff_subclass .wphp R

/-- **Connection to `PV1BoundedArithmetic` `APC₁` (`rwphp_provable_in_pv1_plus_wphp`):**
Every `PV1RWPHPInstance I` is provably total in single-use `PV₁(Th_∀) + WPHP`, while in the
relativized setting of `PNP.PV1BoundedArithmetic`, `APC₁` proves `rwPHP` whereas `PV₁` and `APX₁`
cannot. -/
theorem rwphp_provable_in_pv1_plus_wphp :
    (∀ {ctx : Nat} (I : PV1RWPHPInstance ctx),
      ∃ π : PV1PlusAxProof true .wphp [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 1) ∧
    Nonempty (PV1APC1Proof [] [] pv1RwphpBody) ∧
    ¬ PV1SeqProof true [] [] pv1RwphpBody ∧
    ¬ PV1APX1Proof [] [] pv1RwphpBody :=
  ⟨fun I => manyOne_to_pv1Plus1Ax (rwphp_reduces_to_pwpp I),
   ⟨pv1_apc1_proves_rwphp⟩,
   pv1_unprovable_rwphp,
   pv1_apx1_unprovable_rwphp⟩

/-! ### 3.6 Characterization 6: `PV₁ + EOPL ↔ CLS` (`pv1_plus_eopl_iff_cls`) -/

/-- **Characterization 6 (`pv1_plus_eopl_iff_cls`):**
A `PV1SearchProblem R` is provably total in `PV₁(Th_∀) + EOPL` **iff** `R` reduces via a bounded
`PV₁` Turing reduction to `EndOfPotentialLine` (`CLS`), and is provably total in single-use
`PV₁(Th_∀) + 1·EOPL` **iff** `R` many-one reduces (`≤_m`) to `EndOfPotentialLine` (`CLS`). -/
theorem pv1_plus_eopl_iff_cls {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (PV1PlusAxProof true .eopl [] [R.toSigma1b]) ↔
      ∃ I : PV1CLSInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
    ((∃ π : PV1PlusAxProof true .eopl [] [R.toSigma1b], π.maxAxDepth ≤ 1) ↔
      ∃ I : PV1CLSInstance 1, Nonempty (ManyOneReduces R I.toSearchProblem)) :=
  pv1_plus_ax_iff_subclass .eopl R

/-! ## Section 4: Syntactic Theory Inclusions Directly from the Reduction Lattice -/

/-- Uniform syntactic proof translation `PV1PlusAxProof.translateAx`:
given a uniform derivation of every `AxInstance ax₁ ctx` totality formula inside
`PV1PlusAxProof true ax₂ [] [I.totalityFormula]`, translates ANY `PV1PlusAxProof true ax₁ Γ Δ`
structurally into `PV1PlusAxProof true ax₂ Γ Δ`! -/
def PV1PlusAxProof.translateAx {ax₁ ax₂ : TFNPPrinciple}
    (hAx : ∀ {ctx : Nat} (I : AxInstance ax₁ ctx),
      PV1PlusAxProof true ax₂ [] [I.totalityFormula]) :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof true ax₁ Γ Δ → PV1PlusAxProof true ax₂ Γ Δ
  | _, _, _, .ax => .ax
  | _, _, _, .basicAx h => .basicAx h
  | _, _, _, .trueSharpAx hsem h => .trueSharpAx hsem h
  | _, _, _, .botL => .botL
  | _, _, _, .topR => .topR
  | _, _, _, .eqRefl t => .eqRefl t
  | _, _, _, .eqSubst t₁ t₂ φ => .eqSubst t₁ t₂ φ
  | _, _, _, .weakenL π => .weakenL (translateAx hAx π)
  | _, _, _, .weakenR π => .weakenR (translateAx hAx π)
  | _, _, _, .contractL π => .contractL (translateAx hAx π)
  | _, _, _, .contractR π => .contractR (translateAx hAx π)
  | _, _, _, .exchangeL π => .exchangeL (translateAx hAx π)
  | _, _, _, .exchangeR π => .exchangeR (translateAx hAx π)
  | _, _, _, .sharpNegL π => .sharpNegL (translateAx hAx π)
  | _, _, _, .sharpNegR π => .sharpNegR (translateAx hAx π)
  | _, _, _, .sharpConjL π => .sharpConjL (translateAx hAx π)
  | _, _, _, .sharpConjR d₁ d₂ => .sharpConjR (translateAx hAx d₁) (translateAx hAx d₂)
  | _, _, _, .sharpDisjL d₁ d₂ => .sharpDisjL (translateAx hAx d₁) (translateAx hAx d₂)
  | _, _, _, .sharpDisjR π => .sharpDisjR (translateAx hAx π)
  | _, _, _, .sharpImplL d₁ d₂ => .sharpImplL (translateAx hAx d₁) (translateAx hAx d₂)
  | _, _, _, .sharpImplR π => .sharpImplR (translateAx hAx π)
  | _, _, _, .sAllL t π => .sAllL t (translateAx hAx π)
  | _, _, _, .sAllR π => .sAllR (translateAx hAx π)
  | _, _, _, .sExL π => .sExL (translateAx hAx π)
  | _, _, _, .sExR t π => .sExR t (translateAx hAx π)
  | _, _, _, .conjL π => .conjL (translateAx hAx π)
  | _, _, _, .conjR d₁ d₂ => .conjR (translateAx hAx d₁) (translateAx hAx d₂)
  | _, _, _, .disjL d₁ d₂ => .disjL (translateAx hAx d₁) (translateAx hAx d₂)
  | _, _, _, .disjR π => .disjR (translateAx hAx π)
  | _, _, _, .bExL π => .bExL (translateAx hAx π)
  | _, _, _, .bExR t d₁ d₂ => .bExR t (translateAx hAx d₁) (translateAx hAx d₂)
  | _, _, _, .cut A d₁ d₂ => .cut A (translateAx hAx d₁) (translateAx hAx d₂)
  | _, Γ, _ :: Δ, .axPrinciple I =>
      List.append_nil Γ ▸ weakenLList Γ (weakenRSingle Δ (hAx I))

/-- Helper: convert `PV1PlusAxProof true ax [] [I.toSearchProblem.toSigma1b]` into
`PV1PlusAxProof true ax [] [I.totalityFormula]` (since both encode the exact same witness
predicate up to `evalPV1_sharpToFunc`). -/
private def searchProblemProof_to_totalityProof {ax₁ ax₂ : TFNPPrinciple} {ctx : Nat}
    (I : AxInstance ax₁ ctx)
    (π : PV1PlusAxProof true ax₂ [] [I.toSearchProblem.toSigma1b]) :
    PV1PlusAxProof true ax₂ [] [I.totalityFormula] :=
  let b := I.witBound
  have hbw : I.toSearchProblem.witBound = b := by cases ax₁ <;> rfl
  have himp : ∀ ρ : Fin (ctx + 1) → Nat,
      evalSharp ρ (.impl I.toSearchProblem.verForm I.solForm) = true := fun ρ => by
    let y := ρ 0
    let ρ₀ : Fin ctx → Nat := fun i => ρ i.succ
    have hρ : ρ = consEnv y ρ₀ := by funext i; cases i using Fin.cases <;> rfl
    rw [hρ]
    simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true']
    cases hv : evalSharp (consEnv y ρ₀) I.toSearchProblem.verForm with
    | false => exact Or.inl rfl
    | true =>
        right
        simp only [PV1SearchProblem.verForm, evalSharp, decide_eq_true_eq] at hv
        simp only [evalTermPure, evalTerm, evalTerm_oneTerm] at hv
        cases ax₁ with
        | none => rfl
        | pls | eol | lonely | php | wphp | eopl =>
            simp only [AxInstance.toSearchProblem, plsToSearchProblem,
              PV1EndOfLineInstance.toSearchProblem, PV1LonelyInstance.toSearchProblem,
              PV1PigeonInstance.toSearchProblem, PV1WeakPigeonInstance.toSearchProblem,
              PV1CLSInstance.toSearchProblem, AxInstance.solForm] at hv ⊢
            change evalPV1Pure (PV1SharpFormula.toFunc _) (consEnv y ρ₀) = 1 at hv
            rw [evalPV1_sharpToFunc] at hv
            cases hsh : evalSharp (consEnv y ρ₀) _ with
            | true => rfl
            | false => rw [hsh] at hv; cases hv
  have hsub : ((Sigma1bFormula.sharp I.solForm).rename (liftRen Fin.succ)).subst (substOne (.var 0)) =
      .sharp I.solForm := by
    simp only [Sigma1bFormula.rename, Sigma1bFormula.subst, PV1SharpFormula.subst_rename]
    congr 1
    have hid : (fun i : Fin (ctx + 1) => substOne (b := false) (.var 0) (liftRen Fin.succ i)) =
        PV1Term.var := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hid, PV1SharpFormula.subst_var]
  let dBody : PV1PlusAxProof true ax₂
      [.sharp (.le (.var 0) (b.rename Fin.succ)), .sharp I.toSearchProblem.verForm]
      [.sharp I.solForm] :=
    .cut (.sharp (.impl I.toSearchProblem.verForm I.solForm))
      (.trueSharpAx rfl himp)
      (.sharpImplL (.exchangeL (Γ₁ := []) .ax)
        (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) (.weakenL .ax)))))
  let dStep : PV1PlusAxProof true ax₂
      [.sharp (.le (.var 0) (b.rename Fin.succ)), .sharp I.toSearchProblem.verForm]
      [I.totalityFormula.rename Fin.succ] :=
    I.totalityFormula_eq.symm ▸ .bExR (.var 0) .ax (hsub.symm ▸ dBody)
  have hEx : I.toSearchProblem.toSigma1b = .bEx b (.sharp I.toSearchProblem.verForm) := by
    rw [PV1SearchProblem.toSigma1b, hbw]
  .cut I.toSearchProblem.toSigma1b (.exchangeR (Δ₁ := []) (.weakenR π)) (hEx.symm ▸ .bExL dStep)

/-- Helper: lift any reduction `∀ I, ManyOneReduces I.toSearchProblem (f I).toSearchProblem`
to a full syntactic theory inclusion `PV1PlusAxProof true ax₁ Γ Δ → PV1PlusAxProof true ax₂ Γ Δ`. -/
private def theoryInclusion_of_manyOne {ax₁ ax₂ : TFNPPrinciple}
    (red : ∀ {ctx : Nat} (I : AxInstance ax₁ ctx),
      Σ (J : AxInstance ax₂ ctx), ManyOneReduces I.toSearchProblem J.toSearchProblem)
    {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : PV1PlusAxProof true ax₁ Γ Δ) :
    PV1PlusAxProof true ax₂ Γ Δ :=
  PV1PlusAxProof.translateAx (fun I =>
    let ⟨J, r⟩ := red I
    let I1 : AxInstance ax₂ 1 := J.packArity1
    let r1 : ManyOneReduces I.toSearchProblem I1.toSearchProblem :=
      { instMap := fun _ => (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc
        witMap := r.witMap
        sound := fun ρ a ha => by
          have hpack : (fun _ : Fin 1 =>
              evalPV1Pure (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc ρ) =
              (fun _ => evalTermPure (fun i => evalPV1Pure (r.instMap i) ρ) (packTermVec PV1Term.var)) := by
            funext _
            rw [evalPV1Pure_toFunc]
            exact evalTermPure_packTermVec_app r.instMap ρ
          rw [hpack] at ha
          exact r.sound ρ a ((J.packArity1_isSolution_iff _ a).mp ha) }
    let d0 := oracleTree_to_pv1PlusAx I1 I.toSearchProblem r1.toBoundedTuring.tree id .top
      fun ρ y _ hrel => r1.toBoundedTuring.sound ρ y hrel
    let dSp : PV1PlusAxProof true ax₂ [] [I.toSearchProblem.toSigma1b] :=
      .cut (.sharp .top) .topR (sigma1b_rename_id I.toSearchProblem.toSigma1b ▸ d0)
    searchProblemProof_to_totalityProof I dSp) π

/-- **Syntactic Theory Inclusion 1 (`pv1_wphp_subseteq_php`, `PV₁ + WPHP ⊆ PV₁ + PHP`):**
Every sequent provable in `PV₁(Th_∀) + WPHP` is provable in `PV₁(Th_∀) + PHP`. -/
def pv1_wphp_subseteq_php {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : PV1PlusAxProof true .wphp Γ Δ) : PV1PlusAxProof true .php Γ Δ :=
  theoryInclusion_of_manyOne (ax₁ := .wphp) (ax₂ := .php)
    (fun I => ⟨PV1WeakPigeonInstance.toPigeon I, pwpp_reduces_to_ppp I⟩) π

/-- **Syntactic Theory Inclusion 2 (`pv1_eol_subseteq_lonely`, `PV₁ + EoL ⊆ PV₁ + Lonely`):**
Every sequent provable in `PV₁(Th_∀) + EoL` is provable in `PV₁(Th_∀) + Lonely`. -/
def pv1_eol_subseteq_lonely {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : PV1PlusAxProof true .eol Γ Δ) : PV1PlusAxProof true .lonely Γ Δ :=
  theoryInclusion_of_manyOne (ax₁ := .eol) (ax₂ := .lonely)
    (fun I => ⟨PV1EndOfLineInstance.toLonely I, ppad_reduces_to_ppa I⟩) π

/-- **Syntactic Theory Inclusion 3 (`pv1_eol_subseteq_php`, `PV₁ + EoL ⊆ PV₁ + PHP`):**
Every sequent provable in `PV₁(Th_∀) + EoL` is provable in `PV₁(Th_∀) + PHP`. -/
def pv1_eol_subseteq_php {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : PV1PlusAxProof true .eol Γ Δ) : PV1PlusAxProof true .php Γ Δ :=
  theoryInclusion_of_manyOne (ax₁ := .eol) (ax₂ := .php)
    (fun I => ⟨PV1EndOfLineInstance.toPigeon I, ppad_reduces_to_ppp I⟩) π

/-- **Syntactic Theory Inclusion 4 (`pv1_eopl_subseteq_eol_and_pls`, `PV₁ + EOPL ⊆ (PV₁ + EoL) ∩ (PV₁ + PLS)`):**
Every sequent provable in `PV₁(Th_∀) + EOPL` is provable in BOTH `PV₁(Th_∀) + EoL` and
`PV₁(Th_∀) + PLS`. -/
def pv1_eopl_subseteq_eol_and_pls {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    (π : PV1PlusAxProof true .eopl Γ Δ) :
    PV1PlusAxProof true .eol Γ Δ × PV1PlusAxProof true .pls Γ Δ :=
  (theoryInclusion_of_manyOne (ax₁ := .eopl) (ax₂ := .eol)
      (fun I => ⟨PV1CLSInstance.toEndOfLine I, eopl_reduces_to_ppad I⟩) π,
   theoryInclusion_of_manyOne (ax₁ := .eopl) (ax₂ := .pls)
      (fun I => ⟨PV1CLSInstance.toPLS I, eopl_reduces_to_pls I⟩) π)

/-- **Syntactic Bridge into `T¹₂` (`pv1_eopl_and_pls_in_t12`):**
Every `PV1PLSInstance P` has a finitary `T12Proof [] [P.totalityFormula]`, and every
`PV1CLSInstance I` has a finitary `T12Proof [] [I.toPLS.totalityFormula]` (via `Σᵇ₁-IND` in
`T¹₂`), embedding `PV₁ + PLS` (finitary `semAx = false`) directly into `T¹₂`! -/
def pv1_pls_finitary_subseteq_t12 :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof false .pls Γ Δ → T12Proof Γ Δ
  | _, _, _, .ax => .ax
  | _, _, _, .basicAx h => .basicAx h
  | _, _, _, .trueSharpAx hsem _ => nomatch hsem
  | _, _, _, .botL => .botL
  | _, _, _, .topR => .topR
  | _, _, _, .eqRefl t => .eqRefl t
  | _, _, _, .eqSubst t₁ t₂ φ => .eqSubst t₁ t₂ φ
  | _, _, _, .weakenL π => .weakenL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .weakenR π => .weakenR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .contractL π => .contractL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .contractR π => .contractR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .exchangeL π => .exchangeL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .exchangeR π => .exchangeR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sharpNegL π => .sharpNegL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sharpNegR π => .sharpNegR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sharpConjL π => .sharpConjL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sharpConjR d₁ d₂ =>
      .sharpConjR (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, _, _, .sharpDisjL d₁ d₂ =>
      .sharpDisjL (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, _, _, .sharpDisjR π => .sharpDisjR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sharpImplL d₁ d₂ =>
      .sharpImplL (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, _, _, .sharpImplR π => .sharpImplR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sAllL t π => .sAllL t (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sAllR π => .sAllR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sExL π => .sExL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .sExR t π => .sExR t (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .conjL π => .conjL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .conjR d₁ d₂ =>
      .conjR (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, _, _, .disjL d₁ d₂ =>
      .disjL (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, _, _, .disjR π => .disjR (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .bExL π => .bExL (pv1_pls_finitary_subseteq_t12 π)
  | _, _, _, .bExR t d₁ d₂ =>
      .bExR t (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, _, _, .cut A d₁ d₂ =>
      .cut A (pv1_pls_finitary_subseteq_t12 d₁) (pv1_pls_finitary_subseteq_t12 d₂)
  | _, Γ, _ :: Δ, .axPrinciple P =>
      let rec wL : (Γ₀ : List (Sigma1bFormula _)) → T12Proof [] (P.totalityFormula :: Δ) →
          T12Proof Γ₀ (P.totalityFormula :: Δ)
        | [], d => d
        | _ :: gs, d => .weakenL (wL gs d)
      let rec wR : (Δ₀ : List (Sigma1bFormula _)) → T12Proof [] [P.totalityFormula] →
          T12Proof [] (P.totalityFormula :: Δ₀)
        | [], d => d
        | _ :: ds, d => .exchangeR (Δ₁ := []) (.weakenR (wR ds d))
      wL Γ (wR Δ (pls_totality_provable_in_t12 P))

/-! ## Section 5: Relativized Strict Extensions over `S¹₂(α)` & Master Synthesis -/

/-- Relativized `TFNP` combinatorial principles from `PNP.RelativizedBoundedArithmeticSeparations`. -/
inductive RelTFNPPrinciple : Type
  | eol
  | php
  | wphp
  deriving DecidableEq, Repr

/-- Canonical relativized `∀Σ₁ᵇ(α)` sentence for each `RelTFNPPrinciple`. -/
def RelTFNPPrinciple.axiomForm : RelTFNPPrinciple → RelBussForm 1
  | .eol => endOfLineForm
  | .php => phpForm
  | .wphp => wphpForm

/-- Syntactic sequent calculus `RelS12PlusAxProof ax ctx Γ Δ` extending `S¹₂(α)` (`S12AlphaProof`)
with all substituted instances of `ax.axiomForm` and closed under `Σ₁ᵇ(α)` cuts and weakening. -/
inductive RelS12PlusAxProof (ax : RelTFNPPrinciple) :
    (ctx : Nat) → List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ofS12 {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (π : S12AlphaProof ctx Γ Δ) :
      RelS12PlusAxProof ax ctx Γ Δ
  | axInst {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx) :
      RelS12PlusAxProof ax ctx Γ (ax.axiomForm.subst (fun _ => t) :: Δ)
  | weakenL {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
      (π : RelS12PlusAxProof ax ctx Γ Δ) : RelS12PlusAxProof ax ctx (φ :: Γ) Δ
  | weakenR {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
      (π : RelS12PlusAxProof ax ctx Γ Δ) : RelS12PlusAxProof ax ctx Γ (φ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (RelBussForm ctx)} (φ : RelBussForm ctx)
      (hφ : IsRelSigma1b φ = true)
      (d₁ : RelS12PlusAxProof ax ctx Γ (φ :: Δ))
      (d₂ : RelS12PlusAxProof ax ctx (φ :: Γ) Δ) :
      RelS12PlusAxProof ax ctx Γ Δ

/-- Helper: 2-element fixed-width packing bound and slot projections for `maxRowPack`. -/
private theorem padAppend2_props (M i j : Nat) (hi : i ≤ M) (hj : j ≤ M) :
    let p := BussS12Witnessing.padAppendNat M (BussS12Witnessing.padAppendNat M 0 i) j
    p ≤ smash 3 M ∧
    BussS12Witnessing.seqGetNat (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat M 1) p) 0 = i ∧
    BussS12Witnessing.seqGetNat (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat M 1) p) 1 = j := by
  intro p
  let B := bitLen M
  have hlti : i < 2 ^ B := Nat.lt_of_le_of_lt hi (lt_two_pow_bitLen M)
  have hltj : j < 2 ^ B := Nat.lt_of_le_of_lt hj (lt_two_pow_bitLen M)
  have hposB : 0 < 2 ^ B := Nat.two_pow_pos B
  have hp_eq : p = i * 2 ^ B + j := by
    simp only [p, BussS12Witnessing.padAppendNat, B, Nat.zero_mul, Nat.zero_add,
      Nat.mod_eq_of_lt hlti, Nat.mod_eq_of_lt hltj]
  have hsmash : smash 3 M = 2 ^ (2 * B) := by
    have hbl3 : bitLen 3 = 2 := by
      rw [bitLen_pos (by omega), show (3 : Nat) / 2 = 1 by decide, bitLen_pos (by omega),
        show (1 : Nat) / 2 = 0 by decide, bitLen_zero]
    simp only [smash, hbl3, B]
  have hle : p ≤ smash 3 M := by
    rw [hp_eq, hsmash, Nat.two_mul, Nat.pow_add]
    have hmul : (i + 1) * 2 ^ B ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  have hbl1 : bitLen 1 = 1 := by
    rw [bitLen_pos (by omega), show (1 : Nat) / 2 = 0 by decide, bitLen_zero]
  have hget0 : BussS12Witnessing.seqGetNat
      (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat M 1) p) 0 = i := by
    simp only [BussS12Witnessing.seqGetNat, BussS12Witnessing.fstNat_pairNat,
      BussS12Witnessing.sndNat_pairNat, hbl1, Nat.sub_zero, Nat.one_mul, hp_eq]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hposB, Nat.div_eq_of_lt hltj, Nat.zero_add]
    exact Nat.mod_eq_of_lt hlti
  have hget1 : BussS12Witnessing.seqGetNat
      (BussS12Witnessing.pairNat (BussS12Witnessing.pairNat M 1) p) 1 = j := by
    simp only [BussS12Witnessing.seqGetNat, BussS12Witnessing.fstNat_pairNat,
      BussS12Witnessing.sndNat_pairNat, hbl1, Nat.sub_self, Nat.zero_mul,
      Nat.pow_zero, Nat.div_one, hp_eq]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hltj
  exact ⟨hle, hget0, hget1⟩

/-- **All-Oracle Validity of Relativized `PHP(α)` (`rel_php_valid`):**
For every oracle `α : Oracle` and every `N : Nat`, `RelSat α (fun _ => N) phpForm` holds. -/
theorem rel_php_valid (α : Oracle) (N : Nat) : RelSat α (fun _ => N) phpForm := by
  cases N with
  | zero =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [phpBody, RelSat, evalRelTerm_zero, evalRelTerm]
      exact Or.inl rfl
  | succ m =>
      set N := m + 1
      have h0c : ∀ (x : Nat) (ρ : Fin 1 → Nat), consEnv x ρ 0 = x := fun _ _ => rfl
      have h1c : ∀ (x : Nat) (ρ : Fin 1 → Nat), consEnv x ρ 1 = ρ 0 := fun _ _ => rfl
      let f : Nat → Nat := fun x => Nat.min (α x) N
      let L := List.range (N + 1)
      cases hf : L.find? (fun x => f x == N) with
      | some i =>
          have hi : i ≤ N := by
            have := List.mem_range.mp (List.mem_of_find?_eq_some hf); omega
          have hfi : f i = N := eq_of_beq (by simpa using List.find?_some hf)
          obtain ⟨hle, h0, _⟩ := padAppend2_props N i 0 hi (Nat.zero_le _)
          refine ⟨BussS12Witnessing.padAppendNat N (BussS12Witnessing.padAppendNat N 0 i) 0, ?_, ?_⟩
          · simpa only [maxRowBound, evalRelTerm_smash, evalRelTerm_s1, evalRelTerm_one,
              evalRelTerm] using hle
          · simp only [phpBody, maxRowGet0, maxRowGet1, RelSat, evalRelTerm_zero,
              evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_oracle,
              evalRelTerm, h0c, h1c, h0]
            exact Or.inr (Or.inl ⟨hi, hfi⟩)
      | none =>
          have hlt : ∀ x < N + 1, f x < N := by
            intro x hx
            have hn := List.find?_eq_none.mp hf x (List.mem_range.mpr hx)
            have hle : f x ≤ N := Nat.min_le_right _ _
            have hne : f x ≠ N := fun heq => hn (by rw [heq]; exact beq_self_eq_true N)
            omega
          obtain ⟨i, hi, j, hj, hne, hfeq⟩ :=
            exists_collision_of_range_lt (f := f) (n := N + 1) (m := N) (Nat.lt_succ_self N) hlt
          obtain ⟨hle, h0, h1⟩ := padAppend2_props N i j (by omega) (by omega)
          refine ⟨BussS12Witnessing.padAppendNat N (BussS12Witnessing.padAppendNat N 0 i) j, ?_, ?_⟩
          · simpa only [maxRowBound, evalRelTerm_smash, evalRelTerm_s1, evalRelTerm_one,
              evalRelTerm] using hle
          · simp only [phpBody, maxRowGet0, maxRowGet1, RelSat, evalRelTerm_zero,
              evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_oracle,
              evalRelTerm, h0c, h1c, h0, h1]
            exact Or.inr (Or.inr ⟨by omega, by omega, hne, hfeq⟩)

/-- **All-Oracle Validity of Relativized `WPHP(α)` (`rel_wphp_valid`):**
For every oracle `α : Oracle` and every `N : Nat`, `RelSat α (fun _ => N) wphpForm` holds. -/
theorem rel_wphp_valid (α : Oracle) (N : Nat) : RelSat α (fun _ => N) wphpForm := by
  cases N with
  | zero =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [wphpBody, RelSat, evalRelTerm_zero, evalRelTerm]
      exact Or.inl rfl
  | succ m =>
      set N := m + 1
      have h0c : ∀ (x : Nat) (ρ : Fin 1 → Nat), consEnv x ρ 0 = x := fun _ _ => rfl
      have h1c : ∀ (x : Nat) (ρ : Fin 1 → Nat), consEnv x ρ 1 = ρ 0 := fun _ _ => rfl
      let f : Nat → Nat := fun x => Nat.min (α x) N
      let L := List.range (2 * N + 1)
      cases hf : L.find? (fun x => f x == N) with
      | some i =>
          have hi : i ≤ 2 * N := by
            have := List.mem_range.mp (List.mem_of_find?_eq_some hf); omega
          have hfi : f i = N := eq_of_beq (by simpa using List.find?_some hf)
          obtain ⟨hle, h0, _⟩ := padAppend2_props (2 * N) i 0 hi (Nat.zero_le _)
          refine ⟨BussS12Witnessing.padAppendNat (2 * N)
              (BussS12Witnessing.padAppendNat (2 * N) 0 i) 0, ?_, ?_⟩
          · simpa only [maxRowBound, evalRelTerm_smash, evalRelTerm_s1, evalRelTerm_one,
              evalRelTerm_s0, evalRelTerm] using hle
          · simp only [wphpBody, maxRowGet0, maxRowGet1, RelSat, evalRelTerm_zero,
              evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_oracle,
              evalRelTerm_s0, evalRelTerm, h0c, h1c, h0]
            exact Or.inr (Or.inl ⟨hi, hfi⟩)
      | none =>
          have hlt : ∀ x < 2 * N + 1, f x < N := by
            intro x hx
            have hn := List.find?_eq_none.mp hf x (List.mem_range.mpr hx)
            have hle : f x ≤ N := Nat.min_le_right _ _
            have hne : f x ≠ N := fun heq => hn (by rw [heq]; exact beq_self_eq_true N)
            omega
          obtain ⟨i, hi, j, hj, hne, hfeq⟩ :=
            exists_collision_of_range_lt (f := f) (n := 2 * N + 1) (m := N) (by omega) hlt
          obtain ⟨hle, h0, h1⟩ := padAppend2_props (2 * N) i j (by omega) (by omega)
          refine ⟨BussS12Witnessing.padAppendNat (2 * N)
              (BussS12Witnessing.padAppendNat (2 * N) 0 i) j, ?_, ?_⟩
          · simpa only [maxRowBound, evalRelTerm_smash, evalRelTerm_s1, evalRelTerm_one,
              evalRelTerm_s0, evalRelTerm] using hle
          · simp only [wphpBody, maxRowGet0, maxRowGet1, RelSat, evalRelTerm_zero,
              evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one, evalRelTerm_oracle,
              evalRelTerm_s0, evalRelTerm, h0c, h1c, h0, h1]
            exact Or.inr (Or.inr ⟨by omega, by omega, hne, hfeq⟩)

/-- **All-Oracle Validity of Relativized `EndOfLine(α)` (`rel_eol_valid`):**
For every oracle `α : Oracle` and every `N : Nat`, `RelSat α (fun _ => N) endOfLineForm` holds. -/
theorem rel_eol_valid (α : Oracle) (N : Nat) : RelSat α (fun _ => N) endOfLineForm := by
  have h0c : ∀ (x : Nat) (ρ : Fin 1 → Nat), consEnv x ρ 0 = x := fun _ _ => rfl
  have h1c : ∀ (x : Nat) (ρ : Fin 1 → Nat), consEnv x ρ 1 = ρ 0 := fun _ _ => rfl
  let S : Nat → Nat := fun v => Nat.min (α (2 * v)) N
  let P : Nat → Nat := fun v => Nat.min (α (2 * v + 1)) N
  let hasOutB : Nat → Bool := fun v => decide (S v ≠ v ∧ P (S v) = v)
  let hasInB : Nat → Bool := fun v => decide (P v ≠ v ∧ S (P v) = v)
  have hS_le : ∀ v, S v ≤ N := fun v => Nat.min_le_right _ _
  have hP_le : ∀ v, P v ≤ N := fun v => Nat.min_le_right _ _
  have hevalOut : ∀ u v : Nat,
      RelSat α (consEnv u (fun _ : Fin 1 => N)) (eolHasOut (.var 1) (.var 0)) ↔
        S u ≠ u ∧ P (S u) = u := by
    intro u _; simp only [eolHasOut, eolSuccTerm, eolPredTerm, RelSat, evalRelTerm_oracle,
      evalRelTerm_s0, evalRelTerm_s1, evalRelTerm, h0c, h1c, S, P]
  have hevalOut0 : ∀ u : Nat,
      RelSat α (consEnv u (fun _ : Fin 1 => N)) (eolHasOut (.var 1) relZeroTerm) ↔
        S 0 ≠ 0 ∧ P (S 0) = 0 := by
    intro u; simp only [eolHasOut, eolSuccTerm, eolPredTerm, RelSat, evalRelTerm_oracle,
      evalRelTerm_s0, evalRelTerm_s1, evalRelTerm_zero, evalRelTerm, h1c,
      Nat.mul_zero, S, P]
  have hevalIn : ∀ u : Nat,
      RelSat α (consEnv u (fun _ : Fin 1 => N)) (eolHasIn (.var 1) (.var 0)) ↔
        P u ≠ u ∧ S (P u) = u := by
    intro u; simp only [eolHasIn, eolSuccTerm, eolPredTerm, RelSat, evalRelTerm_oracle,
      evalRelTerm_s0, evalRelTerm_s1, evalRelTerm, h0c, h1c, S, P]
  have hevalIn0 : ∀ u : Nat,
      RelSat α (consEnv u (fun _ : Fin 1 => N)) (eolHasIn (.var 1) relZeroTerm) ↔
        P 0 ≠ 0 ∧ S (P 0) = 0 := by
    intro u; simp only [eolHasIn, eolSuccTerm, eolPredTerm, RelSat, evalRelTerm_oracle,
      evalRelTerm_s0, evalRelTerm_s1, evalRelTerm_zero, evalRelTerm, h1c,
      Nat.mul_zero, Nat.zero_add, S, P]
  cases hO0 : hasOutB 0 with
  | false =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [endOfLineBody, RelSat, hevalOut0]
      left; intro h; have : hasOutB 0 = true := decide_eq_true h; rw [this] at hO0; cases hO0
  | true =>
      cases hI0 : hasInB 0 with
      | true =>
          refine ⟨0, Nat.zero_le _, ?_⟩
          simp only [endOfLineBody, RelSat, hevalIn0]
          exact Or.inr (Or.inl (of_decide_eq_true hI0))
      | false =>
          let L := List.range (N + 1)
          have hbij : (L.filter hasOutB).length = (L.filter hasInB).length := by
            refine list_filter_bijection_length (List.nodup_range) hasOutB hasInB S P ?_ ?_
            · intro x _ hx
              obtain ⟨hne, hps⟩ := of_decide_eq_true hx
              refine ⟨List.mem_range.mpr (by have := hS_le x; omega), ?_, hps⟩
              exact decide_eq_true ⟨by rw [hps]; exact hne.symm, by rw [hps]⟩
            · intro y _ hy
              obtain ⟨hne, hsp⟩ := of_decide_eq_true hy
              refine ⟨List.mem_range.mpr (by have := hP_le y; omega), ?_, hsp⟩
              exact decide_eq_true ⟨by rw [hsp]; exact hne.symm, by rw [hsp]⟩
          let L' := (List.range N).map (· + 1)
          have hL : L = 0 :: L' := list_range_succ_eq N
          have hdiff : 0 < (L'.filter (fun u => hasOutB u != hasInB u)).length := by
            by_cases hpos : 0 < (L'.filter (fun u => hasOutB u != hasInB u)).length
            · exact hpos
            · exfalso
              have hnil : L'.filter (fun u => hasOutB u != hasInB u) = [] :=
                List.eq_nil_of_length_eq_zero (by omega)
              have heq : ∀ u ∈ L', hasOutB u = hasInB u := by
                intro u hu
                cases h1 : hasOutB u <;> cases h2 : hasInB u <;> try rfl
                · have hm : u ∈ L'.filter (fun u => hasOutB u != hasInB u) :=
                    List.mem_filter.mpr ⟨hu, by simp [h1, h2]⟩
                  rw [hnil] at hm; cases hm
                · have hm : u ∈ L'.filter (fun u => hasOutB u != hasInB u) :=
                    List.mem_filter.mpr ⟨hu, by simp [h1, h2]⟩
                  rw [hnil] at hm; cases hm
              have hfilt := list_filter_congr_mem heq
              rw [hL, List.filter_cons, List.filter_cons, hO0, hI0] at hbij
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, hfilt] at hbij
              omega
          obtain ⟨u, huL', hneq⟩ := exists_mem_of_filter_length_pos hdiff
          obtain ⟨hne0, huN⟩ := mem_range_map_succ huL'
          refine ⟨u, huN, ?_⟩
          simp only [endOfLineBody, RelSat, hevalOut u 0, hevalIn u, evalRelTerm_zero, evalRelTerm,
            consEnv_zero]
          cases hOu : hasOutB u <;> cases hIu : hasInB u
          · simp [hOu, hIu] at hneq
          · exact Or.inr (Or.inr (Or.inl ⟨hne0, of_decide_eq_true hIu, fun h => by
              have : hasOutB u = true := decide_eq_true h; rw [this] at hOu; cases hOu⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hne0, of_decide_eq_true hOu, fun h => by
              have : hasInB u = true := decide_eq_true h; rw [this] at hIu; cases hIu⟩))
          · simp [hOu, hIu] at hneq

/-- **All-Oracle Soundness of `RelS12PlusAxProof` (`relS12PlusAx_sound`):**
Every sequent derivable in `S¹₂(α) + Ax` (`Ax ∈ {EoL, PHP, WPHP}`) is true under EVERY oracle `α`
and every environment `ρ`. -/
theorem relS12PlusAx_sound {ax : RelTFNPPrinciple} (α : Oracle) :
    ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      RelS12PlusAxProof ax ctx Γ Δ →
      ∀ ρ : Fin ctx → Nat, (∀ γ ∈ Γ, RelSat α ρ γ) → ∃ δ ∈ Δ, RelSat α ρ δ
  | _, _, _, .ofS12 π, ρ, hΓ => relProof_sound α π ρ hΓ
  | _, _, _, .axInst _ _ t, ρ, _ => by
      refine ⟨_, List.mem_cons_self, ?_⟩
      rw [relSat_subst]
      cases ax with
      | eol => exact rel_eol_valid α (evalRelTerm α ρ t)
      | php => exact rel_php_valid α (evalRelTerm α ρ t)
      | wphp => exact rel_wphp_valid α (evalRelTerm α ρ t)
  | _, _, _, .weakenL _ π, ρ, hΓ =>
      relS12PlusAx_sound α π ρ fun γ h => hΓ γ (List.mem_cons_of_mem _ h)
  | _, _, _, .weakenR _ π, ρ, hΓ =>
      let ⟨δ, hδ, hs⟩ := relS12PlusAx_sound α π ρ hΓ
      ⟨δ, List.mem_cons_of_mem _ hδ, hs⟩
  | _, _, _, .cut _ _ d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hδ₁, hs₁⟩ := relS12PlusAx_sound α d₁ ρ hΓ
      rcases List.mem_cons.mp hδ₁ with heq | hδ₁
      · exact relS12PlusAx_sound α d₂ ρ fun γ h => by
          rcases List.mem_cons.mp h with rfl | h
          · exact heq ▸ hs₁
          · exact hΓ γ h
      · exact ⟨δ₁, hδ₁, hs₁⟩

/-- Consistency of `S¹₂(α) + Ax` (`Ax ∈ {EoL, PHP, WPHP}`). -/
theorem relS12PlusAx_consistent (ax : RelTFNPPrinciple) :
    ¬ Nonempty (RelS12PlusAxProof ax 0 [] []) := fun ⟨π⟩ => by
  obtain ⟨_, h, _⟩ := relS12PlusAx_sound (fun _ => 0) π Fin.elim0 (fun _ hm => nomatch hm)
  cases h

/-- Helper: substituting `RelPV1Term.var` is the identity on `RelPV1Term`. -/
private theorem relPV1Term_subst_id_local {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_id_local _

/-- Helper: substituting `RelPV1Term.var` is the identity on `RelBussForm`. -/
private theorem relBussForm_subst_id_local :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), φ.subst RelPV1Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq _ _ | _, .le _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_id_local]
  | _, .neg φ => congrArg RelBussForm.neg (relBussForm_subst_id_local φ)
  | _, .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_id_local φ) (relBussForm_subst_id_local ψ)
  | _, .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_id_local φ) (relBussForm_subst_id_local ψ)
  | _, .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_id_local φ) (relBussForm_subst_id_local ψ)
  | ctx, .exB _ φ | ctx, .allB _ φ | ctx, .exSharp _ φ | ctx, .allSharp _ φ => by
      have hlift : liftRelSubst (RelPV1Term.var : Fin ctx → RelPV1Term ctx) = RelPV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, relPV1Term_subst_id_local, hlift, relBussForm_subst_id_local]

/-- Helper: substituting `.var 0` into any `RelBussForm 1` is the identity. -/
private theorem relBussForm_subst_var0 (φ : RelBussForm 1) :
    φ.subst (fun _ => .var 0) = φ := by
  have hid : (fun _ : Fin 1 => RelPV1Term.var (0 : Fin 1)) = RelPV1Term.var := by
    funext i; fin_cases i; rfl
  rw [hid]
  exact relBussForm_subst_id_local φ

/-- **Strict Extension 1 (`s12Alpha_strictly_below_eol`, `S¹₂(α) ⊊ S¹₂(α) + EoL`):**
`S¹₂(α)` embeds into `S¹₂(α) + EoL`, which proves `EndOfLine(α)` (consistent), whereas `S¹₂(α)`
cannot prove `EndOfLine(α)`. -/
theorem s12Alpha_strictly_below_eol :
    (∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (RelS12PlusAxProof .eol ctx Γ Δ)) ∧
    Nonempty (RelS12PlusAxProof .eol 1 [] [endOfLineForm]) ∧
    ¬ Nonempty (S12AlphaProof 1 [] [endOfLineForm]) :=
  ⟨fun ⟨π⟩ => ⟨.ofS12 π⟩,
   ⟨by
      have h := RelS12PlusAxProof.axInst (ax := .eol) (ctx := 1) [] [] (.var 0)
      rw [RelTFNPPrinciple.axiomForm, relBussForm_subst_var0] at h
      exact h⟩,
   endOfLine_unprovable_in_s12Alpha⟩

/-- **Strict Extension 2 (`s12Alpha_strictly_below_php`, `S¹₂(α) ⊊ S¹₂(α) + PHP`):**
`S¹₂(α)` embeds into `S¹₂(α) + PHP`, which proves `PHP(α)` (consistent), whereas `S¹₂(α)` cannot
prove `PHP(α)`. -/
theorem s12Alpha_strictly_below_php :
    (∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (RelS12PlusAxProof .php ctx Γ Δ)) ∧
    Nonempty (RelS12PlusAxProof .php 1 [] [phpForm]) ∧
    ¬ Nonempty (S12AlphaProof 1 [] [phpForm]) :=
  ⟨fun ⟨π⟩ => ⟨.ofS12 π⟩,
   ⟨by
      have h := RelS12PlusAxProof.axInst (ax := .php) (ctx := 1) [] [] (.var 0)
      rw [RelTFNPPrinciple.axiomForm, relBussForm_subst_var0] at h
      exact h⟩,
   php_unprovable_in_s12Alpha⟩

/-- **Strict Extension 3 (`s12Alpha_strictly_below_wphp`, `S¹₂(α) ⊊ S¹₂(α) + WPHP`):**
`S¹₂(α)` embeds into `S¹₂(α) + WPHP`, which proves `WPHP(α)` (consistent), whereas `S¹₂(α)` cannot
prove `WPHP(α)`. -/
theorem s12Alpha_strictly_below_wphp :
    (∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (RelS12PlusAxProof .wphp ctx Γ Δ)) ∧
    Nonempty (RelS12PlusAxProof .wphp 1 [] [wphpForm]) ∧
    ¬ Nonempty (S12AlphaProof 1 [] [wphpForm]) :=
  ⟨fun ⟨π⟩ => ⟨.ofS12 π⟩,
   ⟨by
      have h := RelS12PlusAxProof.axInst (ax := .wphp) (ctx := 1) [] [] (.var 0)
      rw [RelTFNPPrinciple.axiomForm, relBussForm_subst_var0] at h
      exact h⟩,
   wphp_unprovable_in_s12Alpha⟩

/-- **Master Synthesis (`tfnp_bounded_arith_lattice_synthesis`):**
Unconditionally unifies the complete Papadimitriou (1994) / Buss–Krajíček (1994) / Buss–Johnson
(2012) syntactic `TFNP` subclass lattice and bounded-arithmetic witnessing equivalences:
1. **Complete Syntactic `TFNP` Inclusion Lattice:** Choice-free totality of all six canonical
   complete problems (`PLS`, `PPAD`, `PPA`, `PPP`, `PWPP`, `CLS`/`EOPL`) and explicit `PV₁`
   many-one reductions (`PWPP ⊆ PPP`, `rwPHP ⊆ PWPP`, `PPAD ⊆ PPA`, `PPAD ⊆ PPP`,
   `CLS/EOPL ⊆ PPAD ∩ PLS`).
2. **All Six Exact Bidirectional Witnessing Equivalences (`T¹₂ ↔ PLS`, `PV₁+EoL ↔ PPAD`,
   `PV₁+Lonely ↔ PPA`, `PV₁+PHP ↔ PPP`, `PV₁+WPHP ↔ PWPP`, `PV₁+EOPL ↔ CLS`):** Both multi-use
   constant-round Turing closure (`BoundedTuringReduces` / `TuringReduces`) and single-use
   many-one closure (`ManyOneReduces` compiling to `BMPolyTimeFn`), plus the `APC₁`/`rwPHP`
   bridge.
3. **Syntactic Theory-Inclusion Lattice:** `PV₁ + WPHP ⊆ PV₁ + PHP`, `PV₁ + EoL ⊆ PV₁ + Lonely`,
   `PV₁ + EoL ⊆ PV₁ + PHP`, `PV₁ + EOPL ⊆ (PV₁ + EoL) ∩ (PV₁ + PLS)`, and finitary
   `PV₁ + PLS ⊆ T¹₂`.
4. **Unconditional Relativized Strict Extensions over `S¹₂(α)`:**
   `S¹₂(α) ⊊ {T¹₂(α), S¹₂(α) + EoL, S¹₂(α) + PHP, S¹₂(α) + WPHP}`, with all-oracle consistency
   of every extension. -/
theorem tfnp_bounded_arith_lattice_synthesis :
    -- (1) Exact bidirectional witnessing equivalences for all 6 syntactic TFNP subclasses
    ((∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        (Nonempty (PV1PlusAxProof true .pls [] [R.toSigma1b]) ↔
          ∃ P : PV1PLSInstance 1, Nonempty (BoundedTuringReduces R (plsToSearchProblem P))) ∧
        (Nonempty (PV1PlusAxProof true .eol [] [R.toSigma1b]) ↔
          ∃ I : PV1EndOfLineInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
        (Nonempty (PV1PlusAxProof true .lonely [] [R.toSigma1b]) ↔
          ∃ I : PV1LonelyInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
        (Nonempty (PV1PlusAxProof true .php [] [R.toSigma1b]) ↔
          ∃ I : PV1PigeonInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
        (Nonempty (PV1PlusAxProof true .wphp [] [R.toSigma1b]) ↔
          ∃ I : PV1WeakPigeonInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem)) ∧
        (Nonempty (PV1PlusAxProof true .eopl [] [R.toSigma1b]) ↔
          ∃ I : PV1CLSInstance 1, Nonempty (BoundedTuringReduces R I.toSearchProblem))) ∧
      (∀ {ctx : Nat} (P : PV1PLSInstance ctx), Nonempty (T12Proof [] [P.totalityFormula])) ∧
      (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        T12Proof [] [R.toSigma1b] →
        ∃ P : PV1PLSInstance ctx, Nonempty (ManyOneReduces R (plsToSearchProblem P)))) ∧
    -- (2) Syntactic theory inclusions from the reduction lattice
    ((∀ {ctx Γ Δ}, Nonempty (PV1PlusAxProof true .wphp (ctx := ctx) Γ Δ) →
        Nonempty (PV1PlusAxProof true .php Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (PV1PlusAxProof true .eol (ctx := ctx) Γ Δ) →
        Nonempty (PV1PlusAxProof true .lonely Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (PV1PlusAxProof true .eol (ctx := ctx) Γ Δ) →
        Nonempty (PV1PlusAxProof true .php Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (PV1PlusAxProof true .eopl (ctx := ctx) Γ Δ) →
        Nonempty (PV1PlusAxProof true .eol Γ Δ) ∧ Nonempty (PV1PlusAxProof true .pls Γ Δ)) ∧
      (∀ {ctx Γ Δ}, Nonempty (PV1PlusAxProof false .pls (ctx := ctx) Γ Δ) →
        Nonempty (T12Proof Γ Δ))) ∧
    -- (3) Unconditional relativized strict extensions: `S¹₂(α) ⊊ {T¹₂(α), S¹₂+EoL, S¹₂+PHP, S¹₂+WPHP}`
    ((Nonempty (T12AlphaProof 1 [] [relIterForm]) ∧ ¬ Nonempty (S12AlphaProof 1 [] [relIterForm])) ∧
      (Nonempty (RelS12PlusAxProof .eol 1 [] [endOfLineForm]) ∧
        ¬ Nonempty (S12AlphaProof 1 [] [endOfLineForm])) ∧
      (Nonempty (RelS12PlusAxProof .php 1 [] [phpForm]) ∧
        ¬ Nonempty (S12AlphaProof 1 [] [phpForm])) ∧
      (Nonempty (RelS12PlusAxProof .wphp 1 [] [wphpForm]) ∧
        ¬ Nonempty (S12AlphaProof 1 [] [wphpForm])) ∧
      (∀ ax : RelTFNPPrinciple, ¬ Nonempty (RelS12PlusAxProof ax 0 [] []))) :=
  ⟨⟨fun R =>
      ⟨(pv1_plus_ax_iff_subclass .pls R).1,
       (pv1_plus_eol_iff_ppad R).1,
       (pv1_plus_lonely_iff_ppa R).1,
       (pv1_plus_php_iff_ppp R).1,
       (pv1_plus_wphp_iff_pwpp R).1,
       (pv1_plus_eopl_iff_cls R).1⟩,
    t12_iff_pls_bridge.1,
    t12_iff_pls_bridge.2.1⟩,
   ⟨fun ⟨π⟩ => ⟨pv1_wphp_subseteq_php π⟩,
    fun ⟨π⟩ => ⟨pv1_eol_subseteq_lonely π⟩,
    fun ⟨π⟩ => ⟨pv1_eol_subseteq_php π⟩,
    fun ⟨π⟩ => let p := pv1_eopl_subseteq_eol_and_pls π; ⟨⟨p.1⟩, ⟨p.2⟩⟩,
    fun ⟨π⟩ => ⟨pv1_pls_finitary_subseteq_t12 π⟩⟩,
   ⟨⟨relIter_provable_in_t12Alpha, relIter_unprovable_in_s12Alpha⟩,
    ⟨s12Alpha_strictly_below_eol.2.1, s12Alpha_strictly_below_eol.2.2⟩,
    ⟨s12Alpha_strictly_below_php.2.1, s12Alpha_strictly_below_php.2.2⟩,
    ⟨s12Alpha_strictly_below_wphp.2.1, s12Alpha_strictly_below_wphp.2.2⟩,
    relS12PlusAx_consistent⟩⟩

end PNP.TFNPBoundedArithLattice
