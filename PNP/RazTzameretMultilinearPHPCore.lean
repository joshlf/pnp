/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SyntacticMultilinearCalculusCore
import PNP.PolynomialCalculusPHPCore
import PNP.RazborovPCPHPLowerBound
import PNP.AC0FregeTseitinSeparations

/-!
# Extension-Free Syntactic Multilinear Proof of `PHP_n` and `NS_F, PC_F ⊊_p fMC_F` Separations

This module mechanizes the Pigeonhole Principle upper bound and strict algebraic proof-system
separations from Ran Raz and Iddo Tzameret (*The strength of multilinear proofs*, STOC 2006 /
*Comput. Complex.* 17(3):301–357, 2008):

1. **Faithful `PC` / `NS` Bridges (`phpPC_to_algCorePC`, `algCorePC_to_phpPC_monomial`):**
   - Bidirectional polynomial-size translations between `PolynomialCalculusPHP.pcCNFSystem` and
     `AlgebraicProofCore.pcCNFSystem`, yielding `PSimulates (fmcCNFSystem F) (pcCNFSystem F)` and
     carrying Razborov's `2 ^ n` monomial lower bound to `AlgebraicProofCore.PCProof`.
2. **Extension-Free `fMC_F` Refutations of `phpCNF n` via Row-Disjoint Symmetric Invariants:**
   - Constructs a shared `SymOracle`-parameterized inductive refutation machine tracking elementary
     symmetric polynomials of the mapped-pigeon indicators `W_{i, m} = 1 - ∏_{j < m} (1 - x_{i, j})`
     across disjoint pigeon rows `i ∈ Fin (n + 1)` without introducing any extension variables.
   - Instantiates the oracle via **Ben-Or Vandermonde/Lagrange interpolation** over every infinite
     field `F` (including `[CharZero F]` and `Rat`), obtaining polynomial size `O((n + 2)^7)`.
   - Instantiates the oracle via **balanced binary-tree convolution** over every nontrivial
     commutative ring `F` (including small finite fields such as `ZMod 2`), obtaining
     quasipolynomial size `2 ^ (O((log₂ (n + 2) + 2)^2))`.
3. **Unconditional Arbitrary-Field Separations (`ns_pc_strictly_below_fmc_all_fields`):**
   - Combines our extension-free `fMC_F` `phpCNF n` upper bounds with
     `PNP.RazborovPCPHPLowerBound` to prove `NS_F, PC_F ⊊_p fMC_F` unconditionally over every
     `[Field F]`.
-/

namespace PNP.RazTzameretMultilinearPHPCore

open scoped BigOperators
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_phpCNF_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.IdealProofSystem (AlgCircuit SparsePoly cnfToPolySystem boolAssignToRing
  boolAxiomCircuit clauseToCircuit)
open PNP.PolynomialCalculusPHP (PCLine PCRule PCValid pcValid_append sparsePolyToMvPoly
  eval₂Hom_sparsePolyToMvPoly sparsePoly_support_card_le_length sparsePoly_length_le_symbolSize
  toMvPoly_boolAxiomCircuit)
open PNP.AlgebraicProofCore (polySize clausePoly AlgNSRefutation algNSCNFSystem
  PCStep pcEvalStep pcLinesAux pcLines pcLinesAux_length_eq)
open PNP.AlgebraicProofSimulations (mvToSparsePoly evalHom_mvToSparsePoly
  evalHom_clauseToCircuit_mv algNS_to_idealNS algNS_to_idealNS_size_le)
open PNP.RazborovPCPHPLowerBound (pc_php_exponential_monomial_size_lower_bound
  ns_php_exponential_size_lower_bound)
open PNP.SyntacticMultilinearCalculusCore

/-! ## Section 1: Polynomial-Size Bridges Between `PolynomialCalculusPHP`, `AlgebraicProofCore`, and `fMC_F` -/

private theorem polySize_le_symbolSize_sparse {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R n) : polySize (sparsePolyToMvPoly p) ≤ p.symbolSize :=
  le_trans (sparsePoly_support_card_le_length p) (sparsePoly_length_le_symbolSize p)

private def translatePHPPCStep {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (line : PCLine R n) : PCStep R n :=
  match line.rule with
  | .zeroStep => .lincomb 0 0 0 0
  | .axiomStep idx => if idx < cnf.length then .axiomStep idx else .lincomb 0 0 0 0
  | .boolStep v => .boolStep v
  | .linCombStep a b i j => .lincomb a i b j
  | .mulVarStep v i => .mulVar i v

private theorem translatePHPPCStep_eval {R : Type} [CommRing R] {n : Nat} (cnf : CNF n)
    (prev : List (SparsePoly R n)) (acc : List (MvPolynomial (Fin n) R))
    (hlen : acc.length = prev.length)
    (hget : ∀ k (hk : k < prev.length), acc[k]'(by omega) = sparsePolyToMvPoly prev[k])
    (line : PCLine R n)
    (hval : line.Valid (cnfToPolySystem R cnf) prev) :
    pcEvalStep (cnf.map (clausePoly R)) acc (translatePHPPCStep cnf line) = sparsePolyToMvPoly line.poly := by
  have hgetD : ∀ k (hk : k < prev.length), acc.getD k 0 = sparsePolyToMvPoly prev[k] := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hget k hk
  cases hrule : line.rule with
  | zeroStep =>
      simp only [PCLine.Valid, hrule] at hval; simp [translatePHPPCStep, hrule, pcEvalStep, hval]
  | axiomStep idx =>
      simp only [PCLine.Valid, hrule] at hval
      obtain ⟨hidx, hpoly⟩ := hval
      have hc : idx < cnf.length := by simpa [cnfToPolySystem] using hidx
      simp only [translatePHPPCStep, hrule, hc, ↓reduceIte, pcEvalStep]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hc,
        Option.map_some, Option.getD_some, hpoly]
      simpa [cnfToPolySystem, AlgCircuit.toMvPoly] using (evalHom_clauseToCircuit_mv (R := R) cnf[idx]).symm
  | boolStep v =>
      simp only [PCLine.Valid, hrule] at hval; simp only [translatePHPPCStep, hrule, pcEvalStep]
      rw [hval, toMvPoly_boolAxiomCircuit]
  | linCombStep a b i j =>
      simp only [PCLine.Valid, hrule] at hval
      obtain ⟨hi, hj, hpoly⟩ := hval
      simp only [translatePHPPCStep, hrule, pcEvalStep, hgetD i hi, hgetD j hj,
        Algebra.smul_def, MvPolynomial.algebraMap_eq]
      exact hpoly.symm
  | mulVarStep v i =>
      simp only [PCLine.Valid, hrule] at hval
      obtain ⟨hi, hpoly⟩ := hval
      simp only [translatePHPPCStep, hrule, pcEvalStep, hgetD i hi]; exact hpoly.symm

private theorem phpPC_to_algCorePC_go {R : Type} [CommRing R] {n : Nat} (cnf : CNF n) :
    ∀ (lines : List (PCLine R n)) (prev : List (SparsePoly R n)) (acc : List (MvPolynomial (Fin n) R)),
      (hlen : acc.length = prev.length) →
      (∀ k (hk : k < prev.length), acc[k]'(by omega) = sparsePolyToMvPoly prev[k]) →
      PCValid (cnfToPolySystem R cnf) prev lines →
      let steps := lines.map (translatePHPPCStep cnf); let out := pcLinesAux (cnf.map (clausePoly R)) acc steps
      out = acc ++ lines.map (fun l => sparsePolyToMvPoly l.poly) ∧
      (∀ hne : lines ≠ [], out.getLast? = some (sparsePolyToMvPoly (lines.getLast hne).poly))
  | [], prev, acc, _, _, _ => by refine ⟨by simp [pcLinesAux], fun hne => False.elim (hne rfl)⟩
  | l :: ls, prev, acc, hlen, hget, hval => by
      have hev := translatePHPPCStep_eval cnf prev acc hlen hget l hval.1
      let p := pcEvalStep (cnf.map (clausePoly R)) acc (translatePHPPCStep cnf l); let acc' := acc ++ [p]
      let prev' := prev ++ [l.poly]
      have hlen' : acc'.length = prev'.length := by simp [acc', prev', hlen]
      have hget' : ∀ k (hk : k < prev'.length), acc'[k]'(by omega) = sparsePolyToMvPoly prev'[k] := by
        intro k hk
        dsimp only [acc', prev'] at hk ⊢; rw [List.length_append, List.length_singleton] at hk
        by_cases hkp : k < prev.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hkp]
          exact hget k hkp
        · have hk_eq : k = prev.length := by omega
          subst hk_eq
          rw [List.getElem_append_right (by omega), List.getElem_append_right (le_refl _)]; simp [p, hlen, hev]
      have hih := phpPC_to_algCorePC_go cnf ls prev' acc' hlen' hget' hval.2
      refine ⟨?_, ?_⟩
      · have hstep : pcLinesAux (cnf.map (clausePoly R)) acc ((l :: ls).map (translatePHPPCStep cnf)) =
            pcLinesAux (cnf.map (clausePoly R)) acc' (ls.map (translatePHPPCStep cnf)) := rfl
        rw [hstep, hih.1]; simp [acc', p, hev, List.append_assoc]
      · intro _
        have hstep : pcLinesAux (cnf.map (clausePoly R)) acc ((l :: ls).map (translatePHPPCStep cnf)) =
            pcLinesAux (cnf.map (clausePoly R)) acc' (ls.map (translatePHPPCStep cnf)) := rfl
        rw [hstep, hih.1]
        cases ls with
        | nil => simp [acc', p, hev, List.getLast?_eq_some_getLast]
        | cons l2 ls2 =>
            have hgl : ((l :: l2 :: ls2).getLast (List.cons_ne_nil l _)) =
                ((l2 :: ls2).getLast (List.cons_ne_nil l2 ls2)) := rfl
            rw [hgl]
            have hmem := hih.2 (List.cons_ne_nil l2 ls2)
            rw [hih.1] at hmem; simpa [acc', p, hev, List.append_assoc] using hmem

/-- **Linear-Size Translation `PolynomialCalculusPHP.PCProof → AlgebraicProofCore.PCProof`:**
Compiles any `PolynomialCalculusPHP` refutation `π` into an `AlgebraicProofCore.PCProof` with
`size ≤ π.size`. -/
noncomputable def phpPC_to_algCorePC {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf)) :
    AlgebraicProofCore.PCProof R (cnf.map (clausePoly R)) where
  steps := π.lines.map (translatePHPPCStep cnf)
  last_one := by
    have hgo := (phpPC_to_algCorePC_go cnf π.lines [] [] rfl
      (fun _ hk => absurd hk (Nat.not_lt_zero _)) π.valid).2 π.nonempty
    change (pcLinesAux (cnf.map (clausePoly R)) [] (π.lines.map (translatePHPPCStep cnf))).getLast? = some 1
    rw [hgo, π.derives_one]

/-- Exact linear bound: `(phpPC_to_algCorePC π).size ≤ π.size`. -/
theorem phpPC_to_algCorePC_size_le {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf)) :
    (phpPC_to_algCorePC π).size ≤ π.size := by
  dsimp only [AlgebraicProofCore.PCProof.size, PNP.PolynomialCalculusPHP.PCProof.size, phpPC_to_algCorePC, pcLines]
  have hgo := (phpPC_to_algCorePC_go cnf π.lines [] [] rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) π.valid).1
  rw [hgo, List.nil_append, List.map_map]
  have hsum : (π.lines.map (polySize ∘ fun l => sparsePolyToMvPoly l.poly)).sum ≤
      (π.lines.map fun l => SparsePoly.symbolSize l.poly + 1).sum := by
    clear * -
    induction π.lines with
    | nil => simp
    | cons l ls ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_def] at ih ⊢
        have h1 := polySize_le_symbolSize_sparse l.poly
        omega
  omega

/-- **`fMC_F` `p`-simulates `PolynomialCalculusPHP.pcCNFSystem F` (`fmc_p_simulates_polyCalcPHP`):**
Over every nontrivial commutative ring `F`, `PSimulates (fmcCNFSystem F) (PNP.PolynomialCalculusPHP.pcCNFSystem F)`. -/
theorem fmc_p_simulates_polyCalcPHP (F : Type) [CommRing F] [Nontrivial F] :
    PSimulates (fmcCNFSystem F) (PNP.PolynomialCalculusPHP.pcCNFSystem F) := by
  refine psimulates_trans (fmc_p_simulates_pc F) ⟨1, 1, fun {n cnf} π => ?_⟩
  refine ⟨phpPC_to_algCorePC π, ?_⟩
  have hle := phpPC_to_algCorePC_size_le π
  change (phpPC_to_algCorePC π).size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  simp only [Nat.one_mul, Nat.pow_one]; omega

private noncomputable def algCorePC_to_phpPC_go {R : Type} [CommRing R] {n : Nat}
    (cnf : CNF n) (axiomsCore : List (MvPolynomial (Fin n) R))
    (axiomsPhp : List (AlgCircuit R n))
    (hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly)
    (hc_len : axiomsCore.length = cnf.length) (hp_len : axiomsPhp.length = cnf.length) :
    ∀ (steps : List (PCStep R n)) (prevAlg : List (MvPolynomial (Fin n) R))
      (prevLines : List (PCLine R n)),
      (hlen : prevLines.length = prevAlg.length + 1) →
      PCValid axiomsPhp [] prevLines →
      sparsePolyToMvPoly (prevLines[0]'(by omega)).poly = 0 →
      (∀ k (hk : k < prevAlg.length), sparsePolyToMvPoly (prevLines[k + 1]'(by omega)).poly = prevAlg[k]'hk) →
      { out : List (PCLine R n) //
        PCValid axiomsPhp [] out ∧
        (out.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum =
          (prevLines.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum +
            ((pcLinesAux axiomsCore prevAlg steps).drop prevAlg.length |>.map polySize).sum ∧
        out.length = prevLines.length + steps.length ∧
        (∀ hne : out ≠ [],
          (pcLinesAux axiomsCore prevAlg steps).getLast? = some (sparsePolyToMvPoly (out.getLast hne).poly) ∨
          (steps = [] ∧ prevAlg = [])) }
  | [], prevAlg, prevLines, hlen, hval, _, hspec =>
      ⟨prevLines, hval, by
        simp [pcLinesAux], by simp, fun hne => by
        cases hpa : prevAlg with
        | nil => right; exact ⟨rfl, rfl⟩
        | cons a as =>
            left
            have hne_a : prevAlg ≠ [] := by simp [hpa]
            have hk : prevAlg.length - 1 < prevAlg.length :=
              Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hne_a) one_pos
            have hs := hspec (prevAlg.length - 1) hk
            have hlast1' : prevLines.getLast hne = prevLines[prevAlg.length - 1 + 1]'(by omega) := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have hlast2 : (a :: as).getLast (List.cons_ne_nil a as) = prevAlg[prevAlg.length - 1]'hk := by
              simp only [← hpa, List.getLast_eq_getElem]
            rw [hlast1', hs, ← hlast2, pcLinesAux, List.getLast?_eq_some_getLast (List.cons_ne_nil a as)]⟩
  | s :: ss, prevAlg, prevLines, hlen, hval, hz, hspec =>
      let p := pcEvalStep axiomsCore prevAlg s; let sp := mvToSparsePoly p
      have hsp : sparsePolyToMvPoly sp = p := by
        dsimp only [sparsePolyToMvPoly]; simpa using evalHom_mvToSparsePoly MvPolynomial.C MvPolynomial.X p
      let mapIdx (k : Nat) : Nat := if k < prevAlg.length then k + 1 else 0
      have hmap_val : ∀ k, ∃ h : mapIdx k < prevLines.length,
          sparsePolyToMvPoly (prevLines[mapIdx k]'h).poly = prevAlg.getD k 0 := by
        intro k
        by_cases hk : k < prevAlg.length
        · refine ⟨by dsimp [mapIdx]; simp [hk]; omega, ?_⟩
          simp only [mapIdx, hk, ↓reduceIte, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hk, Option.getD_some]
          exact hspec k hk
        · refine ⟨by dsimp [mapIdx]; simp [hk]; omega, ?_⟩
          simp only [mapIdx, hk, ↓reduceIte, hz]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]; rfl
      let rulePhp : PCRule R n :=
        match s with
        | .axiomStep j => if j < cnf.length then .axiomStep j else .zeroStep
        | .boolStep i => .boolStep i
        | .lincomb a idx₁ b idx₂ => .linCombStep a b (mapIdx idx₁) (mapIdx idx₂)
        | .mulVar idx v => .mulVarStep v (mapIdx idx)
      let linePhp : PCLine R n := { rule := rulePhp, poly := sp }
      have hline_val : linePhp.Valid axiomsPhp (prevLines.map PCLine.poly) := by
        dsimp only [linePhp, rulePhp, PCLine.Valid]
        cases s with
        | axiomStep j =>
            dsimp only
            split_ifs with hj
            · refine ⟨by omega, ?_⟩
              rw [hsp]; dsimp only [p, pcEvalStep]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
              exact hax_eq j (by omega) (by omega)
            · rw [hsp]; dsimp only [p, pcEvalStep]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        | boolStep i =>
            dsimp only
            rw [hsp, toMvPoly_boolAxiomCircuit]; rfl
        | lincomb a idx₁ b idx₂ =>
            obtain ⟨h1, hm1⟩ := hmap_val idx₁
            obtain ⟨h2, hm2⟩ := hmap_val idx₂
            refine ⟨by simp; exact h1, by simp; exact h2, ?_⟩
            rw [hsp]; simp only [List.getElem_map, hm1, hm2]; dsimp only [p, pcEvalStep]
            simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        | mulVar idx v =>
            obtain ⟨h1, hm1⟩ := hmap_val idx
            refine ⟨by simp; exact h1, ?_⟩
            rw [hsp]; dsimp only [p, pcEvalStep]; simp only [List.getElem_map, hm1]
      have hval_next : PCValid axiomsPhp [] (prevLines ++ [linePhp]) := by
        refine pcValid_append axiomsPhp [] prevLines [linePhp] hval ?_
        simpa using ⟨hline_val, trivial⟩
      let rec1 := algCorePC_to_phpPC_go cnf axiomsCore axiomsPhp hax_eq hc_len hp_len
        ss (prevAlg ++ [p]) (prevLines ++ [linePhp]) (by simp [hlen]) hval_next
        (by simpa [List.getElem_append_left (by omega : 0 < prevLines.length)] using hz)
        (fun k hk => by
          simp only [List.length_append, List.length_singleton] at hk
          by_cases hkp : k < prevAlg.length
          · simpa [List.getElem_append_left (by omega : k + 1 < prevLines.length),
              List.getElem_append_left hkp] using hspec k hkp
          · have hkeq : k = prevAlg.length := by omega
            subst hkeq
            have hleft : prevLines.length = prevAlg.length + 1 := hlen
            simp [linePhp, hsp, hleft])
      ⟨rec1.1, rec1.2.1, by
        have hlen_pa : (prevAlg ++ [p]).length = prevAlg.length + 1 := by simp
        have hdrop_rec := rec1.2.2.1
        have hpref : ∀ (xs : List (PCStep R n)) (pa : List (MvPolynomial (Fin n) R)),
            pa <+: pcLinesAux axiomsCore pa xs := by
          intro xs
          induction xs with
          | nil => intro pa; exact List.prefix_refl _
          | cons t ts ih =>
              intro pa
              exact List.IsPrefix.trans ⟨[pcEvalStep axiomsCore pa t], rfl⟩
                (ih (pa ++ [pcEvalStep axiomsCore pa t]))
        have hdrop_eq : (pcLinesAux axiomsCore prevAlg (s :: ss)).drop prevAlg.length =
            p :: ((pcLinesAux axiomsCore (prevAlg ++ [p]) ss).drop (prevAlg ++ [p]).length) := by
          obtain ⟨tl, htl⟩ := hpref ss (prevAlg ++ [p])
          have hstep : pcLinesAux axiomsCore prevAlg (s :: ss) = pcLinesAux axiomsCore (prevAlg ++ [p]) ss := rfl
          rw [hstep, ← htl, List.append_assoc, List.drop_left' (by simp),
            ← List.append_assoc, List.drop_left' (by simp)]
          simp
        rw [hdrop_eq, List.map_cons, List.sum_cons, hdrop_rec]
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, linePhp, hsp]
        dsimp only [polySize]; omega,
        by
          rw [rec1.2.2.2.1]; simp only [List.length_append, List.length_cons, List.length_nil]
          omega,
        fun hne => by
        rcases rec1.2.2.2.2 hne with h | ⟨_, h1⟩
        · exact Or.inl h
        · simp at h1⟩

/-- **Monomial-Count Preserving Bridge `AlgebraicProofCore.PCProof → PolynomialCalculusPHP.PCProof`:**
Compiles any `AlgebraicProofCore.PCProof` into a `PolynomialCalculusPHP.PCProof` over
`cnfToPolySystem R cnf` with `.monomialCount ≤ π.size`. -/
theorem algCorePC_to_phpPC_monomial {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgebraicProofCore.PCProof R (cnf.map (clausePoly R))) :
    ∃ π' : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf), π'.monomialCount ≤ π.size := by
  let axiomsCore := cnf.map (clausePoly R); let axiomsPhp := cnfToPolySystem R cnf
  let zeroLine : PCLine R n := { rule := .zeroStep, poly := [] }
  have hz0 : sparsePolyToMvPoly zeroLine.poly = 0 := by simp [zeroLine, sparsePolyToMvPoly, SparsePoly.evalHom]
  have hax_eq : ∀ j (h1 : j < axiomsCore.length) (h2 : j < axiomsPhp.length),
      axiomsCore[j]'h1 = (axiomsPhp[j]'h2).toMvPoly := by
    intro j h1 h2
    have hc : j < cnf.length := by simpa [axiomsCore] using h1
    simp only [axiomsCore, axiomsPhp, cnfToPolySystem, List.getElem_map, AlgCircuit.toMvPoly]
    exact (evalHom_clauseToCircuit_mv (R := R) cnf[j]).symm
  let res := algCorePC_to_phpPC_go cnf axiomsCore axiomsPhp hax_eq
    (by simp [axiomsCore]) (by simp [axiomsPhp, cnfToPolySystem])
    π.steps [] [zeroLine] rfl ⟨hz0, trivial⟩ hz0 (fun _ h => absurd h (Nat.not_lt_zero _))
  have hlast_one := π.last_one
  have hne : res.1 ≠ [] := by
    intro h
    have := res.2.2.2.1
    rw [h, List.length_nil] at this; simp only [List.length_singleton] at this; omega
  refine ⟨⟨res.1, res.2.1, hne, ?_⟩, ?_⟩
  · rcases res.2.2.2.2 hne with h | ⟨hs0, _⟩
    · have hget : (pcLinesAux axiomsCore [] π.steps).getLast? =
          some (sparsePolyToMvPoly (res.1.getLast hne).poly) := h
      dsimp only [pcLines] at hlast_one; exact Option.some.inj (hlast_one.symm.trans hget).symm
    · rw [hs0] at hlast_one
      dsimp only [pcLines, pcLinesAux] at hlast_one
      simp at hlast_one
  · dsimp only [PNP.PolynomialCalculusPHP.PCProof.monomialCount, AlgebraicProofCore.PCProof.size]
    have hm := res.2.2.1
    have h0 : (sparsePolyToMvPoly zeroLine.poly).support.card = 0 := by rw [hz0]; simp
    simp only [List.map_singleton, List.sum_singleton, h0, zero_add] at hm
    change (res.1.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum ≤
      ((pcLines axiomsCore π.steps).map polySize).sum + 1
    rw [hm]; exact Nat.le_add_right _ 1

/-- Over every `[Field F]`, every `AlgebraicProofCore.PCProof` of `phpCNF n` has syntactic size `≥ 2 ^ n`. -/
theorem algCorePC_php_exponential_size_lb (F : Type) [Field F] (n : Nat)
    (π : AlgebraicProofCore.PCProof F ((phpCNF n).map (clausePoly F))) :
    2 ^ n ≤ π.size := by
  obtain ⟨π', hπ'⟩ := algCorePC_to_phpPC_monomial π
  exact le_trans (pc_php_exponential_monomial_size_lower_bound F n π') hπ'

/-- Over every `[Field F]`, every `AlgNSRefutation` of `phpCNF n` satisfies
`2 ^ (n / 8) ≤ 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * π.size`. -/
theorem algNS_php_exponential_size_lb (F : Type) [Field F] (n : Nat)
    (π : AlgNSRefutation F ((phpCNF n).map (clausePoly F))) :
    2 ^ (n / 8) ≤ 4 * ((n + 1) * n + cnfSize (phpCNF n) + 2) ^ 3 * π.size :=
  le_trans (ns_php_exponential_size_lower_bound F n (algNS_to_idealNS π)) (algNS_to_idealNS_size_le π)

/-! ## Section 2: Constructive Ring-Identity Combinators and Symmetric Polynomial Oracle -/

/-- Right-associated syntactic multilinear sum of a list of formulas. -/
def sumForms (F : Type) [CommRing F] {n : Nat} : List (SynMultilinearForm F n) → SynMultilinearForm F n
  | [] => .zero
  | x :: xs => .add x (sumForms F xs)

/-- Variable support of `sumForms F xs` is contained in any `U` containing every element's support. -/
theorem sumForms_vars_subset (F : Type) [CommRing F] {n : Nat} {U : Finset (Fin n)} :
    ∀ {xs : List (SynMultilinearForm F n)}, (∀ x ∈ xs, x.vars ⊆ U) → (sumForms F xs).vars ⊆ U
  | [], _ => by simp [sumForms]
  | x :: xs, hx => by
      dsimp only [sumForms]; rw [SynMultilinearForm.vars_add]
      exact Finset.union_subset (hx x List.mem_cons_self)
        (sumForms_vars_subset F fun y hy => hx y (List.mem_cons_of_mem x hy))

/-- Syntactic size of `sumForms F xs` when every term has size at most `M`. -/
theorem sumForms_size_le (F : Type) [CommRing F] {n : Nat} (M : Nat) :
    ∀ {xs : List (SynMultilinearForm F n)}, (∀ x ∈ xs, x.size ≤ M) → (sumForms F xs).size ≤ xs.length * (M + 1) + 1
  | [], _ => by simp [sumForms]
  | x :: xs, hx => by
      dsimp only [sumForms, List.length_cons]; rw [SynMultilinearForm.size_add]
      have hx0 := hx x List.mem_cons_self
      have hxs := sumForms_size_le F M (xs := xs) fun y hy => hx y (List.mem_cons_of_mem x hy)
      rw [Nat.succ_mul]; omega

/-- Congruence over lists of syntactic multilinear forms of equal length. -/
def sumFormsCongr {F : Type} [CommRing F] {n : Nat} :
    ∀ {xs ys : List (SynMultilinearForm F n)}, (h : xs.length = ys.length) →
      (∀ i : Fin xs.length, SynMLEqProof F (xs[i.val]'i.isLt) (ys[i.val]'(h ▸ i.isLt))) →
      SynMLEqProof F (sumForms F xs) (sumForms F ys)
  | [], [], _, _ => .refl .zero
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, heq =>
      .congrAdd (heq ⟨0, Nat.succ_pos _⟩)
        (sumFormsCongr (Nat.succ.inj h) fun i => heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Size bound for `sumFormsCongr`. -/
theorem sumFormsCongr_size_le {F : Type} [CommRing F] {n : Nat} (S : Nat) :
    ∀ {xs ys : List (SynMultilinearForm F n)} (h : xs.length = ys.length)
      (heq : ∀ i : Fin xs.length, SynMLEqProof F (xs[i.val]'i.isLt) (ys[i.val]'(h ▸ i.isLt))),
      (∀ i : Fin xs.length, (heq i).size ≤ S) →
      (sumFormsCongr h heq).size ≤ (xs.length + 1) * (S + 1)
  | [], [], _, _, _ => by dsimp [sumFormsCongr, SynMLEqProof.size]; omega
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | x :: xs, y :: ys, h, heq, hsz => by
      dsimp only [sumFormsCongr, SynMLEqProof.size, List.length_cons]
      have h0 := hsz ⟨0, Nat.succ_pos _⟩
      have htl := sumFormsCongr_size_le S (Nat.succ.inj h)
        (fun i => heq ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        (fun i => hsz ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      rw [Nat.succ_mul]; omega

/-- Linearity of `sumForms` with respect to pointwise addition (`List.zipWith`). -/
def sumFormsAddZip {F : Type} [CommRing F] {n : Nat} :
    ∀ (xs ys : List (SynMultilinearForm F n)), xs.length = ys.length →
      SynMLEqProof F (.add (sumForms F xs) (sumForms F ys)) (sumForms F (List.zipWith .add xs ys))
  | [], [], _ => .zeroAdd .zero
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h =>
      .trans (.addFourSwap x (sumForms F xs) y (sumForms F ys))
        (.congrAdd (.refl (.add x y)) (sumFormsAddZip xs ys (Nat.succ.inj h)))

/-- Size bound for `sumFormsAddZip`. -/
theorem sumFormsAddZip_size_le {F : Type} [CommRing F] {n : Nat} :
    ∀ (xs ys : List (SynMultilinearForm F n)) (h : xs.length = ys.length),
      (sumFormsAddZip xs ys h).size ≤ 19 * xs.length + 2
  | [], [], _ => by dsimp [sumFormsAddZip, SynMLEqProof.size]; omega
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      dsimp only [sumFormsAddZip, SynMLEqProof.addFourSwap, SynMLEqProof.size, List.length_cons]
      have hih := sumFormsAddZip_size_le xs ys (Nat.succ.inj h)
      omega

/-- Scalar homogeneity of `sumForms`. -/
def sumFormsSmul {F : Type} [CommRing F] {n : Nat} (c : F) :
    ∀ xs : List (SynMultilinearForm F n), SynMLEqProof F (.smul c (sumForms F xs)) (sumForms F (xs.map (.smul c)))
  | [] => .trans (.congrSmul c (.refl (.zero : SynMultilinearForm F n)))
      (.trans (.constSmul c 0)
        ((SynMLEqProof.refl (.zero : SynMultilinearForm F n)).castEq
          (by dsimp [SynMultilinearForm.zero]; congr 1; simp) rfl))
  | x :: xs =>
      .trans (.smulAdd c x (sumForms F xs)) (.congrAdd (.refl (.smul c x)) (sumFormsSmul c xs))

/-- Size bound for `sumFormsSmul`. -/
theorem sumFormsSmul_size_le {F : Type} [CommRing F] {n : Nat} (c : F) :
    ∀ xs : List (SynMultilinearForm F n), (sumFormsSmul c xs).size ≤ 4 * xs.length + 8
  | [] => by
      dsimp only [sumFormsSmul, SynMLEqProof.size]; erw [SynMLEqProof.size_castEq]
      dsimp only [SynMLEqProof.size]; omega
  | x :: xs => by
      have hih := sumFormsSmul_size_le c xs
      dsimp only [sumFormsSmul, SynMLEqProof.size, List.length_cons]; omega

/-- Sum of all-zero syntactic multilinear forms equals `.zero`. -/
def sumFormsAllZero {F : Type} [CommRing F] {n : Nat} :
    ∀ xs : List (SynMultilinearForm F n), (∀ x ∈ xs, x = .zero) → SynMLEqProof F (sumForms F xs) .zero
  | [], _ => .refl .zero
  | x :: xs, hx =>
      let hz : x = .zero := hx x List.mem_cons_self
      let htl := sumFormsAllZero xs fun y hy => hx y (List.mem_cons_of_mem x hy)
      .trans (.congrAdd ((SynMLEqProof.refl .zero).castEq hz.symm rfl) htl) (.zeroAdd .zero)

/-- Size bound for `sumFormsAllZero`. -/
theorem sumFormsAllZero_size_le {F : Type} [CommRing F] {n : Nat} :
    ∀ (xs : List (SynMultilinearForm F n)) (hx : ∀ x ∈ xs, x = .zero),
      (sumFormsAllZero xs hx).size ≤ 4 * xs.length + 2
  | [], _ => by dsimp [sumFormsAllZero, SynMLEqProof.size]; omega
  | x :: xs, hx => by
      have hih := sumFormsAllZero_size_le xs fun y hy => hx y (List.mem_cons_of_mem x hy)
      dsimp only [sumFormsAllZero, SynMLEqProof.size, List.length_cons]; erw [SynMLEqProof.size_castEq]
      dsimp only [SynMLEqProof.size]; omega

/-- Multiply every form in a variable-disjoint list on the left by `A`. -/
def disjMulList {F : Type} [CommRing F] {n : Nat} (A : SynMultilinearForm F n) :
    (xs : List (SynMultilinearForm F n)) → (∀ x ∈ xs, Disjoint A.vars x.vars) →
    List (SynMultilinearForm F n)
  | [], _ => []
  | x :: xs, hxs =>
      .disjMul A x (hxs x List.mem_cons_self) :: disjMulList A xs (fun y hy => hxs y (List.mem_cons_of_mem x hy))

/-- Left distributivity of `.disjMul A` over `sumForms`. -/
def sumFormsDisjMulLeft {F : Type} [CommRing F] {n : Nat} (A : SynMultilinearForm F n) :
    ∀ (xs : List (SynMultilinearForm F n)) (hxs : ∀ x ∈ xs, Disjoint A.vars x.vars),
      have hsum : Disjoint A.vars (sumForms F xs).vars :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => by
          have hv := sumForms_vars_subset F (U := (Finset.univ \ A.vars)) (fun x hx => by
            intro u hu; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_right.mp (hxs x hx) hu⟩) hv2
          exact (Finset.mem_sdiff.mp hv).2 hv1
      SynMLEqProof F (.disjMul A (sumForms F xs) hsum)
        (sumForms F (disjMulList A xs hxs))
  | [], _ => SynMLEqProof.mulZero A
  | x :: xs, hxs => by
      intro hsum
      have hx0 : Disjoint A.vars x.vars := hxs x List.mem_cons_self
      have htl : ∀ y ∈ xs, Disjoint A.vars y.vars := fun y hy => hxs y (List.mem_cons_of_mem x hy)
      have hsum_tl : Disjoint A.vars (sumForms F xs).vars :=
        Finset.disjoint_left.mpr fun v hv1 hv2 => by
          have hv := sumForms_vars_subset F (U := (Finset.univ \ A.vars)) (fun y hy => by
            intro u hu; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, Finset.disjoint_right.mp (htl y hy) hu⟩) hv2
          exact (Finset.mem_sdiff.mp hv).2 hv1
      exact .trans (.leftDistrib A x (sumForms F xs) hx0 hsum_tl hsum)
        (.congrAdd (.refl (.disjMul A x hx0)) (sumFormsDisjMulLeft A xs htl))

/-- Size bound for `sumFormsDisjMulLeft`. -/
theorem sumFormsDisjMulLeft_size_le {F : Type} [CommRing F] {n : Nat}
    (A : SynMultilinearForm F n) :
    ∀ (xs : List (SynMultilinearForm F n)) (hxs : ∀ x ∈ xs, Disjoint A.vars x.vars),
      (sumFormsDisjMulLeft A xs hxs).size ≤ 4 * xs.length + 6
  | [], _ => by dsimp [sumFormsDisjMulLeft, SynMLEqProof.mulZero, SynMLEqProof.zeroMul, SynMLEqProof.size]; omega
  | x :: xs, hxs => by
      have hih := sumFormsDisjMulLeft_size_le A xs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
      dsimp only [sumFormsDisjMulLeft, SynMLEqProof.size, List.length_cons]; omega

/-! ### Part 2B: Row Partition and Generic `SymOracle` Interface -/

/-- Row variable block `{phpVar n i j | j : Fin n}` of pigeon `i : Fin (n + 1)`. -/
def rowVars (n : Nat) (i : Fin (n + 1)) : Finset (Fin ((n + 1) * n)) := Finset.univ.image (phpVar n i)

/-- Distinct pigeons have strictly disjoint row variable blocks. -/
theorem rowVars_disjoint {n : Nat} {i₁ i₂ : Fin (n + 1)} (hne : i₁ ≠ i₂) :
    Disjoint (rowVars n i₁) (rowVars n i₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ => ?_
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hv₁
  obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hv₂
  exact hne (phpVar_inj h.symm).1

/-- Active syntactic variables of a row bundle `xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)`. -/
def activeRowVars {F : Type} {n : Nat}
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) : Finset (Fin ((n + 1) * n)) :=
  Finset.univ.biUnion fun i => (xs i).vars

/-- When `xs s = .zero` and `∀ i, (xs i).vars ⊆ rowVars n i`, row `s` variables are absent from
`activeRowVars xs`. -/
theorem activeRowVars_disjoint_of_zero {F : Type} [Zero F] {n : Nat}
    (xs : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (hrow : ∀ i, (xs i).vars ⊆ rowVars n i) {s : Fin (n + 1)} (hz : xs s = .zero) :
    Disjoint (rowVars n s) (activeRowVars xs) := by
  refine Finset.disjoint_right.mpr fun v hv => ?_
  obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
  have his : i ≠ s := by
    rintro rfl
    rw [hz] at hvi
    simp at hvi
  exact Finset.disjoint_left.mp (rowVars_disjoint his) (hrow i hvi)

/-- Abstract syntactic multilinear symmetric-polynomial oracle over `n + 1` disjoint pigeon rows,
supporting both polynomial-size Ben-Or interpolation (over infinite fields) and arbitrary-ring
balanced binary-tree convolution. -/
structure SymOracle (F : Type) [CommRing F] (n B : Nat) where
  -- Constructive formula representing `e_d(xs 0, ..., xs n)`.
  sym : (Fin (n + 1) → SynMultilinearForm F ((n + 1) * n)) → Nat → SynMultilinearForm F ((n + 1) * n)
  -- Variable support of `sym xs d` stays within `activeRowVars xs`.
  sym_vars : ∀ xs d, (sym xs d).vars ⊆ activeRowVars xs
  -- Formula size bound whenever each row `xs i` has size `≤ 16 * (n + 2)`.
  sym_size_le : ∀ xs d, d ≤ n + 1 → (∀ i, (xs i).size ≤ 16 * (n + 2)) → (sym xs d).size ≤ B
  -- Equivalence `sym (fun _ => .zero) d ≡ .zero` for `1 ≤ d ≤ n + 1`.
  sym_all_zero : ∀ d, 1 ≤ d → d ≤ n + 1 → ∃ p : SynMLEqProof F (sym (fun _ => .zero) d) .zero, p.size ≤ B
  -- Equivalence `sym (fun _ => .one) (n + 1) ≡ .one`.
  sym_all_one : ∃ p : SynMLEqProof F (sym (fun _ => .one) (n + 1)) .one, p.size ≤ B
  -- Row extraction equivalence at zeroed slot `xs' s = .zero`, degree `d' + 1 ≤ n + 1`, with
  -- constant `c` independent of the inserted row formula `A`.
  sym_row_extract : ∀ (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (s : Fin (n + 1)) (hzero : xs' s = .zero)
    (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (_hsz' : ∀ i, (xs' i).size ≤ 16 * (n + 2))
    (d' : Nat) (_hd : d' ≤ n),
    ∃ (c : F),
      ∀ (A : SynMultilinearForm F ((n + 1) * n))
        (hrowA : A.vars ⊆ rowVars n s) (_hszA : A.size ≤ 16 * (n + 2)),
        have hdisj : Disjoint A.vars
            (SynMultilinearForm.add (sym xs' d') (.smul c (sym xs' (n + 1)))).vars := by
          simp only [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul]
          exact Finset.disjoint_union_right.mpr
            ⟨(activeRowVars_disjoint_of_zero xs' hrow' hzero).mono hrowA (sym_vars xs' d'),
             (activeRowVars_disjoint_of_zero xs' hrow' hzero).mono hrowA (sym_vars xs' (n + 1))⟩
        ∃ p : SynMLEqProof F (sym (Function.update xs' s A) (d' + 1))
          (.add (sym xs' (d' + 1))
            (.disjMul A (.add (sym xs' d') (.smul c (sym xs' (n + 1)))) hdisj)),
          p.size ≤ B

/-! ## Section 3: Generic Extension-Free `fMC_F` Refutation Engine for `phpCNF n` -/

private def uSegAux (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (a len : Nat) :
    { f : SynMultilinearForm F ((n + 1) * n) //
      f.vars ⊆ Finset.univ.filter (fun v => ∃ j : Fin n, a ≤ j.val ∧ j.val < a + len ∧ v = phpVar n i j) ∧
      f.size ≤ 5 * len + 1 } :=
  match len with
  | 0 => ⟨.one, by simp, by simp⟩
  | len' + 1 =>
      let recRes := uSegAux F n i (a + 1) len'
      if ha : a < n then
        let xij : SynMultilinearForm F ((n + 1) * n) := .sub .one (.var (phpVar n i ⟨a, ha⟩))
        have hdisj : Disjoint xij.vars recRes.1.vars := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hvx : v = phpVar n i ⟨a, ha⟩ := by dsimp only [xij] at hv1; simpa using hv1
          have hvr := Finset.mem_filter.mp (recRes.2.1 hv2)
          obtain ⟨j, hj1, _, hveq⟩ := hvr.2
          have hj_eq := (phpVar_inj (hvx.symm.trans hveq)).2; have hval := congrArg Fin.val hj_eq
          dsimp only at hval
          omega
        ⟨.disjMul xij recRes.1 hdisj, by
          refine ⟨fun v hv => ?_, ?_⟩
          · rw [SynMultilinearForm.vars_disjMul] at hv
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
            rcases Finset.mem_union.mp hv with hv1 | hv2
            · have hvx : v = phpVar n i ⟨a, ha⟩ := by
                dsimp only [xij] at hv1; simpa using hv1
              exact ⟨⟨a, ha⟩, le_rfl, Nat.lt_add_of_pos_right (Nat.succ_pos len'), hvx⟩
            · obtain ⟨j, hj1, hj2, hveq⟩ := (Finset.mem_filter.mp (recRes.2.1 hv2)).2
              exact ⟨j, by omega, by omega, hveq⟩
          · rw [SynMultilinearForm.size_disjMul]
            have h1 : xij.size ≤ 4 := by dsimp only [xij]; simp
            have h2 := recRes.2.2
            omega⟩
      else
        ⟨.one, by simp, by simp⟩

/-- Segment product `U_{i, [a, a + len)} = ∏_{a ≤ j < a + len, j < n} (1 - x_{i, j})`. -/
def uSeg (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (a len : Nat) : SynMultilinearForm F ((n + 1) * n) :=
  (uSegAux F n i a len).1

/-- Variable support and size bound of `uSeg`. -/
theorem uSeg_spec (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (a len : Nat) :
    (uSeg F n i a len).vars ⊆
      Finset.univ.filter (fun v => ∃ j : Fin n, a ≤ j.val ∧ j.val < a + len ∧ v = phpVar n i j) ∧
    (uSeg F n i a len).size ≤ 5 * len + 1 :=
  (uSegAux F n i a len).2

/-- All syntactic variables of `uSeg F n i a len` lie in `rowVars n i`. -/
theorem uSeg_vars_subset_rowVars (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    (a len : Nat) :
    (uSeg F n i a len).vars ⊆ rowVars n i := by
  intro v hv
  obtain ⟨j, _, _, rfl⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i a len).1 hv)).2
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

/-- Empty segment `uSeg F n i a 0` is `.one`. -/
theorem uSeg_zero (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (a : Nat) : uSeg F n i a 0 = .one := rfl

private theorem uSeg_succ_eq (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    {a : Nat} (ha : a < n) (len : Nat) :
    uSeg F n i a (len + 1) =
      .disjMul (.sub .one (.var (phpVar n i ⟨a, ha⟩)))
        (uSeg F n i (a + 1) len) (by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have hvx : v = phpVar n i ⟨a, ha⟩ := by simpa using hv1
          obtain ⟨j, hj1, _, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i (a + 1) len).1 hv2)).2
          have hval := congrArg Fin.val (phpVar_inj (hvx.symm.trans hveq)).2
          dsimp only at hval; omega) := by
  apply SynMultilinearForm.ext_raw
  dsimp only [uSeg, uSegAux]; simp only [ha, ↓reduceDIte]

private theorem uSeg_one_eq (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    {a : Nat} (ha : a < n) :
    uSeg F n i a 1 = .disjMul (.sub .one (.var (phpVar n i ⟨a, ha⟩))) .one (by simp) := by
  apply SynMultilinearForm.ext_raw
  have h1 := congrArg (fun f : SynMultilinearForm F ((n + 1) * n) => f.form.raw)
    (uSeg_succ_eq F n i ha 0)
  have h2 := congrArg (fun f : SynMultilinearForm F ((n + 1) * n) => f.form.raw)
    (uSeg_zero F n i (a + 1))
  change (uSeg F n i a 1).form.raw = _
  rw [h1]; dsimp only [SynMultilinearForm.disjMul]; rw [h2]

private theorem uSeg_concat_disj (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    (a len₁ len₂ : Nat) :
    Disjoint (uSeg F n i a len₁).vars (uSeg F n i (a + len₁) len₂).vars := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  obtain ⟨j₁, _, hlt1, rfl⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i a len₁).1 hv1)).2
  obtain ⟨j₂, hle2, _, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i (a + len₁) len₂).1 hv2)).2
  have hval := congrArg Fin.val (phpVar_inj hveq).2
  omega

private def uSegSplitProof (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) :
    ∀ (a len₁ len₂ : Nat), a + len₁ + len₂ ≤ n →
      SynMLEqProof F (uSeg F n i a (len₁ + len₂))
        (.disjMul (uSeg F n i a len₁) (uSeg F n i (a + len₁) len₂)
          (uSeg_concat_disj F n i a len₁ len₂))
  | a, 0, len₂, _ =>
      ((SynMLEqProof.oneMul (uSeg F n i a len₂)).symm).castEq
        (by simp)
        (by apply SynMultilinearForm.ext_raw; simp [uSeg_zero])
  | a, len₁ + 1, len₂, hle =>
      have ha : a < n := by omega
      let x := SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n))
        (.var (phpVar n i ⟨a, ha⟩))
      let M := uSeg F n i (a + 1) len₁; let R := uSeg F n i (a + 1 + len₁) len₂
      have hxM : Disjoint x.vars M.vars := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have hvx : v = phpVar n i ⟨a, ha⟩ := by simpa [x] using hv1
        obtain ⟨j, hj1, _, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i (a + 1) len₁).1 hv2)).2
        have hval := congrArg Fin.val (phpVar_inj (hvx.symm.trans hveq)).2
        dsimp only at hval; omega
      have hxR : Disjoint x.vars R.vars := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have hvx : v = phpVar n i ⟨a, ha⟩ := by simpa [x] using hv1
        obtain ⟨j, hj1, _, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i (a + 1 + len₁) len₂).1 hv2)).2
        have hval := congrArg Fin.val (phpVar_inj (hvx.symm.trans hveq)).2
        dsimp only at hval; omega
      have hMR : Disjoint M.vars R.vars := uSeg_concat_disj F n i (a + 1) len₁ len₂
      have hx_MR : Disjoint x.vars (SynMultilinearForm.disjMul M R hMR).vars := by
        rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hxM, hxR⟩
      have hxM_R : Disjoint (SynMultilinearForm.disjMul x M hxM).vars R.vars := by
        rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hxR, hMR⟩
      let ih := uSegSplitProof F n i (a + 1) len₁ len₂ (by omega)
      have hx_cat : Disjoint x.vars (uSeg F n i (a + 1) (len₁ + len₂)).vars := by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        have hvx : v = phpVar n i ⟨a, ha⟩ := by simpa [x] using hv1
        obtain ⟨j, hj1, _, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i (a + 1) (len₁ + len₂)).1 hv2)).2
        have hval := congrArg Fin.val (phpVar_inj (hvx.symm.trans hveq)).2
        dsimp only at hval; omega
      have hlhs : SynMultilinearForm.disjMul x (uSeg F n i (a + 1) (len₁ + len₂)) hx_cat =
          uSeg F n i a ((len₁ + 1) + len₂) := by
        rw [show (len₁ + 1) + len₂ = (len₁ + len₂) + 1 by omega, uSeg_succ_eq F n i ha]
      have hrhs : SynMultilinearForm.disjMul (SynMultilinearForm.disjMul x M hxM) R hxM_R =
          SynMultilinearForm.disjMul (uSeg F n i a (len₁ + 1)) (uSeg F n i (a + (len₁ + 1)) len₂)
            (uSeg_concat_disj F n i a (len₁ + 1) len₂) := by
        have hL : SynMultilinearForm.disjMul x M hxM = uSeg F n i a (len₁ + 1) := (uSeg_succ_eq F n i ha len₁).symm
        have hR : R = uSeg F n i (a + (len₁ + 1)) len₂ := by dsimp only [R]; congr 1; omega
        congr 1
      (SynMLEqProof.trans (SynMLEqProof.congrDisjMul hx_cat hx_MR (SynMLEqProof.refl x) ih)
        (SynMLEqProof.symm (SynMLEqProof.mulAssoc x M R hxM hxM_R hMR hx_MR))).castEq hlhs hrhs

private theorem uSegSplitProof_size_le (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) :
    ∀ (a len₁ len₂ : Nat) (hle : a + len₁ + len₂ ≤ n), (uSegSplitProof F n i a len₁ len₂ hle).size ≤ 6 * len₁ + 6
  | _, 0, _, _ => by
      dsimp only [uSegSplitProof]; erw [SynMLEqProof.size_castEq]
      dsimp only [SynMLEqProof.size, SynMLEqProof.oneMul]; omega
  | a, len₁ + 1, len₂, hle => by
      have hih := uSegSplitProof_size_le F n i (a + 1) len₁ len₂ (by omega)
      dsimp only [uSegSplitProof]; erw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega

private theorem prodLitMLForms_congr (F : Type) [CommRing F] {N : Nat}
    {l₁ l₂ : List (Lit N)} (h : l₁ = l₂)
    (h₁ : (l₁.map Lit.var).Nodup) (h₂ : (l₂.map Lit.var).Nodup) :
    prodLitMLForms F l₁ h₁ = prodLitMLForms F l₂ h₂ := by
  subst h
  rfl

/-- Totality formula `uSeg F n i 0 n` coincides with `clauseMLForm F (phpTotalityClause n i)`. -/
private def uSegTotalityProof (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) :
    { p : SynMLEqProof F (clauseMLForm F (phpTotalityClause n i)) (uSeg F n i 0 n) //
      p.size ≤ 6 * n + 6 } := by
  have hnd : ((phpTotalityClause n i).map Lit.var).Nodup := by
    dsimp only [phpTotalityClause]; rw [List.map_map]
    exact (List.nodup_finRange n).map fun j₁ j₂ hj => (phpVar_inj hj).2
  have hnt := (clauseMLForm_toMvPoly_of_nodup F hnd).1; have hdedup := dedupClauseVars_eq_self_of_nodup hnd
  have hnd_k : ∀ (k : Nat) (hk : k ≤ n),
      (((List.finRange k).map fun t =>
        (⟨phpVar n i ⟨n - k + t.val, by omega⟩, true⟩ : Lit ((n + 1) * n))).map Lit.var).Nodup := by
    intro k hk
    rw [List.map_map]
    exact (List.nodup_finRange k).map fun a b hab => by
      have h := congrArg Fin.val (phpVar_inj hab).2
      dsimp only at h
      exact Fin.ext (by omega)
  have heq_list : ∀ k (hk : k ≤ n),
      uSeg F n i (n - k) k =
        prodLitMLForms F ((List.finRange k).map fun t => ⟨phpVar n i ⟨n - k + t.val, by
          omega⟩, true⟩)
          (hnd_k k hk) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp only [List.finRange_zero, List.map_nil, uSeg_zero]; rfl
    | succ k' ih =>
        intro hk
        have hstep : ((List.finRange (k' + 1)).map fun t : Fin (k' + 1) =>
            (⟨phpVar n i ⟨n - (k' + 1) + t.val, by omega⟩, true⟩ : Lit ((n + 1) * n))) =
            ⟨phpVar n i ⟨n - (k' + 1), by
              omega⟩, true⟩ ::
              ((List.finRange k').map fun t : Fin k' =>
                ⟨phpVar n i ⟨n - k' + t.val, by omega⟩, true⟩) := by
          apply List.ext_getElem (by simp)
          intro idx hi1 hi2
          cases idx with
          | zero => simp
          | succ idx' =>
              simp only [List.getElem_map, List.getElem_finRange, List.getElem_cons_succ]
              have h1 : n - (k' + 1) + (idx' + 1) = n - k' + idx' := by omega
              simp [h1]
        have hih' := ih (by omega)
        have ha : n - (k' + 1) < n := by omega
        have hadj : uSeg F n i (n - (k' + 1) + 1) k' = uSeg F n i (n - k') k' := by congr 1; omega
        have hnd1 := hnd_k (k' + 1) hk
        have hnd2 : (((⟨phpVar n i ⟨n - (k' + 1), by
            omega⟩, true⟩ : Lit ((n + 1) * n)) ::
            ((List.finRange k').map fun t : Fin k' =>
              (⟨phpVar n i ⟨n - k' + t.val, by omega⟩, true⟩ : Lit ((n + 1) * n)))).map Lit.var).Nodup :=
          hstep ▸ hnd1
        apply SynMultilinearForm.ext_raw
        have h1 := congrArg (fun f : SynMultilinearForm F ((n + 1) * n) => f.form.raw)
          (uSeg_succ_eq F n i ha k')
        have h2 := congrArg (fun f : SynMultilinearForm F ((n + 1) * n) => f.form.raw) hadj
        have hih_raw := congrArg (fun f : SynMultilinearForm F ((n + 1) * n) => f.form.raw) hih'
        have hprod := congrArg (fun f : SynMultilinearForm F ((n + 1) * n) => f.form.raw)
          (prodLitMLForms_congr F hstep hnd1 hnd2)
        change (uSeg F n i (n - (k' + 1)) (k' + 1)).form.raw = _
        rw [h1]; dsimp only [SynMultilinearForm.disjMul]; rw [h2, hih_raw]; exact hprod.symm
  have hfin : clauseMLForm F (phpTotalityClause n i) = uSeg F n i 0 n := by
    have h1 := heq_list n (le_refl n)
    have hcl : clauseMLForm F (phpTotalityClause n i) = prodLitMLForms F (phpTotalityClause n i) hnd := by
      dsimp only [clauseMLForm]; rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact prodLitMLForms_congr F hdedup (hdedup.symm ▸ hnd) hnd
    rw [hcl]
    have hl_eq : phpTotalityClause n i =
        ((List.finRange n).map fun t => ⟨phpVar n i ⟨n - n + t.val, by omega⟩, true⟩) := by
      dsimp only [phpTotalityClause]
      apply List.map_congr_left; intro t _; congr 2; ext; simp
    have hu : uSeg F n i (n - n) n = uSeg F n i 0 n := by congr 1; omega
    rw [← hu, h1]; exact prodLitMLForms_congr F hl_eq hnd (hnd_k n (le_refl n))
  exact ⟨(SynMLEqProof.refl _).castEq hfin.symm rfl, by
    erw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega⟩

private def uForm (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat) :
    SynMultilinearForm F ((n + 1) * n) :=
  uSeg F n i 0 m

private def wForm (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat) :
    SynMultilinearForm F ((n + 1) * n) :=
  .sub .one (uForm F n i m)

private def vForm (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat) (hm : m < n) :
    SynMultilinearForm F ((n + 1) * n) :=
  .disjMul (uForm F n i m) (.var (phpVar n i ⟨m, hm⟩)) (by
    rw [Finset.disjoint_right]
    intro v hv1 hv2
    have hvx : v = phpVar n i ⟨m, hm⟩ := by simpa using hv1
    obtain ⟨j, _, hlt, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i 0 m).1 hv2)).2
    have hval := congrArg Fin.val (phpVar_inj (hvx.symm.trans hveq)).2
    dsimp only at hval; omega)

private theorem uForm_vars (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat) :
    (uForm F n i m).vars ⊆ rowVars n i :=
  uSeg_vars_subset_rowVars F n i 0 m

private theorem wForm_vars (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat) :
    (wForm F n i m).vars ⊆ rowVars n i := by
  dsimp only [wForm]; simpa using uForm_vars F n i m

private theorem vForm_vars (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat)
    (hm : m < n) : (vForm F n i m hm).vars ⊆ rowVars n i := by
  dsimp only [vForm]; rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_var]
  exact Finset.union_subset (uForm_vars F n i m)
    (Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩))

private theorem wForm_size_le (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat)
    (hm : m ≤ n) : (wForm F n i m).size ≤ 5 * n + 4 := by
  dsimp only [wForm, uForm]; rw [SynMultilinearForm.size_sub, SynMultilinearForm.size_one]
  have hu := (uSeg_spec F n i 0 m).2
  omega

private def substConst_one_sub_var_one (F : Type) [CommRing F] {N : Nat} (v : Fin N) :
    SynMLEqProof F ((SynMultilinearForm.sub (.one : SynMultilinearForm F N) (.var v)).substConst v 1) .zero :=
  let s : SynMultilinearForm F N := .add (.const (1 : F)) (.smul (-1 : F) (.const (1 : F)))
  have hs : (SynMultilinearForm.sub (.one : SynMultilinearForm F N) (.var v)).substConst v 1 = s := by
    apply SynMultilinearForm.ext_raw
    simp [s, SynMultilinearForm.sub, SynMultilinearForm.one, SynMultilinearForm.neg,
      SynMultilinearForm.smul, SynMultilinearForm.var, SynMultilinearForm.const,
      SynMultilinearForm.add, SynMultilinearForm.substConst,
      MultilinearFormulaAndLogProdCore.RawMLFormula.substConst]
  (SynMLEqProof.trans
    (SynMLEqProof.congrAdd (SynMLEqProof.refl (.const 1)) (SynMLEqProof.constSmul (-1) 1))
    (SynMLEqProof.trans (SynMLEqProof.constAdd (1 : F) (-1 * 1))
      ((SynMLEqProof.refl (.zero : SynMultilinearForm F N)).castEq
        (by dsimp [SynMultilinearForm.zero]; congr 1; ring) rfl))).castEq hs.symm rfl

private theorem substConst_one_sub_var_one_size (F : Type) [CommRing F] {N : Nat} (v : Fin N) :
    (substConst_one_sub_var_one F v).size ≤ 10 := by
  dsimp only [substConst_one_sub_var_one]; erw [SynMLEqProof.size_castEq]
  dsimp only [SynMLEqProof.size]; erw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega

private def substConst_uSeg_head_zero (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    (t m : Nat) (htm : t < m) (hmn : m ≤ n) :
    SynMLEqProof F
      ((uSeg F n i t (m - t)).substConst (phpVar n i ⟨t, by omega⟩) 1) .zero := by
  let v := phpVar n i ⟨t, by omega⟩
  have h0 : uSeg F n i t (m - t) =
      .disjMul (.sub .one (.var v)) (uSeg F n i (t + 1) (m - (t + 1))) (by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        have hux : u = v := by simpa [v] using hu1
        obtain ⟨j, hj1, _, hueq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i (t + 1) _).1 hu2)).2
        have hval := congrArg Fin.val (phpVar_inj (hux.symm.trans hueq)).2
        dsimp only at hval; omega) := by
    have hlen : m - t = (m - (t + 1)) + 1 := by omega
    rw [hlen, uSeg_succ_eq F n i (by omega)]
  let head : SynMultilinearForm F ((n + 1) * n) :=
    (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) (.var v)).substConst v (1 : F)
  let tail : SynMultilinearForm F ((n + 1) * n) := (uSeg F n i (t + 1) (m - (t + 1))).substConst v (1 : F)
  have hdisj_ht : Disjoint head.vars tail.vars := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    have hhv : head.vars = ∅ := by
      have hsubv : (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) (.var v)).vars = {v} := by
        simp
      exact Finset.subset_empty.mp (fun x hx => by
        have hx1 := (SynMultilinearForm.vars_substConst_subset v (1 : F) _) hx
        rw [hsubv, Finset.erase_singleton] at hx1; exact absurd hx1 (Finset.notMem_empty _))
    rw [hhv] at hu1; exact Finset.notMem_empty _ hu1
  have hsub : (uSeg F n i t (m - t)).substConst v 1 = .disjMul head tail hdisj_ht := by
    apply SynMultilinearForm.ext_raw
    rw [h0]; rfl
  exact (SynMLEqProof.trans
    (SynMLEqProof.congrDisjMul hdisj_ht (by simp)
      (substConst_one_sub_var_one F v) (SynMLEqProof.refl tail))
    (SynMLEqProof.zeroMul tail)).castEq hsub.symm rfl

private theorem substConst_uSeg_head_zero_size (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    (t m : Nat) (htm : t < m) (hmn : m ≤ n) :
    (substConst_uSeg_head_zero F n i t m htm hmn).size ≤ 20 := by
  dsimp only [substConst_uSeg_head_zero]; erw [SynMLEqProof.size_castEq]
  dsimp only [SynMLEqProof.size, SynMLEqProof.zeroMul, SynMLEqProof.zeroSmul, SynMLEqProof.constMulEqSmul]
  have h1 := substConst_one_sub_var_one_size F (phpVar n i ⟨t, by omega⟩)
  omega

/-- Syntactic equality proof size lemma `synML_size_addAssoc`. -/
theorem synML_size_addAssoc {F : Type} [CommRing F] {n : Nat}
    (a b c : SynMultilinearForm F n) : (SynMLEqProof.addAssoc a b c).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_addNeg`. -/
theorem synML_size_addNeg {F : Type} [CommRing F] {n : Nat}
    (a : SynMultilinearForm F n) : (SynMLEqProof.addNeg a).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_oneSmul`. -/
theorem synML_size_oneSmul {F : Type} [CommRing F] {n : Nat}
    (a : SynMultilinearForm F n) : (SynMLEqProof.oneSmul a).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_mulComm`. -/
theorem synML_size_mulComm {F : Type} [CommRing F] {n : Nat}
    (a b : SynMultilinearForm F n) (h : Disjoint a.vars b.vars) :
    (SynMLEqProof.mulComm a b h).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_mulAssoc`. -/
theorem synML_size_mulAssoc {F : Type} [CommRing F] {n : Nat}
    (a b c : SynMultilinearForm F n)
    (hab : Disjoint a.vars b.vars) (habc : Disjoint (SynMultilinearForm.disjMul a b hab).vars c.vars)
    (hbc : Disjoint b.vars c.vars) (ha_bc : Disjoint a.vars (SynMultilinearForm.disjMul b c hbc).vars) :
    (SynMLEqProof.mulAssoc a b c hab habc hbc ha_bc).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_leftDistrib`. -/
theorem synML_size_leftDistrib {F : Type} [CommRing F] {n : Nat}
    (a b c : SynMultilinearForm F n)
    (hab : Disjoint a.vars b.vars) (hac : Disjoint a.vars c.vars)
    (h_a_bc : Disjoint a.vars (SynMultilinearForm.add b c).vars) :
    (SynMLEqProof.leftDistrib a b c hab hac h_a_bc).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_oneMul`. -/
theorem synML_size_oneMul {F : Type} [CommRing F] {n : Nat}
    (a : SynMultilinearForm F n) : (SynMLEqProof.oneMul a).size = 3 := by
  dsimp only [SynMLEqProof.oneMul, SynMLEqProof.size]
/-- Syntactic equality proof size lemma `synML_size_mulOne`. -/
theorem synML_size_mulOne {F : Type} [CommRing F] {n : Nat}
    (a : SynMultilinearForm F n) : (SynMLEqProof.mulOne a).size = 5 := by
  dsimp only [SynMLEqProof.mulOne, SynMLEqProof.oneMul, SynMLEqProof.size]
/-- Syntactic equality proof size lemma `synML_size_addZero`. -/
theorem synML_size_addZero {F : Type} [CommRing F] {n : Nat}
    (a : SynMultilinearForm F n) : (SynMLEqProof.addZero a).size = 3 := by
  dsimp only [SynMLEqProof.addZero, SynMLEqProof.size]
/-- Syntactic equality proof size lemma `synML_size_zeroMul`. -/
theorem synML_size_zeroMul {F : Type} [CommRing F] {n : Nat}
    (a : SynMultilinearForm F n) : (SynMLEqProof.zeroMul a).size = 3 := by
  dsimp only [SynMLEqProof.zeroMul, SynMLEqProof.size]

/-- Syntactic equality proof size lemma `synML_size_smulMulRight`. -/
theorem synML_size_smulMulRight {F : Type} [CommRing F] {n : Nat}
    (c : F) (a b : SynMultilinearForm F n) (h : Disjoint a.vars b.vars) :
    (SynMLEqProof.smulMulRight c a b h).size = 6 := by
  dsimp only [SynMLEqProof.smulMulRight, SynMLEqProof.size]

/-- Syntactic equality proof size lemma `synML_size_factorComplementLit`. -/
theorem synML_size_factorComplementLit {F : Type} [CommRing F] {n : Nat}
    (v : Fin n) (D : SynMultilinearForm F n) (hv : v ∉ D.vars) :
    (SynMLEqProof.factorComplementLit v D hv).size = 26 := by
  dsimp only [SynMLEqProof.factorComplementLit, SynMLEqProof.rightDistrib,
    SynMLEqProof.complementLitSum, SynMLEqProof.addZero, SynMLEqProof.oneMul,
    SynMLEqProof.size]

/-- Syntactic equality proof size lemma `synML_size_addFourSwap`. -/
theorem synML_size_addFourSwap {F : Type} [CommRing F] {n : Nat}
    (a b c d : SynMultilinearForm F n) :
    (SynMLEqProof.addFourSwap a b c d).size = 15 := by
  dsimp only [SynMLEqProof.addFourSwap, SynMLEqProof.size]

/-- Syntactic equality proof size lemma `synML_size_complementLitSum`. -/
theorem synML_size_complementLitSum {F : Type} [CommRing F] {n : Nat}
    (v : Fin n) :
    (SynMLEqProof.complementLitSum (F := F) v).size = 11 := by
  dsimp only [SynMLEqProof.complementLitSum, SynMLEqProof.addZero, SynMLEqProof.size]

/-- Syntactic equality proof size lemma `synML_size_refl`. -/
theorem synML_size_refl {F : Type} [CommRing F] {n : Nat} (a : SynMultilinearForm F n) :
    (SynMLEqProof.refl a).size = 1 := rfl
/-- Syntactic equality proof size lemma `synML_size_symm`. -/
theorem synML_size_symm {F : Type} [CommRing F] {n : Nat} {a b : SynMultilinearForm F n}
    (p : SynMLEqProof F a b) : p.symm.size = 1 + p.size := rfl
/-- Syntactic equality proof size lemma `synML_size_trans`. -/
theorem synML_size_trans {F : Type} [CommRing F] {n : Nat} {a b c : SynMultilinearForm F n}
    (p : SynMLEqProof F a b) (q : SynMLEqProof F b c) : (p.trans q).size = 1 + p.size + q.size := rfl
/-- Syntactic equality proof size lemma `synML_size_congrAdd`. -/
theorem synML_size_congrAdd {F : Type} [CommRing F] {n : Nat} {a₁ a₂ b₁ b₂ : SynMultilinearForm F n}
    (p : SynMLEqProof F a₁ a₂) (q : SynMLEqProof F b₁ b₂) :
    (SynMLEqProof.congrAdd p q).size = 1 + p.size + q.size := rfl
/-- Syntactic equality proof size lemma `synML_size_congrSmul`. -/
theorem synML_size_congrSmul {F : Type} [CommRing F] {n : Nat} (c : F) {a b : SynMultilinearForm F n}
    (p : SynMLEqProof F a b) : (SynMLEqProof.congrSmul c p).size = 1 + p.size := rfl
/-- Syntactic equality proof size lemma `synML_size_congrDisjMul`. -/
theorem synML_size_congrDisjMul {F : Type} [CommRing F] {n : Nat} {a₁ a₂ b₁ b₂ : SynMultilinearForm F n}
    (h₁ : Disjoint a₁.vars b₁.vars) (h₂ : Disjoint a₂.vars b₂.vars)
    (p : SynMLEqProof F a₁ a₂) (q : SynMLEqProof F b₁ b₂) :
    (SynMLEqProof.congrDisjMul h₁ h₂ p q).size = 1 + p.size + q.size := rfl
/-- Syntactic equality proof size lemma `synML_size_rightDistrib`. -/
theorem synML_size_rightDistrib {F : Type} [CommRing F] {n : Nat}
    (a b c : SynMultilinearForm F n)
    (hac : Disjoint a.vars c.vars) (hbc : Disjoint b.vars c.vars)
    (habc : Disjoint (SynMultilinearForm.add a b).vars c.vars) :
    (SynMLEqProof.rightDistrib a b c hac hbc habc).size = 7 := by
  dsimp only [SynMLEqProof.rightDistrib, SynMLEqProof.size]

private theorem phpVar_notMem_uSeg {F : Type} [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (lo len t : Nat) (ht : t < n) (hout : t < lo ∨ lo + len ≤ t) :
    phpVar n s ⟨t, ht⟩ ∉ (uSeg F n s lo len).vars := by
  intro hm
  obtain ⟨j, hj1, hj2, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n s lo len).1 hm)).2
  have hval := congrArg Fin.val (phpVar_inj hveq).2; dsimp only at hval; omega

private theorem rowVars_disj_sub_uSeg {F : Type} [CommRing F] {n : Nat}
    {s : Fin (n + 1)} {X : SynMultilinearForm F ((n + 1) * n)} (hX : Disjoint (rowVars n s) X.vars)
    (lo len : Nat) :
    Disjoint (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) (uSeg F n s lo len)).vars
      X.vars := by
  rw [SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]
  exact hX.mono_left (uSeg_vars_subset_rowVars F n s lo len)

private theorem substConst_disj_one {F : Type} [CommRing F] {N : Nat}
    {A B : SynMultilinearForm F N} (v : Fin N) (h : Disjoint A.vars B.vars) :
    Disjoint (A.substConst v 1).vars (B.substConst v 1).vars :=
  h.mono (le_trans (SynMultilinearForm.vars_substConst_subset v 1 _) (Finset.erase_subset v _))
    (le_trans (SynMultilinearForm.vars_substConst_subset v 1 _) (Finset.erase_subset v _))

private theorem rowElim_AB_disj {F : Type} [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t : Nat) (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    Disjoint (uSeg F n s 0 t).vars (SynMultilinearForm.add A B).vars := by
  rw [SynMultilinearForm.vars_add]
  exact Finset.disjoint_union_right.mpr
    ⟨hA.mono_left (uSeg_vars_subset_rowVars F n s 0 t), hB.mono_left (uSeg_vars_subset_rowVars F n s 0 t)⟩

private theorem rowElim_v_UAB_disj {F : Type} [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t : Nat) (ht : t < n) (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars)
    (hAB : Disjoint (uSeg F n s 0 t).vars (SynMultilinearForm.add A B).vars) :
    Disjoint (SynMultilinearForm.var (phpVar n s ⟨t, ht⟩) : SynMultilinearForm F ((n + 1) * n)).vars
      (SynMultilinearForm.disjMul (uSeg F n s 0 t) (.add A B) hAB).vars := by
  rw [SynMultilinearForm.vars_var, Finset.disjoint_singleton_left,
    SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_add]
  intro hm; rcases Finset.mem_union.mp hm with hmU | hmAB
  · exact phpVar_notMem_uSeg s 0 t t ht (Or.inr (by omega)) hmU
  · rcases Finset.mem_union.mp hmAB with hmA | hmB
    · exact Finset.disjoint_left.mp hA (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩) hmA
    · exact Finset.disjoint_left.mp hB (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩) hmB

private def swapProdML {F : Type} [CommRing F] {N : Nat}
    (U X Y : SynMultilinearForm F N)
    (hUY : Disjoint U.vars Y.vars) (hXY : Disjoint X.vars Y.vars) (hUX : Disjoint U.vars X.vars) :
    { p : SynMLEqProof F
        (.disjMul U (.disjMul X Y hXY) (by
          rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hUX, hUY⟩))
        (.disjMul X (.disjMul U Y hUY) (by
          rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hUX.symm, hXY⟩)) //
      p.size ≤ 10 } :=
  have hUX_Y : Disjoint (SynMultilinearForm.disjMul U X hUX).vars Y.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hUY, hXY⟩
  have hXU_Y : Disjoint (SynMultilinearForm.disjMul X U hUX.symm).vars Y.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hXY, hUY⟩
  have hU_XY : Disjoint U.vars (SynMultilinearForm.disjMul X Y hXY).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hUX, hUY⟩
  have hX_UY : Disjoint X.vars (SynMultilinearForm.disjMul U Y hUY).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hUX.symm, hXY⟩
  ⟨.trans (.symm (.mulAssoc U X Y hUX hUX_Y hXY hU_XY))
    (.trans (.congrDisjMul hUX_Y hXU_Y (.mulComm U X hUX) (.refl Y))
      (.mulAssoc X U Y hUX.symm hXU_Y hUY hX_UY)), by
    dsimp only [SynMLEqProof.size]; omega⟩

private def rowElimBody (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (A B : SynMultilinearForm F ((n + 1) * n))
    (hB : Disjoint (rowVars n s) B.vars) : SynMultilinearForm F ((n + 1) * n) :=
  .add A (.disjMul (.sub .one (uSeg F n s t (m - t))) B (rowVars_disj_sub_uSeg hB t (m - t)))

private theorem rowElimBody_vars_disj (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    Disjoint (uSeg F n s 0 t).vars (rowElimBody F s t m A B hB).vars := by
  dsimp only [rowElimBody]
  rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul,
    SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]
  exact Finset.disjoint_union_right.mpr
    ⟨hA.mono_left (uSeg_vars_subset_rowVars F n s 0 t),
     Finset.disjoint_union_right.mpr
       ⟨by simpa only [Nat.zero_add] using uSeg_concat_disj F n s 0 t (m - t),
        hB.mono_left (uSeg_vars_subset_rowVars F n s 0 t)⟩⟩

private theorem rowElimBody_notMem_row (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (htm : t < m) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    phpVar n s ⟨t, by omega⟩ ∉ (rowElimBody F s (t + 1) m A B hB).vars := by
  dsimp only [rowElimBody]
  rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul,
    SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]
  intro hm
  rcases Finset.mem_union.mp hm with hmA | hm2
  · exact Finset.disjoint_left.mp hA (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩) hmA
  · rcases Finset.mem_union.mp hm2 with hmU | hmB
    · exact phpVar_notMem_uSeg s (t + 1) (m - (t + 1)) t (by omega) (Or.inl (by omega)) hmU
    · exact Finset.disjoint_left.mp hB (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩) hmB

private theorem rowElim_Uprev_bodyNext_disj {F : Type} [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    Disjoint (uSeg F n s 0 t).vars (rowElimBody F s (t + 1) m A B hB).vars := by
  dsimp only [rowElimBody]
  rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul,
    SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]
  refine Finset.disjoint_union_right.mpr
    ⟨hA.mono_left (uSeg_vars_subset_rowVars F n s 0 t),
     Finset.disjoint_union_right.mpr ⟨?_, hB.mono_left (uSeg_vars_subset_rowVars F n s 0 t)⟩⟩
  rw [Finset.disjoint_left]; intro u hu1 hu2
  obtain ⟨j₁, _, hj₁, rfl⟩ := (Finset.mem_filter.mp ((uSeg_spec F n s 0 t).1 hu1)).2
  obtain ⟨j₂, hj₂, _, hueq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n s (t + 1) _).1 hu2)).2
  have hval := congrArg Fin.val (phpVar_inj hueq).2; omega

private theorem rowElim_v_bodyNext_disj {F : Type} [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (htm : t < m) (hmn : m ≤ n) (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars)
    (hUB : Disjoint (uSeg F n s 0 t).vars (rowElimBody F s (t + 1) m A B hB).vars) :
    Disjoint (SynMultilinearForm.var (phpVar n s ⟨t, by omega⟩) : SynMultilinearForm F ((n + 1) * n)).vars
      (SynMultilinearForm.disjMul (uSeg F n s 0 t) (rowElimBody F s (t + 1) m A B hB) hUB).vars := by
  rw [SynMultilinearForm.vars_var, Finset.disjoint_singleton_left, SynMultilinearForm.vars_disjMul]
  exact fun hm => (Finset.mem_union.mp hm).elim
    (phpVar_notMem_uSeg s 0 t t (by omega) (Or.inr (by omega)))
    (rowElimBody_notMem_row F s t m htm hmn A B hA hB)

private def rowElimMVProof (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (htm : t < m) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    let v := phpVar n s ⟨t, by omega⟩
    let Uprev := uSeg F n s 0 t
    let L := SynMultilinearForm.disjMul Uprev (rowElimBody F s t m A B hB)
      (rowElimBody_vars_disj F s t m A B hA hB)
    have hAB_disj : Disjoint Uprev.vars (SynMultilinearForm.add A B).vars := rowElim_AB_disj s t A B hA hB
    have hv_UAB : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
        (SynMultilinearForm.disjMul Uprev (.add A B) hAB_disj).vars :=
      rowElim_v_UAB_disj s t (by omega) A B hA hB hAB_disj
    have hv_subst : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
        (L.substConst v 1).vars := by
      rw [SynMultilinearForm.vars_var, Finset.disjoint_singleton_left]
      exact SynMultilinearForm.notMem_vars_substConst v 1 _
    { p : SynMLEqProof F
        (.disjMul (.var v) (L.substConst v 1) hv_subst)
        (.disjMul (.var v) (.disjMul Uprev (.add A B) hAB_disj) hv_UAB) //
      p.size ≤ 50 } := by
  intro v Uprev L hAB_disj hv_UAB hv_subst
  let Ucur := uSeg F n s t (m - t)
  have hvU : v ∉ Uprev.vars := phpVar_notMem_uSeg s 0 t t (by omega) (Or.inr (by omega))
  have hvA : v ∉ A.vars := fun hm =>
    Finset.disjoint_left.mp hA (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩) hm
  have hvB : v ∉ B.vars := fun hm =>
    Finset.disjoint_left.mp hB (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩) hm
  have hUprevA : Disjoint Uprev.vars A.vars := hA.mono_left (uSeg_vars_subset_rowVars F n s 0 t)
  have hUprevB : Disjoint Uprev.vars B.vars := hB.mono_left (uSeg_vars_subset_rowVars F n s 0 t)
  have h_subUcur_B := rowVars_disj_sub_uSeg hB t (m - t)
  have h_cur_B_1 := substConst_disj_one v h_subUcur_B
  have h_U_rhs_1 : Disjoint (Uprev.substConst v 1).vars
      (SynMultilinearForm.add (A.substConst v 1)
        (.disjMul ((SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Ucur).substConst v 1)
          (B.substConst v 1) h_cur_B_1)).vars := by
    rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul]
    have hUU : Disjoint Uprev.vars
        (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Ucur).vars := by
      rw [SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]
      simpa only [Nat.zero_add] using uSeg_concat_disj F n s 0 t (m - t)
    exact Finset.disjoint_union_right.mpr
      ⟨substConst_disj_one v hUprevA,
       Finset.disjoint_union_right.mpr ⟨substConst_disj_one v hUU, substConst_disj_one v hUprevB⟩⟩
  have h1_eq : L.substConst v 1 =
      .disjMul (Uprev.substConst v 1)
        (.add (A.substConst v 1)
          (.disjMul ((SynMultilinearForm.sub .one Ucur).substConst v 1) (B.substConst v 1) h_cur_B_1))
        h_U_rhs_1 := rfl
  have hUp_1 : Uprev.substConst v 1 = Uprev := SynMultilinearForm.substConst_eq_self_of_notMem 1 hvU
  have hA_1 : A.substConst v 1 = A := SynMultilinearForm.substConst_eq_self_of_notMem 1 hvA
  have hB_1 : B.substConst v 1 = B := SynMultilinearForm.substConst_eq_self_of_notMem 1 hvB
  have h1mU_1 : (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Ucur).substConst v 1 =
      .add .one (.smul (-1 : F) (Ucur.substConst v 1)) := rfl
  let heq_Ucur1 := substConst_uSeg_head_zero F n s t m htm hmn
  let smulNegZero : SynMLEqProof F (.smul (-1 : F) (.zero : SynMultilinearForm F ((n + 1) * n))) .zero :=
    .trans (.symm (.constMulEqSmul (-1) .zero)) (.mulZero (.const (-1)))
  let inner1mU : SynMLEqProof F
      (.add .one (.smul (-1 : F) (Ucur.substConst v 1))) .one :=
    .trans (.congrAdd (.refl .one) (.trans (.congrSmul (-1) heq_Ucur1) smulNegZero)) (.addZero .one)
  let heq_1mU : SynMLEqProof F
      ((SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Ucur).substConst v 1) .one :=
    inner1mU.castEq h1mU_1.symm rfl
  let pU := (SynMLEqProof.refl Uprev).castEq hUp_1.symm rfl
  let pA := (SynMLEqProof.refl A).castEq hA_1.symm rfl
  let pB := (SynMLEqProof.refl B).castEq hB_1.symm rfl
  let innerC := SynMLEqProof.congrDisjMul h_cur_B_1 (by simp) heq_1mU pB
  let innerEq : SynMLEqProof F
      (.disjMul (Uprev.substConst v 1)
        (.add (A.substConst v 1)
          (.disjMul ((SynMultilinearForm.sub .one Ucur).substConst v 1) (B.substConst v 1) h_cur_B_1))
        h_U_rhs_1)
      (.disjMul Uprev (.add A B) hAB_disj) :=
    .congrDisjMul h_U_rhs_1 hAB_disj pU (.congrAdd pA (.trans innerC (.oneMul B)))
  let eq_inner : SynMLEqProof F (L.substConst v 1) (.disjMul Uprev (.add A B) hAB_disj) :=
    innerEq.castEq h1_eq.symm rfl
  refine ⟨SynMLEqProof.congrDisjMul hv_subst hv_UAB (SynMLEqProof.refl (.var v)) eq_inner, ?_⟩
  have hsm0 : smulNegZero.size = 8 := by
    dsimp only [smulNegZero, SynMLEqProof.mulZero, SynMLEqProof.zeroMul, SynMLEqProof.constMulEqSmul,
      SynMLEqProof.size]
  have hz1 : heq_Ucur1.size ≤ 20 := substConst_uSeg_head_zero_size F n s t m htm hmn
  have h_in1mU : inner1mU.size = heq_Ucur1.size + 16 := by
    dsimp only [inner1mU]
    rw [synML_size_trans, synML_size_congrAdd, synML_size_refl, synML_size_trans, synML_size_congrSmul,
      synML_size_addZero, hsm0]
    omega
  have h_1mU : heq_1mU.size = inner1mU.size := SynMLEqProof.size_castEq _ _ _
  have hpU : pU.size = 1 := SynMLEqProof.size_castEq _ _ _
  have hpA : pA.size = 1 := SynMLEqProof.size_castEq _ _ _
  have hpB : pB.size = 1 := SynMLEqProof.size_castEq _ _ _
  have h_inC : innerC.size = 1 + heq_1mU.size + pB.size := synML_size_congrDisjMul _ _ _ _
  have h_inEq : innerEq.size = 1 + pU.size + (1 + pA.size + (1 + innerC.size + 3)) := by
    dsimp only [innerEq]
    rw [synML_size_congrDisjMul, synML_size_congrAdd, synML_size_trans, synML_size_oneMul]
  have h_eqIn : eq_inner.size = innerEq.size := SynMLEqProof.size_castEq _ _ _
  rw [synML_size_congrDisjMul, synML_size_refl]; omega

private def rowElimKeyProof (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (htm : t < m) (hmn : m ≤ n)
    (hv_Ut : phpVar n s ⟨t, by omega⟩ ∉ (uSeg F n s (t + 1) (m - (t + 1))).vars) :
    let v := phpVar n s ⟨t, by omega⟩
    let lv : SynMultilinearForm F ((n + 1) * n) := .sub .one (.var v)
    let Utail := uSeg F n s (t + 1) (m - (t + 1))
    let Wtail := SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Utail
    have h1lv_W : Disjoint lv.vars Wtail.vars := by simpa [Wtail, lv, Finset.disjoint_singleton_left] using hv_Ut
    { p : SynMLEqProof F
        (.sub (.one : SynMultilinearForm F ((n + 1) * n)) (uSeg F n s t (m - t)))
        (.add (.disjMul lv Wtail h1lv_W) (.var v)) //
      p.size ≤ 45 } := by
  intro v lv Utail Wtail h1lv_W
  let Ucur := uSeg F n s t (m - t)
  have hlv_Ut : Disjoint lv.vars Utail.vars := by simpa [lv, Finset.disjoint_singleton_left] using hv_Ut
  have hUcur_eq : Ucur = .disjMul lv Utail hlv_Ut := by
    have hlen : m - t = (m - (t + 1)) + 1 := by omega
    rw [show Ucur = uSeg F n s t (m - t) from rfl, hlen, uSeg_succ_eq F n s (by omega)]
  have h1Ucur : SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Ucur =
      .add .one (.neg (.disjMul lv Utail hlv_Ut)) := by rw [hUcur_eq]; rfl
  let negUt : SynMultilinearForm F ((n + 1) * n) := .smul (-1 : F) Utail
  have hlv_negUt : Disjoint lv.vars negUt.vars := by simpa [negUt] using hlv_Ut
  let p1 : SynMLEqProof F (.disjMul lv Wtail h1lv_W)
      (.add (.disjMul lv .one (by simp)) (.disjMul lv negUt hlv_negUt)) :=
    SynMLEqProof.leftDistrib lv .one negUt (by simp) hlv_negUt h1lv_W
  let p2 : SynMLEqProof F (.add (.disjMul lv Wtail h1lv_W) (.var v))
      (.add (.add lv (.neg (.disjMul lv Utail hlv_Ut))) (.var v)) :=
    .congrAdd (.trans p1 (.congrAdd (SynMLEqProof.mulOne lv)
      (SynMLEqProof.smulMulRight (-1) lv Utail hlv_Ut))) (.refl (.var v))
  let p3 : SynMLEqProof F (.add (.add lv (.neg (.disjMul lv Utail hlv_Ut))) (.var v))
      (.add (.add lv (.var v)) (.neg (.disjMul lv Utail hlv_Ut))) :=
    .trans (.addAssoc lv (.neg (.disjMul lv Utail hlv_Ut)) (.var v))
      (.trans (.congrAdd (.refl lv) (.addComm (.neg (.disjMul lv Utail hlv_Ut)) (.var v)))
        (.symm (.addAssoc lv (.var v) (.neg (.disjMul lv Utail hlv_Ut)))))
  let p4 : SynMLEqProof F (.add (.add lv (.var v)) (.neg (.disjMul lv Utail hlv_Ut)))
      (.add .one (.neg (.disjMul lv Utail hlv_Ut))) :=
    .congrAdd (SynMLEqProof.complementLitSum v) (.refl _)
  have hp1 : p1.size = 1 := rfl
  have hp2 : p2.size = 16 := by
    have hsm := synML_size_smulMulRight (-1 : F) lv Utail hlv_Ut
    have hmo : (SynMLEqProof.mulOne lv).size = 5 := by
      dsimp only [SynMLEqProof.mulOne, SynMLEqProof.oneMul, SynMLEqProof.size]
    change 1 + (1 + p1.size + (1 + (SynMLEqProof.mulOne lv).size +
      (SynMLEqProof.smulMulRight (-1) lv Utail hlv_Ut).size)) + 1 = 16
    omega
  have hp3 : p3.size = 8 := by dsimp only [p3, SynMLEqProof.size]
  have hp4 : p4.size = 13 := by
    have hcl := synML_size_complementLitSum (F := F) v
    dsimp only [p4, SynMLEqProof.size]; rw [hcl]
  let q := SynMLEqProof.symm (SynMLEqProof.trans p2 (SynMLEqProof.trans p3 p4))
  have hq : q.size = 40 := by dsimp only [q, SynMLEqProof.size]; rw [hp2, hp3, hp4]
  refine ⟨q.castEq h1Ucur.symm rfl, ?_⟩
  rw [SynMLEqProof.size_castEq, hq]; omega

private def rowElimSplitProof (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (htm : t < m) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    let v := phpVar n s ⟨t, by omega⟩
    let lv : SynMultilinearForm F ((n + 1) * n) := .sub .one (.var v); let Uprev := uSeg F n s 0 t
    let bodyCur := rowElimBody F s t m A B hB; let bodyNext := rowElimBody F s (t + 1) m A B hB
    let L := SynMultilinearForm.disjMul Uprev bodyCur (rowElimBody_vars_disj F s t m A B hA hB)
    have hUprevBodyNext : Disjoint Uprev.vars bodyNext.vars := rowElim_Uprev_bodyNext_disj s t m A B hA hB
    have hAB_disj : Disjoint Uprev.vars (SynMultilinearForm.add A B).vars := rowElim_AB_disj s t A B hA hB
    have hv_bodyNext : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
        (SynMultilinearForm.disjMul Uprev bodyNext hUprevBodyNext).vars :=
      rowElim_v_bodyNext_disj s t m htm hmn A B hA hB hUprevBodyNext
    have hlv_bodyNext : Disjoint lv.vars
        (SynMultilinearForm.disjMul Uprev bodyNext hUprevBodyNext).vars := by
      simpa [lv, SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one] using hv_bodyNext
    have hv_UAB : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
        (SynMultilinearForm.disjMul Uprev (.add A B) hAB_disj).vars :=
      rowElim_v_UAB_disj s t (by omega) A B hA hB hAB_disj
    { p : SynMLEqProof F L
        (.add (.disjMul lv (.disjMul Uprev bodyNext hUprevBodyNext) hlv_bodyNext)
              (.disjMul (.var v) (.disjMul Uprev (.add A B) hAB_disj) hv_UAB)) //
      p.size ≤ 220 } := by
  intro v lv Uprev bodyCur bodyNext L hUprevBodyNext hAB_disj hv_bodyNext hlv_bodyNext hv_UAB
  let Utail := uSeg F n s (t + 1) (m - (t + 1)); let Ucur := uSeg F n s t (m - t)
  have hvU : v ∉ Uprev.vars := phpVar_notMem_uSeg s 0 t t (by omega) (Or.inr (by omega))
  have hvA : v ∉ A.vars := fun hm =>
    Finset.disjoint_left.mp hA (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩) hm
  have hvB : v ∉ B.vars := fun hm =>
    Finset.disjoint_left.mp hB (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩) hm
  have hv_Ut : v ∉ Utail.vars := phpVar_notMem_uSeg s (t + 1) (m - (t + 1)) t (by omega) (Or.inl (by omega))
  have hlv_Ut : Disjoint lv.vars Utail.vars := by simpa [lv, Finset.disjoint_singleton_left] using hv_Ut
  have hlvB : Disjoint lv.vars B.vars := by simpa [lv, Finset.disjoint_singleton_left] using hvB
  have hUtB : Disjoint Utail.vars B.vars := hB.mono_left (uSeg_vars_subset_rowVars F n s (t + 1) _)
  let Wtail := SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) Utail
  have hWtailB : Disjoint Wtail.vars B.vars := rowVars_disj_sub_uSeg hB (t + 1) _
  have h1lv_W : Disjoint lv.vars Wtail.vars := by simpa [Wtail, lv] using hlv_Ut
  have h_subUcur_B := rowVars_disj_sub_uSeg hB t (m - t)
  let keyRes := rowElimKeyProof F s t m htm hmn hv_Ut
  have hsum_vB : Disjoint
      (SynMultilinearForm.add (.disjMul lv Wtail h1lv_W) (.var v)).vars B.vars := by
    rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul]
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hlvB, ?_⟩, ?_⟩
    · dsimp only [Wtail]; simpa using hUtB
    · simpa [Finset.disjoint_singleton_left] using hvB
  have hvB_disj : Disjoint
      (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars B.vars := by
    simpa [Finset.disjoint_singleton_left] using hvB
  have hlv_WB : Disjoint lv.vars (SynMultilinearForm.disjMul Wtail B hWtailB).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨h1lv_W, hlvB⟩
  have h1lvW_B : Disjoint (SynMultilinearForm.disjMul lv Wtail h1lv_W).vars B.vars := by
    rw [SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_left.mpr ⟨hlvB, by dsimp only [Wtail]; simpa using hUtB⟩
  let eq_rhs_split : SynMLEqProof F
      (.disjMul (.sub .one Ucur) B h_subUcur_B)
      (.add (.disjMul lv (.disjMul Wtail B hWtailB) hlv_WB) (.disjMul (.var v) B hvB_disj)) :=
    .trans (.congrDisjMul h_subUcur_B hsum_vB keyRes.1 (.refl B))
      (.trans (SynMLEqProof.rightDistrib (.disjMul lv Wtail h1lv_W) (.var v) B h1lvW_B hvB_disj hsum_vB)
        (.congrAdd (.mulAssoc lv Wtail B h1lv_W h1lvW_B hWtailB hlv_WB) (.refl _)))
  have hlvA : Disjoint lv.vars A.vars := by simpa [lv, Finset.disjoint_singleton_left] using hvA
  have hvA_disj : Disjoint
      (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars A.vars := by
    simpa [Finset.disjoint_singleton_left] using hvA
  have hlv_bodyNext_inner : Disjoint lv.vars bodyNext.vars := by
    dsimp only [bodyNext, rowElimBody]; rw [SynMultilinearForm.vars_add]
    exact Finset.disjoint_union_right.mpr ⟨hlvA, hlv_WB⟩
  have hv_AB_inner : Disjoint
      (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
      (SynMultilinearForm.add A B).vars := by
    rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_right.mpr ⟨hvA_disj, hvB_disj⟩
  let lhsA : SynMLEqProof F A (.add (.disjMul lv A hlvA) (.disjMul (.var v) A hvA_disj)) :=
    .symm (SynMLEqProof.factorComplementLit v A hvA)
  let p_inner := SynMLEqProof.congrAdd lhsA eq_rhs_split
  let q_inner := SynMLEqProof.addFourSwap (.disjMul lv A hlvA) (.disjMul (.var v) A hvA_disj)
    (.disjMul lv (.disjMul Wtail B hWtailB) hlv_WB) (.disjMul (.var v) B hvB_disj)
  let r_inner := SynMLEqProof.congrAdd
    (.symm (.leftDistrib lv A (.disjMul Wtail B hWtailB) hlvA hlv_WB hlv_bodyNext_inner))
    (.symm (.leftDistrib (.var v) A B hvA_disj hvB_disj hv_AB_inner))
  let eq_inner_split : SynMLEqProof F bodyCur
      (.add (.disjMul lv bodyNext hlv_bodyNext_inner) (.disjMul (.var v) (.add A B) hv_AB_inner)) :=
    .trans p_inner (.trans q_inner r_inner)
  have hUprev_split : Disjoint Uprev.vars
      (SynMultilinearForm.add (.disjMul lv bodyNext hlv_bodyNext_inner)
        (.disjMul (.var v) (.add A B) hv_AB_inner)).vars := by
    rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_disjMul]
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr ⟨?_, hUprevBodyNext⟩,
      Finset.disjoint_union_right.mpr ⟨?_, hAB_disj⟩⟩ <;>
      simpa [lv, Finset.disjoint_singleton_right] using hvU
  have hU_lv : Disjoint Uprev.vars lv.vars := by simpa [lv, Finset.disjoint_singleton_right] using hvU
  have hU_v : Disjoint Uprev.vars
      (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars := by
    simpa [Finset.disjoint_singleton_right] using hvU
  have hU_d1 : Disjoint Uprev.vars
      (SynMultilinearForm.disjMul lv bodyNext hlv_bodyNext_inner).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hU_lv, hUprevBodyNext⟩
  have hU_d2 : Disjoint Uprev.vars
      (SynMultilinearForm.disjMul (.var v) (.add A B) hv_AB_inner).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hU_v, hAB_disj⟩
  let sw1 := swapProdML Uprev lv bodyNext hUprevBodyNext hlv_bodyNext_inner hU_lv
  let sw2 := swapProdML Uprev (.var v) (.add A B) hAB_disj hv_AB_inner hU_v
  refine ⟨SynMLEqProof.trans
      (SynMLEqProof.congrDisjMul (rowElimBody_vars_disj F s t m A B hA hB) hUprev_split
        (SynMLEqProof.refl Uprev) eq_inner_split)
      (SynMLEqProof.trans
        (SynMLEqProof.leftDistrib Uprev (.disjMul lv bodyNext hlv_bodyNext_inner)
          (.disjMul (.var v) (.add A B) hv_AB_inner) hU_d1 hU_d2 hUprev_split)
        (SynMLEqProof.congrAdd sw1.1 sw2.1)), ?_⟩
  have hsw1 := sw1.2; have hsw2 := sw2.2; have hkey : keyRes.1.size ≤ 45 := keyRes.2
  have hrd_sz := synML_size_rightDistrib (.disjMul lv Wtail h1lv_W) (.var v) B h1lvW_B hvB_disj hsum_vB
  have hma_sz : (SynMLEqProof.mulAssoc lv Wtail B h1lv_W h1lvW_B hWtailB hlv_WB).size = 1 := rfl
  have hrhs_sz : eq_rhs_split.size ≤ 65 := by
    change 1 + (1 + keyRes.1.size + 1) + (1 + _ + (1 + _ + 1)) ≤ 65
    omega
  have hlhsA_sz : lhsA.size = 27 := by
    have hf := synML_size_factorComplementLit v A hvA
    change 1 + (SynMLEqProof.factorComplementLit v A hvA).size = 27
    omega
  have hq_sz : q_inner.size = 15 := synML_size_addFourSwap _ _ _ _
  have hr_sz : r_inner.size = 5 := by change 1 + (1 + 1) + (1 + 1) = 5; rfl
  have hp_inner_sz : p_inner.size ≤ 93 := by change 1 + lhsA.size + eq_rhs_split.size ≤ 93; omega
  have hinner_sz : eq_inner_split.size ≤ 125 := by
    change 1 + p_inner.size + (1 + q_inner.size + r_inner.size) ≤ 125; omega
  have hld_top : (SynMLEqProof.leftDistrib Uprev (.disjMul lv bodyNext hlv_bodyNext_inner)
      (.disjMul (.var v) (.add A B) hv_AB_inner) hU_d1 hU_d2 hUprev_split).size = 1 := rfl
  have hres_sz :
      (SynMLEqProof.trans
        (SynMLEqProof.congrDisjMul (rowElimBody_vars_disj F s t m A B hA hB) hUprev_split
          (SynMLEqProof.refl Uprev) eq_inner_split)
        (SynMLEqProof.trans
          (SynMLEqProof.leftDistrib Uprev (.disjMul lv bodyNext hlv_bodyNext_inner)
            (.disjMul (.var v) (.add A B) hv_AB_inner) hU_d1 hU_d2 hUprev_split)
          (SynMLEqProof.congrAdd sw1.1 sw2.1))).size ≤ 220 := by
    change 1 + (1 + 1 + eq_inner_split.size) + (1 + 1 + (1 + sw1.1.size + sw2.1.size)) ≤ 220
    omega
  exact hres_sz

private def rowElimNextProof (F : Type) [CommRing F] {n : Nat}
    (s : Fin (n + 1)) (t m : Nat) (htm : t < m) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    let v := phpVar n s ⟨t, by omega⟩
    let lv : SynMultilinearForm F ((n + 1) * n) := .sub .one (.var v); let Uprev := uSeg F n s 0 t
    let Unext := uSeg F n s 0 (t + 1); let bodyNext := rowElimBody F s (t + 1) m A B hB
    have hUprevBodyNext : Disjoint Uprev.vars bodyNext.vars := rowElim_Uprev_bodyNext_disj s t m A B hA hB
    have hAB_disj : Disjoint Uprev.vars (SynMultilinearForm.add A B).vars := rowElim_AB_disj s t A B hA hB
    have hv_bodyNext : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
        (SynMultilinearForm.disjMul Uprev bodyNext hUprevBodyNext).vars :=
      rowElim_v_bodyNext_disj s t m htm hmn A B hA hB hUprevBodyNext
    have hlv_bodyNext : Disjoint lv.vars
        (SynMultilinearForm.disjMul Uprev bodyNext hUprevBodyNext).vars := by
      simpa [lv, SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one] using hv_bodyNext
    have hv_UAB : Disjoint (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars
        (SynMultilinearForm.disjMul Uprev (.add A B) hAB_disj).vars :=
      rowElim_v_UAB_disj s t (by omega) A B hA hB hAB_disj
    let lhsTerm := SynMultilinearForm.disjMul lv (.disjMul Uprev bodyNext hUprevBodyNext) hlv_bodyNext
    let rhsTerm := SynMultilinearForm.disjMul (.var v) (.disjMul Uprev (.add A B) hAB_disj) hv_UAB
    { p : SynMLEqProof F
        (.add (.smul 1 (.add lhsTerm rhsTerm)) (.smul (-1) rhsTerm))
        (.disjMul Unext bodyNext (rowElimBody_vars_disj F s (t + 1) m A B hA hB)) //
      p.size ≤ 6 * n + 80 } := by
  intro v lv Uprev Unext bodyNext hUprevBodyNext hAB_disj hv_bodyNext hlv_bodyNext hv_UAB lhsTerm rhsTerm
  have hvU : v ∉ Uprev.vars := phpVar_notMem_uSeg s 0 t t (by omega) (Or.inr (by omega))
  have hU_lv : Disjoint Uprev.vars lv.vars := by simpa [lv, Finset.disjoint_singleton_right] using hvU
  have hv_bodyNext_inner : Disjoint
      (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars bodyNext.vars := by
    rw [SynMultilinearForm.vars_var, Finset.disjoint_singleton_left]
    exact rowElimBody_notMem_row F s t m htm hmn A B hA hB
  have hlv_bodyNext_inner : Disjoint lv.vars bodyNext.vars := by
    simpa [lv, SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one] using hv_bodyNext_inner
  let eq_cancel : SynMLEqProof F
      (.add (.smul 1 (.add lhsTerm rhsTerm)) (.smul (-1) rhsTerm)) lhsTerm :=
    .trans (.congrAdd (.oneSmul (.add lhsTerm rhsTerm)) (.refl _))
      (.trans (.addAssoc lhsTerm rhsTerm (.smul (-1) rhsTerm))
        (.trans (.congrAdd (.refl lhsTerm) (.addNeg rhsTerm)) (SynMLEqProof.addZero lhsTerm)))
  let h1lv_eq : SynMLEqProof F (uSeg F n s (0 + t) 1) lv :=
    (SynMLEqProof.mulOne lv).castEq (by rw [Nat.zero_add, uSeg_one_eq F n s (by omega)]) rfl
  let hUnext_eq : SynMLEqProof F (.disjMul Uprev lv hU_lv) Unext :=
    .trans (.congrDisjMul hU_lv (uSeg_concat_disj F n s 0 t 1) (.refl Uprev) (.symm h1lv_eq))
      (.symm (uSegSplitProof F n s 0 t 1 (by omega)))
  have h_lvU_body : Disjoint (SynMultilinearForm.disjMul lv Uprev hU_lv.symm).vars bodyNext.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hlv_bodyNext_inner, hUprevBodyNext⟩
  refine ⟨.trans eq_cancel
      (.trans (.symm (.mulAssoc lv Uprev bodyNext hU_lv.symm h_lvU_body hUprevBodyNext hlv_bodyNext))
        (.congrDisjMul h_lvU_body (rowElimBody_vars_disj F s (t + 1) m A B hA hB)
          (.trans (.mulComm lv Uprev hU_lv.symm) hUnext_eq) (.refl bodyNext))), ?_⟩
  have hus : (uSegSplitProof F n s 0 t 1 (by omega)).size ≤ 6 * t + 6 :=
    uSegSplitProof_size_le F n s 0 t 1 (by omega)
  have heqc_sz : eq_cancel.size = 13 := by
    change 1 + (1 + 1 + 1) + (1 + 1 + (1 + (1 + 1 + 1) + (1 + 1 + 1))) = 13; rfl
  have h1lv_sz : h1lv_eq.size = 5 := by
    dsimp only [h1lv_eq]; rw [SynMLEqProof.size_castEq]
    dsimp only [SynMLEqProof.mulOne, SynMLEqProof.oneMul, SynMLEqProof.size]
  have hUnext_sz : hUnext_eq.size ≤ 6 * t + 18 := by
    change 1 + (1 + 1 + (1 + h1lv_eq.size)) + (1 + (uSegSplitProof F n s 0 t 1 _).size) ≤ 6 * t + 18
    omega
  have hma_sz : (SynMLEqProof.mulAssoc lv Uprev bodyNext hU_lv.symm h_lvU_body hUprevBodyNext
      hlv_bodyNext).size = 1 := rfl
  have hmc_sz : (SynMLEqProof.mulComm lv Uprev hU_lv.symm).size = 1 := rfl
  change 1 + eq_cancel.size + (1 + (1 + 1) + (1 + (1 + 1 + hUnext_eq.size) + 1)) ≤ 6 * n + 80
  omega

private def eqProofSource {F : Type} [CommRing F] {N : Nat} {a b : SynMultilinearForm F N}
    (_p : SynMLEqProof F a b) : SynMultilinearForm F N := a

private def eqProofTarget {F : Type} [CommRing F] {N : Nat} {a b : SynMultilinearForm F N}
    (_p : SynMLEqProof F a b) : SynMultilinearForm F N := b

private def fMC_eqRewrite {F : Type} [CommRing F] {N : Nat}
    {axioms : List (SynMultilinearForm F N)} (st : fMCState F axioms)
    (idx : Fin st.lines.length) (A B : SynMultilinearForm F N)
    (hA : st.lines[idx.val]'idx.isLt = A) (p : SynMLEqProof F A B) :
    { st' : fMCState F axioms // st.Extends st' ∧
      ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt = B ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + B.size + p.size } := by
  let q := p.castEq hA.symm rfl
  let step : fMCStep F axioms st.lines := .eqRewrite idx B q
  refine ⟨st.snoc step, fMCState.Extends.snoc st step, st.lastIdx step,
    by rw [fMCState.get_lastIdx]; rfl, ?_⟩
  rw [fMCState.traceSize_snoc]
  have hq : q.size = p.size := SynMLEqProof.size_castEq _ _ _
  have hss : step.stepSize = B.size + q.size := rfl
  omega

private def fMC_disjMul {F : Type} [CommRing F] {N : Nat}
    {axioms : List (SynMultilinearForm F N)} (st : fMCState F axioms)
    (idx : Fin st.lines.length) (A B : SynMultilinearForm F N)
    (hA : st.lines[idx.val]'idx.isLt = A) (hdisj : Disjoint A.vars B.vars) :
    { st' : fMCState F axioms // st.Extends st' ∧
      ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt = .disjMul A B hdisj ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + A.size + B.size + 2 } := by
  let step : fMCStep F axioms st.lines := .disjMulLine idx B (by rw [hA]; exact hdisj)
  refine ⟨st.snoc step, fMCState.Extends.snoc st step, st.lastIdx step,
    by rw [fMCState.get_lastIdx]; dsimp only [step, fMCStep.formula]; congr 1, ?_⟩
  rw [fMCState.traceSize_snoc]
  have hss : step.stepSize = step.formula.size + 1 := rfl
  dsimp only [step, fMCStep.formula] at hss
  rw [hss, SynMultilinearForm.size_disjMul, hA]; omega

-- Single step of row elimination: advances `uSeg F n s 0 t * body(t)` to
-- `uSeg F n s 0 (t + 1) * body(t + 1)`.
private noncomputable def rowElimStep (F : Type) [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F ((n + 1) * n))}
    (s : Fin (n + 1)) (m t : Nat) (hlt : t < m) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars)
    (st : fMCState F axioms) (idx : Fin st.lines.length)
    (hidx : st.lines[idx.val]'idx.isLt =
      .disjMul (uSeg F n s 0 t) (rowElimBody F s t m A B hB) (rowElimBody_vars_disj F s t m A B hA hB)) :
    { st5 : fMCState F axioms // st.Extends st5 ∧
      ∃ idx5 : Fin st5.lines.length,
        st5.lines[idx5.val]'idx5.isLt =
          .disjMul (uSeg F n s 0 (t + 1)) (rowElimBody F s (t + 1) m A B hB)
            (rowElimBody_vars_disj F s (t + 1) m A B hA hB) ∧
        st5.deriv.traceSize ≤ st.deriv.traceSize + (14 * (A.size + B.size) + 400 * (n + 2)) } := by
  let v := phpVar n s ⟨t, by omega⟩
  let Uprev := uSeg F n s 0 t; let Utail := uSeg F n s (t + 1) (m - (t + 1)); let Unext := uSeg F n s 0 (t + 1)
  let lv : SynMultilinearForm F ((n + 1) * n) := .sub .one (.var v); let bodyCur := rowElimBody F s t m A B hB
  let bodyNext := rowElimBody F s (t + 1) m A B hB; let mvRes := rowElimMVProof F s t m hlt hmn A B hA hB
  let spRes := rowElimSplitProof F s t m hlt hmn A B hA hB
  let nxRes := rowElimNextProof F s t m hlt hmn A B hA hB
  have h1U : Uprev.size ≤ 5 * n + 1 := le_trans (uSeg_spec F n s 0 t).2 (by omega)
  have h2U : Utail.size ≤ 5 * n + 1 := le_trans (uSeg_spec F n s (t + 1) _).2 (by omega)
  have h3U : Unext.size ≤ 5 * n + 1 := le_trans (uSeg_spec F n s 0 (t + 1)).2 (by omega)
  have hbc_sz : bodyCur.size ≤ A.size + B.size + 5 * n + 10 := by
    have h2 : (uSeg F n s t (m - t)).size ≤ 5 * n + 1 := le_trans (uSeg_spec F n s t (m - t)).2 (by omega)
    dsimp only [bodyCur, rowElimBody]
    rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul,
      SynMultilinearForm.size_sub, SynMultilinearForm.size_one]; omega
  have hbn_sz : bodyNext.size ≤ A.size + B.size + 5 * n + 10 := by
    have h2 : Utail.size ≤ 5 * n + 1 := h2U
    dsimp only [Utail] at h2; dsimp only [bodyNext, rowElimBody]
    rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul,
      SynMultilinearForm.size_sub, SynMultilinearForm.size_one]; omega
  have hL_sz : (SynMultilinearForm.disjMul Uprev bodyCur
      (rowElimBody_vars_disj F s t m A B hA hB)).size ≤ A.size + B.size + 10 * n + 18 := by
    rw [SynMultilinearForm.size_disjMul]; omega
  let stepMV : fMCStep F axioms st.lines := .mulVarMLLine v idx; let st1 := st.snoc stepMV
  let idx1 := st.lastIdx stepMV
  have hst1_eq : st1.lines[idx1.val]'idx1.isLt = eqProofSource mvRes.1 := by
    apply SynMultilinearForm.ext_raw
    rw [fMCState.get_lastIdx]; dsimp only [stepMV, fMCStep.formula, SynMultilinearForm.mulVarML]; rw [hidx]; rfl
  let r2 := fMC_eqRewrite st1 idx1 _ (eqProofTarget mvRes.1) hst1_eq mvRes.1
  let idx_in_2 := fMCState.castIdx ((fMCState.Extends.snoc st stepMV).trans r2.2.1) idx
  have hst2_eq : r2.1.lines[idx_in_2.val]'idx_in_2.isLt = eqProofSource spRes.1 := by
    apply SynMultilinearForm.ext_raw
    dsimp only [idx_in_2]; rw [fMCState.get_castIdx, hidx]; rfl
  let r3 := fMC_eqRewrite r2.1 idx_in_2 _ (eqProofTarget spRes.1) hst2_eq spRes.1
  let idx2_in_3 := fMCState.castIdx r3.2.1 r2.2.2.choose
  let stepSub : fMCStep F axioms r3.1.lines := .linComb 1 r3.2.2.choose (-1) idx2_in_3
  let st4 := r3.1.snoc stepSub; let idx4 := r3.1.lastIdx stepSub
  have hst4_eq : st4.lines[idx4.val]'idx4.isLt = eqProofSource nxRes.1 := by
    rw [fMCState.get_lastIdx]; dsimp only [stepSub, fMCStep.formula]
    rw [r3.2.2.choose_spec.1, fMCState.get_castIdx, r2.2.2.choose_spec.1]; rfl
  let r5 := fMC_eqRewrite st4 idx4 _ (eqProofTarget nxRes.1) hst4_eq nxRes.1
  have hext5 : st.Extends r5.1 :=
    (fMCState.Extends.snoc st stepMV).trans (r2.2.1.trans (r3.2.1.trans
      ((fMCState.Extends.snoc r3.1 stepSub).trans r5.2.1)))
  refine ⟨r5.1, hext5, r5.2.2.choose, r5.2.2.choose_spec.1, ?_⟩
  have hmv_sz : stepMV.formula.size ≤ A.size + B.size + 10 * n + 20 := by
    dsimp only [stepMV, fMCStep.formula]
    dsimp only [Uprev] at h1U; dsimp only [bodyCur] at hbc_sz
    rw [SynMultilinearForm.mulVarML, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var,
      SynMultilinearForm.size_substConst, hidx, SynMultilinearForm.size_disjMul]; omega
  have hmvt_sz : (eqProofTarget mvRes.1).size ≤ A.size + B.size + 5 * n + 10 := by
    change ((SynMultilinearForm.var v).disjMul (Uprev.disjMul (A.add B) _) _).size ≤ _
    rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var,
      SynMultilinearForm.size_disjMul, SynMultilinearForm.size_add]; omega
  have hspt_sz : (eqProofTarget spRes.1).size ≤ 2 * A.size + 2 * B.size + 20 * n + 40 := by
    change ((lv.disjMul (Uprev.disjMul bodyNext _) _).add
      ((SynMultilinearForm.var v).disjMul (Uprev.disjMul (A.add B) _) _)).size ≤ _
    have hlv_sz : lv.size ≤ 5 := by
      dsimp only [lv]; rw [SynMultilinearForm.size_sub, SynMultilinearForm.size_one, SynMultilinearForm.size_var]
      omega
    rw [SynMultilinearForm.size_add, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_disjMul,
      SynMultilinearForm.size_disjMul, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var,
      SynMultilinearForm.size_add]; omega
  have hnxt_sz : (eqProofTarget nxRes.1).size ≤ A.size + B.size + 10 * n + 20 := by
    change (Unext.disjMul bodyNext _).size ≤ _; rw [SynMultilinearForm.size_disjMul]; omega
  have hsub_sz : stepSub.formula.size ≤ 3 * A.size + 3 * B.size + 25 * n + 60 := by
    dsimp only [stepSub, fMCStep.formula]; rw [r3.2.2.choose_spec.1, fMCState.get_castIdx, r2.2.2.choose_spec.1,
      SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul]; omega
  have htr1 : st1.deriv.traceSize ≤ st.deriv.traceSize + A.size + B.size + 10 * n + 21 := by
    have h := fMCState.traceSize_snoc st stepMV
    have hss : stepMV.stepSize = stepMV.formula.size + 1 := rfl; rw [h, hss]; omega
  have hr2 : r2.1.deriv.traceSize ≤ st1.deriv.traceSize + A.size + B.size + 5 * n + 60 := by
    have h : r2.1.deriv.traceSize ≤ st1.deriv.traceSize + (eqProofTarget mvRes.1).size + mvRes.1.size :=
      r2.2.2.choose_spec.2
    have hp : mvRes.1.size ≤ 50 := mvRes.2
    linarith [h, hmvt_sz, hp]
  have hr3 : r3.1.deriv.traceSize ≤ r2.1.deriv.traceSize + 2 * A.size + 2 * B.size + 20 * n + 260 := by
    have h : r3.1.deriv.traceSize ≤ r2.1.deriv.traceSize + (eqProofTarget spRes.1).size + spRes.1.size :=
      r3.2.2.choose_spec.2
    have hp : spRes.1.size ≤ 220 := spRes.2
    linarith [h, hspt_sz, hp]
  have htr4 : st4.deriv.traceSize ≤ r3.1.deriv.traceSize + 3 * A.size + 3 * B.size + 25 * n + 61 := by
    have h := fMCState.traceSize_snoc r3.1 stepSub
    have hss : stepSub.stepSize = stepSub.formula.size + 1 := rfl; rw [h, hss]; omega
  have hr5 : r5.1.deriv.traceSize ≤ st4.deriv.traceSize + A.size + B.size + 16 * n + 100 := by
    have h : r5.1.deriv.traceSize ≤ st4.deriv.traceSize + (eqProofTarget nxRes.1).size + nxRes.1.size :=
      r5.2.2.choose_spec.2
    have hp : nxRes.1.size ≤ 6 * n + 80 := nxRes.2
    linarith [h, hnxt_sz, hp]
  linarith [htr1, hr2, hr3, htr4, hr5]

private def oneSubOneProof (F : Type) [CommRing F] {N : Nat} :
    { p : SynMLEqProof F (.sub (.one : SynMultilinearForm F N) .one) .zero // p.size ≤ 12 } := by
  refine ⟨SynMLEqProof.trans
    (SynMLEqProof.congrAdd (SynMLEqProof.refl (.const 1)) (SynMLEqProof.constSmul (-1) 1))
    (SynMLEqProof.trans (SynMLEqProof.constAdd 1 (-1 * 1))
      ((SynMLEqProof.refl (.zero : SynMultilinearForm F N)).castEq
        (by dsimp [SynMultilinearForm.zero]; congr 1; ring) rfl)), ?_⟩
  dsimp only [SynMLEqProof.size]; erw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega

-- Base case `t = m` of row elimination: collapses `A + (1 - 1) * B` to `A` via `oneSubOneProof`.
private noncomputable def rowElimBase (F : Type) [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F ((n + 1) * n))}
    (s : Fin (n + 1)) (m : Nat) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars)
    (st : fMCState F axioms) (idx : Fin st.lines.length)
    (hidx : st.lines[idx.val]'idx.isLt =
      .disjMul (uSeg F n s 0 m) (rowElimBody F s m m A B hB) (rowElimBody_vars_disj F s m m A B hA hB)) :
    { st' : fMCState F axioms // st.Extends st' ∧
      ∃ idx' : Fin st'.lines.length,
        st'.lines[idx'.val]'idx'.isLt =
          .disjMul (uSeg F n s 0 m) A (hA.mono_left (uSeg_vars_subset_rowVars F n s 0 m)) ∧
        st'.deriv.traceSize ≤ st.deriv.traceSize + (14 * (A.size + B.size) + 400 * (n + 2)) } := by
  let U := uSeg F n s 0 m
  have hUB : Disjoint U.vars B.vars := hB.mono_left (uSeg_vars_subset_rowVars F n s 0 m)
  have hUA : Disjoint U.vars A.vars := hA.mono_left (uSeg_vars_subset_rowVars F n s 0 m)
  have h_sub_eq : SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n))
      (uSeg F n s m (m - m)) = .sub .one .one := by
    rw [Nat.sub_self, uSeg_zero]
  have h_sub_B : Disjoint
      (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n))
        (uSeg F n s m (m - m))).vars B.vars := by
    rw [h_sub_eq, SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]
    exact Finset.disjoint_empty_left B.vars
  have h_U_rhs : Disjoint U.vars
      (SynMultilinearForm.add A (.disjMul (.sub .one (uSeg F n s m (m - m))) B h_sub_B)).vars := by
    rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_disjMul,
      SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union,
      Nat.sub_self, uSeg_zero, SynMultilinearForm.vars_one, Finset.empty_union]
    exact Finset.disjoint_union_right.mpr ⟨hUA, hUB⟩
  let eq_rhs : SynMLEqProof F
      (.add A (.disjMul (.sub .one (uSeg F n s m (m - m))) B h_sub_B)) A :=
    SynMLEqProof.trans (SynMLEqProof.congrAdd (SynMLEqProof.refl A)
      (SynMLEqProof.trans (SynMLEqProof.congrDisjMul h_sub_B (by simp)
        ((oneSubOneProof F).1.castEq h_sub_eq.symm rfl)
        (SynMLEqProof.refl B)) (SynMLEqProof.zeroMul B))) (SynMLEqProof.addZero A)
  let stepEnd : fMCStep F axioms st.lines :=
    .eqRewrite idx (.disjMul U A hUA)
      ((SynMLEqProof.congrDisjMul h_U_rhs hUA (.refl U) eq_rhs).castEq hidx.symm rfl)
  refine ⟨st.snoc stepEnd, fMCState.Extends.snoc st stepEnd, st.lastIdx stepEnd,
    by rw [fMCState.get_lastIdx]; rfl, ?_⟩
  have h_step_end_sz : stepEnd.stepSize ≤ A.size + 5 * n + 35 := by
    have hU_sz : U.size ≤ 5 * n + 1 := le_trans (uSeg_spec F n s 0 m).2 (by omega)
    have h1s1 : ((oneSubOneProof F (N := (n + 1) * n)).1.castEq h_sub_eq.symm rfl).size ≤ 12 := by
      have hce := SynMLEqProof.size_castEq (oneSubOneProof F (N := (n + 1) * n)).1 h_sub_eq.symm rfl
      rw [hce]; exact (oneSubOneProof F).2
    have haz : (SynMLEqProof.addZero A).size = 3 := synML_size_addZero A
    have hzm : (SynMLEqProof.zeroMul B).size = 3 := synML_size_zeroMul B
    have heq_sz : eq_rhs.size ≤ 28 := by
      dsimp only [eq_rhs, SynMLEqProof.size]; omega
    have hce2 := SynMLEqProof.size_castEq
      (SynMLEqProof.congrDisjMul h_U_rhs hUA (.refl U) eq_rhs) hidx.symm rfl
    have hss : stepEnd.stepSize =
        (SynMultilinearForm.disjMul U A hUA).size +
          (1 + (SynMLEqProof.refl U).size + eq_rhs.size) := by
      dsimp only [stepEnd, fMCStep.stepSize]; rw [hce2]; rfl
    rw [hss, SynMultilinearForm.size_disjMul, synML_size_refl]; omega
  rw [fMCState.traceSize_snoc]; omega

-- Structural-recursion helper for `rowElimLoop` indexed by remaining steps `k = m - t`.
private noncomputable def rowElimLoopAux (F : Type) [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F ((n + 1) * n))}
    (s : Fin (n + 1)) (m : Nat) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars) :
    ∀ (k t : Nat), t + k = m → (st : fMCState F axioms) → (idx : Fin st.lines.length) →
      st.lines[idx.val]'idx.isLt =
        .disjMul (uSeg F n s 0 t) (rowElimBody F s t m A B hB) (rowElimBody_vars_disj F s t m A B hA hB) →
      { st' : fMCState F axioms // st.Extends st' ∧
        ∃ idx' : Fin st'.lines.length,
          st'.lines[idx'.val]'idx'.isLt =
            .disjMul (uSeg F n s 0 m) A (hA.mono_left (uSeg_vars_subset_rowVars F n s 0 m)) ∧
          st'.deriv.traceSize ≤ st.deriv.traceSize + (k + 1) * (14 * (A.size + B.size) + 400 * (n + 2)) }
  | 0, t, htm, st, idx, hidx => by
      have hteq : t = m := by omega
      subst hteq
      simpa using rowElimBase F s t hmn A B hA hB st idx hidx
  | k + 1, t, hk, st, idx, hidx => by
      let oneStep := rowElimStep F s m t (by omega) hmn A B hA hB st idx hidx
      let recRes := rowElimLoopAux F s m hmn A B hA hB k (t + 1) (by omega)
        oneStep.1 oneStep.2.2.choose oneStep.2.2.choose_spec.1
      refine ⟨recRes.1, oneStep.2.1.trans recRes.2.1, ?_⟩
      obtain ⟨idx', hidx'_eq, hrec⟩ := recRes.2.2
      refine ⟨idx', hidx'_eq, ?_⟩
      have hstep1 := oneStep.2.2.choose_spec.2
      have hmul : (k + 1 + 1) * (14 * (A.size + B.size) + 400 * (n + 2)) =
          (14 * (A.size + B.size) + 400 * (n + 2)) +
            (k + 1) * (14 * (A.size + B.size) + 400 * (n + 2)) := by
        rw [Nat.add_comm (k + 1) 1, Nat.add_mul, Nat.one_mul]
      omega

-- Row elimination loop: given derived line `A + (1 - U_{s, m}) * B = 0` where `A, B` avoid row `s`,
-- derives `V_{s, m} * A = 0` in `m + 1` steps of size `O((m + 1) * (size A + size B + n))`.
private noncomputable def rowElimLoop (F : Type) [CommRing F] {n : Nat}
    {axioms : List (SynMultilinearForm F ((n + 1) * n))}
    (s : Fin (n + 1)) (m : Nat) (hmn : m ≤ n)
    (A B : SynMultilinearForm F ((n + 1) * n))
    (hA : Disjoint (rowVars n s) A.vars) (hB : Disjoint (rowVars n s) B.vars)
    (t : Nat) (ht : t ≤ m) (st : fMCState F axioms)
    (idx : Fin st.lines.length)
    (hidx : st.lines[idx.val]'idx.isLt =
      .disjMul (uSeg F n s 0 t) (rowElimBody F s t m A B hB) (rowElimBody_vars_disj F s t m A B hA hB)) :
    { st' : fMCState F axioms // st.Extends st' ∧
      ∃ idx' : Fin st'.lines.length,
        st'.lines[idx'.val]'idx'.isLt =
          .disjMul (uSeg F n s 0 m) A (hA.mono_left (uSeg_vars_subset_rowVars F n s 0 m)) ∧
        st'.deriv.traceSize ≤ st.deriv.traceSize + (m - t + 1) * (14 * (A.size + B.size) + 400 * (n + 2)) } :=
  rowElimLoopAux F s m hmn A B hA hB (m - t) t (by omega) st idx hidx

private def wZeroEqProof (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) :
    { p : SynMLEqProof F (wForm F n i 0) .zero // p.size ≤ 12 } :=
  ⟨(oneSubOneProof F).1.castEq rfl rfl, by erw [SynMLEqProof.size_castEq]; exact (oneSubOneProof F).2⟩

private def wStepSplitProof (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1))
    (m : Nat) (hm : m < n) :
    { p : SynMLEqProof F (wForm F n i (m + 1)) (.add (wForm F n i m) (vForm F n i m hm)) //
      p.size ≤ 6 * n + 75 } := by
  let U := uForm F n i m; let v := phpVar n i ⟨m, hm⟩; let V := vForm F n i m hm
  let lv : SynMultilinearForm F ((n + 1) * n) := .sub .one (.var v)
  have hUv : Disjoint U.vars (SynMultilinearForm.var v : SynMultilinearForm F ((n + 1) * n)).vars := by
    rw [Finset.disjoint_right]; intro x hx1 hx2
    have hxv : x = v := by simpa using hx1
    obtain ⟨j, _, hlt, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n i 0 m).1 hx2)).2
    have hval := congrArg Fin.val (phpVar_inj (hxv.symm.trans hveq)).2
    dsimp only at hval; omega
  have hUlv : Disjoint U.vars lv.vars := by
    dsimp only [lv]; rw [SynMultilinearForm.vars_sub, SynMultilinearForm.vars_one, Finset.empty_union]; exact hUv
  have hU_1v : Disjoint U.vars (uSeg F n i m 1).vars := by
    change Disjoint (uSeg F n i 0 m).vars (uSeg F n i m 1).vars
    simpa only [Nat.zero_add] using uSeg_concat_disj F n i 0 m 1
  have h1v_eq : uSeg F n i m 1 = .disjMul lv .one (by simp) := uSeg_one_eq F n i hm
  let pSplit : SynMLEqProof F (uForm F n i (m + 1)) (.disjMul U (uSeg F n i m 1) hU_1v) :=
    (uSegSplitProof F n i 0 m 1 (by omega)).castEq rfl (by simp only [Nat.zero_add]; rfl)
  have hpSplit_sz : pSplit.size ≤ 6 * m + 6 := by
    dsimp only [pSplit]; erw [SynMLEqProof.size_castEq]; exact uSegSplitProof_size_le F n i 0 m 1 (by omega)
  let pMulOneLv : SynMLEqProof F (uSeg F n i m 1) lv := (SynMLEqProof.mulOne lv).castEq h1v_eq.symm rfl
  have hpMulOneLv_sz : pMulOneLv.size = 5 := by
    dsimp only [pMulOneLv]; erw [SynMLEqProof.size_castEq]; exact synML_size_mulOne lv
  let pU_lv : SynMLEqProof F (uForm F n i (m + 1)) (.disjMul U lv hUlv) :=
    pSplit.trans (SynMLEqProof.congrDisjMul hU_1v hUlv (.refl U) pMulOneLv)
  have hpU_lv_sz : pU_lv.size ≤ 6 * m + 16 := by dsimp only [pU_lv, SynMLEqProof.size]; omega
  have hU_one : Disjoint U.vars (.one : SynMultilinearForm F ((n + 1) * n)).vars := by simp
  have hU_negv : Disjoint U.vars (.smul (-1 : F) (.var v) : SynMultilinearForm F ((n + 1) * n)).vars := by
    simpa [SynMultilinearForm.vars_smul] using hUv
  let pDist : SynMLEqProof F (.disjMul U lv hUlv)
      (.add (.disjMul U .one hU_one) (.disjMul U (.smul (-1 : F) (.var v)) hU_negv)) :=
    SynMLEqProof.leftDistrib U .one (.smul (-1 : F) (.var v)) hU_one hU_negv hUlv
  let pSmulR : SynMLEqProof F (.disjMul U (.smul (-1 : F) (.var v)) hU_negv) V.neg :=
    (SynMLEqProof.smulMulRight (-1 : F) U (.var v) hU_negv).castEq rfl
      (by dsimp only [V, vForm]; congr 1)
  let pSub : SynMLEqProof F (uForm F n i (m + 1)) (.sub U V) :=
    pU_lv.trans (pDist.trans (SynMLEqProof.congrAdd (SynMLEqProof.mulOne U) pSmulR))
  have hpSub_sz : pSub.size ≤ 6 * n + 45 := by
    have hsm : pSmulR.size = 6 := by
      dsimp only [pSmulR]; erw [SynMLEqProof.size_castEq]; exact synML_size_smulMulRight _ _ _ _
    have hmo : (SynMLEqProof.mulOne U).size = 5 := synML_size_mulOne U
    have hp : pSub.size = 1 + pU_lv.size + (1 + 1 + (1 + (SynMLEqProof.mulOne U).size + pSmulR.size)) := rfl
    omega
  let pNegSub : SynMLEqProof F (wForm F n i (m + 1)) (.add .one (.smul (-1 : F) (.sub U V))) :=
    SynMLEqProof.congrAdd (SynMLEqProof.refl .one) (SynMLEqProof.congrSmul (-1 : F) pSub)
  let pFlipV : SynMLEqProof F (.smul (-1 : F) (.smul (-1 : F) V)) V :=
    (SynMLEqProof.smulSmul (-1 : F) (-1 : F) V).trans
      (((SynMLEqProof.refl (.smul (1 : F) V)).castEq (by congr 1; ring) rfl).trans (SynMLEqProof.oneSmul V))
  have hpFlipV_sz : pFlipV.size = 5 := by
    dsimp only [pFlipV, SynMLEqProof.size]; erw [SynMLEqProof.size_castEq]; rfl
  let pFin : SynMLEqProof F (.add .one (.smul (-1 : F) (.sub U V))) (.add (wForm F n i m) V) :=
    (SynMLEqProof.congrAdd (SynMLEqProof.refl .one)
      ((SynMLEqProof.smulAdd (-1 : F) U (.smul (-1 : F) V)).trans
        (SynMLEqProof.congrAdd (SynMLEqProof.refl (.smul (-1 : F) U)) pFlipV))).trans
      (SynMLEqProof.symm (SynMLEqProof.addAssoc .one (.smul (-1 : F) U) V))
  refine ⟨pNegSub.trans pFin, ?_⟩
  have hpNegSub_sz : pNegSub.size ≤ 6 * n + 50 := by dsimp only [pNegSub, SynMLEqProof.size]; omega
  have hpFin_sz : pFin.size ≤ 18 := by
    dsimp only [pFin, SynMLEqProof.size]; erw [synML_size_addAssoc]; omega
  dsimp only [SynMLEqProof.size]; omega

private def oneEqWAddUProof (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) (m : Nat) :
    { p : SynMLEqProof F .one (.add (wForm F n i m) (uForm F n i m)) // p.size ≤ 20 } := by
  let U := uForm F n i m
  let p : SynMLEqProof F (.add (wForm F n i m) U) .one :=
    (SynMLEqProof.addAssoc .one (.smul (-1 : F) U) U).trans
      ((SynMLEqProof.congrAdd (SynMLEqProof.refl .one)
        ((SynMLEqProof.addComm (.smul (-1 : F) U) U).trans (SynMLEqProof.addNeg U))).trans
        (SynMLEqProof.addZero .one))
  exact ⟨p.symm, by dsimp only [p, SynMLEqProof.size]; erw [synML_size_addAssoc, synML_size_addZero]; omega⟩

private theorem uForm_size_le {F : Type} [CommRing F] (n : Nat) (s : Fin (n + 1)) (m : Nat) (hm : m ≤ n) :
    (uForm (F := F) n s m).size ≤ 5 * n + 1 :=
  le_trans (uSeg_spec F n s 0 m).2 (by omega)

private theorem vForm_size_le {F : Type} [CommRing F] (n : Nat) (s : Fin (n + 1)) (m : Nat) (hm : m < n) :
    (vForm (F := F) n s m hm).size ≤ 5 * n + 3 := by
  dsimp only [vForm]; rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var]
  have hu := uForm_size_le (F := F) n s m (Nat.le_of_lt hm); omega

private theorem symK_disj_row {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (s : Fin (n + 1)) (hzero : xs' s = .zero) (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (d' : Nat) (c : F) :
    Disjoint (rowVars n s)
      (SynMultilinearForm.add (oracle.sym xs' d') (.smul c (oracle.sym xs' (n + 1)))).vars := by
  rw [SynMultilinearForm.vars_add, SynMultilinearForm.vars_smul]
  exact Finset.disjoint_union_right.mpr
    ⟨(activeRowVars_disjoint_of_zero xs' hrow' hzero).mono_right (oracle.sym_vars xs' d'),
     (activeRowVars_disjoint_of_zero xs' hrow' hzero).mono_right (oracle.sym_vars xs' (n + 1))⟩

private theorem symK_disj {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (s : Fin (n + 1)) (hzero : xs' s = .zero) (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (d' : Nat) (c : F) {X : SynMultilinearForm F ((n + 1) * n)} (hX : X.vars ⊆ rowVars n s) :
    Disjoint X.vars
      (SynMultilinearForm.add (oracle.sym xs' d') (.smul c (oracle.sym xs' (n + 1)))).vars :=
  (symK_disj_row oracle xs' s hzero hrow' d' c).mono_left hX

private def symSwapOneRowProof {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (s : Fin (n + 1)) (hzero : xs' s = .zero)
    (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (d' : Nat) (c : F)
    (A B_f Δ : SynMultilinearForm F ((n + 1) * n))
    (hA : A.vars ⊆ rowVars n s) (hB : B_f.vars ⊆ rowVars n s) (hΔ : Δ.vars ⊆ rowVars n s)
    (p₁ : SynMLEqProof F (oracle.sym (Function.update xs' s A) (d' + 1))
      (.add (oracle.sym xs' (d' + 1))
        (.disjMul A (.add (oracle.sym xs' d') (.smul c (oracle.sym xs' (n + 1))))
          (symK_disj oracle xs' s hzero hrow' d' c hA))))
    (p₂ : SynMLEqProof F (oracle.sym (Function.update xs' s B_f) (d' + 1))
      (.add (oracle.sym xs' (d' + 1))
        (.disjMul B_f (.add (oracle.sym xs' d') (.smul c (oracle.sym xs' (n + 1))))
          (symK_disj oracle xs' s hzero hrow' d' c hB))))
    (pΔ : SynMLEqProof F B_f (.add A Δ)) :
    let K := SynMultilinearForm.add (oracle.sym xs' d') (.smul c (oracle.sym xs' (n + 1)))
    have hdisjK : Disjoint Δ.vars K.vars := symK_disj oracle xs' s hzero hrow' d' c hΔ
    { p : SynMLEqProof F (oracle.sym (Function.update xs' s B_f) (d' + 1))
        (.add (oracle.sym (Function.update xs' s A) (d' + 1)) (.disjMul Δ K hdisjK)) //
      p.size ≤ p₁.size + p₂.size + pΔ.size + 25 } := by
  intro K hdisjK
  have hAK : Disjoint A.vars K.vars := symK_disj oracle xs' s hzero hrow' d' c hA
  have hBK : Disjoint B_f.vars K.vars := symK_disj oracle xs' s hzero hrow' d' c hB
  have hAΔ_K : Disjoint (SynMultilinearForm.add A Δ).vars K.vars := by
    rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_left.mpr ⟨hAK, hdisjK⟩
  let q1 := SynMLEqProof.congrDisjMul hBK hAΔ_K pΔ (.refl K)
  let q2 := SynMLEqProof.rightDistrib A Δ K hAK hdisjK hAΔ_K
  let q3 := SynMLEqProof.congrAdd (SynMLEqProof.refl (oracle.sym xs' (d' + 1))) (q1.trans q2)
  let q4 := SynMLEqProof.symm (SynMLEqProof.addAssoc (oracle.sym xs' (d' + 1)) (.disjMul A K hAK) (.disjMul Δ K hdisjK))
  let q5 := SynMLEqProof.congrAdd (SynMLEqProof.symm p₁) (SynMLEqProof.refl (.disjMul Δ K hdisjK))
  refine ⟨p₂.trans (q3.trans (q4.trans q5)), ?_⟩
  have hq1 : q1.size = 1 + pΔ.size + 1 := rfl
  have hq2 : q2.size = 7 := synML_size_rightDistrib A Δ K hAK hdisjK hAΔ_K
  have hq3 : q3.size = 1 + 1 + (1 + q1.size + q2.size) := rfl; have hq4 : q4.size = 2 := rfl
  have hq5 : q5.size = 1 + (1 + p₁.size) + 1 := rfl
  have htot : (p₂.trans (q3.trans (q4.trans q5))).size = 1 + p₂.size + (1 + q3.size + (1 + q4.size + q5.size)) := rfl
  omega

private def fMC_add_rewrite {F : Type} [CommRing F] {N : Nat}
    {axioms : List (SynMultilinearForm F N)}
    (st : fMCState F axioms)
    (idxX idxY : Fin st.lines.length)
    (X Y Z : SynMultilinearForm F N)
    (hX : st.lines[idxX.val]'idxX.isLt = X)
    (hY : st.lines[idxY.val]'idxY.isLt = Y)
    (p : SynMLEqProof F Z (.add X Y)) :
    { st' : fMCState F axioms // st.Extends st' ∧ ∃ idxZ : Fin st'.lines.length, st'.lines[idxZ.val]'idxZ.isLt = Z ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + (X.size + Y.size + Z.size + p.size + 25) } := by
  let step1 : fMCStep F axioms st.lines := .linComb 1 idxX 1 idxY; let st1 := st.snoc step1
  let idx1 := st.lastIdx step1
  let eq1 : SynMLEqProof F (st1.lines[idx1.val]'idx1.isLt) Z :=
    ((SynMLEqProof.congrAdd (SynMLEqProof.oneSmul X) (SynMLEqProof.oneSmul Y)).trans
      p.symm).castEq (by rw [fMCState.get_lastIdx]; dsimp only [step1, fMCStep.formula]; rw [hX, hY]) rfl
  let step2 : fMCStep F axioms st1.lines := .eqRewrite idx1 Z eq1; let st2 := st1.snoc step2
  let idx2 := st1.lastIdx step2
  refine ⟨st2, (fMCState.Extends.snoc st step1).trans (fMCState.Extends.snoc st1 step2), idx2,
    by rw [fMCState.get_lastIdx]; rfl, ?_⟩
  have htr1 : st1.deriv.traceSize = st.deriv.traceSize + step1.stepSize := fMCState.traceSize_snoc st step1
  have htr2 : st2.deriv.traceSize = st1.deriv.traceSize + step2.stepSize := fMCState.traceSize_snoc st1 step2
  have hs1 : step1.stepSize ≤ X.size + Y.size + 6 := by
    have hss : step1.stepSize = step1.formula.size + 1 := rfl
    dsimp only [step1, fMCStep.formula] at hss
    rw [hss, SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul, hX, hY]; omega
  have hs2 : step2.stepSize ≤ Z.size + p.size + 18 := by
    have hss : step2.stepSize = Z.size + eq1.size := rfl
    rw [hss]; dsimp only [eq1]; erw [SynMLEqProof.size_castEq]
    have h1 := synML_size_oneSmul X; have h2 := synML_size_oneSmul Y
    dsimp only [SynMLEqProof.size] at h1 h2 ⊢; omega
  omega

private noncomputable def phpAxiomLine {F : Type} [CommRing F] {n : Nat}
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (cl : Clause ((n + 1) * n)) (hcl : cl ∈ phpCNF n) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
      ∃ idx : Fin st'.lines.length, st'.lines[idx.val]'idx.isLt = clauseMLForm F cl ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + 5 * cl.length + 2 } := by
  have hmem : clauseMLForm F cl ∈ cnfToMLForms F (phpCNF n) := List.mem_map.mpr ⟨cl, hcl, rfl⟩
  have hex := List.mem_iff_getElem.mp hmem; let axioms := cnfToMLForms F (phpCNF n)
  let j : Fin axioms.length := ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩
  have hj : axioms[j.val]'j.isLt = clauseMLForm F cl := (Classical.choose_spec hex).2
  let step : fMCStep F axioms st.lines := .axiomLine j
  refine ⟨st.snoc step, fMCState.Extends.snoc st step, st.lastIdx step,
    by rw [fMCState.get_lastIdx]; exact hj, ?_⟩
  rw [fMCState.traceSize_snoc]
  have hss : step.stepSize = (clauseMLForm F cl).size + 1 := by change axioms[j.val].size + 1 = _; rw [hj]
  have hsz := clauseMLForm_size_le F cl
  omega

private noncomputable def zeroizeRowLoop {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (d' : Nat) (hd' : d' ≤ n)
    (k : Nat) (hk : k ≤ n + 1) :
    { p : SynMLEqProof F
        (oracle.sym (fun i => if i.val < k then .zero else wForm F n i 0) (d' + 1))
        (oracle.sym (fun _ => .zero) (d' + 1)) //
      p.size ≤ (n + 1 - k) * (B + 40) + 1 } :=
  if hke : k = n + 1 then
    by
      subst hke
      have heq : (fun i : Fin (n + 1) => if i.val < n + 1 then
          (.zero : SynMultilinearForm F ((n + 1) * n)) else wForm F n i 0) =
          fun _ => .zero := by
        funext i; simp [i.isLt]
      refine ⟨(SynMLEqProof.refl _).castEq (congrArg (fun x => oracle.sym x (d' + 1)) heq.symm) rfl, ?_⟩
      erw [SynMLEqProof.size_castEq]; dsimp only [SynMLEqProof.size]; omega
  else by
    have hklt : k < n + 1 := by omega
    let s : Fin (n + 1) := ⟨k, hklt⟩
    let xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) :=
      fun i => if i.val < k + 1 then .zero else wForm F n i 0
    have hzero : xs' s = .zero := by dsimp only [xs', s]; simp
    have hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i := fun i => by
      dsimp only [xs']; split_ifs
      · simp
      · exact wForm_vars F n i 0
    have hsz' : ∀ i, (xs' i).size ≤ 16 * (n + 2) := fun i => by
      dsimp only [xs']; split_ifs
      · rw [SynMultilinearForm.size_zero]; omega
      · exact le_trans (wForm_size_le F n i 0 (Nat.zero_le n)) (by omega)
    have hupd : Function.update xs' s (wForm F n s 0) =
        (fun i => if i.val < k then .zero else wForm F n i 0) := by
      funext i
      by_cases his : i = s
      · subst his; simp [s]
      · have hne : i.val ≠ k := fun h => his (Fin.ext h)
        simp only [xs', Function.update_of_ne his]
        split_ifs with h1 h2 <;> try rfl
        · omega
        · omega
    have hex := oracle.sym_row_extract xs' s hzero hrow' hsz' d' hd'; let c := Classical.choose hex
    have hexA := Classical.choose_spec hex (wForm F n s 0) (wForm_vars F n s 0)
      (le_trans (wForm_size_le F n s 0 (Nat.zero_le n)) (by omega))
    let pRow := Classical.choose hexA; have hpRow : pRow.size ≤ B := Classical.choose_spec hexA
    let wZero := wZeroEqProof F n s
    have hdisj0 : Disjoint (.zero : SynMultilinearForm F ((n + 1) * n)).vars
        (SynMultilinearForm.add (oracle.sym xs' d') (.smul c (oracle.sym xs' (n + 1)))).vars := by
      simp
    let pCast := pRow.castEq (congrArg (fun x => oracle.sym x (d' + 1)) hupd) rfl
    have hpCast : pCast.size ≤ B := by dsimp only [pCast]; erw [SynMLEqProof.size_castEq]; exact hpRow
    let pStep : SynMLEqProof F
        (oracle.sym (fun i => if i.val < k then .zero else wForm F n i 0) (d' + 1))
        (oracle.sym xs' (d' + 1)) :=
      pCast.trans
        ((SynMLEqProof.congrAdd (SynMLEqProof.refl _)
          ((SynMLEqProof.congrDisjMul _ hdisj0 wZero.1 (SynMLEqProof.refl _)).trans
            (SynMLEqProof.zeroMul _))).trans
          (SynMLEqProof.addZero _))
    let ih := zeroizeRowLoop oracle d' hd' (k + 1) (by omega)
    refine ⟨pStep.trans ih.1, ?_⟩
    have hpStep_sz : pStep.size ≤ B + 35 := by
      dsimp only [pStep]
      change 1 + pCast.size + (1 + (1 + 1 + (1 + (1 + wZero.1.size + 1) + _)) + _) ≤ _
      rw [synML_size_zeroMul, synML_size_addZero]
      have hwz := wZero.2
      omega
    have hih_sz := ih.2
    have hrem : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
    have hmul : (n + 1 - k) * (B + 40) = (B + 40) + (n + 1 - (k + 1)) * (B + 40) := by
      rw [hrem, Nat.add_mul, Nat.one_mul]; omega
    change 1 + pStep.size + ih.1.size ≤ _; omega
  termination_by n + 1 - k

private noncomputable def initPhase0Step {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (st1 : fMCState F (cnfToMLForms F (phpCNF n)))
    (zeroCast : Fin st1.lines.length)
    (hzc : st1.lines[zeroCast.val]'zeroCast.isLt = .zero)
    (k : Nat) (hk : k + 1 ≤ n + 1) :
    { st2 : fMCState F (cnfToMLForms F (phpCNF n)) // st1.Extends st2 ∧
      ∃ idx2 : Fin st2.lines.length, st2.lines[idx2.val]'idx2.isLt = oracle.sym (fun i => wForm F n i 0) (k + 1) ∧
      st2.deriv.traceSize ≤ st1.deriv.traceSize + (4 * B + 2 * n * B + 120 * (n + 2)) } := by
  let pZero := zeroizeRowLoop oracle k (by omega) 0 (Nat.zero_le _)
  have hall0 := oracle.sym_all_zero (k + 1) (by omega) hk; let pAll0 := Classical.choose hall0
  have hpAll0 : pAll0.size ≤ B := Classical.choose_spec hall0
  let tgt := oracle.sym (fun i => wForm F n i 0) (k + 1)
  have h0_eq : (fun i : Fin (n + 1) => if i.val < 0 then .zero else wForm F n i 0) =
      (fun i => wForm F n i 0) := by funext i; simp
  let eqFull : SynMLEqProof F .zero tgt :=
    ((pZero.1.castEq (congrArg (fun x => oracle.sym x (k + 1)) h0_eq) rfl).trans pAll0).symm
  let r1 := fMC_eqRewrite st1 zeroCast .zero tgt hzc eqFull
  refine ⟨r1.1, r1.2.1, r1.2.2.choose, r1.2.2.choose_spec.1, ?_⟩
  have htgt_sz : tgt.size ≤ B :=
    oracle.sym_size_le _ (k + 1) hk fun i => le_trans (wForm_size_le F n i 0 (Nat.zero_le n)) (by omega)
  have heq_sz : eqFull.size ≤ B + (n + 1) * (B + 40) + 6 := by
    dsimp only [eqFull]; rw [synML_size_symm, synML_size_trans, SynMLEqProof.size_castEq]
    have hp0 : pZero.1.size ≤ (n + 1) * (B + 40) + 1 := by simpa only [Nat.sub_zero] using pZero.2
    omega
  have hr1 := r1.2.2.choose_spec.2
  have hnb : n * B ≤ 2 * n * B := by nlinarith
  have hnmul : (n + 1) * (B + 40) ≤ 2 * n * B + B + 40 * n + 40 := by nlinarith
  omega

private noncomputable def initPhase0Loop {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (st0 : fMCState F (cnfToMLForms F (phpCNF n)))
    (zeroIdx : Fin st0.lines.length)
    (hzero : st0.lines[zeroIdx.val]'zeroIdx.isLt = .zero) :
    ∀ (k : Nat) (_hk : k ≤ n + 1),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st0.Extends st' ∧
        (∀ d, 1 ≤ d → d ≤ k → ∃ idx : Fin st'.lines.length,
          st'.lines[idx.val]'idx.isLt = oracle.sym (fun i => wForm F n i 0) d) ∧
        st'.deriv.traceSize ≤ st0.deriv.traceSize + k * (4 * B + 2 * n * B + 120 * (n + 2)) }
  | 0, _ => ⟨st0, fMCState.Extends.refl st0, fun _ h1 h0 => by omega, by simp⟩
  | k + 1, hk => by
      let prev := initPhase0Loop oracle st0 zeroIdx hzero k (by omega)
      let zeroCast := fMCState.castIdx prev.2.1 zeroIdx
      have hzc : prev.1.lines[zeroCast.val]'zeroCast.isLt = .zero := by rw [fMCState.get_castIdx, hzero]
      let stepRes := initPhase0Step oracle prev.1 zeroCast hzc k hk
      refine ⟨stepRes.1, prev.2.1.trans stepRes.2.1, ?_, ?_⟩
      · intro d hd1 hdk
        by_cases hde : d = k + 1
        · subst hde; exact ⟨stepRes.2.2.choose, stepRes.2.2.choose_spec.1⟩
        · obtain ⟨idx, hidx⟩ := prev.2.2.1 d hd1 (by omega)
          exact ⟨fMCState.castIdx stepRes.2.1 idx, by rw [fMCState.get_castIdx]; exact hidx⟩
      · have h1 := prev.2.2.2
        have h2 := stepRes.2.2.choose_spec.2
        have hmul : (k + 1) * (4 * B + 2 * n * B + 120 * (n + 2)) =
            k * (4 * B + 2 * n * B + 120 * (n + 2)) + (4 * B + 2 * n * B + 120 * (n + 2)) :=
          Nat.succ_mul _ _
        omega

private theorem uForm_upd_disj {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (s : Fin (n + 1)) (m e : Nat) :
    Disjoint (uForm F n s m).vars
      (oracle.sym (Function.update (fun i => wForm F n i m) s .zero) e).vars :=
  (activeRowVars_disjoint_of_zero _
    (fun i => by by_cases h : i = s <;> simp [h, wForm_vars])
    (Function.update_self s (.zero : SynMultilinearForm F ((n + 1) * n)) (fun i => wForm F n i m))).mono
    (uForm_vars F n s m) (oracle.sym_vars _ e)

private noncomputable def elimOnePair {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n) (s : Fin (n + 1)) (e : Nat) (he1 : m + 1 ≤ e) (he2 : e ≤ n + 1)
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (idx : Fin st.lines.length)
    (hidx : st.lines[idx.val]'idx.isLt = oracle.sym (fun i => wForm F n i m) e) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
      ∃ idx' : Fin st'.lines.length,
        st'.lines[idx'.val]'idx'.isLt =
          .disjMul (uForm F n s m)
            (oracle.sym (Function.update (fun i => wForm F n i m) s .zero) e)
            (uForm_upd_disj oracle s m e) ∧
        st'.deriv.traceSize ≤ st.deriv.traceSize + 50 * (n + 2) * (B + 16 * (n + 2)) } := by
  let xs' := Function.update (fun i : Fin (n + 1) => wForm F n i m) s .zero
  have hzero : xs' s = .zero :=
    Function.update_self s (.zero : SynMultilinearForm F ((n + 1) * n)) (fun i => wForm F n i m)
  have hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i := fun i => by
    by_cases h : i = s <;> simp [xs', h, wForm_vars]
  have hsz' : ∀ i, (xs' i).size ≤ 16 * (n + 2) := fun i => by
    by_cases h : i = s
    · subst h; rw [hzero, SynMultilinearForm.size_zero]; omega
    · simp only [xs', Function.update_of_ne h]
      exact le_trans (wForm_size_le F n i m (Nat.le_of_lt hm)) (by omega)
  let e' := e - 1
  have he_eq : e = e' + 1 := by omega
  have hex := oracle.sym_row_extract xs' s hzero hrow' hsz' e' (by omega); let c := Classical.choose hex
  have hupd : Function.update xs' s (wForm F n s m) = fun i => wForm F n i m := by
    funext i; by_cases h : i = s <;> simp [xs', h]
  have hexW := Classical.choose_spec hex (wForm F n s m) (wForm_vars F n s m)
    (le_trans (wForm_size_le F n s m (Nat.le_of_lt hm)) (by omega))
  let pExtract := Classical.choose hexW; have hpExtract : pExtract.size ≤ B := Classical.choose_spec hexW
  let A_f := oracle.sym xs' e
  let B_f := SynMultilinearForm.add (oracle.sym xs' (e - 1)) (.smul c (oracle.sym xs' (n + 1)))
  have hdisj_row : Disjoint (rowVars n s) A_f.vars :=
    (activeRowVars_disjoint_of_zero xs' hrow' hzero).mono_right (oracle.sym_vars xs' e)
  have hdisj_rowB : Disjoint (rowVars n s) B_f.vars := symK_disj_row oracle xs' s hzero hrow' (e - 1) c
  have hsubB_disj : Disjoint
      (SynMultilinearForm.sub (.one : SynMultilinearForm F ((n + 1) * n)) (uSeg F n s 0 (m - 0))).vars B_f.vars := by
    rw [Nat.sub_zero]; exact rowVars_disj_sub_uSeg hdisj_rowB 0 m
  have hone_disj : Disjoint (uSeg F n s 0 0).vars
      (SynMultilinearForm.add A_f
        (SynMultilinearForm.disjMul (.sub .one (uSeg F n s 0 (m - 0))) B_f hsubB_disj)).vars := by
    rw [uSeg_zero]; simp
  let tgt := SynMultilinearForm.disjMul (uSeg F n s 0 0)
    (.add A_f (.disjMul (.sub .one (uSeg F n s 0 (m - 0))) B_f hsubB_disj)) hone_disj
  have hp_lhs : st.lines[idx.val]'idx.isLt = oracle.sym (Function.update xs' s (wForm F n s m)) (e' + 1) := by
    rw [hidx, hupd, ← he_eq]
  have h_w_disj : Disjoint (wForm F n s m).vars
      (SynMultilinearForm.add (oracle.sym xs' e') (.smul c (oracle.sym xs' (n + 1)))).vars :=
    symK_disj oracle xs' s hzero hrow' e' c (wForm_vars F n s m)
  have hp_rhs : SynMultilinearForm.add (oracle.sym xs' (e' + 1))
      (.disjMul (wForm F n s m) (.add (oracle.sym xs' e') (.smul c (oracle.sym xs' (n + 1)))) h_w_disj) =
      .add A_f (.disjMul (.sub .one (uSeg F n s 0 (m - 0))) B_f hsubB_disj) := by
    congr 1
    exact congrArg (oracle.sym xs') he_eq.symm
  let eqInit : SynMLEqProof F (st.lines[idx.val]'idx.isLt) tgt :=
    ((pExtract.castEq hp_lhs.symm hp_rhs).trans
      ((SynMLEqProof.oneMul _).symm.castEq rfl rfl))
  let stepInit : fMCStep F (cnfToMLForms F (phpCNF n)) st.lines := .eqRewrite idx tgt eqInit
  let st1 := st.snoc stepInit; let idx1 := st.lastIdx stepInit
  let loopRes := rowElimLoop F s m (Nat.le_of_lt hm) A_f B_f hdisj_row hdisj_rowB
    0 (Nat.zero_le m) st1 idx1 (by rw [fMCState.get_lastIdx]; rfl)
  refine ⟨loopRes.1, (fMCState.Extends.snoc st stepInit).trans loopRes.2.1, ?_⟩
  obtain ⟨idx', hidx'_eq, hloop_sz⟩ := loopRes.2.2
  refine ⟨idx', ?_, ?_⟩
  · simpa only [uForm] using hidx'_eq
  · have hA_sz : A_f.size ≤ B := oracle.sym_size_le xs' e he2 hsz'
    have hB_sz : B_f.size ≤ 2 * B + 3 := by
      dsimp only [B_f]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul]
      have h1 := oracle.sym_size_le xs' (e - 1) (by omega) hsz'
      have h2 := oracle.sym_size_le xs' (n + 1) le_rfl hsz'
      omega
    have htr1 := fMCState.traceSize_snoc st stepInit; have hss : stepInit.stepSize = tgt.size + eqInit.size := rfl
    have htgt_sz : tgt.size ≤ A_f.size + B_f.size + 5 * n + 8 := by
      dsimp only [tgt]; rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_add,
        SynMultilinearForm.size_disjMul, SynMultilinearForm.size_sub, SynMultilinearForm.size_one,
        uSeg_zero, SynMultilinearForm.size_one]
      have hu := (uSeg_spec F n s 0 (m - 0)).2
      omega
    have heq_sz : eqInit.size ≤ B + 6 := by
      let bodyT := SynMultilinearForm.add A_f
        (SynMultilinearForm.disjMul (.sub .one (uSeg F n s 0 (m - 0))) B_f hsubB_disj)
      have h1 : eqInit.size = 1 + (pExtract.castEq hp_lhs.symm hp_rhs).size +
          (1 + (SynMLEqProof.oneMul bodyT).size) := rfl
      have h2 : (pExtract.castEq hp_lhs.symm hp_rhs).size = pExtract.size := SynMLEqProof.size_castEq _ _ _
      have h3 : (SynMLEqProof.oneMul bodyT).size = 3 := synML_size_oneMul bodyT
      rw [h1, h2, h3]; omega
    have hm1 : m - 0 + 1 ≤ n + 2 := by omega
    have hprod1 : (m - 0 + 1) * (14 * (A_f.size + B_f.size) + 400 * (n + 2)) ≤
        (n + 2) * (42 * B + 400 * (n + 2) + 42) :=
      Nat.mul_le_mul hm1 (by omega)
    have hsum1 : 4 * B + 5 * n + 18 + (n + 2) * (42 * B + 400 * (n + 2) + 42) ≤
        50 * (n + 2) * (B + 16 * (n + 2)) := by
      have hstep : 4 * B + 5 * n + 18 ≤ (n + 2) * (8 * B + 40 * (n + 2)) := by nlinarith
      have hstep2 : (n + 2) * (42 * B + 400 * (n + 2) + 42) + (n + 2) * (8 * B + 40 * (n + 2)) =
          (n + 2) * (50 * B + 440 * (n + 2) + 42) := by ring
      have hstep3 : (n + 2) * (50 * B + 440 * (n + 2) + 42) ≤
          50 * (n + 2) * (B + 16 * (n + 2)) := by
        rw [show 50 * (n + 2) * (B + 16 * (n + 2)) = (n + 2) * (50 * B + 800 * (n + 2)) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    calc loopRes.1.deriv.traceSize
        ≤ st1.deriv.traceSize + (m - 0 + 1) * (14 * (A_f.size + B_f.size) + 400 * (n + 2)) := hloop_sz
      _ = st.deriv.traceSize + (tgt.size + eqInit.size) +
            (m - 0 + 1) * (14 * (A_f.size + B_f.size) + 400 * (n + 2)) := by rw [htr1, hss]
      _ ≤ st.deriv.traceSize + 50 * (n + 2) * (B + 16 * (n + 2)) := by omega

private noncomputable def elimRowsLoop {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n)
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (hIH : ∀ d, m + 1 ≤ d → d ≤ n + 1 → ∃ idx : Fin st.lines.length,
      st.lines[idx.val]'idx.isLt = oracle.sym (fun i => wForm F n i m) d) :
    ∀ (k : Nat) (_hk : k ≤ n + 1),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
        (∀ s : Fin (n + 1), s.val < k → ∀ e, m + 1 ≤ e → e ≤ n + 1 →
          ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt =
            .disjMul (uForm F n s m)
              (oracle.sym (Function.update (fun i => wForm F n i m) s .zero) e)
              (uForm_upd_disj oracle s m e)) ∧
        st'.deriv.traceSize ≤ st.deriv.traceSize + k * (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2))) } := by
  let rec innerE (s : Fin (n + 1)) (stE : fMCState F (cnfToMLForms F (phpCNF n)))
      (hext : st.Extends stE) :
      ∀ (r : Nat) (_hr : r ≤ n + 1),
        { st' : fMCState F (cnfToMLForms F (phpCNF n)) // stE.Extends st' ∧
          (∀ e, m + 1 ≤ e → e ≤ r →
            ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt =
              .disjMul (uForm F n s m)
                (oracle.sym (Function.update (fun i => wForm F n i m) s .zero) e)
                (uForm_upd_disj oracle s m e)) ∧
          st'.deriv.traceSize ≤ stE.deriv.traceSize + r * (50 * (n + 2) * (B + 16 * (n + 2))) }
    | 0, _ => ⟨stE, fMCState.Extends.refl stE, fun _ h1 h0 => by omega, by simp⟩
    | r + 1, hr => by
        let prevE := innerE s stE hext r (by omega)
        by_cases hmr : m + 1 ≤ r + 1
        · let idx_r := (hIH (r + 1) hmr hr).choose
          have hidx_r := (hIH (r + 1) hmr hr).choose_spec
          let idxCast := fMCState.castIdx (hext.trans prevE.2.1) idx_r
          have hcast : prevE.1.lines[idxCast.val]'idxCast.isLt = oracle.sym (fun i => wForm F n i m) (r + 1) := by
            rw [fMCState.get_castIdx]; exact hidx_r
          let res := elimOnePair oracle m hm s (r + 1) hmr hr prevE.1 idxCast hcast
          refine ⟨res.1, prevE.2.1.trans res.2.1, ?_, ?_⟩
          · intro e he1 he2
            by_cases hee : e = r + 1
            · subst hee; exact ⟨res.2.2.choose, res.2.2.choose_spec.1⟩
            · obtain ⟨idx0, hidx0⟩ := prevE.2.2.1 e he1 (by omega)
              exact ⟨fMCState.castIdx res.2.1 idx0, by rw [fMCState.get_castIdx]; exact hidx0⟩
          · have h1 := prevE.2.2.2
            have h2 := res.2.2.choose_spec.2
            have hmul : (r + 1) * (50 * (n + 2) * (B + 16 * (n + 2))) =
                r * (50 * (n + 2) * (B + 16 * (n + 2))) + 50 * (n + 2) * (B + 16 * (n + 2)) := Nat.succ_mul _ _
            omega
        · refine ⟨prevE.1, prevE.2.1, ?_, ?_⟩
          · intro e he1 he2; exact prevE.2.2.1 e he1 (by omega)
          · have h1 := prevE.2.2.2
            have hle : r * (50 * (n + 2) * (B + 16 * (n + 2))) ≤
                (r + 1) * (50 * (n + 2) * (B + 16 * (n + 2))) :=
              Nat.mul_le_mul_right _ (Nat.le_succ r)
            omega
  intro k hk
  induction k with
  | zero => exact ⟨st, fMCState.Extends.refl st, fun s hs => by omega, by simp⟩
  | succ k' ih =>
      obtain ⟨stK, hextK, hrowsK, hszK⟩ := ih (by omega)
      let resS := innerE ⟨k', hk⟩ stK hextK (n + 1) le_rfl
      refine ⟨resS.1, hextK.trans resS.2.1, ?_, ?_⟩
      · intro s hs e he1 he2
        by_cases hsk : s.val = k'
        · have hs_eq : s = ⟨k', hk⟩ := Fin.ext hsk
          subst hs_eq; exact resS.2.2.1 e he1 he2
        · obtain ⟨idx0, hidx0⟩ := hrowsK s (by omega) e he1 he2
          exact ⟨fMCState.castIdx resS.2.1 idx0, by rw [fMCState.get_castIdx]; exact hidx0⟩
      · have h1 := resS.2.2.2
        have hmul : (k' + 1) * (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2))) =
            k' * (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2))) +
              (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2))) := by ring
        have hle : (n + 1) * (50 * (n + 2) * (B + 16 * (n + 2))) ≤
            (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2))) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        omega

private def mul4Swap {F : Type} [CommRing F] {N : Nat}
    (a b c d : SynMultilinearForm F N)
    (hab : Disjoint a.vars b.vars) (hac : Disjoint a.vars c.vars) (had : Disjoint a.vars d.vars)
    (hbc : Disjoint b.vars c.vars) (hbd : Disjoint b.vars d.vars) (hcd : Disjoint c.vars d.vars) :
    have hdb : Disjoint d.vars b.vars := hbd.symm; have hca : Disjoint c.vars a.vars := hac.symm
    have h_ab_c : Disjoint (SynMultilinearForm.disjMul a b hab).vars c.vars := by
      rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
    have h_abc_d : Disjoint (SynMultilinearForm.disjMul (.disjMul a b hab) c h_ab_c).vars d.vars := by
      rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_disjMul]
      exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨had, hbd⟩, hcd⟩
    have h_db_ca : Disjoint (SynMultilinearForm.disjMul d b hdb).vars
        (SynMultilinearForm.disjMul c a hca).vars := by
      rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_disjMul]
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hcd.symm, had.symm⟩, Finset.disjoint_union_right.mpr ⟨hbc, hab.symm⟩⟩
    { p : SynMLEqProof F
        (.disjMul (.disjMul (.disjMul a b hab) c h_ab_c) d h_abc_d)
        (.disjMul (.disjMul d b hdb) (.disjMul c a hca) h_db_ca) // p.size ≤ 24 } := by
  intro hdb hca h_ab_c h_abc_d h_db_ca
  have hba : Disjoint b.vars a.vars := hab.symm
  have h_ba_c : Disjoint (SynMultilinearForm.disjMul b a hba).vars c.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hbc, hac⟩
  have h_ac : Disjoint a.vars c.vars := hac
  have h_b_ac : Disjoint b.vars (SynMultilinearForm.disjMul a c h_ac).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hba, hbc⟩
  have h_b_ca : Disjoint b.vars (SynMultilinearForm.disjMul c a hca).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hbc, hba⟩
  have h_b_ca_d : Disjoint (SynMultilinearForm.disjMul b (.disjMul c a hca) h_b_ca).vars d.vars := by
    rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_left.mpr ⟨hbd, Finset.disjoint_union_left.mpr ⟨hcd, had⟩⟩
  have h_d_b_ca : Disjoint d.vars (SynMultilinearForm.disjMul b (.disjMul c a hca) h_b_ca).vars := h_b_ca_d.symm
  let q1 := SynMLEqProof.congrDisjMul h_abc_d h_b_ca_d
    ((SynMLEqProof.congrDisjMul h_ab_c h_ba_c (SynMLEqProof.mulComm a b hab) (.refl c)).trans
      ((SynMLEqProof.mulAssoc b a c hba h_ba_c h_ac h_b_ac).trans
        (SynMLEqProof.congrDisjMul h_b_ac h_b_ca (.refl b) (SynMLEqProof.mulComm a c h_ac))))
    (.refl d)
  let q2 := (SynMLEqProof.mulComm (.disjMul b (.disjMul c a hca) h_b_ca) d h_b_ca_d).trans
    (SynMLEqProof.symm (SynMLEqProof.mulAssoc d b (.disjMul c a hca) hdb h_db_ca h_b_ca h_d_b_ca))
  refine ⟨q1.trans q2, ?_⟩
  have hq1 : q1.size = 11 := by
    dsimp only [q1]
    change 1 + (1 + (1 + _ + 1) + (1 + _ + (1 + 1 + _))) + 1 = 11
    rw [synML_size_mulComm, synML_size_mulAssoc, synML_size_mulComm]
  have hq2 : q2.size = 4 := by
    dsimp only [q2]; change 1 + _ + (1 + _) = 4; rw [synML_size_mulComm, synML_size_mulAssoc]
  change 1 + q1.size + q2.size ≤ 24; omega

private noncomputable def deriveVVZero {F : Type} [CommRing F] (n : Nat)
    {r s : Fin (n + 1)} (hrs : r.val < s.val) (m : Nat) (hm : m < n)
    (st : fMCState F (cnfToMLForms F (phpCNF n))) :
    have hdisj_v : Disjoint (vForm F n s m hm).vars (vForm F n r m hm).vars :=
      (rowVars_disjoint (fun heq => by
        subst heq; omega : s ≠ r)).mono
        (vForm_vars F n s m hm) (vForm_vars F n r m hm)
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
      ∃ idx : Fin st'.lines.length, st'.lines[idx.val]'idx.isLt =
        .disjMul (vForm F n s m hm) (vForm F n r m hm) hdisj_v ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + 30 * n + 100 } := by
  intro hdisj_v
  let v_r := phpVar n r ⟨m, hm⟩; let v_s := phpVar n s ⟨m, hm⟩; let cl := phpInjectivityClause n r s ⟨m, hm⟩
  let st1 := phpAxiomLine st cl (phpInjectivityClause_mem_phpCNF hrs ⟨m, hm⟩); let idx1 := st1.2.2.choose
  have hidx1 : st1.1.lines[idx1.val]'idx1.isLt = clauseMLForm F cl := st1.2.2.choose_spec.1
  have hne : v_r ≠ v_s := fun h => by have := congrArg Fin.val (phpVar_inj h).1; omega
  let vrF : SynMultilinearForm F ((n + 1) * n) := .var v_r
  let vsF : SynMultilinearForm F ((n + 1) * n) := .var v_s; let urF := uForm F n r m; let usF := uForm F n s m
  have hab : Disjoint vrF.vars vsF.vars := by simp [vrF, vsF, hne]
  have had : Disjoint vrF.vars usF.vars :=
    (rowVars_disjoint (fun h => by
      subst h; omega : r ≠ s)).mono
      (by
          dsimp only [vrF]; rw [SynMultilinearForm.vars_var]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩))
      (uForm_vars F n s m)
  have hbc : Disjoint vsF.vars urF.vars :=
    (rowVars_disjoint (fun h => by
      subst h; omega : s ≠ r)).mono
      (by
          dsimp only [vsF]; rw [SynMultilinearForm.vars_var]
          exact Finset.singleton_subset_iff.mpr (Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩))
      (uForm_vars F n r m)
  have hac : Disjoint vrF.vars urF.vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxr : x = v_r := by simpa [vrF] using hx1
    obtain ⟨j, _, hlt, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n r 0 m).1 hx2)).2
    have hval := congrArg Fin.val (phpVar_inj (hxr.symm.trans hveq)).2; dsimp only at hval; omega
  have hbd : Disjoint vsF.vars usF.vars := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have hxs : x = v_s := by simpa [vsF] using hx1
    obtain ⟨j, _, hlt, hveq⟩ := (Finset.mem_filter.mp ((uSeg_spec F n s 0 m).1 hx2)).2
    have hval := congrArg Fin.val (phpVar_inj (hxs.symm.trans hveq)).2; dsimp only at hval; omega
  have hcd : Disjoint urF.vars usF.vars :=
    (rowVars_disjoint (fun h => by
      subst h; omega : r ≠ s)).mono
      (uForm_vars F n r m) (uForm_vars F n s m)
  have hvs1 : Disjoint vsF.vars (.one : SynMultilinearForm F ((n + 1) * n)).vars := by simp
  have h_vr_vs1 : Disjoint vrF.vars (SynMultilinearForm.disjMul vsF .one hvs1).vars := by
    rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_one, Finset.union_empty]; exact hab
  have hcl_eq : clauseMLForm F cl =
      SynMultilinearForm.disjMul vrF (SynMultilinearForm.disjMul vsF .one hvs1) h_vr_vs1 := by
    apply SynMultilinearForm.ext_raw
    have hnd : (cl.map Lit.var).Nodup := by
      dsimp only [cl, phpInjectivityClause]
      rw [List.map_cons, List.map_cons, List.map_nil, List.nodup_cons, List.nodup_cons]
      exact ⟨by simpa [v_r, v_s] using hne, List.not_mem_nil, List.nodup_nil⟩
    have hnt := (clauseMLForm_toMvPoly_of_nodup F hnd).1
    dsimp only [clauseMLForm]; rw [hnt]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hded : dedupClauseVars cl = cl := dedupClauseVars_eq_self_of_nodup hnd
    have hpr := congrArg (fun f => f.form.raw) (prodLitMLForms_congr F hded (hded.symm ▸ hnd) hnd)
    change (prodLitMLForms F (dedupClauseVars cl) (nodup_vars_dedupClauseVars cl)).form.raw =
      (vrF.disjMul (vsF.disjMul .one hvs1) _).form.raw
    rw [hpr]; rfl
  let eqDrop1In : SynMLEqProof F
      (.disjMul vrF (.disjMul vsF .one hvs1) h_vr_vs1) (.disjMul vrF vsF hab) :=
    SynMLEqProof.congrDisjMul h_vr_vs1 hab (.refl _) (SynMLEqProof.mulOne vsF)
  let eqDrop1 : SynMLEqProof F (clauseMLForm F cl) (.disjMul vrF vsF hab) :=
    eqDrop1In.castEq hcl_eq.symm rfl
  let r2 := fMC_eqRewrite st1.1 idx1 _ (.disjMul vrF vsF hab) hidx1 eqDrop1
  have h_ab_c : Disjoint (SynMultilinearForm.disjMul vrF vsF hab).vars urF.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hac, hbc⟩
  let r3 := fMC_disjMul r2.1 r2.2.2.choose _ urF r2.2.2.choose_spec.1 h_ab_c
  have h_abc_d : Disjoint (SynMultilinearForm.disjMul (.disjMul vrF vsF hab) urF h_ab_c).vars usF.vars := by
    rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_disjMul]
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨had, hbd⟩, hcd⟩
  let r4 := fMC_disjMul r3.1 r3.2.2.choose _ usF r3.2.2.choose_spec.1 h_abc_d
  let swap := mul4Swap vrF vsF urF usF hab hac had hbc hbd hcd
  let r5 := fMC_eqRewrite r4.1 r4.2.2.choose _
    (.disjMul (vForm F n s m hm) (vForm F n r m hm) hdisj_v) r4.2.2.choose_spec.1 swap.1
  refine ⟨r5.1, st1.2.1.trans (r2.2.1.trans (r3.2.1.trans (r4.2.1.trans r5.2.1))),
    r5.2.2.choose, r5.2.2.choose_spec.1, ?_⟩
  have h_ax : st1.1.deriv.traceSize ≤ st.deriv.traceSize + 12 := by
    simpa [cl, phpInjectivityClause] using st1.2.2.choose_spec.2
  have hur : urF.size ≤ 5 * n + 1 := uForm_size_le n r m (Nat.le_of_lt hm)
  have hus : usF.size ≤ 5 * n + 1 := uForm_size_le n s m (Nat.le_of_lt hm)
  have hvr : vrF.size = 1 := SynMultilinearForm.size_var v_r
  have hvs : vsF.size = 1 := SynMultilinearForm.size_var v_s
  have heqD : eqDrop1.size ≤ 9 := by
    dsimp only [eqDrop1, eqDrop1In]
    rw [SynMLEqProof.size_castEq, synML_size_congrDisjMul, synML_size_refl, synML_size_mulOne]
    omega
  have h_sz2 : (SynMultilinearForm.disjMul vrF vsF hab).size = 3 := by
    rw [SynMultilinearForm.size_disjMul, hvr, hvs]
  have h_ab_sz : (SynMultilinearForm.disjMul (.disjMul vrF vsF hab) urF h_ab_c).size = 4 + urF.size := by
    rw [SynMultilinearForm.size_disjMul, h_sz2]
  have hv1 : (vForm F n s m hm).size ≤ usF.size + 2 := by
    dsimp only [vForm, usF]; rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var]; omega
  have hv2 : (vForm F n r m hm).size ≤ urF.size + 2 := by
    dsimp only [vForm, urF]; rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var]; omega
  have h_tgt : (SynMultilinearForm.disjMul (vForm F n s m hm) (vForm F n r m hm) hdisj_v).size ≤
      urF.size + usF.size + 5 := by rw [SynMultilinearForm.size_disjMul]; omega
  have hr2 : r2.1.deriv.traceSize ≤ st1.1.deriv.traceSize + 12 :=
    le_trans r2.2.2.choose_spec.2 (by rw [h_sz2]; have := heqD; omega)
  have hr3 : r3.1.deriv.traceSize ≤ r2.1.deriv.traceSize + urF.size + 5 := by
    have := r3.2.2.choose_spec.2; omega
  have hr4 : r4.1.deriv.traceSize ≤ r3.1.deriv.traceSize + urF.size + usF.size + 6 := by
    have := r4.2.2.choose_spec.2; omega
  have hr5 : r5.1.deriv.traceSize ≤ r4.1.deriv.traceSize + urF.size + usF.size + 29 := by
    have h5 := r5.2.2.choose_spec.2; have hsw := swap.2
    exact le_trans h5 (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h_tgt _) hsw) (by omega))
  omega

private def xsVec {F : Type} [CommRing F] (n : Nat) (s : Fin (n + 1)) (k m : Nat) :
    Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) :=
  fun i => if i = s then .zero else if i.val < k then wForm F n i (m + 1) else wForm F n i m

private theorem xsVec_row {F : Type} [CommRing F] (n : Nat) (s : Fin (n + 1)) (k m : Nat) :
    ∀ i, (xsVec (F := F) n s k m i).vars ⊆ rowVars n i := fun i => by
  dsimp only [xsVec]; split_ifs
  · simp
  · exact wForm_vars F n i (m + 1)
  · exact wForm_vars F n i m

private theorem xsVec_size {F : Type} [CommRing F] (n : Nat) (s : Fin (n + 1)) (k m : Nat)
    (hm : m < n) : ∀ i, (xsVec (F := F) n s k m i).size ≤ 16 * (n + 2) := fun i => by
  dsimp only [xsVec]; split_ifs
  · rw [SynMultilinearForm.size_zero]; omega
  · exact le_trans (wForm_size_le F n i (m + 1) hm) (by omega)
  · exact le_trans (wForm_size_le F n i m (Nat.le_of_lt hm)) (by omega)

private theorem xsVec_self {F : Type} [CommRing F] (n : Nat) (s : Fin (n + 1)) (k m : Nat) :
    xsVec (F := F) n s k m s = .zero := by simp [xsVec]

private theorem uForm_xsVec_disj {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (s : Fin (n + 1)) (k m r : Nat) :
    Disjoint (uForm F n s m).vars (oracle.sym (xsVec n s k m) r).vars :=
  (activeRowVars_disjoint_of_zero _ (xsVec_row n s k m) (xsVec_self n s k m)).mono
    (uForm_vars F n s m) (oracle.sym_vars _ r)

private theorem vForm_xsVec_disj {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (s : Fin (n + 1)) (k m r : Nat) (hm : m < n) :
    Disjoint (vForm F n s m hm).vars (oracle.sym (xsVec n s k m) r).vars :=
  (activeRowVars_disjoint_of_zero _ (xsVec_row n s k m) (xsVec_self n s k m)).mono
    (vForm_vars F n s m hm) (oracle.sym_vars _ r)

private noncomputable def symSwapWStep {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (xs' : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n))
    (t : Fin (n + 1)) (hzero : xs' t = .zero) (hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i)
    (hsz' : ∀ i, (xs' i).size ≤ 16 * (n + 2))
    (m : Nat) (hm : m < n) (r' : Nat) (hr' : r' ≤ n) :
    { c : F //
      ∃ p : SynMLEqProof F (oracle.sym (Function.update xs' t (wForm F n t (m + 1))) (r' + 1))
        (.add (oracle.sym (Function.update xs' t (wForm F n t m)) (r' + 1))
          (.disjMul (vForm F n t m hm)
            (.add (oracle.sym xs' r') (.smul c (oracle.sym xs' (n + 1))))
            (symK_disj oracle xs' t hzero hrow' r' c (vForm_vars F n t m hm)))),
        p.size ≤ 2 * B + 6 * n + 100 } := by
  have hex := oracle.sym_row_extract xs' t hzero hrow' hsz' r' hr'
  let c := Classical.choose hex
  have hA0 := Classical.choose_spec hex (wForm F n t m) (wForm_vars F n t m)
    (le_trans (wForm_size_le F n t m (Nat.le_of_lt hm)) (by omega))
  have hB0 := Classical.choose_spec hex (wForm F n t (m + 1)) (wForm_vars F n t (m + 1))
    (le_trans (wForm_size_le F n t (m + 1) hm) (by omega))
  let wSplit := wStepSplitProof F n t m hm
  let swap := symSwapOneRowProof oracle xs' t hzero hrow' r' c
    (wForm F n t m) (wForm F n t (m + 1)) (vForm F n t m hm)
    (wForm_vars F n t m) (wForm_vars F n t (m + 1)) (vForm_vars F n t m hm)
    (Classical.choose hA0) (Classical.choose hB0) wSplit.1
  refine ⟨c, swap.1, le_trans swap.2 ?_⟩
  have h1 := Classical.choose_spec hA0; have h2 := Classical.choose_spec hB0
  have h3 := wSplit.2; omega

private noncomputable def deriveVSZeroBase {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n) (s : Fin (n + 1)) (r : Nat) (_hr1 : 1 ≤ r) (hr2 : r ≤ n + 1)
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (idx0 : Fin st.lines.length)
    (hidx0 : st.lines[idx0.val]'idx0.isLt =
      .disjMul (uForm F n s m) (oracle.sym (xsVec n s 0 m) r) (uForm_xsVec_disj oracle s 0 m r)) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
      ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt =
        .disjMul (vForm F n s m hm) (oracle.sym (xsVec n s 0 m) r) (vForm_xsVec_disj oracle s 0 m r hm) ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + (12 * B + 90 * (n + 4)) } := by
  let v_s := phpVar n s ⟨m, hm⟩; let S := oracle.sym (xsVec (F := F) n s 0 m) r
  have hS_row : Disjoint (rowVars n s) S.vars :=
    (activeRowVars_disjoint_of_zero _ (xsVec_row n s 0 m) (xsVec_self n s 0 m)).mono_right (oracle.sym_vars _ r)
  have hv_in_row : v_s ∈ rowVars n s := Finset.mem_image.mpr ⟨⟨m, hm⟩, Finset.mem_univ _, rfl⟩
  have hvs_u : v_s ∉ (uForm F n s m).vars := phpVar_notMem_uSeg s 0 m m hm (Or.inr (by omega))
  have hvs_S : v_s ∉ S.vars := Finset.disjoint_left.mp hS_row hv_in_row
  have hus_S : Disjoint (uForm F n s m).vars S.vars := hS_row.mono_left (uForm_vars F n s m)
  have hvs_uS : Disjoint (SynMultilinearForm.var v_s : SynMultilinearForm F ((n + 1) * n)).vars
      (SynMultilinearForm.disjMul (uForm F n s m) S hus_S).vars := by
    rw [SynMultilinearForm.vars_disjMul, SynMultilinearForm.vars_var]
    exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_singleton_left.mpr hvs_u,
      Finset.disjoint_singleton_left.mpr hvs_S⟩
  have hu_vs : Disjoint (uForm F n s m).vars (SynMultilinearForm.var v_s : SynMultilinearForm F ((n + 1) * n)).vars :=
    Finset.disjoint_singleton_right.mpr hvs_u
  have hvS_disj : Disjoint (vForm F n s m hm).vars S.vars := hS_row.mono_left (vForm_vars F n s m hm)
  have hvs_us_S : Disjoint (SynMultilinearForm.disjMul (.var v_s) (uForm F n s m) hu_vs.symm).vars S.vars := by
    simpa only [vForm, SynMultilinearForm.vars_disjMul, Finset.union_comm] using hvS_disj
  let stepMV : fMCStep F (cnfToMLForms F (phpCNF n)) st.lines := .mulVarMLLine v_s idx0
  let st1 := st.snoc stepMV; let idx1 := st.lastIdx stepMV
  have hidx1_eq : st1.lines[idx1.val]'idx1.isLt =
      .disjMul (.var v_s) (.disjMul (uForm F n s m) S hus_S) hvs_uS := by
    rw [fMCState.get_lastIdx]; dsimp only [stepMV, fMCStep.formula, SynMultilinearForm.mulVarML]; rw [hidx0]
    have hsub : ((uForm F n s m).disjMul S hus_S).substConst v_s 1 = (uForm F n s m).disjMul S hus_S :=
      SynMultilinearForm.substConst_eq_self_of_notMem 1 (Finset.disjoint_singleton_left.mp hvs_uS)
    exact SynMultilinearForm.ext_raw
      (congrArg (PNP.MultilinearFormulaAndLogProdCore.RawMLFormula.mul (.var v_s))
        (congrArg (fun x => x.form.raw) hsub))
  let mc : SynMLEqProof F (.disjMul (.var v_s) (uForm F n s m) hu_vs.symm) (vForm F n s m hm) :=
    (SynMLEqProof.mulComm (.var v_s) (uForm F n s m) hu_vs.symm).castEq rfl rfl
  let eqClean : SynMLEqProof F (.disjMul (.var v_s) (.disjMul (uForm F n s m) S hus_S) hvs_uS)
      (.disjMul (vForm F n s m hm) S hvS_disj) :=
    ((SynMLEqProof.symm (SynMLEqProof.mulAssoc (.var v_s) (uForm F n s m) S hu_vs.symm
        hvs_us_S hus_S hvs_uS)).trans
      (SynMLEqProof.congrDisjMul hvs_us_S hvS_disj mc (.refl S)))
  let r2 := fMC_eqRewrite st1 idx1 _ (.disjMul (vForm F n s m hm) S hvS_disj) hidx1_eq eqClean
  refine ⟨r2.1, (fMCState.Extends.snoc st stepMV).trans r2.2.1,
    r2.2.2.choose, r2.2.2.choose_spec.1, ?_⟩
  have htr1 : st1.deriv.traceSize = st.deriv.traceSize + stepMV.stepSize :=
    fMCState.traceSize_snoc st stepMV
  have hr2_sz := r2.2.2.choose_spec.2
  have hS_sz : S.size ≤ B := oracle.sym_size_le _ r hr2 (xsVec_size n s 0 m hm)
  have hu_sz : (uForm F n s m).size ≤ 5 * n + 1 := uForm_size_le n s m (Nat.le_of_lt hm)
  have hv_sz : (vForm F n s m hm).size ≤ 5 * n + 3 := vForm_size_le n s m hm
  have hs1 : stepMV.stepSize ≤ (uForm F n s m).size + S.size + 4 := by
    have hss : stepMV.stepSize = stepMV.formula.size + 1 := rfl
    dsimp only [stepMV, fMCStep.formula] at hss
    rw [hss, SynMultilinearForm.mulVarML, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_var,
      SynMultilinearForm.size_substConst, hidx0, SynMultilinearForm.size_disjMul]
    change 1 + 1 + (1 + (uForm F n s m).size + S.size) + 1 ≤ _; omega
  have hmc : mc.size = 1 := by dsimp only [mc]; erw [SynMLEqProof.size_castEq]; rfl
  have heq_sz : eqClean.size ≤ 6 := by
    dsimp only [eqClean]
    simp only [synML_size_trans, synML_size_symm, synML_size_mulAssoc, synML_size_congrDisjMul, hmc,
      synML_size_refl]
    omega
  have htgt_sz : (SynMultilinearForm.disjMul (vForm F n s m hm) S hvS_disj).size =
      1 + (vForm F n s m hm).size + S.size := SynMultilinearForm.size_disjMul _ _ _
  calc r2.1.deriv.traceSize
      ≤ st1.deriv.traceSize + (SynMultilinearForm.disjMul (vForm F n s m hm) S hvS_disj).size +
          eqClean.size := hr2_sz
    _ ≤ st.deriv.traceSize + (12 * B + 90 * (n + 4)) := by rw [htr1]; omega

private noncomputable def deriveVSZeroStep {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n) (s : Fin (n + 1)) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1)
    (k' : Nat) (hk : k' < n + 1) (hks : k' ≠ s.val)
    (stK : fMCState F (cnfToMLForms F (phpCNF n))) (idxK : Fin stK.lines.length)
    (hidxK : stK.lines[idxK.val]'idxK.isLt =
      .disjMul (vForm F n s m hm) (oracle.sym (xsVec n s k' m) r) (vForm_xsVec_disj oracle s k' m r hm)) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // stK.Extends st' ∧
      ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt =
        .disjMul (vForm F n s m hm) (oracle.sym (xsVec n s (k' + 1) m) r)
          (vForm_xsVec_disj oracle s (k' + 1) m r hm) ∧
      st'.deriv.traceSize ≤ stK.deriv.traceSize + (12 * B + 90 * (n + 4)) } := by
  let t : Fin (n + 1) := ⟨k', hk⟩; have hts : t ≠ s := fun h => hks (congrArg Fin.val h)
  let xs' := Function.update (xsVec (F := F) n s k' m) t (.zero : SynMultilinearForm F ((n + 1) * n))
  have hzero_t : xs' t = .zero := Function.update_self t _ _
  have hzero_s : xs' s = .zero := by simp [xs', hts.symm, xsVec_self]
  have hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i := fun i => by
    by_cases hit : i = t <;> simp [xs', hit, xsVec_row]
  have hsz' : ∀ i, (xs' i).size ≤ 16 * (n + 2) := fun i => by
    by_cases hit : i = t
    · subst hit; rw [hzero_t, SynMultilinearForm.size_zero]; omega
    · simp only [xs', Function.update_of_ne hit]; exact xsVec_size n s k' m hm i
  have hupd0 : Function.update xs' t (wForm F n t m) = xsVec n s k' m := by
    funext i; by_cases hit : i = t
    · subst hit; simp [xs', xsVec, hts, t]
    · simp only [xs', Function.update_of_ne hit]
  have hupd1 : Function.update xs' t (wForm F n t (m + 1)) = xsVec n s (k' + 1) m := by
    funext i; by_cases hit : i = t
    · subst hit; simp [xs', xsVec, hts, t]
    · simp only [xs', Function.update_of_ne hit]
      have hiff : i.val < k' + 1 ↔ i.val < k' := by
        have : i.val ≠ k' := fun h => hit (Fin.ext h)
        omega
      by_cases his : i = s <;> by_cases hik : i.val < k' <;> simp [xsVec, his, hik, hiff]
  let r' := r - 1; have hr_eq : r = r' + 1 := by omega
  let swRes := symSwapWStep oracle xs' t hzero_t hrow' hsz' m hm r' (by omega)
  let c := swRes.1; have hswap_sz : swRes.2.choose.size ≤ 2 * B + 6 * n + 100 := swRes.2.choose_spec
  let K := SynMultilinearForm.add (oracle.sym xs' r') (.smul c (oracle.sym xs' (n + 1)))
  have hK_row : ∀ u : Fin (n + 1), u = s ∨ u = t → Disjoint (rowVars n u) K.vars := fun u hu => by
    rcases hu with rfl | rfl <;> exact symK_disj_row oracle xs' _ (by assumption) hrow' r' c
  have hK_disj_all : Disjoint (vForm F n t m hm).vars K.vars :=
    (hK_row t (Or.inr rfl)).mono_left (vForm_vars F n t m hm)
  have hVs_K : Disjoint (vForm F n s m hm).vars K.vars := (hK_row s (Or.inl rfl)).mono_left (vForm_vars F n s m hm)
  have hVs_Vt : Disjoint (vForm F n s m hm).vars (vForm F n t m hm).vars :=
    (rowVars_disjoint hts.symm).mono (vForm_vars F n s m hm) (vForm_vars F n t m hm)
  let vvRes : { stV : fMCState F (cnfToMLForms F (phpCNF n)) // stK.Extends stV ∧
      ∃ idxV : Fin stV.lines.length, stV.lines[idxV.val]'idxV.isLt =
        .disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt ∧
      stV.deriv.traceSize ≤ stK.deriv.traceSize + 45 * n + 125 } :=
    if hlt : t.val < s.val then
      let r0 := deriveVVZero n hlt m hm stK
      ⟨r0.1, r0.2.1, r0.2.2.choose, r0.2.2.choose_spec.1, by have := r0.2.2.choose_spec.2; omega⟩
    else
      let r0 := deriveVVZero n (by omega : s.val < t.val) m hm stK
      let tgt := SynMultilinearForm.disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt
      let eqC := (SynMLEqProof.mulComm (vForm F n t m hm) (vForm F n s m hm) hVs_Vt.symm).castEq
        r0.2.2.choose_spec.1.symm rfl
      let stepC : fMCStep F (cnfToMLForms F (phpCNF n)) r0.1.lines := .eqRewrite r0.2.2.choose tgt eqC
      ⟨r0.1.snoc stepC, r0.2.1.trans (fMCState.Extends.snoc r0.1 stepC), r0.1.lastIdx stepC,
        by rw [fMCState.get_lastIdx]; rfl, by
          have h1 := r0.2.2.choose_spec.2; have h2 := fMCState.traceSize_snoc r0.1 stepC
          have hss : stepC.stepSize = tgt.size + eqC.size := rfl
          have hvs_sz := vForm_size_le (F := F) n s m hm
          have hvt_sz := vForm_size_le (F := F) n t m hm
          have heqC : eqC.size = 1 := by dsimp only [eqC]; erw [SynMLEqProof.size_castEq]; rfl
          have htgt_sz : tgt.size = 1 + (vForm F n s m hm).size + (vForm F n t m hm).size :=
            SynMultilinearForm.size_disjMul _ _ _
          omega⟩
  let stV := vvRes.1; let idxV := vvRes.2.2.choose
  have hidxV : stV.lines[idxV.val]'idxV.isLt =
      .disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt := vvRes.2.2.choose_spec.1
  have hVV_K : Disjoint (SynMultilinearForm.disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt).vars K.vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_left.mpr ⟨hVs_K, hK_disj_all⟩
  let rM := fMC_disjMul stV idxV (.disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt) K hidxV hVV_K
  let X_f := SynMultilinearForm.disjMul (vForm F n s m hm) (oracle.sym (xsVec n s k' m) r)
    (vForm_xsVec_disj oracle s k' m r hm)
  let Y_f := SynMultilinearForm.disjMul (.disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt) K hVV_K
  let Z_f := SynMultilinearForm.disjMul (vForm F n s m hm) (oracle.sym (xsVec n s (k' + 1) m) r)
    (vForm_xsVec_disj oracle s (k' + 1) m r hm)
  have hVs_sym0 := vForm_xsVec_disj oracle s k' m r hm
  have hVs_sym1 := vForm_xsVec_disj oracle s (k' + 1) m r hm
  have hVs_vtK : Disjoint (vForm F n s m hm).vars
      (SynMultilinearForm.disjMul (vForm F n t m hm) K hK_disj_all).vars := by
    rw [SynMultilinearForm.vars_disjMul]; exact Finset.disjoint_union_right.mpr ⟨hVs_Vt, hVs_K⟩
  have hVs_sum : Disjoint (vForm F n s m hm).vars
      (SynMultilinearForm.add (oracle.sym (xsVec n s k' m) r)
        (.disjMul (vForm F n t m hm) K hK_disj_all)).vars := by
    rw [SynMultilinearForm.vars_add]; exact Finset.disjoint_union_right.mpr ⟨hVs_sym0, hVs_vtK⟩
  let eqSwap : SynMLEqProof F (oracle.sym (xsVec n s (k' + 1) m) r)
      (.add (oracle.sym (xsVec n s k' m) r) (.disjMul (vForm F n t m hm) K hK_disj_all)) :=
    swRes.2.choose.castEq (by rw [← hr_eq, hupd1])
      (congrArg (fun x => SynMultilinearForm.add x (.disjMul (vForm F n t m hm) K hK_disj_all))
        (by rw [← hr_eq, hupd0]))
  let pFin : SynMLEqProof F Z_f (.add X_f Y_f) :=
    ((SynMLEqProof.congrDisjMul hVs_sym1 hVs_sum (.refl _) eqSwap).trans
      ((SynMLEqProof.leftDistrib (vForm F n s m hm) (oracle.sym (xsVec n s k' m) r)
        (.disjMul (vForm F n t m hm) K hK_disj_all) hVs_sym0 hVs_vtK hVs_sum).trans
        (SynMLEqProof.congrAdd (.refl X_f)
          (SynMLEqProof.symm (SynMLEqProof.mulAssoc (vForm F n s m hm) (vForm F n t m hm) K
            hVs_Vt hVV_K hK_disj_all hVs_vtK)))))
  let idxK_in_M := fMCState.castIdx (vvRes.2.1.trans rM.2.1) idxK
  have hKM : rM.1.lines[idxK_in_M.val]'idxK_in_M.isLt = X_f := by rw [fMCState.get_castIdx]; exact hidxK
  let addRes := fMC_add_rewrite rM.1 idxK_in_M rM.2.2.choose X_f Y_f Z_f hKM rM.2.2.choose_spec.1 pFin
  refine ⟨addRes.1, vvRes.2.1.trans (rM.2.1.trans addRes.2.1),
    addRes.2.2.choose, addRes.2.2.choose_spec.1, ?_⟩
  have hV_sz : stV.deriv.traceSize ≤ stK.deriv.traceSize + (45 * n + 125) := by
    have := vvRes.2.2.choose_spec.2; omega
  have hKr' := oracle.sym_size_le xs' r' (by omega) hsz'; have hKnp1 := oracle.sym_size_le xs' (n + 1) le_rfl hsz'
  have hK_sz : K.size ≤ 2 * B + 2 := by
    dsimp only [K]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul]; omega
  have hvs_sz := vForm_size_le (F := F) n s m hm; have hvt_sz := vForm_size_le (F := F) n t m hm
  have hX_sz : X_f.size ≤ B + 5 * n + 4 := by
    dsimp only [X_f]; rw [SynMultilinearForm.size_disjMul]
    have := oracle.sym_size_le (xsVec n s k' m) r hr2 (xsVec_size n s k' m hm); omega
  have hY_sz : Y_f.size ≤ 2 * B + 10 * n + 10 := by
    dsimp only [Y_f]; rw [SynMultilinearForm.size_disjMul, SynMultilinearForm.size_disjMul]; omega
  have hZ_sz : Z_f.size ≤ B + 5 * n + 4 := by
    dsimp only [Z_f]; rw [SynMultilinearForm.size_disjMul]
    have := oracle.sym_size_le (xsVec n s (k' + 1) m) r hr2 (xsVec_size n s (k' + 1) m hm); omega
  have heqSw_sz : eqSwap.size ≤ 2 * B + 6 * n + 100 := by
    dsimp only [eqSwap]; rw [SynMLEqProof.size_castEq]; exact hswap_sz
  have hpFin_sz : pFin.size ≤ 2 * B + 6 * n + 109 := by
    dsimp only [pFin]; change 1 + (1 + 1 + eqSwap.size) + (1 + _ + (1 + 1 + (1 + _))) ≤ _
    rw [synML_size_leftDistrib, synML_size_mulAssoc]; omega
  have hm_tr : rM.1.deriv.traceSize ≤ stV.deriv.traceSize + (2 * B + 10 * n + 11) := by
    have h := rM.2.2.choose_spec.2
    have hvv : (SynMultilinearForm.disjMul (vForm F n s m hm) (vForm F n t m hm) hVs_Vt).size ≤ 10 * n + 7 := by
      rw [SynMultilinearForm.size_disjMul]; omega
    omega
  have hadd_sz := addRes.2.2.choose_spec.2; omega

private noncomputable def deriveVSZeroSym {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n) (s : Fin (n + 1)) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1)
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (idx0 : Fin st.lines.length)
    (hidx0 : st.lines[idx0.val]'idx0.isLt =
      .disjMul (uForm F n s m) (oracle.sym (xsVec n s 0 m) r) (uForm_xsVec_disj oracle s 0 m r)) :
    ∀ (k : Nat) (_hk : k ≤ n + 1),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
        ∃ idx' : Fin st'.lines.length, st'.lines[idx'.val]'idx'.isLt =
          .disjMul (vForm F n s m hm) (oracle.sym (xsVec n s k m) r) (vForm_xsVec_disj oracle s k m r hm) ∧
        st'.deriv.traceSize ≤ st.deriv.traceSize + (k + 1) * (12 * B + 90 * (n + 4)) } := by
  intro k hk
  induction k with
  | zero =>
      let b := deriveVSZeroBase oracle m hm s r hr1 hr2 st idx0 hidx0
      exact ⟨b.1, b.2.1, b.2.2.choose, b.2.2.choose_spec.1,
        le_trans b.2.2.choose_spec.2 (by rw [Nat.zero_add, Nat.one_mul])⟩
  | succ k' ih =>
      let ihK := ih (by omega); let stK := ihK.1; let hextK := ihK.2.1; let idxK := ihK.2.2.choose
      have hidxK := ihK.2.2.choose_spec.1; have hszK := ihK.2.2.choose_spec.2
      by_cases hks : k' = s.val
      · have heq_vec : xsVec (F := F) n s (k' + 1) m = xsVec n s k' m := by
          funext i; dsimp only [xsVec]
          split_ifs with h1 h2 h3 <;> try rfl
          · exfalso; exact h1 (Fin.ext (by omega))
          · exfalso; omega
        refine ⟨stK, hextK, idxK, by simp only [heq_vec]; exact hidxK, ?_⟩
        exact Nat.le_trans hszK (Nat.add_le_add_left
          (Nat.mul_le_mul_right (12 * B + 90 * (n + 4)) (Nat.le_succ (k' + 1))) _)
      · let stp := deriveVSZeroStep oracle m hm s r hr1 hr2 k' hk hks stK idxK hidxK
        refine ⟨stp.1, hextK.trans stp.2.1, stp.2.2.choose, stp.2.2.choose_spec.1, ?_⟩
        have hmul : (k' + 1 + 1) * (12 * B + 90 * (n + 4)) =
            (k' + 1) * (12 * B + 90 * (n + 4)) + (12 * B + 90 * (n + 4)) := Nat.succ_mul _ _
        exact le_trans stp.2.2.choose_spec.2 (le_trans (Nat.add_le_add_right hszK _)
          (le_of_eq (by rw [Nat.add_assoc, ← hmul])))

private def rowWVec (F : Type) [CommRing F] (n m : Nat) : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) :=
  fun i => wForm F n i m

private def mixWVec (F : Type) [CommRing F] (n k m : Nat) : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) :=
  fun i => if i.val < k then wForm F n i (m + 1) else wForm F n i m

private theorem mixWVec_size {F : Type} [CommRing F] (n k m : Nat) (hm : m < n) :
    ∀ i, (mixWVec (F := F) n k m i).size ≤ 16 * (n + 2) := fun i => by
  dsimp only [mixWVec]; split_ifs
  · exact le_trans (wForm_size_le F n i (m + 1) hm) (by omega)
  · exact le_trans (wForm_size_le F n i m (Nat.le_of_lt hm)) (by omega)

private noncomputable def advanceOneDegreeStep {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n) (r : Nat) (hr_lo : m + 2 ≤ r) (hr_hi : r ≤ n + 1)
    (k : Nat) (hk : k < n + 1)
    (stK : fMCState F (cnfToMLForms F (phpCNF n)))
    (idxK : Fin stK.lines.length)
    (hidxK : stK.lines[idxK.val]'idxK.isLt = oracle.sym (mixWVec F n k m) r)
    (hz_r' : ∃ idx : Fin stK.lines.length, stK.lines[idx.val]'idx.isLt =
      .disjMul (uForm F n ⟨k, hk⟩ m) (oracle.sym (xsVec n ⟨k, hk⟩ 0 m) (r - 1))
        (uForm_xsVec_disj oracle ⟨k, hk⟩ 0 m (r - 1)))
    (hz_np1 : ∃ idx : Fin stK.lines.length, stK.lines[idx.val]'idx.isLt =
      .disjMul (uForm F n ⟨k, hk⟩ m) (oracle.sym (xsVec n ⟨k, hk⟩ 0 m) (n + 1))
        (uForm_xsVec_disj oracle ⟨k, hk⟩ 0 m (n + 1))) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // stK.Extends st' ∧
      (∃ idx : Fin st'.lines.length, st'.lines[idx.val]'idx.isLt = oracle.sym (mixWVec F n (k + 1) m) r) ∧
      st'.deriv.traceSize ≤ stK.deriv.traceSize + (n + 3) * (25 * B + 185 * (n + 4)) } := by
  let s : Fin (n + 1) := ⟨k, hk⟩; let xs' := xsVec (F := F) n s k m
  have hzero_s : xs' s = .zero := xsVec_self n s k m; have hrow' := xsVec_row (F := F) n s k m
  have hsz' := xsVec_size (F := F) n s k m hm
  have hupd0 : Function.update xs' s (wForm F n s m) = mixWVec F n k m := by
    funext i; by_cases hi : i = s
    · subst hi; simp [xs', mixWVec, s]
    · have : i.val ≠ k := fun h => hi (Fin.ext h)
      by_cases hik : i.val < k <;> simp [xs', xsVec, mixWVec, hi, hik]
  have hupd1 : Function.update xs' s (wForm F n s (m + 1)) = mixWVec F n (k + 1) m := by
    funext i; by_cases hi : i = s
    · subst hi; simp [xs', mixWVec, s]
    · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      by_cases hik : i.val < k <;> simp [xs', xsVec, mixWVec, hi, hik, hiff]
  let r' := r - 1
  have hr_eq : r = r' + 1 := by omega
  let swRes := symSwapWStep oracle xs' s hzero_s hrow' hsz' m hm r' (by omega)
  let c := swRes.1
  let K := SynMultilinearForm.add (oracle.sym xs' r') (.smul c (oracle.sym xs' (n + 1)))
  have hVs_r' : Disjoint (vForm F n s m hm).vars (oracle.sym xs' r').vars :=
    (activeRowVars_disjoint_of_zero xs' hrow' hzero_s).mono (vForm_vars F n s m hm) (oracle.sym_vars xs' r')
  have hVs_np1 : Disjoint (vForm F n s m hm).vars (oracle.sym xs' (n + 1)).vars :=
    (activeRowVars_disjoint_of_zero xs' hrow' hzero_s).mono
      (vForm_vars F n s m hm) (oracle.sym_vars xs' (n + 1))
  have hVs_smul : Disjoint (vForm F n s m hm).vars
      (SynMultilinearForm.smul c (oracle.sym xs' (n + 1))).vars := by
    simpa [SynMultilinearForm.vars_smul] using hVs_np1
  have hVs_K := symK_disj oracle xs' s hzero_s hrow' r' c (vForm_vars F n s m hm)
  let d1 := deriveVSZeroSym oracle m hm s r' (by omega) (by omega) stK
    hz_r'.choose hz_r'.choose_spec k (by omega)
  let d2 := deriveVSZeroSym oracle m hm s (n + 1) (by omega) le_rfl d1.1
    (fMCState.castIdx d1.2.1 hz_np1.choose) (by rw [fMCState.get_castIdx]; exact hz_np1.choose_spec) k (by omega)
  let idx1_in_2 := fMCState.castIdx d2.2.1 d1.2.2.choose
  have hidx1 : d2.1.lines[idx1_in_2.val]'idx1_in_2.isLt =
      .disjMul (vForm F n s m hm) (oracle.sym xs' r') hVs_r' := by
    rw [fMCState.get_castIdx]; exact d1.2.2.choose_spec.1
  let idx2 := d2.2.2.choose
  have hidx2 : d2.1.lines[idx2.val]'idx2.isLt =
      .disjMul (vForm F n s m hm) (oracle.sym xs' (n + 1)) hVs_np1 := d2.2.2.choose_spec.1
  let stepLC : fMCStep F (cnfToMLForms F (phpCNF n)) d2.1.lines := .linComb 1 idx1_in_2 c idx2
  let st3 := d2.1.snoc stepLC; let idx3 := d2.1.lastIdx stepLC
  have hidx3 : st3.lines[idx3.val]'idx3.isLt =
      .add (.smul 1 (.disjMul (vForm F n s m hm) (oracle.sym xs' r') hVs_r'))
        (.smul c (.disjMul (vForm F n s m hm) (oracle.sym xs' (n + 1)) hVs_np1)) := by
    rw [fMCState.get_lastIdx]; dsimp only [stepLC, fMCStep.formula]; rw [hidx1, hidx2]
  let pR := ((SynMLEqProof.smulMulRight c (vForm F n s m hm)
      (oracle.sym xs' (n + 1)) hVs_np1).symm.castEq rfl rfl :
    SynMLEqProof F (.smul c (.disjMul (vForm F n s m hm) (oracle.sym xs' (n + 1)) hVs_np1))
      (.disjMul (vForm F n s m hm) (.smul c (oracle.sym xs' (n + 1))) hVs_smul))
  let eqVK : SynMLEqProof F (st3.lines[idx3.val]'idx3.isLt) (.disjMul (vForm F n s m hm) K hVs_K) :=
    ((SynMLEqProof.congrAdd (SynMLEqProof.oneSmul _) pR).trans
      (SynMLEqProof.symm (SynMLEqProof.leftDistrib (vForm F n s m hm) (oracle.sym xs' r')
        (.smul c (oracle.sym xs' (n + 1))) hVs_r' hVs_smul hVs_K))).castEq hidx3.symm rfl
  let stepEq : fMCStep F (cnfToMLForms F (phpCNF n)) st3.lines :=
    .eqRewrite idx3 (.disjMul (vForm F n s m hm) K hVs_K) eqVK
  let st4 := st3.snoc stepEq; let idx4 := st3.lastIdx stepEq
  have hidx4 : st4.lines[idx4.val]'idx4.isLt = .disjMul (vForm F n s m hm) K hVs_K := by
    rw [fMCState.get_lastIdx]; rfl
  let idxK_in_4 := fMCState.castIdx
    (d1.2.1.trans (d2.2.1.trans ((fMCState.Extends.snoc d2.1 stepLC).trans (fMCState.Extends.snoc st3 stepEq)))) idxK
  have hK4 : st4.lines[idxK_in_4.val]'idxK_in_4.isLt = oracle.sym (mixWVec F n k m) r := by
    rw [fMCState.get_castIdx]; exact hidxK
  let eqSwap : SynMLEqProof F (oracle.sym (mixWVec F n (k + 1) m) r)
      (.add (oracle.sym (mixWVec F n k m) r) (.disjMul (vForm F n s m hm) K hVs_K)) :=
    swRes.2.choose.castEq (by rw [← hr_eq, hupd1])
      (congrArg (fun x => SynMultilinearForm.add x (.disjMul (vForm F n s m hm) K hVs_K))
        (by rw [← hr_eq, hupd0]))
  let addRes := fMC_add_rewrite st4 idxK_in_4 idx4
    (oracle.sym (mixWVec F n k m) r) (.disjMul (vForm F n s m hm) K hVs_K)
    (oracle.sym (mixWVec F n (k + 1) m) r) hK4 hidx4 eqSwap
  refine ⟨addRes.1, d1.2.1.trans (d2.2.1.trans
    ((fMCState.Extends.snoc d2.1 stepLC).trans ((fMCState.Extends.snoc st3 stepEq).trans addRes.2.1))),
    ⟨addRes.2.2.choose, addRes.2.2.choose_spec.1⟩, ?_⟩
  have hd1_sz := d1.2.2.choose_spec.2; have hd2_sz := d2.2.2.choose_spec.2
  have htr3 : st3.deriv.traceSize ≤ d2.1.deriv.traceSize + stepLC.stepSize :=
    le_of_eq (fMCState.traceSize_snoc d2.1 stepLC)
  have htr4 : st4.deriv.traceSize ≤ st3.deriv.traceSize + stepEq.stepSize :=
    le_of_eq (fMCState.traceSize_snoc st3 stepEq)
  have hadd_sz := addRes.2.2.choose_spec.2
  have hvs_sz := vForm_size_le (F := F) n s m hm
  have hsym_r' := oracle.sym_size_le xs' r' (by omega) hsz'
  have hsym_np1 := oracle.sym_size_le xs' (n + 1) le_rfl hsz'
  have hK_sz : K.size ≤ 2 * B + 2 := by
    dsimp only [K]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul]; omega
  have hVK_sz : (SynMultilinearForm.disjMul (vForm F n s m hm) K hVs_K).size ≤ 2 * B + 5 * n + 6 := by
    rw [SynMultilinearForm.size_disjMul]; omega
  have hpR_sz : pR.size = 7 := by
    dsimp only [pR]; erw [SynMLEqProof.size_castEq]; change 1 + _ = 7; rw [synML_size_smulMulRight]
  have heqVK_sz : eqVK.size = 12 := by
    dsimp only [eqVK]; erw [SynMLEqProof.size_castEq]
    change 1 + (1 + _ + pR.size) + (1 + _) = 12
    rw [synML_size_oneSmul, hpR_sz, synML_size_leftDistrib]
  have hstepLC : stepLC.stepSize ≤ 2 * B + 10 * n + 12 := by
    have hss : stepLC.stepSize = stepLC.formula.size + 1 := rfl
    dsimp only [stepLC, fMCStep.formula] at hss
    rw [hss, SynMultilinearForm.size_add, SynMultilinearForm.size_smul, SynMultilinearForm.size_smul,
      hidx1, hidx2, SynMultilinearForm.size_disjMul, SynMultilinearForm.size_disjMul]; omega
  have hstepEq : stepEq.stepSize ≤ 2 * B + 5 * n + 18 := by
    have hss : stepEq.stepSize = (SynMultilinearForm.disjMul (vForm F n s m hm) K hVs_K).size + eqVK.size := rfl
    rw [hss]; omega
  have hsw_sz : eqSwap.size ≤ 2 * B + 6 * n + 100 := by
    dsimp only [eqSwap]; erw [SynMLEqProof.size_castEq]; exact swRes.2.choose_spec
  have hm0 := oracle.sym_size_le (mixWVec F n k m) r hr_hi (mixWVec_size n k m hm)
  have hm1 := oracle.sym_size_le (mixWVec F n (k + 1) m) r hr_hi (mixWVec_size n (k + 1) m hm)
  have hk1 : (k + 1) * (12 * B + 90 * (n + 4)) ≤ (n + 2) * (12 * B + 90 * (n + 4)) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2m : 2 * ((n + 2) * (12 * B + 90 * (n + 4))) =
      (n + 2) * (12 * B + 90 * (n + 4)) + (n + 2) * (12 * B + 90 * (n + 4)) := Nat.two_mul _
  have hstep_le : 2 * ((n + 2) * (12 * B + 90 * (n + 4))) + (10 * B + 26 * n + 185) ≤
      (n + 3) * (25 * B + 185 * (n + 4)) := by nlinarith
  omega

private noncomputable def advanceOneDegree {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B)
    (m : Nat) (hm : m < n) (r : Nat) (hr_lo : m + 2 ≤ r) (hr_hi : r ≤ n + 1)
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (hsym_m : ∃ idx : Fin st.lines.length, st.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n m) r)
    (hzeros : ∀ s : Fin (n + 1), ∀ e, m + 1 ≤ e → e ≤ n + 1 →
      ∃ idx : Fin st.lines.length, st.lines[idx.val]'idx.isLt =
        .disjMul (uForm F n s m) (oracle.sym (xsVec n s 0 m) e) (uForm_xsVec_disj oracle s 0 m e)) :
    ∀ (k : Nat) (_hk : k ≤ n + 1),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
        (∃ idx : Fin st'.lines.length, st'.lines[idx.val]'idx.isLt = oracle.sym (mixWVec F n k m) r) ∧
        st'.deriv.traceSize ≤ st.deriv.traceSize + k * ((n + 3) * (25 * B + 185 * (n + 4))) } := by
  intro k hk
  induction k with
  | zero =>
      exact ⟨st, fMCState.Extends.refl st, by
        have h0 : mixWVec (F := F) n 0 m = rowWVec F n m := by funext i; simp [mixWVec, rowWVec]
        simpa only [h0] using hsym_m, by simp⟩
  | succ k ih =>
      let ihK := ih (by omega); let stK := ihK.1; let hextK := ihK.2.1; let idxK := ihK.2.2.1.choose
      have hidxK : stK.lines[idxK.val]'idxK.isLt = oracle.sym (mixWVec F n k m) r := ihK.2.2.1.choose_spec
      have hih_sz := ihK.2.2.2
      have hz1 : ∃ idx : Fin stK.lines.length, stK.lines[idx.val]'idx.isLt =
          .disjMul (uForm F n ⟨k, hk⟩ m) (oracle.sym (xsVec n ⟨k, hk⟩ 0 m) (r - 1))
            (uForm_xsVec_disj oracle ⟨k, hk⟩ 0 m (r - 1)) := by
        obtain ⟨idx, hidx⟩ := hzeros ⟨k, hk⟩ (r - 1) (by omega) (by omega)
        exact ⟨fMCState.castIdx hextK idx, by rw [fMCState.get_castIdx]; exact hidx⟩
      have hz2 : ∃ idx : Fin stK.lines.length, stK.lines[idx.val]'idx.isLt =
          .disjMul (uForm F n ⟨k, hk⟩ m) (oracle.sym (xsVec n ⟨k, hk⟩ 0 m) (n + 1))
            (uForm_xsVec_disj oracle ⟨k, hk⟩ 0 m (n + 1)) := by
        obtain ⟨idx, hidx⟩ := hzeros ⟨k, hk⟩ (n + 1) (by omega) le_rfl
        exact ⟨fMCState.castIdx hextK idx, by rw [fMCState.get_castIdx]; exact hidx⟩
      let res := advanceOneDegreeStep oracle m hm r hr_lo hr_hi k hk stK idxK hidxK hz1 hz2
      refine ⟨res.1, hextK.trans res.2.1, res.2.2.1, ?_⟩
      have hmul : (k + 1) * ((n + 3) * (25 * B + 185 * (n + 4))) =
          k * ((n + 3) * (25 * B + 185 * (n + 4))) + (n + 3) * (25 * B + 185 * (n + 4)) :=
        Nat.succ_mul _ _
      calc res.1.deriv.traceSize
          ≤ stK.deriv.traceSize + (n + 3) * (25 * B + 185 * (n + 4)) := res.2.2.2
        _ ≤ st.deriv.traceSize + k * ((n + 3) * (25 * B + 185 * (n + 4))) +
              (n + 3) * (25 * B + 185 * (n + 4)) := Nat.add_le_add_right hih_sz _
        _ = st.deriv.traceSize + (k + 1) * ((n + 3) * (25 * B + 185 * (n + 4))) := by rw [Nat.add_assoc, ← hmul]

private noncomputable def stepColumnM {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (m : Nat) (hm : m < n)
    (st : fMCState F (cnfToMLForms F (phpCNF n)))
    (hIH : ∀ d, m + 1 ≤ d → d ≤ n + 1 → ∃ idx : Fin st.lines.length,
      st.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n m) d) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st.Extends st' ∧
      (∀ d, m + 2 ≤ d → d ≤ n + 1 → ∃ idx : Fin st'.lines.length,
        st'.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n (m + 1)) d) ∧
      st'.deriv.traceSize ≤ st.deriv.traceSize + 80 * (n + 4) ^ 3 * (B + 16 * (n + 4)) } := by
  let el := elimRowsLoop oracle m hm st hIH (n + 1) le_rfl
  have hzeros : ∀ s : Fin (n + 1), ∀ e, m + 1 ≤ e → e ≤ n + 1 →
      ∃ idx : Fin el.1.lines.length, el.1.lines[idx.val]'idx.isLt =
        .disjMul (uForm F n s m) (oracle.sym (xsVec n s 0 m) e) (uForm_xsVec_disj oracle s 0 m e) :=
    fun s e he1 he2 => by
      have hz := el.2.2.1 s s.isLt e he1 he2
      have hxs : Function.update (fun i => wForm F n i m) s .zero = xsVec (F := F) n s 0 m := by
        funext i; by_cases hi : i = s <;> simp [xsVec, hi]
      rcases hz with ⟨idx, hidx⟩
      exact ⟨idx, by simpa only [hxs] using hidx⟩
  let rec degLoop : ∀ (d : Nat) (_hd : d ≤ n + 1),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // el.1.Extends st' ∧
        (∀ r, m + 2 ≤ r → r ≤ d → ∃ idx : Fin st'.lines.length,
          st'.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n (m + 1)) r) ∧
        st'.deriv.traceSize ≤ el.1.deriv.traceSize + d * ((n + 1) * ((n + 3) * (25 * B + 185 * (n + 4)))) }
    | 0, _ => ⟨el.1, fMCState.Extends.refl el.1, fun _ h1 h0 => by omega, by simp⟩
    | d + 1, hd => by
        let prev := degLoop d (by omega)
        by_cases hmr : m + 2 ≤ d + 1
        · have hsym_m : ∃ idx : Fin prev.1.lines.length,
              prev.1.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n m) (d + 1) := by
            obtain ⟨idx0, hidx0⟩ := hIH (d + 1) (by omega) hd
            exact ⟨fMCState.castIdx (el.2.1.trans prev.2.1) idx0, by rw [fMCState.get_castIdx]; exact hidx0⟩
          have hz_prev : ∀ s : Fin (n + 1), ∀ e, m + 1 ≤ e → e ≤ n + 1 →
              ∃ idx : Fin prev.1.lines.length, prev.1.lines[idx.val]'idx.isLt =
                .disjMul (uForm F n s m) (oracle.sym (xsVec n s 0 m) e)
                  (uForm_xsVec_disj oracle s 0 m e) := fun s e he1 he2 => by
            obtain ⟨idx0, hidx0⟩ := hzeros s e he1 he2
            exact ⟨fMCState.castIdx prev.2.1 idx0, by rw [fMCState.get_castIdx]; exact hidx0⟩
          let adv := advanceOneDegree oracle m hm (d + 1) hmr hd prev.1 hsym_m hz_prev (n + 1) le_rfl
          refine ⟨adv.1, prev.2.1.trans adv.2.1, ?_, ?_⟩
          · intro r hr1 hr2
            by_cases hrd : r = d + 1
            · subst hrd
              have hfin : mixWVec (F := F) n (n + 1) m = rowWVec F n (m + 1) := by
                funext i; simp [mixWVec, rowWVec, i.isLt]
              obtain ⟨idx, hidx⟩ := adv.2.2.1
              exact ⟨idx, by simpa only [hfin] using hidx⟩
            · obtain ⟨idx, hidx⟩ := prev.2.2.1 r hr1 (by omega)
              exact ⟨fMCState.castIdx adv.2.1 idx, by rw [fMCState.get_castIdx]; exact hidx⟩
          · have h1 := prev.2.2.2; have h2 := adv.2.2.2
            have hmul : (d + 1) * ((n + 1) * ((n + 3) * (25 * B + 185 * (n + 4)))) =
                d * ((n + 1) * ((n + 3) * (25 * B + 185 * (n + 4)))) +
                  (n + 1) * ((n + 3) * (25 * B + 185 * (n + 4))) := Nat.succ_mul _ _
            omega
        · refine ⟨prev.1, prev.2.1, fun r hr1 hr2 => prev.2.2.1 r hr1 (by omega),
            Nat.le_trans prev.2.2.2 (Nat.add_le_add_left
              (Nat.mul_le_mul_right ((n + 1) * ((n + 3) * (25 * B + 185 * (n + 4)))) (Nat.le_succ d)) _)⟩
  let res := degLoop (n + 1) le_rfl
  refine ⟨res.1, el.2.1.trans res.2.1, res.2.2.1, ?_⟩
  have h_el := el.2.2.2; have h_res := res.2.2.2
  have h1 : (n + 1) * (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2))) ≤
      50 * (n + 4) ^ 3 * (B + 16 * (n + 4)) := by
    calc (n + 1) * (n + 2) * (50 * (n + 2) * (B + 16 * (n + 2)))
        ≤ (n + 4) * (n + 4) * (50 * (n + 4) * (B + 16 * (n + 4))) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
            (Nat.mul_le_mul (Nat.mul_le_mul_left 50 (by omega)) (by omega))
      _ = 50 * (n + 4) ^ 3 * (B + 16 * (n + 4)) := by ring
  have h2 : (n + 1) * ((n + 1) * ((n + 3) * (25 * B + 185 * (n + 4)))) ≤
      25 * (n + 4) ^ 3 * (B + 16 * (n + 4)) := by
    have hc : 25 * B + 185 * (n + 4) ≤ 25 * (B + 16 * (n + 4)) := by omega
    calc (n + 1) * ((n + 1) * ((n + 3) * (25 * B + 185 * (n + 4))))
        ≤ (n + 4) * ((n + 4) * ((n + 4) * (25 * (B + 16 * (n + 4))))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hc))
      _ = 25 * (n + 4) ^ 3 * (B + 16 * (n + 4)) := by ring
  have h50 : ∀ A : Nat, 50 * A + 25 * A ≤ 80 * A := fun A => by omega
  have hcomb : 50 * (n + 4) ^ 3 * (B + 16 * (n + 4)) + 25 * (n + 4) ^ 3 * (B + 16 * (n + 4)) ≤
      80 * (n + 4) ^ 3 * (B + 16 * (n + 4)) := by
    simpa only [Nat.mul_assoc] using h50 ((n + 4) ^ 3 * (B + 16 * (n + 4)))
  omega

private noncomputable def columnsLoop {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (st0 : fMCState F (cnfToMLForms F (phpCNF n)))
    (h0 : ∀ d, 1 ≤ d → d ≤ n + 1 → ∃ idx : Fin st0.lines.length,
      st0.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n 0) d) :
    ∀ (m : Nat) (_hm : m ≤ n),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st0.Extends st' ∧
        (∀ d, m + 1 ≤ d → d ≤ n + 1 → ∃ idx : Fin st'.lines.length,
          st'.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n m) d) ∧
        st'.deriv.traceSize ≤ st0.deriv.traceSize + m * (80 * (n + 4) ^ 3 * (B + 16 * (n + 4))) }
  | 0, _ => ⟨st0, fMCState.Extends.refl st0, h0, by simp⟩
  | m + 1, hm => by
      let prev := columnsLoop oracle st0 h0 m (by omega); let step := stepColumnM oracle m hm prev.1 prev.2.2.1
      refine ⟨step.1, prev.2.1.trans step.2.1, step.2.2.1, ?_⟩
      have h1 := prev.2.2.2; have h2 := step.2.2.2
      have hmul : (m + 1) * (80 * (n + 4) ^ 3 * (B + 16 * (n + 4))) =
          m * (80 * (n + 4) ^ 3 * (B + 16 * (n + 4))) + 80 * (n + 4) ^ 3 * (B + 16 * (n + 4)) :=
        Nat.succ_mul _ _
      omega

private def finVec (F : Type) [CommRing F] (n k : Nat) : Fin (n + 1) → SynMultilinearForm F ((n + 1) * n) :=
  fun i => if i.val < k then .one else wForm F n i n

private theorem finVec_row {F : Type} [CommRing F] (n k : Nat) :
    ∀ i, (finVec (F := F) n k i).vars ⊆ rowVars n i := fun i => by
  dsimp only [finVec]; split_ifs
  · simp [SynMultilinearForm.vars_one]
  · exact wForm_vars F n i n

private theorem finVec_size {F : Type} [CommRing F] (n k : Nat) :
    ∀ i, (finVec (F := F) n k i).size ≤ 16 * (n + 2) := fun i => by
  dsimp only [finVec]; split_ifs
  · rw [SynMultilinearForm.size_one]; omega
  · exact le_trans (wForm_size_le F n i n le_rfl) (by omega)

private noncomputable def totalityFinishStep {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (k : Nat) (hk : k < n + 1)
    (stK : fMCState F (cnfToMLForms F (phpCNF n))) (idxK : Fin stK.lines.length)
    (hidxK : stK.lines[idxK.val]'idxK.isLt = oracle.sym (finVec F n k) (n + 1)) :
    { st' : fMCState F (cnfToMLForms F (phpCNF n)) // stK.Extends st' ∧
      (∃ idx : Fin st'.lines.length, st'.lines[idx.val]'idx.isLt = oracle.sym (finVec F n (k + 1)) (n + 1)) ∧
      st'.deriv.traceSize ≤ stK.deriv.traceSize + (8 * B + 30 * (n + 4)) } := by
  let s : Fin (n + 1) := ⟨k, hk⟩
  let ax := phpAxiomLine stK (phpTotalityClause n s) (phpTotalityClause_mem_phpCNF n s)
  let tot := uSegTotalityProof F n s
  let rU := fMC_eqRewrite ax.1 ax.2.2.choose _ (uForm F n s n) ax.2.2.choose_spec.1 tot.1
  let xs' := Function.update (finVec (F := F) n k) s (.zero : SynMultilinearForm F ((n + 1) * n))
  have hzero_s : xs' s = .zero := Function.update_self s _ _
  have hrow' : ∀ i, (xs' i).vars ⊆ rowVars n i := fun i => by
    by_cases hi : i = s <;> simp [xs', hi, finVec_row]
  have hsz' : ∀ i, (xs' i).size ≤ 16 * (n + 2) := fun i => by
    by_cases hi : i = s
    · subst hi; rw [hzero_s, SynMultilinearForm.size_zero]; omega
    · simp only [xs', Function.update_of_ne hi]; exact finVec_size n k i
  have hupd0 : Function.update xs' s (wForm F n s n) = finVec F n k := by
    funext i; by_cases hi : i = s
    · subst hi; simp [xs', finVec, s]
    · simp [xs', hi]
  have hupd1 : Function.update xs' s .one = finVec F n (k + 1) := by
    funext i; by_cases hi : i = s
    · subst hi; simp [xs', finVec, s]
    · have hne : i.val ≠ k := fun h => hi (Fin.ext h)
      have hiff : i.val < k + 1 ↔ i.val < k := by omega
      by_cases hik : i.val < k <;> simp [xs', finVec, hi, hik, hiff]
  have hex := oracle.sym_row_extract xs' s hzero_s hrow' hsz' n le_rfl; let c := Classical.choose hex
  have hA0 := Classical.choose_spec hex (wForm F n s n) (wForm_vars F n s n)
    (le_trans (wForm_size_le F n s n le_rfl) (by omega))
  have hB0 := Classical.choose_spec hex .one (by simp [SynMultilinearForm.vars_one])
    (by rw [SynMultilinearForm.size_one]; omega)
  let wAdd := oneEqWAddUProof F n s n
  let swap := symSwapOneRowProof oracle xs' s hzero_s hrow' n c
    (wForm F n s n) .one (uForm F n s n)
    (wForm_vars F n s n) (by simp [SynMultilinearForm.vars_one]) (uForm_vars F n s n)
    (Classical.choose hA0) (Classical.choose hB0) wAdd.1
  let K := SynMultilinearForm.add (oracle.sym xs' n) (.smul c (oracle.sym xs' (n + 1)))
  have huK : Disjoint (uForm F n s n).vars K.vars := symK_disj oracle xs' s hzero_s hrow' n c (uForm_vars F n s n)
  let rM := fMC_disjMul rU.1 rU.2.2.choose (uForm F n s n) K rU.2.2.choose_spec.1 huK
  let idxK_in_M := fMCState.castIdx (ax.2.1.trans (rU.2.1.trans rM.2.1)) idxK
  have hKM : rM.1.lines[idxK_in_M.val]'idxK_in_M.isLt = oracle.sym (finVec F n k) (n + 1) := by
    rw [fMCState.get_castIdx]; exact hidxK
  let eqSwap : SynMLEqProof F (oracle.sym (finVec F n (k + 1)) (n + 1))
      (.add (oracle.sym (finVec F n k) (n + 1)) (.disjMul (uForm F n s n) K huK)) :=
    swap.1.castEq (by rw [hupd1]) (by rw [hupd0])
  let addRes := fMC_add_rewrite rM.1 idxK_in_M rM.2.2.choose
    (oracle.sym (finVec F n k) (n + 1)) (.disjMul (uForm F n s n) K huK)
    (oracle.sym (finVec F n (k + 1)) (n + 1)) hKM rM.2.2.choose_spec.1 eqSwap
  refine ⟨addRes.1, ax.2.1.trans (rU.2.1.trans (rM.2.1.trans addRes.2.1)),
    ⟨addRes.2.2.choose, addRes.2.2.choose_spec.1⟩, ?_⟩
  have h_ax : ax.1.deriv.traceSize ≤ stK.deriv.traceSize + 5 * n + 2 := by
    simpa [phpTotalityClause] using ax.2.2.choose_spec.2
  have hu_sz : (uForm F n s n).size ≤ 5 * n + 1 := uForm_size_le n s n le_rfl
  have hsym_n := oracle.sym_size_le xs' n (Nat.le_succ n) hsz'
  have hsym_np1 := oracle.sym_size_le xs' (n + 1) le_rfl hsz'
  have hK_sz : K.size ≤ 2 * B + 2 := by
    dsimp only [K]; rw [SynMultilinearForm.size_add, SynMultilinearForm.size_smul]; omega
  have huK_sz : (SynMultilinearForm.disjMul (uForm F n s n) K huK).size ≤ 2 * B + 5 * n + 4 := by
    rw [SynMultilinearForm.size_disjMul]; omega
  have hrU : rU.1.deriv.traceSize ≤ ax.1.deriv.traceSize + 11 * n + 7 :=
    calc rU.1.deriv.traceSize
        ≤ ax.1.deriv.traceSize + (uForm F n s n).size + tot.1.size := rU.2.2.choose_spec.2
      _ ≤ ax.1.deriv.traceSize + (5 * n + 1) + (6 * n + 6) :=
          Nat.add_le_add (Nat.add_le_add_left hu_sz _) tot.2
      _ = ax.1.deriv.traceSize + 11 * n + 7 := by ring
  have hrM : rM.1.deriv.traceSize ≤ rU.1.deriv.traceSize + 2 * B + 5 * n + 5 :=
    calc rM.1.deriv.traceSize
        ≤ rU.1.deriv.traceSize + (uForm F n s n).size + K.size + 2 := rM.2.2.choose_spec.2
      _ ≤ rU.1.deriv.traceSize + (5 * n + 1) + (2 * B + 2) + 2 :=
          Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_left hu_sz _) hK_sz) 2
      _ = rU.1.deriv.traceSize + 2 * B + 5 * n + 5 := by ring
  have heqSw_sz : eqSwap.size ≤ 2 * B + 45 := by
    dsimp only [eqSwap]; rw [SynMLEqProof.size_castEq]
    have h1 := Classical.choose_spec hA0; have h2 := Classical.choose_spec hB0
    have h3 := wAdd.2; have hsw := swap.2; omega
  have hf0 := oracle.sym_size_le (finVec F n k) (n + 1) le_rfl (finVec_size n k)
  have hf1 := oracle.sym_size_le (finVec F n (k + 1)) (n + 1) le_rfl (finVec_size n (k + 1))
  have hadd : addRes.1.deriv.traceSize ≤ rM.1.deriv.traceSize + 6 * B + 5 * n + 74 := by
    calc addRes.1.deriv.traceSize
        ≤ rM.1.deriv.traceSize + ((oracle.sym (finVec F n k) (n + 1)).size +
            (SynMultilinearForm.disjMul (uForm F n s n) K huK).size +
            (oracle.sym (finVec F n (k + 1)) (n + 1)).size + eqSwap.size + 25) :=
          addRes.2.2.choose_spec.2
      _ ≤ rM.1.deriv.traceSize + (B + (2 * B + 5 * n + 4) + B + (2 * B + 45) + 25) :=
          Nat.add_le_add_left
            (Nat.add_le_add_right
              (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hf0 huK_sz) hf1) heqSw_sz) 25) _
      _ = rM.1.deriv.traceSize + 6 * B + 5 * n + 74 := by ring
  omega

private noncomputable def totalityFinishLoop {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) (st0 : fMCState F (cnfToMLForms F (phpCNF n)))
    (h0 : ∃ idx : Fin st0.lines.length, st0.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n n) (n + 1)) :
    ∀ (k : Nat) (_hk : k ≤ n + 1),
      { st' : fMCState F (cnfToMLForms F (phpCNF n)) // st0.Extends st' ∧
        (∃ idx : Fin st'.lines.length, st'.lines[idx.val]'idx.isLt = oracle.sym (finVec F n k) (n + 1)) ∧
        st'.deriv.traceSize ≤ st0.deriv.traceSize + k * (8 * B + 30 * (n + 4)) } := by
  intro k hk; induction k with
  | zero =>
      exact ⟨st0, fMCState.Extends.refl st0, by
        have hf : finVec (F := F) n 0 = rowWVec F n n := by funext i; simp [finVec, rowWVec]
        simpa only [hf] using h0, by simp⟩
  | succ k ih =>
      let ihK := ih (by omega)
      let stp := totalityFinishStep oracle k hk ihK.1 ihK.2.2.1.choose ihK.2.2.1.choose_spec
      refine ⟨stp.1, ihK.2.1.trans stp.2.1, stp.2.2.1, ?_⟩
      have hmul : (k + 1) * (8 * B + 30 * (n + 4)) =
          k * (8 * B + 30 * (n + 4)) + (8 * B + 30 * (n + 4)) := Nat.succ_mul _ _
      exact le_trans stp.2.2.2 (le_trans (Nat.add_le_add_right ihK.2.2.2 _)
        (le_of_eq (by rw [Nat.add_assoc, ← hmul])))

/-- Generic extension-free `fMC_F` refutation of `phpCNF n` from any `SymOracle F n B`. -/
noncomputable def php_refute_from_oracle {F : Type} [CommRing F] {n B : Nat}
    (oracle : SymOracle F n B) :
    { π : fMCProof F (cnfToMLForms F (phpCNF n)) //
      π.size ≤ 2000 * (n + 4) ^ 4 * (B + n + 4) } := by
  let st0 := (fMCState.empty (cnfToMLForms F (phpCNF n))).snoc .zeroLine
  let zeroIdx := (fMCState.empty (cnfToMLForms F (phpCNF n))).lastIdx .zeroLine
  have hzero : st0.lines[zeroIdx.val]'zeroIdx.isLt = .zero := fMCState.get_lastIdx _ _
  have hst0_sz : st0.deriv.traceSize = 2 := by
    simp [st0, fMCState.empty, fMCDerivation.traceSize, fMCStep.stepSize, fMCStep.formula]
  let init := initPhase0Loop oracle st0 zeroIdx hzero (n + 1) le_rfl
  let cols := columnsLoop oracle init.1 init.2.2.1 n le_rfl
  have hcol_n : ∃ idx : Fin cols.1.lines.length,
      cols.1.lines[idx.val]'idx.isLt = oracle.sym (rowWVec F n n) (n + 1) :=
    cols.2.2.1 (n + 1) le_rfl le_rfl
  let fin := totalityFinishLoop oracle cols.1 hcol_n (n + 1) le_rfl
  have hfin1 : finVec (F := F) n (n + 1) = fun _ => .one := by funext i; simp [finVec, i.isLt]
  let idxF := fin.2.2.1.choose; have hidxF_raw := fin.2.2.1.choose_spec
  have hidxF : fin.1.lines[idxF.val]'idxF.isLt = oracle.sym (fun _ => .one) (n + 1) := by
    rw [← hfin1]; exact hidxF_raw
  let pAll1 := Classical.choose oracle.sym_all_one; have hpAll1 := Classical.choose_spec oracle.sym_all_one
  let eqEnd := pAll1.castEq hidxF.symm rfl
  refine ⟨fin.1.toProof idxF eqEnd, ?_⟩
  rw [fMCState.size_toProof]
  have heq_sz : eqEnd.size ≤ B := by dsimp only [eqEnd]; erw [SynMLEqProof.size_castEq]; exact hpAll1
  have h_init := init.2.2.2; have h_cols := cols.2.2.2; have h_fin := fin.2.2.2
  have hpow2 : 1 ≤ (n + 4) ^ 2 := Nat.one_le_pow 2 (n + 4) (by omega)
  have hpow3 : 1 ≤ (n + 4) ^ 3 := Nat.one_le_pow 3 (n + 4) (by omega)
  have h1 : 2 + (n + 1) * (4 * B + 2 * n * B + 120 * (n + 2)) ≤ 130 * (n + 4) ^ 4 * (B + n + 4) := by
    let S := (n + 4) * (B + n + 4)
    have hS : S = (n + 4) * (B + n + 4) := rfl
    have h4S : 4 ≤ S := Nat.le_trans (by omega : 4 ≤ 4 * 4) (Nat.mul_le_mul (by omega) (by omega))
    have ha : 4 * B + 2 * n * B ≤ 2 * S := by nlinarith [hS]
    have hb : 120 * (n + 2) ≤ 120 * S := Nat.mul_le_mul_left 120 (by nlinarith [hS])
    have hc : (n + 1) * (4 * B + 2 * n * B + 120 * (n + 2)) ≤ 122 * ((n + 4) * S) := by nlinarith [hS]
    have h4nS : 4 ≤ (n + 4) * S := le_trans h4S (Nat.le_mul_of_pos_left S (by omega))
    calc 2 + (n + 1) * (4 * B + 2 * n * B + 120 * (n + 2))
        ≤ 130 * ((n + 4) * S) := by omega
      _ ≤ 130 * ((n + 4) ^ 2 * ((n + 4) * S)) := Nat.mul_le_mul_left 130 (Nat.le_mul_of_pos_left _ hpow2)
      _ = 130 * (n + 4) ^ 4 * (B + n + 4) := by dsimp only [S]; ring
  have h2 : n * (80 * (n + 4) ^ 3 * (B + 16 * (n + 4))) ≤ 1280 * (n + 4) ^ 4 * (B + n + 4) := by
    calc n * (80 * (n + 4) ^ 3 * (B + 16 * (n + 4)))
        ≤ (n + 4) * (80 * (n + 4) ^ 3 * (16 * (B + n + 4))) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))
      _ = 1280 * (n + 4) ^ 4 * (B + n + 4) := by ring
  have h3 : (n + 1) * (8 * B + 30 * (n + 4)) + B + 2 ≤ 100 * (n + 4) ^ 4 * (B + n + 4) := by
    have hA : (n + 1) * (8 * B + 30 * (n + 4)) ≤ 30 * ((n + 4) * (B + n + 4)) := by nlinarith
    have hB : B + 2 ≤ (n + 4) * (B + n + 4) := by nlinarith
    calc (n + 1) * (8 * B + 30 * (n + 4)) + B + 2
        ≤ 100 * ((n + 4) ^ 3 * ((n + 4) * (B + n + 4))) :=
          Nat.le_trans (by omega) (Nat.mul_le_mul (by omega : 31 ≤ 100) (Nat.le_mul_of_pos_left _ hpow3))
      _ = 100 * (n + 4) ^ 4 * (B + n + 4) := by ring
  have hfin_tot : fin.1.deriv.traceSize + eqEnd.size + 2 ≤
      130 * (n + 4) ^ 4 * (B + n + 4) + 1280 * (n + 4) ^ 4 * (B + n + 4) + 100 * (n + 4) ^ 4 * (B + n + 4) := by
    omega
  have hlin : ∀ A : Nat, 130 * A + 1280 * A + 100 * A ≤ 2000 * A := fun A => by omega
  exact le_trans hfin_tot (by simpa only [Nat.mul_assoc] using hlin ((n + 4) ^ 4 * (B + n + 4)))


end PNP.RazTzameretMultilinearPHPCore
