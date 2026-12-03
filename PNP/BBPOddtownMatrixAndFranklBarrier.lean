/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBPCombinatorialTautologiesCore
import PNP.HardMatrixIdentitiesIPSAndLA
import PNP.MatrixProofComplexityAtlas
import PNP.BonetPitassiRazFregeBarrier
import PNP.RenamingAndTreeSubstitutionFregeCore

/-!
# Bonet–Buss–Pitassi (1995): Oddtown, Matrix Identities, `NC²` Barrier, and Frankl's Theorem

Bonet, Buss, and Pitassi, *Are There Hard Examples for Frege Systems?* (Feasible Mathematics II,
Birkhäuser, 1995, pp. 30–56, `doi:10.1007/978-1-4612-2566-9_3`), analyze candidate hard
tautologies for propositional Frege systems and distinguish purely combinatorial principles
(Bondy, Sperner, Kruskal–Katona, Local LYM — handled in `BBPBondyAndKruskalKatonaFregeUB`) from
linear-algebraic and VC-dimension principles:

* the **Oddtown theorem** (`n + 1` odd subsets of `Fin n` with pairwise even intersection over `𝔽₂`),
* **matrix-inverse identities** (`AB = I → BA = I` and rectangular `A_{(n+1)×n} B_{n×(n+1)} = I_{n+1}`),
* **Frankl's set-trace / Vapnik–Chervonenkis dimension principle** (`franklVC_CNF n k`).

This module establishes six constructive results covering the full BBP linear-algebraic and
Frankl barrier landscape:

1. **Polynomial `ER` / `EF` Proofs of Oddtown (`Section 1`):** Every variable renaming yields a
   zero-extension `ERReduction (mapCNF f G) G` (`renamingERReduction`) of size `G.length`. Pulling
   back `erRefuteRectMatInv n` along `oddtownVarMap n` (`B := Aᵀ`) gives explicit `O(n⁴)`
   `ERProof (oddtownCNF n)` (`er_refutes_oddtown_poly`) and polynomial-size `EFProof (oddtownCNF n)`
   (`extendedFrege_refutes_oddtown_poly`).
2. **Unconditional Exponential `AC⁰`-Frege and `DAGRes` Lower Bounds for Oddtown (`Section 2`):**
   `rectPhpSubst n` factors through `oddtownVarMap n` (`rectPhpSubst_oddToGen`), giving depth-`2`
   derivations of every substituted Oddtown clause from `fOntoPhpCNF n` (`oddtownHypsDerived`) and
   unconditional exponential lower bounds for depth-`d` `AC⁰`-Frege and `DAGRes`
   (`ac0Frege_oddtown_exponential_lower_bound`, `dagRes_oddtown_exponential_lower_bound`).
3. **Exact `IPS_{𝔽₂}` Certificate Renaming (`Section 3`):** Algebraic circuits and `IPSProof`s
   transport along variable renamings (`ipsRename`) preserving size, depth, and formal degree,
   yielding `O(log² n)`-depth, `O(n⁵)`-size `IPSProof (ZMod 2)` refutations of `oddtownCNF n`
   (`ips_refutes_oddtown_poly`).
4. **Quasipolynomial `NC²` Determinant Formula Unwinding (`Section 4`):** Fan-in-2 De Morgan
   circuits `BoolNC2Circuit V` unwind directly into propositional formulas `PForm` of size
   `≤ 8 * 2 ^ C.depth` (`boolNC2ToPForm_spec`). Applied to `detF2_in_NC2`, this yields explicit
   `2 ^ (30 * (log₂ (n + 2) + 1)² + 3)`-size propositional formulas computing `det_{𝔽₂}(A)`
   (`detF2_quasipoly_pform`).
5. **Depth-`D` Extension Unwinding & `NC²`-Provability Barrier (`Section 5`):** Any Extended Frege
   proof `PEFDeriv hyps goal` whose extension definitions have dependency depth `≤ D` and formula
   size `≤ S` (`1 ≤ S`) unwinds constructively into an extension-free `GenFregeDeriv stdPFormRules`
   proof of size `≤ bbpIffReflSchema.treeSize * π.proof.proofSize * S ^ D`
   (`pefUnwind_to_genFrege`), and for `hyps = []` into a tree-like Hilbert proof `FDeriv [] goal`
   (`pefUnwind_to_fDeriv`). Consequently, any tautology family with polynomial-size `O(log² n)`-depth
   `PEFDeriv` proofs (the `NC²`-Frege regime) admits `2^{O(log² n)}`-size unrestricted Frege proofs
   (`nc2_pef_no_exp_ef_frege_separation`), formally ruling out an exponential `EF` vs. `Frege`
   separation from `NC²`-provable matrix identities, alongside `matInv_frege_compiles_to_nc1_frege`
   and the Bonet–Pitassi–Raz non-interpolation barriers.
6. **Frankl's Set-Trace / `VC`-Dimension Candidate (`Section 6`):** Explicit depth-`1` `PKT`
   (`O(n)` steps) and polynomial-size `FregeRefutation` upper bounds for the `k = 1` Frankl instance
   `franklVC_CNF n 1` (`tc0Frege_proves_frankl_vc1_poly`, `frege_proves_frankl_vc1_poly`), together
   with the formal open-frontier statements `OddtownFregeOpenFrontier` and `FranklFregeOpenFrontier`
   (honestly recording that polynomial-size Frege proofs for Oddtown and general-`k` Frankl remain
   open).
-/

namespace PNP.BBPOddtownMatrixAndFranklBarrier

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word RawLit
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause liftFormula
open PNP.ExtendedAndSubstitutionFrege
open PNP.RenamingAndTreeSubstitutionFregeCore
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.AC02FregeWRPBarrier
open PNP.AC0FregeTseitinCore
open PNP.TreeCPCommunicationCore
open PNP.IdealProofSystem
open PNP.BerkowitzNC2Determinant
open PNP.HardMatrixIdentitiesIPS
open PNP.HardMatrixIdentitiesF2IPS
open PNP.HardMatrixIdentitiesERCore
open PNP.HardMatrixIdentitiesER
open PNP.HardMatrixIdentitiesIPSAndLA
open PNP.MatrixProofComplexityAtlas
open PNP.BonetPitassiRazFregeBarrier
open PNP.TC0Frege
open PNP.BBPCombinatorialTautologies

/-! ## Section 1: Zero-Extension Renaming Reductions & Polynomial `ER` / `EF` Proofs of Oddtown -/

/-- Axiom buffer for `renamingERReduction f G`: every clause of `liftCNF 0 (mapCNF f G)` pushed as a
`DAGRes` axiom of the extension-free formula `erExtendedCNF (mapCNF f G) []`. -/
noncomputable def renamingPush {n₁ n₂ : Nat} (f : Fin n₂ → Fin n₁) (G : CNF n₂) :=
  dagPushAxList (DAGResBuilder.empty (erExtendedCNF (mapCNF f G) ([] : List (ERExtDef (n₁ + 0)))))
    (liftCNF 0 (mapCNF f G)) (fun _ hc => List.mem_append_left _ hc)

/-- Renaming a clause along `f` and lifting by `0` extension variables equals renaming along
`Fin.castAdd 0 ∘ f`. -/
theorem mapClauseVar_castAdd_eq {n₁ n₂ : Nat} (f : Fin n₂ → Fin n₁) (c : Clause n₂) :
    mapClauseVar (fun v => Fin.castAdd 0 (f v)) c = liftClause 0 (mapClause f c) := by
  simp only [mapClauseVar, liftClause, mapClause, List.map_map]; rfl

/-- Every renamed clause of `G` occurs in the axiom buffer `renamingPush f G`. -/
theorem renamingPush_has {n₁ n₂ : Nat} (f : Fin n₂ → Fin n₁) (G : CNF n₂) (c : Clause n₂)
    (hc : c ∈ G) :
    ∃ idx, (renamingPush f G).1.1.HasClause idx (mapClauseVar (fun v => Fin.castAdd 0 (f v)) c) := by
  have hmap := (renamingPush f G).2.2.2.1
  have hhas := (renamingPush f G).2.2.2.2
  have hc' : liftClause 0 (mapClause f c) ∈ (renamingPush f G).1.2.map Prod.snd := by
    rw [hmap]; exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨c, hc, rfl⟩, rfl⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hc'
  refine ⟨q.1, ?_⟩
  rw [mapClauseVar_castAdd_eq, ← hqe]; exact hhas q hq

/-- **Zero-Extension Renaming Reduction (`renamingERReduction`):** for every variable renaming
`f : Fin n₂ → Fin n₁`, `mapCNF f G` derives every renamed clause of `G` by axiom steps alone,
yielding an `ERReduction (mapCNF f G) G` with zero extension variables. -/
noncomputable def renamingERReduction {n₁ n₂ : Nat} (f : Fin n₂ → Fin n₁) (G : CNF n₂) :
    ERReduction (mapCNF f G) G where
  extCount := 0
  extDefs := []
  extLen := rfl
  extValid := rfl
  varMap := fun v => Fin.castAdd 0 (f v)
  builder := (renamingPush f G).1.1
  clausesDerived := fun c hc =>
    ⟨Classical.choose (renamingPush_has f G c hc), Classical.choose_spec (renamingPush_has f G c hc)⟩

/-- The renaming reduction has size equal to the clause count of `G`. -/
theorem renamingERReduction_size {n₁ n₂ : Nat} (f : Fin n₂ → Fin n₁) (G : CNF n₂) :
    (renamingERReduction f G).size = G.length := by
  have h := (renamingPush f G).2.1
  simp only [DAGResBuilder.empty, List.length_nil, Nat.zero_add, liftCNF, mapCNF, List.length_map] at h
  simp only [ERReduction.size, renamingERReduction, Nat.zero_add]; exact h

/-- Transporting an `ERProof` along an equality of CNFs preserves its size. -/
theorem erProof_size_cast {n : Nat} {F F' : CNF n} (h : F = F') (π : ERProof F) :
    (h ▸ π).size = π.size := by
  subst h; rfl

/-- **Polynomial Extended Resolution Refutation of Oddtown (`er_refutes_oddtown_poly`):**
`oddtownCNF n` admits an `ERProof` of size `≤ (n + 1)² (8n + 2) + rectERConst · (n + 2)⁴`,
obtained by pulling back `erRefuteRectMatInv n` along `renamingERReduction (oddtownVarMap n)`. -/
theorem er_refutes_oddtown_poly (n : Nat) :
    ∃ π : ERProof (oddtownCNF n),
      π.size ≤ ((n + 1) * (n + 1)) * (8 * n + 2) + rectERConst * (n + 2) ^ 4 := by
  obtain ⟨π', hπ'⟩ := (renamingERReduction (oddtownVarMap n) (rectMatInvF2CNF n)).pullback
    (erRefuteRectMatInv n).1
  have hE := mapCNF_rectMatInv_eq_oddtown n
  have hlen : (rectMatInvF2CNF n).length = ((n + 1) * (n + 1)) * (8 * n + 2) :=
    (genMatInvF2CNF_len_width (n + 1) n).1
  refine ⟨hE ▸ π', ?_⟩
  rw [erProof_size_cast hE, hπ', renamingERReduction_size, hlen]
  exact Nat.add_le_add_left (erRefuteRectMatInv n).2 _

/-- Polynomial bounds `(n + 1)² (8n + 2) ≤ 8 (n + 2)⁴` (clause count) and
`oddtownNumVars n ≤ 2 (n + 2)⁴` (variable count) for `oddtownCNF n`. -/
theorem oddtown_poly_aux (n : Nat) :
    ((n + 1) * (n + 1)) * (8 * n + 2) ≤ 8 * (n + 2) ^ 4 ∧ oddtownNumVars n ≤ 2 * (n + 2) ^ 4 := by
  have h1 : n + 1 ≤ n + 2 := by omega
  have h3 : 1 ≤ n + 2 := by omega
  have hp34 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right h3 (by omega)
  have hp24 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right h3 (by omega)
  have hA : ((n + 1) * (n + 1)) * (8 * n + 2) ≤ 8 * (n + 2) ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) (by omega : 8 * n + 2 ≤ 8 * (n + 2))).trans_eq (by ring)
  have hB : (n + 1) * n ≤ (n + 2) ^ 2 := (Nat.mul_le_mul h1 (by omega : n ≤ n + 2)).trans_eq (by ring)
  have hC : ((n + 1) * (n + 1)) * (n + 1) ≤ (n + 2) ^ 3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h1).trans_eq (by ring)
  refine ⟨hA.trans (Nat.mul_le_mul_left 8 hp34), ?_⟩
  dsimp only [oddtownNumVars]; omega

/-- **Polynomial Extended Frege Proofs of Oddtown (`extendedFrege_refutes_oddtown_poly`):**
there exist constants `C, k` such that every `oddtownCNF n` admits an `EFProof` with step count and
symbol size both `≤ C · (n + 2) ^ k`. -/
theorem extendedFrege_refutes_oddtown_poly :
    ∃ C k : Nat, ∀ n : Nat, ∃ π : EFProof (oddtownCNF n),
      π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k :=
  efProof_of_erProof_poly oddtownNumVars oddtownCNF id (rectERConst + 8) 8 2 4
    (fun x => (oddtownCNF_len_width x).2)
    (fun x => by rw [(oddtownCNF_len_width x).1]; exact (oddtown_poly_aux x).1)
    (fun x => (oddtown_poly_aux x).2)
    (fun x => by
      obtain ⟨π, hπ⟩ := er_refutes_oddtown_poly x
      refine ⟨π, hπ.trans ?_⟩
      show _ ≤ (rectERConst + 8) * (x + 2) ^ 4
      have := (oddtown_poly_aux x).1; rw [Nat.add_mul rectERConst 8]; omega)

/-! ## Section 2: Unconditional Exponential `AC⁰`-Frege and `DAGRes` Lower Bounds for Oddtown -/

/-- Index embedding of Oddtown variables into the rectangular matrix-inverse layout: the `A`-block
stays in place and the running-XOR block shifts past the `B`-block. -/
def oddToGen (n : Nat) (w : Fin (oddtownNumVars n)) : Fin (genMatInvVars (n + 1) n) :=
  if h : w.val < (n + 1) * n then ⟨w.val, by dsimp only [genMatInvVars]; omega⟩
  else ⟨w.val + n * (n + 1), by
    have := w.isLt; dsimp only [oddtownNumVars] at this; dsimp only [genMatInvVars]; omega⟩

/-- `oddToGen` sends `oddVarA i k` to `genVarA i k`. -/
theorem oddToGen_varA (n : Nat) (i : Fin (n + 1)) (k : Fin n) :
    oddToGen n (oddVarA i k) = genVarA i k := by
  have h : (oddVarA i k).val < (n + 1) * n := (rectFlat i k).isLt
  unfold oddToGen; simp only [h, ↓reduceDIte]; rfl

/-- `oddToGen` sends `oddVarS i j r` to `genVarS i j r`. -/
theorem oddToGen_varS (n : Nat) (i j : Fin (n + 1)) (r : Fin (n + 1)) :
    oddToGen n (oddVarS i j r) = genVarS i j r := by
  have h : ¬ (oddVarS i j r).val < (n + 1) * n := by simp only [oddVarS]; omega
  unfold oddToGen; simp only [h, ↓reduceDIte]; apply Fin.ext; simp only [oddVarS, genVarS]; omega

/-- **Factorization of `rectPhpSubst` through `oddtownVarMap` (`rectPhpSubst_oddToGen`):**
since `rectPhpSubst n` maps both `A_{j, k}` and `B_{k, j}` to `x_{j, k}`, composing with
`oddtownVarMap n` and `oddToGen n` leaves the substitution unchanged. -/
theorem rectPhpSubst_oddToGen (n : Nat) (v : Fin (genMatInvVars (n + 1) n)) :
    rectPhpSubst n (oddToGen n (oddtownVarMap n v)) = rectPhpSubst n v := by
  rcases hv : decodeGenMatInvVar v with ⟨i, k⟩ | ⟨k, j⟩ | ⟨i, j, r⟩
  · have hf : oddtownVarMap n v = oddVarA i k := by simp only [oddtownVarMap, hv]
    have hr : rectPhpSubst n v = .var (phpVar n i k) := by simp only [rectPhpSubst, hv]
    rw [hf, oddToGen_varA, rectPhpSubst_varA, hr]
  · have hf : oddtownVarMap n v = oddVarA j k := by simp only [oddtownVarMap, hv]
    have hr : rectPhpSubst n v = .var (phpVar n j k) := by simp only [rectPhpSubst, hv]
    rw [hf, oddToGen_varA, rectPhpSubst_varA, hr]
  · have hf : oddtownVarMap n v = oddVarS i j r := by simp only [oddtownVarMap, hv]
    rw [hf, oddToGen_varS, rectPhpSubst_varS]; simp only [rectPhpSubst, hv]

/-- Substituting the Oddtown pigeonhole embedding into a renamed clause agrees with substituting
`rectPhpSubst n` into the original rectangular matrix-inverse clause. -/
theorem substAC02_oddtown_clause (n : Nat) (c : Clause (genMatInvVars (n + 1) n)) :
    substAC02 (fun w => rectPhpSubst n (oddToGen n w)) (clauseToAC02 (mapClause (oddtownVarMap n) c)) =
      substAC02 (rectPhpSubst n) (clauseToAC02 c) := by
  rw [substAC02_clauseToAC02, substAC02_clauseToAC02]; congr 1
  simp only [mapClause, List.map_map]; apply List.map_congr_left; intro l _
  simp only [Function.comp_apply, substLit, mapLit, rectPhpSubst_oddToGen]

/-- Transport a bounded `AC⁰`-Frege hypothesis derivation along an equality of target formulas. -/
def castAC0Hyp {m d B : Nat} {cnf' : CNF m} {F G : AC02Formula m} (h : F = G)
    (x : { πc : AC0FregeDerivation cnf' d ⟨[], [F]⟩ // πc.symbolSize ≤ B }) :
    { πc : AC0FregeDerivation cnf' d ⟨[], [G]⟩ // πc.symbolSize ≤ B } :=
  h ▸ x

/-- **Depth-`2` Derivations of Substituted Oddtown Clauses (`oddtownHypsDerived`):** every clause
of `oddtownCNF n`, under the pigeonhole substitution, is derivable from `fOntoPhpCNF n` in depth `2`
and symbol size `≤ (15 (n + 1) + 30)(12 (n + 1) + 40) + 1`. -/
noncomputable def oddtownHypsDerived (n : Nat) (c : Clause (oddtownNumVars n)) (hc : c ∈ oddtownCNF n) :
    { πc : AC0FregeDerivation (fOntoPhpCNF n) 2
        ⟨[], [substAC02 (fun w => rectPhpSubst n (oddToGen n w)) (clauseToAC02 c)]⟩ //
      πc.symbolSize ≤ (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1 } :=
  let h : ∃ c₀, c₀ ∈ rectMatInvF2CNF n ∧ mapClause (oddtownVarMap n) c₀ = c := by
    rw [← mapCNF_rectMatInv_eq_oddtown n] at hc; exact List.mem_map.mp hc
  let c₀ := Classical.choose h
  have hc₀ := Classical.choose_spec h
  castAC0Hyp (by rw [← substAC02_oddtown_clause n c₀, hc₀.2])
    (rectMatInv_hyps_derived n c₀ hc₀.1)

/-- The hypothesis-derivation size bound `max (n + 2) B` is at most `1024 (n + 2)²`. -/
theorem oddtown_pullback_factor_le (n : Nat) :
    max (n + 2) ((15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1) ≤ 1024 * (n + 2) ^ 2 := by
  have h1 : 15 * (n + 1) + 31 ≤ 32 * (n + 2) := by omega
  have h2 : 12 * (n + 1) + 40 ≤ 32 * (n + 2) := by omega
  have hmul := Nat.mul_le_mul h1 h2
  have hadd : (15 * (n + 1) + 31) * (12 * (n + 1) + 40) =
      (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + (12 * (n + 1) + 40) := by ring
  have hrew : 32 * (n + 2) * (32 * (n + 2)) = 1024 * (n + 2) ^ 2 := by ring
  have hs : n + 2 ≤ 1024 * (n + 2) ^ 2 := by
    rw [Nat.pow_two]; have := Nat.mul_le_mul_left (n + 2) (show 1 ≤ n + 2 by omega); omega
  exact Nat.max_le.mpr ⟨hs, by omega⟩

/-- **Unconditional Exponential `AC⁰`-Frege Lower Bound for Oddtown
(`ac0Frege_oddtown_exponential_lower_bound`):** for every depth `d`, every `m ≥ 4`, and every
`n ≥ m ^ (5 ^ (d + 4))`, every depth-`d` `AC⁰`-Frege refutation `π` of `oddtownCNF n` satisfies
`2 ^ m ≤ π.symbolSize · 1024 (n + 2)²`. -/
theorem ac0Frege_oddtown_exponential_lower_bound (d m n : Nat) (hm : 4 ≤ m) (hn : m ^ (5 ^ (d + 4)) ≤ n)
    (π : AC0FregeRefutation (oddtownCNF n) d) : 2 ^ m ≤ π.symbolSize * (1024 * (n + 2) ^ 2) := by
  obtain ⟨π', hsz'⟩ := ac0Frege_cnf_pullback (d := d) (d₀ := 1) (s₀ := n + 2) (d_hyp := 2)
    (B := (15 * (n + 1) + 30) * (12 * (n + 1) + 40) + 1)
    (fun w => rectPhpSubst n (oddToGen n w)) (fun _ => rectPhpSubst_hasNoXor n _)
    (fun _ => rectPhpSubst_depth_le n _) (by omega) (fun _ => rectPhpSubst_size_le n _) (by omega)
    (oddtownHypsDerived n) π
  let π'' : AC0FregeRefutation (fOntoPhpCNF n) (d + 2) :=
    { steps := π'.steps
      valid := π'.valid
      nonempty := π'.nonempty
      last_eq := π'.last_eq
      depth_le := Nat.le_trans π'.depth_le (by omega)
      no_xor := π'.no_xor }
  have hlb0 : 2 ^ m ≤ π''.symbolSize := ac0Frege_fOntoPhp_exp_lower_bound_of_pow (d + 2) n m hm hn π''
  exact hlb0.trans (hsz'.trans (Nat.mul_le_mul_left _ (oddtown_pullback_factor_le n)))

/-- **Unconditional Exponential `DAGRes` Lower Bound for Oddtown
(`dagRes_oddtown_exponential_lower_bound`):** compiling a DAG Resolution refutation of `oddtownCNF n`
into depth-`1` `AC⁰`-Frege, every `DAGResProof (oddtownCNF n)` with `n ≥ m ^ (5 ^ 5)` and `m ≥ 4`
satisfies `2 ^ m ≤ ((S · 16 + 1)(2 V + 13) + 1) · 1024 (n + 2)²`, where `S = π.size` and
`V = oddtownNumVars n`. -/
theorem dagRes_oddtown_exponential_lower_bound (m n : Nat) (hm : 4 ≤ m) (hn : m ^ (5 ^ 5) ≤ n)
    (π : DAGResProof (oddtownCNF n)) :
    2 ^ m ≤ ((π.size * (3 * 4 + 4) + 1) * (2 * oddtownNumVars n + 2 * 4 + 5) + 1) *
      (1024 * (n + 2) ^ 2) := by
  obtain ⟨π1, hπ1⟩ := dagRes_to_ac0Frege_depth1 π 4 (oddtownCNF_len_width n).2
  exact (ac0Frege_oddtown_exponential_lower_bound 1 m n hm hn π1).trans (Nat.mul_le_mul_right _ hπ1)

/-! ## Section 3: Exact Transport of `IPS` Certificates Along Variable Renamings -/

/-- Rename the input variables of a single algebraic gate along `ψ`. -/
def renameGate {R : Type} {V W : Nat} (ψ : Fin V → Fin W) : AlgGate R V → AlgGate R W
  | .const c => .const c
  | .var v => .var (ψ v)
  | .add i j => .add i j
  | .mul i j => .mul i j

/-- Rename the input variables of an algebraic circuit along `ψ` (gate list length and output wire
unchanged). -/
def renameCircuit {R : Type} {V W : Nat} (ψ : Fin V → Fin W) (C : AlgCircuit R V) : AlgCircuit R W :=
  ⟨C.gates.map (renameGate ψ), C.out⟩

/-- Gate-list evaluation commutes with variable renaming. -/
theorem evalAlgGates_renameGate {R S : Type} [Zero S] [Add S] [Mul S] {V W : Nat} (cm : R → S)
    (x : Fin W → S) (ψ : Fin V → Fin W) : ∀ (gs : List (AlgGate R V)) (vals : List S),
    evalAlgGates cm x vals (gs.map (renameGate ψ)) = evalAlgGates cm (fun v => x (ψ v)) vals gs
  | [], _ => rfl
  | g :: gs, vals => by
      have hg : evalAlgGate cm x vals (renameGate ψ g) = evalAlgGate cm (fun v => x (ψ v)) vals g := by
        cases g <;> rfl
      simp only [List.map_cons, evalAlgGates, hg]; exact evalAlgGates_renameGate cm x ψ gs _

/-- Universal evaluation of a renamed circuit equals evaluation of the original circuit at `x ∘ ψ`. -/
theorem evalHom_renameCircuit {R S : Type} [CommRing R] [CommRing S] {V W : Nat} (ι : R →+* S)
    (ψ : Fin V → Fin W) (C : AlgCircuit R V) (x : Fin W → S) :
    (renameCircuit ψ C).evalHom ι x = C.evalHom ι (fun v => x (ψ v)) := by
  simp only [AlgCircuit.evalHom, renameCircuit, evalAlgGates_renameGate]

/-- Formal-degree accumulation is invariant under variable renaming. -/
theorem evalGateDegs_renameGate {R : Type} {V W : Nat} (ψ : Fin V → Fin W) :
    ∀ (gs : List (AlgGate R V)) (degs : List Nat),
      evalGateDegs degs (gs.map (renameGate ψ)) = evalGateDegs degs gs
  | [], _ => rfl
  | g :: gs, degs => by
      have hg : evalGateDeg degs (renameGate ψ g) = evalGateDeg degs g := by cases g <;> rfl
      simp only [List.map_cons, evalGateDegs, hg]; exact evalGateDegs_renameGate ψ gs _

/-- Depth accumulation is invariant under variable renaming. -/
theorem evalGateDepths_renameGate {R : Type} {V W : Nat} (ψ : Fin V → Fin W) :
    ∀ (gs : List (AlgGate R V)) (ds : List Nat),
      evalGateDepths ds (gs.map (renameGate ψ)) = evalGateDepths ds gs
  | [], _ => rfl
  | g :: gs, ds => by
      have hg : evalGateDepth ds (renameGate ψ g) = evalGateDepth ds g := by cases g <;> rfl
      simp only [List.map_cons, evalGateDepths, hg]; exact evalGateDepths_renameGate ψ gs _

/-- Renaming preserves algebraic circuit size, depth, and formal degree identically. -/
theorem renameCircuit_measures {R : Type} {V W : Nat} (ψ : Fin V → Fin W) (C : AlgCircuit R V) :
    (renameCircuit ψ C).size = C.size ∧ (renameCircuit ψ C).depth = C.depth ∧
      (renameCircuit ψ C).formalDegree = C.formalDegree := by
  refine ⟨by simp [AlgCircuit.size, renameCircuit], ?_, ?_⟩
  · simp only [AlgCircuit.depth, renameCircuit, evalGateDepths_renameGate]
  · simp only [AlgCircuit.formalDegree, renameCircuit, evalGateDegs_renameGate]

/-- Variable map `(x, y, z) ↦ (f x, y, f z)` between `IPS` certificate layouts of `cnf` and
`mapCNF f cnf` (whose axiom counts `m₁ = m₂` agree). -/
def ipsVarMap {V₁ V₂ m₁ m₂ : Nat} (f : Fin V₁ → Fin V₂) (hm : m₂ = m₁)
    (idx : Fin (V₁ + m₁ + V₁)) : Fin (V₂ + m₂ + V₂) :=
  if h1 : idx.val < V₁ then ⟨(f ⟨idx.val, h1⟩).val, by have := (f ⟨idx.val, h1⟩).isLt; omega⟩
  else if h2 : idx.val < V₁ + m₁ then ⟨V₂ + (idx.val - V₁), by omega⟩
  else ⟨V₂ + m₂ + (f ⟨idx.val - (V₁ + m₁), by have := idx.isLt; omega⟩).val, by
    have := (f ⟨idx.val - (V₁ + m₁), by have := idx.isLt; omega⟩).isLt; omega⟩

/-- The falsity circuit of a renamed clause evaluates at `x` like the original clause at `x ∘ f`. -/
theorem evalHom_clauseToCircuit_mapClause {R S : Type} [CommRing R] [CommRing S] {V₁ V₂ : Nat}
    (ι : R →+* S) (f : Fin V₁ → Fin V₂) (c : Clause V₁) (x : Fin V₂ → S) :
    (clauseToCircuit R (mapClause f c)).evalHom ι x = (clauseToCircuit R c).evalHom ι (fun v => x (f v)) := by
  rw [evalHom_clauseToCircuit, evalHom_clauseToCircuit]
  simp only [mapClause, List.map_map]; rfl

/-- Zero-placeholder substitution commutes with `ipsVarMap`. -/
theorem ipsZeroSub_ipsVarMap {R S : Type} [CommRing R] [CommRing S] {V₁ V₂ m₁ m₂ : Nat}
    (ι : R →+* S) (f : Fin V₁ → Fin V₂) (hm : m₂ = m₁) (x : Fin V₂ → S) (idx : Fin (V₁ + m₁ + V₁)) :
    (ipsZeroSub R (ipsVarMap f hm idx)).evalHom ι x = (ipsZeroSub R idx).evalHom ι (fun v => x (f v)) := by
  unfold ipsVarMap ipsZeroSub
  by_cases h1 : idx.val < V₁
  · have h1' : (f ⟨idx.val, h1⟩).val < V₂ := (f ⟨idx.val, h1⟩).isLt
    simp only [h1, h1', ↓reduceDIte, AlgCircuit.evalHom_var]
  · by_cases h2 : idx.val < V₁ + m₁
    · have h2' : ¬ V₂ + (idx.val - V₁) < V₂ := by omega
      simp only [h1, h2, h2', ↓reduceDIte, AlgCircuit.evalHom_const]
    · have h3' : ¬ V₂ + m₂ + (f ⟨idx.val - (V₁ + m₁), by have := idx.isLt; omega⟩).val < V₂ := by omega
      simp only [h1, h2, h3', ↓reduceDIte, AlgCircuit.evalHom_const]

/-- **Renaming of `IPS` Refutations (`ipsRename`):** every `IPSProof R (cnfToPolySystem R cnf)`
transports along a variable renaming `f` to an `IPSProof R (cnfToPolySystem R (mapCNF f cnf))`
whose certificate is the renamed certificate. -/
def ipsRename {R : Type} [CommRing R] {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (cnf : CNF V₁)
    (π : IPSProof R (cnfToPolySystem R cnf)) : IPSProof R (cnfToPolySystem R (mapCNF f cnf)) :=
  have hm : (cnfToPolySystem R (mapCNF f cnf)).length = (cnfToPolySystem R cnf).length := by
    simp [cnfToPolySystem, mapCNF]
  { cert := renameCircuit (ipsVarMap f hm) π.cert
    zero_at_origin := fun {S} _ ι x => by
      have h0 := π.zero_at_origin ι (fun v => x (f v))
      unfold substZeroPlaceholders at h0 ⊢
      rw [AlgCircuit.evalHom_subst] at h0 ⊢; rw [evalHom_renameCircuit]
      simpa only [ipsZeroSub_ipsVarMap] using h0
    one_at_axioms := fun {S} _ ι x => by
      have h1 := π.one_at_axioms ι (fun v => x (f v))
      unfold substAxioms at h1 ⊢
      rw [AlgCircuit.evalHom_subst] at h1 ⊢; rw [evalHom_renameCircuit]
      convert h1 using 2
      funext idx
      unfold ipsVarMap ipsAxiomSub
      by_cases ha : idx.val < V₁
      · have ha' : (f ⟨idx.val, ha⟩).val < V₂ := (f ⟨idx.val, ha⟩).isLt
        simp only [ha, ha', ↓reduceDIte, AlgCircuit.evalHom_var]
      · by_cases hb : idx.val < V₁ + (cnfToPolySystem R cnf).length
        · have hb1 : ¬ V₂ + (idx.val - V₁) < V₂ := by omega
          have hb2 : V₂ + (idx.val - V₁) < V₂ + (cnfToPolySystem R (mapCNF f cnf)).length := by omega
          simp only [ha, hb, hb1, hb2, ↓reduceDIte]
          have hj : idx.val - V₁ < cnf.length := by
            have : (cnfToPolySystem R cnf).length = cnf.length := by simp [cnfToPolySystem]
            omega
          simp only [cnfToPolySystem, mapCNF, List.getElem_map, Nat.add_sub_cancel_left]
          exact evalHom_clauseToCircuit_mapClause ι f _ x
        · have hc1 : ¬ V₂ + (cnfToPolySystem R (mapCNF f cnf)).length +
              (f ⟨idx.val - (V₁ + (cnfToPolySystem R cnf).length), by have := idx.isLt; omega⟩).val < V₂ := by
            omega
          have hc2 : ¬ V₂ + (cnfToPolySystem R (mapCNF f cnf)).length +
              (f ⟨idx.val - (V₁ + (cnfToPolySystem R cnf).length), by have := idx.isLt; omega⟩).val <
              V₂ + (cnfToPolySystem R (mapCNF f cnf)).length := by omega
          simp only [ha, hb, hc1, hc2, ↓reduceDIte, evalHom_boolAxiomCircuit]
          congr 2 <;> simp only [Nat.add_sub_cancel_left, hm] }

/-- `ipsRename` preserves certificate size, depth, and formal degree identically. -/
theorem ipsRename_measures {R : Type} [CommRing R] {V₁ V₂ : Nat} (f : Fin V₁ → Fin V₂) (cnf : CNF V₁)
    (π : IPSProof R (cnfToPolySystem R cnf)) :
    (ipsRename f cnf π).size = π.size ∧ (ipsRename f cnf π).cert.depth = π.cert.depth ∧
      (ipsRename f cnf π).formalDegree = π.formalDegree :=
  renameCircuit_measures _ π.cert

/-- Transporting an `IPSProof` along an equality of formulas preserves size, depth, and degree. -/
theorem ipsProof_cast_measures {R : Type} [CommRing R] {V : Nat} {F F' : CNF V} (h : F = F')
    (π : IPSProof R (cnfToPolySystem R F)) :
    (h ▸ π).size = π.size ∧ (h ▸ π).cert.depth = π.cert.depth ∧ (h ▸ π).formalDegree = π.formalDegree := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- **`O(log² n)`-Depth Polynomial-Size `IPS_{𝔽₂}` Refutations of Oddtown
(`ips_refutes_oddtown_poly`):** `oddtownCNF n` admits an `IPSProof (ZMod 2)` of size
`≤ 36 (n + 3)⁵`, depth `≤ 18 (log₂ (n + 3) + 1)²`, and formal degree `≤ 8 (n + 3)²`. -/
theorem ips_refutes_oddtown_poly (n : Nat) :
    ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (oddtownCNF n)),
      π.size ≤ 36 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
      π.formalDegree ≤ 8 * (n + 3) ^ 2 := by
  obtain ⟨π, hs, hd, hf⟩ := ips_refutes_rectMatInvF2CNF_poly n
  have hE := mapCNF_rectMatInv_eq_oddtown n
  obtain ⟨hs1, hd1, hf1⟩ := ipsRename_measures (oddtownVarMap n) (rectMatInvF2CNF n) π
  obtain ⟨hs2, hd2, hf2⟩ := ipsProof_cast_measures hE (ipsRename (oddtownVarMap n) (rectMatInvF2CNF n) π)
  exact ⟨hE ▸ ipsRename (oddtownVarMap n) (rectMatInvF2CNF n) π, by rw [hs2, hs1]; exact hs,
    by rw [hd2, hd1]; exact hd, by rw [hf2, hf1]; exact hf⟩

/-! ## Section 4: `NC²` Determinant Formula Unwinding (`BoolNC2Circuit` → Quasipolynomial `PForm`) -/

/-- Translate one fan-in-2 De Morgan gate `BoolNC2Gate V` into a propositional formula `PForm`
referencing already-unwound gate formulas `fs`. -/
def boolGateToPForm {V : Nat} (fs : List PForm) : BoolNC2Gate V → PForm
  | .const false => .bot
  | .const true => PForm.top
  | .var v => .var v.val
  | .not i => (fs.getD i .bot).neg
  | .and i j => PForm.and (fs.getD i .bot) (fs.getD j .bot)
  | .or i j => PForm.or (fs.getD i .bot) (fs.getD j .bot)

/-- Sequentially unwind a list of `BoolNC2Gate V` gates into propositional formulas `PForm`. -/
def boolGatesToPForms {V : Nat} (fs : List PForm) : List (BoolNC2Gate V) → List PForm
  | [] => fs
  | g :: gs => boolGatesToPForms (fs ++ [boolGateToPForm fs g]) gs

/-- Unwind a fan-in-2 Boolean circuit `C : BoolNC2Circuit V` into a propositional formula `PForm`. -/
def boolNC2ToPForm {V : Nat} (C : BoolNC2Circuit V) : PForm :=
  (boolGatesToPForms [] C.gates).getD C.out .bot

private theorem boolGatesToPForms_inv {V : Nat} (ρ : Nat → Bool) :
    ∀ (gs : List (BoolNC2Gate V)) (fs : List PForm) (vals : List Bool) (ds : List Nat),
      fs.length = vals.length → ds.length = vals.length →
      (∀ k, (fs.getD k .bot).eval ρ = vals.getD k false) →
      (∀ k, (fs.getD k .bot).formSize + 5 ≤ 8 * 2 ^ (ds.getD k 0)) →
      (∀ k, ((boolGatesToPForms fs gs).getD k .bot).eval ρ =
          (evalBoolGates (fun v : Fin V => ρ v.val) vals gs).getD k false) ∧
      (∀ k, ((boolGatesToPForms fs gs).getD k .bot).formSize + 5 ≤
          8 * 2 ^ ((evalBoolGateDepths ds gs).getD k 0))
  | [], fs, vals, ds, _, _, hev, hsz => ⟨hev, hsz⟩
  | g :: gs, fs, vals, ds, hfv, hdv, hev, hsz => by
      have hg_ev : (boolGateToPForm fs g).eval ρ = evalBoolGate (fun v : Fin V => ρ v.val) vals g := by
        cases g with
        | const b => cases b <;> rfl
        | var v => rfl
        | not i => dsimp only [boolGateToPForm, evalBoolGate]; simp only [PForm.eval_neg, hev i]
        | and i j => dsimp only [boolGateToPForm, evalBoolGate]; simp only [PForm.eval_and, hev i, hev j]
        | or i j => dsimp only [boolGateToPForm, evalBoolGate]; simp only [PForm.eval_or, hev i, hev j]
      have hg_sz : (boolGateToPForm fs g).formSize + 5 ≤ 8 * 2 ^ (evalBoolGateDepth ds g) := by
        cases g with
        | const b => cases b <;> simp [boolGateToPForm, evalBoolGateDepth, PForm.formSize]
        | var v => simp [boolGateToPForm, evalBoolGateDepth, PForm.formSize]
        | not i =>
            have hi := hsz i
            simp only [boolGateToPForm, evalBoolGateDepth, PForm.formSize_neg, Nat.pow_succ]; omega
        | and i j =>
            have hi := hsz i; have hj := hsz j
            have hmi : 2 ^ (ds.getD i 0) ≤ 2 ^ max (ds.getD i 0) (ds.getD j 0) :=
              Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
            have hmj : 2 ^ (ds.getD j 0) ≤ 2 ^ max (ds.getD i 0) (ds.getD j 0) :=
              Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
            simp only [boolGateToPForm, evalBoolGateDepth, PForm.formSize_and, Nat.pow_succ]; omega
        | or i j =>
            have hi := hsz i; have hj := hsz j
            have hmi : 2 ^ (ds.getD i 0) ≤ 2 ^ max (ds.getD i 0) (ds.getD j 0) :=
              Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
            have hmj : 2 ^ (ds.getD j 0) ≤ 2 ^ max (ds.getD i 0) (ds.getD j 0) :=
              Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
            simp only [boolGateToPForm, evalBoolGateDepth, PForm.formSize_or, Nat.pow_succ]; omega
      refine boolGatesToPForms_inv ρ gs (fs ++ [boolGateToPForm fs g])
        (vals ++ [evalBoolGate (fun v : Fin V => ρ v.val) vals g])
        (ds ++ [evalBoolGateDepth ds g]) (by simp [hfv]) (by simp [hdv]) (fun k => ?_) (fun k => ?_)
      · by_cases hk : k < fs.length
        · have hk1 : k < vals.length := hfv ▸ hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
            List.getElem?_append_left hk1]
          simpa only [List.getD_eq_getElem?_getD] using hev k
        · by_cases heq : k = fs.length
          · subst heq
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some,
              List.getD_eq_getElem?_getD, hfv, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hg_ev]
          · have hgt : fs.length + 1 ≤ k := by omega
            have hgt1 : vals.length + 1 ≤ k := hfv ▸ hgt
            have hn1 : ¬ k < (fs ++ [boolGateToPForm fs g]).length := by simp; omega
            have hn2 : ¬ k < (vals ++ [evalBoolGate (fun v : Fin V => ρ v.val) vals g]).length := by
              simp; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn1),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn2)]; rfl
      · by_cases hk : k < fs.length
        · have hk1 : k < ds.length := (hdv.trans hfv.symm) ▸ hk
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk,
            List.getElem?_append_left hk1]
          simpa only [List.getD_eq_getElem?_getD] using hsz k
        · by_cases heq : k = fs.length
          · subst heq
            have hfd : fs.length = ds.length := hfv.trans hdv.symm
            simp only [List.getD_eq_getElem?_getD, hfd, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [← hfd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some]; exact hg_sz
          · have hn1 : ¬ k < (fs ++ [boolGateToPForm fs g]).length := by simp; omega
            have hn2 : ¬ k < (ds ++ [evalBoolGateDepth ds g]).length := by
              have hfd : fs.length = ds.length := hfv.trans hdv.symm; simp; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn1),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hn2)]
            simp [PForm.formSize]

/-- **Circuit-to-Formula Unwinding Specification (`boolNC2ToPForm_spec`):**
`boolNC2ToPForm C` computes the exact Boolean function of `C` and has propositional formula size
`≤ 8 * 2 ^ C.depth`. -/
theorem boolNC2ToPForm_spec {V : Nat} (C : BoolNC2Circuit V) (ρ : Nat → Bool) :
    (boolNC2ToPForm C).eval ρ = C.eval (fun v => ρ v.val) ∧
    (boolNC2ToPForm C).formSize ≤ 8 * 2 ^ C.depth := by
  have h := boolGatesToPForms_inv ρ C.gates [] [] [] rfl rfl (fun _ => rfl)
    (fun _ => by simp [PForm.formSize])
  exact ⟨h.1 C.out, Nat.le_trans (Nat.le_add_right _ 5) (h.2 C.out)⟩

/-- **Quasipolynomial Propositional `𝔽₂`-Determinant Formulas (`detF2_quasipoly_pform`):**
Unwinding Berkowitz's `NC²` determinant circuit (`detF2_in_NC2`) produces explicit propositional
formulas `φ_n : PForm` computing `detF2Bool n` with quasipolynomial size
`≤ 8 * 2 ^ (30 * (Nat.log2 (n + 2) + 1) ^ 2)`. -/
theorem detF2_quasipoly_pform :
    ∃ φ : Nat → PForm,
      (∀ (n : Nat) (ρ : Nat → Bool), (φ n).eval ρ = detF2Bool n (fun v => ρ v.val)) ∧
      (∀ n : Nat, (φ n).formSize ≤ 8 * 2 ^ (30 * (Nat.log2 (n + 2) + 1) ^ 2)) := by
  refine ⟨fun n => boolNC2ToPForm (algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n)),
    fun n ρ => ?_, fun n => ?_⟩
  · have hsp := boolNC2ToPForm_spec (algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n)) ρ
    have hb := algCircuitF2ToBoolCircuit_spec (berkowitzDetCirc (ZMod 2) n)
    have hcomp := (berkowitzDetCirc_computes_det (ZMod 2) n).2.2.2 (RingHom.id (ZMod 2))
      (fun v => if ρ v.val then 1 else 0)
    rw [hsp.1, hb.2.2]; exact congrArg (fun x => decide (x = 1)) hcomp
  · have hsp := boolNC2ToPForm_spec (algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n)) (fun _ => false)
    have hb := (algCircuitF2ToBoolCircuit_spec (berkowitzDetCirc (ZMod 2) n)).2.1
    have hd := (berkowitzDetCirc_computes_det (ZMod 2) n).2.1
    have hdep : (algCircuitF2ToBoolCircuit (berkowitzDetCirc (ZMod 2) n)).depth ≤
        30 * (Nat.log2 (n + 2) + 1) ^ 2 := by omega
    exact hsp.2.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by decide) hdep))

/-! ## Section 5: Depth-`D` Extension Unwinding & `NC²`-Provability Barrier (`EF` vs. `Frege`) -/

/-- Closed Hilbert proof schema for biconditional reflexivity `x₀ ↔ x₀` over `PForm`. -/
def bbpIffReflSchema : FDeriv [] ((PForm.var 0).iff (PForm.var 0)) :=
  fDeriv_complete fun ρ _ => by simp only [PForm.eval_iff, PForm.eval]; cases ρ 0 <;> rfl

/-- Bounded Hilbert derivation of `A ↔ A` from hypotheses `Γ` of size
`≤ bbpIffReflSchema.treeSize * A.formSize`. -/
def bbpIffReflDeriv (Γ : List PForm) (A : PForm) : FDeriv Γ (A.iff A) :=
  (bbpIffReflSchema.subst (fun _ => A)).weaken (fun _ h => by simp at h)

/-- Size bound on `bbpIffReflDeriv Γ A`. -/
theorem bbpIffReflDeriv_treeSize_le (Γ : List PForm) (A : PForm) :
    (bbpIffReflDeriv Γ A).treeSize ≤ bbpIffReflSchema.treeSize * A.formSize := by
  have h1 : (bbpIffReflDeriv Γ A).treeSize = (bbpIffReflSchema.subst (fun _ => A)).treeSize :=
    FDeriv.treeSize_weaken (fun _ h => by simp at h) (bbpIffReflSchema.subst (fun _ => A))
  rw [h1]
  exact FDeriv.treeSize_subst_le (fun _ => A) bbpIffReflSchema A.formSize A.formSize_pos
    (fun _ => Nat.le_refl _)

/-- Maximum extension dependency depth among all variables occurring in `φ`. -/
def pformMaxDep (dep : Nat → Nat) : PForm → Nat
  | .var v => dep v
  | .bot => 0
  | .imp α β => max (pformMaxDep dep α) (pformMaxDep dep β)

/-- Every variable occurring in `φ` has `dep v ≤ pformMaxDep dep φ`. -/
theorem dep_le_pformMaxDep (dep : Nat → Nat) (φ : PForm) (v : Nat) (hv : φ.occursIn v = true) :
    dep v ≤ pformMaxDep dep φ := by
  induction φ with
  | var w =>
      have heq : v = w := of_decide_eq_true hv
      subst heq; exact Nat.le_refl _
  | bot => cases hv
  | imp α β ih₁ ih₂ =>
      simp only [PForm.occursIn, Bool.or_eq_true] at hv
      dsimp only [pformMaxDep]
      rcases hv with h₁ | h₂
      · exact (ih₁ h₁).trans (Nat.le_max_left _ _)
      · exact (ih₂ h₂).trans (Nat.le_max_right _ _)

/-- Sequential accumulation of extension dependency depth across an acyclic definition list. -/
def pefExtDepthAux : Nat → (Nat → Nat) → List PForm → (Nat → Nat)
  | _, dep, [] => dep
  | base, dep, D :: rest =>
      pefExtDepthAux (base + 1) (fun v => if v = base then pformMaxDep dep D + 1 else dep v) rest

/-- Dependency depth map `pefExtDepth base defs` (depth `0` on base variables `< base`). -/
def pefExtDepth (base : Nat) (defs : List PForm) : Nat → Nat :=
  pefExtDepthAux base (fun _ => 0) defs

/-- Maximum extension dependency depth over all variables introduced by `defs`. -/
def pefMaxExtDepth (base : Nat) (defs : List PForm) : Nat :=
  ((List.range defs.length).map fun j => pefExtDepth base defs (base + j)).foldl max 0

/-- Sequential unwinding substitution replacing every extension variable `base + j` by its pure
base-variable formula. -/
def pefUnwindAux : Nat → (Nat → PForm) → List PForm → (Nat → PForm)
  | _, σ, [] => σ
  | base, σ, D :: rest =>
      pefUnwindAux (base + 1) (fun v => if v = base then D.subst σ else σ v) rest

/-- Full unwinding substitution for `PEFDeriv` extensions starting at `base`. -/
def pefUnwind (base : Nat) (defs : List PForm) : Nat → PForm :=
  pefUnwindAux base PForm.var defs

private theorem pefUnwindAux_lt :
    ∀ (defs : List PForm) (base : Nat) (σ : Nat → PForm) {v : Nat},
      v < base → pefUnwindAux base σ defs v = σ v
  | [], _, _, _, _ => rfl
  | D :: rest, base, σ, v, hv => by
      dsimp only [pefUnwindAux]
      rw [pefUnwindAux_lt rest (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

private theorem pefExtDepthAux_lt :
    ∀ (defs : List PForm) (base : Nat) (dep : Nat → Nat) {v : Nat},
      v < base → pefExtDepthAux base dep defs v = dep v
  | [], _, _, _, _ => rfl
  | D :: rest, base, dep, v, hv => by
      dsimp only [pefExtDepthAux]
      rw [pefExtDepthAux_lt rest (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

private theorem pefUnwindAux_ge :
    ∀ (defs : List PForm) (base : Nat) (σ : Nat → PForm) {v : Nat},
      base + defs.length ≤ v → pefUnwindAux base σ defs v = σ v
  | [], _, _, _, _ => rfl
  | D :: rest, base, σ, v, hv => by
      simp only [List.length_cons] at hv
      dsimp only [pefUnwindAux]
      rw [pefUnwindAux_ge rest (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

private theorem pefExtDepthAux_ge :
    ∀ (defs : List PForm) (base : Nat) (dep : Nat → Nat) {v : Nat},
      base + defs.length ≤ v → pefExtDepthAux base dep defs v = dep v
  | [], _, _, _, _ => rfl
  | D :: rest, base, dep, v, hv => by
      simp only [List.length_cons] at hv
      dsimp only [pefExtDepthAux]
      rw [pefExtDepthAux_ge rest (base + 1) _ (by omega)]
      have hne : v ≠ base := by omega
      simp [hne]

private theorem foldl_max_ge_mem :
    ∀ (xs : List Nat) (acc x : Nat), x ∈ xs → x ≤ xs.foldl max acc
  | [], _, _, hx => by cases hx
  | y :: ys, acc, x, hx => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hrest
      · have hacc : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
          intro l; induction l with
          | nil => intro a; exact Nat.le_refl a
          | cons z zs ih => intro a; exact (Nat.le_max_left a z).trans (ih _)
        exact (Nat.le_max_right acc x).trans (hacc ys _)
      · exact foldl_max_ge_mem ys (max acc y) x hrest

/-- Every variable `v` has extension depth at most `pefMaxExtDepth base defs`. -/
theorem pefExtDepth_le_max (base : Nat) (defs : List PForm) (v : Nat) :
    pefExtDepth base defs v ≤ pefMaxExtDepth base defs := by
  by_cases h1 : v < base
  · rw [pefExtDepth, pefExtDepthAux_lt defs base _ h1]; exact Nat.zero_le _
  · by_cases h2 : v < base + defs.length
    · have hj : v - base < defs.length := by omega
      have hv : base + (v - base) = v := by omega
      refine hv ▸ foldl_max_ge_mem _ 0 _ (List.mem_map.mpr ⟨v - base, List.mem_range.mpr hj, rfl⟩)
    · rw [pefExtDepth, pefExtDepthAux_ge defs base _ (by omega)]; exact Nat.zero_le _

private theorem pefUnwindAux_formSize_le {S : Nat} (hS : 1 ≤ S) :
    ∀ (defs : List PForm) (base : Nat) (σ : Nat → PForm) (dep : Nat → Nat),
      (∀ D ∈ defs, D.formSize ≤ S) →
      (∀ v, (σ v).formSize ≤ S ^ (dep v)) →
      ∀ v, (pefUnwindAux base σ defs v).formSize ≤ S ^ (pefExtDepthAux base dep defs v)
  | [], _, _, _, _, hinv, v => hinv v
  | D :: rest, base, σ, dep, hDsz, hinv, v => by
      have hD : D.formSize ≤ S := hDsz D List.mem_cons_self
      have hpow_pos : 1 ≤ S ^ (pformMaxDep dep D) := Nat.one_le_pow _ S hS
      have hSub : (D.subst σ).formSize ≤ S ^ (pformMaxDep dep D + 1) := by
        have h1 := PForm.formSize_subst_le σ D (S ^ (pformMaxDep dep D)) hpow_pos fun w hw =>
          (hinv w).trans (Nat.pow_le_pow_right hS (dep_le_pformMaxDep dep D w hw))
        calc (D.subst σ).formSize ≤ D.formSize * S ^ (pformMaxDep dep D) := h1
          _ ≤ S * S ^ (pformMaxDep dep D) := Nat.mul_le_mul_right _ hD
          _ = S ^ (pformMaxDep dep D + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      refine pefUnwindAux_formSize_le hS rest (base + 1) _ _
        (fun E hE => hDsz E (List.mem_cons_of_mem _ hE)) (fun w => ?_) v
      by_cases hw : w = base
      · subst hw; simp only [↓reduceIte]; exact hSub
      · simp only [hw, ↓reduceIte]; exact hinv w

/-- **Depth-Parameterized Size Bound on Unwound Extension Formulas (`pefUnwind_formSize_le`):**
if every extension definition has size `≤ S` (`1 ≤ S`), then every variable unwinds to a formula of
size `≤ S ^ (pefMaxExtDepth base defs)`. -/
theorem pefUnwind_formSize_le (base : Nat) (defs : List PForm) {S : Nat} (hS : 1 ≤ S)
    (hDsz : ∀ D ∈ defs, D.formSize ≤ S) (v : Nat) :
    (pefUnwind base defs v).formSize ≤ S ^ (pefMaxExtDepth base defs) := by
  have h1 := pefUnwindAux_formSize_le hS defs base PForm.var (fun _ => 0) hDsz
    (fun _ => by simp [PForm.formSize]) v
  exact h1.trans (Nat.pow_le_pow_right hS (pefExtDepth_le_max base defs v))

private def pefExtIndex : Nat → List PForm → PForm → Nat
  | _, [], _ => 0
  | base, D :: rest, φ =>
      if φ = (PForm.var base).iff D then 0 else 1 + pefExtIndex (base + 1) rest φ

private theorem pefUnwind_ext_refl :
    ∀ (defs : List PForm) (base : Nat) (σ : Nat → PForm),
      pefExtValid base defs →
      ∀ h ∈ pefExtHyps base defs,
        let A := pefUnwindAux base σ defs (base + pefExtIndex base defs h)
        h.subst (pefUnwindAux base σ defs) = A.iff A
  | [], _, _, _, _, hm => by cases hm
  | D :: rest, base, σ, hval, h, hm => by
      rcases hval with ⟨hDlt, hrest⟩
      by_cases heq : h = (PForm.var base).iff D
      · subst heq
        let σ' : Nat → PForm := fun v => if v = base then D.subst σ else σ v
        have hL : pefUnwindAux (base + 1) σ' rest base = D.subst σ := by
          rw [pefUnwindAux_lt rest (base + 1) σ' (by omega)]; simp [σ']
        have hR : D.subst (pefUnwindAux (base + 1) σ' rest) = D.subst σ := by
          apply PForm.subst_congr_occurs D
          intro v hv
          have hvlt : v < base := Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hDlt
          rw [pefUnwindAux_lt rest (base + 1) σ' (by omega)]
          have hne : v ≠ base := by omega
          simp [σ', hne]
        dsimp only [σ'] at hL hR
        simp only [pefExtIndex, ↓reduceIte, Nat.add_zero, pefUnwindAux, PForm.iff, PForm.and,
          PForm.neg, PForm.subst, hL, hR]
      · simp only [pefExtHyps, List.mem_cons] at hm
        have hmem : h ∈ pefExtHyps (base + 1) rest := hm.resolve_left heq
        let σ' : Nat → PForm := fun v => if v = base then D.subst σ else σ v
        have ih := pefUnwind_ext_refl rest (base + 1) σ' hrest h hmem
        simp only [pefExtIndex, heq, ↓reduceIte, pefUnwindAux]
        rwa [show base + (1 + pefExtIndex (base + 1) rest h) =
          base + 1 + pefExtIndex (base + 1) rest h by omega]

private theorem pefUnwind_base_fixed (base : Nat) (defs : List PForm) (φ : PForm)
    (hφ : φ.maxVarSucc ≤ base) :
    φ.subst (pefUnwind base defs) = φ := by
  have h1 : φ.subst (pefUnwind base defs) = φ.subst PForm.var :=
    PForm.subst_congr_occurs φ fun v hv =>
      pefUnwindAux_lt defs base PForm.var (Nat.lt_of_lt_of_le (PForm.lt_maxVarSucc_of_occursIn hv) hφ)
  rw [h1, PForm.subst_var]

private theorem pform_subst_isValid_rule {hyps : List PForm} {prev : List pformLang.Form}
    {b : GFBuilder pformLang stdPFormRules hyps} {idxMap : List Nat}
    (σ : Nat → PForm) {idx : Nat} {premIdxs : List Nat} {τ : Nat → PForm}
    (hidx : idx < stdPFormRules.length)
    (hlen : premIdxs.length = stdPFormRules[idx].premises.length)
    (hall : (List.zip premIdxs stdPFormRules[idx].premises).all (fun pr =>
      decide (pr.1 < prev.length) &&
        decide (prev.getD pr.1 pformLang.botForm = pformLang.subst τ pr.2)) = true)
    (hmap : ∀ k < prev.length, idxMap.getD k 0 < b.steps.length ∧
      b.lines.getD (idxMap.getD k 0) pformLang.botForm =
        PForm.subst σ (prev.getD k pformLang.botForm)) :
    (GenFregeStep.rule idx (premIdxs.map fun k => idxMap.getD k 0) (fun v => (τ v).subst σ)).isValid
      hyps stdPFormRules b.lines = true := by
  dsimp only [GenFregeStep.isValid]
  simp only [hidx, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [hlen], List.all_eq_true.mpr fun pr hpr => ?_⟩
  obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hpr
  have hk1 : k < premIdxs.length := by simp [List.length_zip, hlen] at hk; omega
  have hk2 : k < stdPFormRules[idx].premises.length := by omega
  let zp := List.zip premIdxs stdPFormRules[idx].premises
  have hzk : k < zp.length := by simp [zp, List.length_zip, hk1, hk2]
  have hz := List.all_eq_true.mp hall zp[k] (List.getElem_mem hzk)
  simp only [zp, List.getElem_zip, Bool.and_eq_true, decide_eq_true_eq] at hz
  have hm := hmap premIdxs[k] hz.1
  have hpr_eq : pr = (idxMap.getD premIdxs[k] 0, stdPFormRules[idx].premises[k]) := by
    rw [← hkeq]; simp [List.getElem_zip]
  rw [hpr_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, b.lines_length]
  refine ⟨hm.1, ?_⟩
  change b.lines.getD (idxMap.getD premIdxs[k] 0) pformLang.botForm =
    PForm.subst (fun v => (τ v).subst σ) stdPFormRules[idx].premises[k]
  rw [hm.2, hz.2]
  exact PForm.subst_comp τ σ _

private theorem pformListFormSize_le_genFregeRun :
    ∀ (ss : List (GenFregeStep pformLang)) (prev : List pformLang.Form),
      @langListFormSize pformLang prev ≤
        @langListFormSize pformLang (genFregeRun stdPFormRules prev ss)
  | [], _ => Nat.le_refl _
  | s :: ss, prev => by
      dsimp only [genFregeRun]
      have h1 : @langListFormSize pformLang prev ≤
          @langListFormSize pformLang (prev ++ [s.formula stdPFormRules]) := by
        simp [langListFormSize]
      exact Nat.le_trans h1 (pformListFormSize_le_genFregeRun ss _)

private def replayPEFSteps {hyps : List PForm} (base : Nat) (defs : List PForm) (M : Nat)
    (hM : 1 ≤ M) (hσ : ∀ v, (pefUnwind base defs v).formSize ≤ M)
    (hHypsFix : ∀ h ∈ hyps, h.subst (pefUnwind base defs) = h)
    (hExtValid : pefExtValid base defs) :
    ∀ (steps : List (GenFregeStep pformLang)) (prev : List pformLang.Form)
      (b : GFBuilder pformLang stdPFormRules hyps) (idxMap : List Nat),
      genFregeStepsValid (pefExtHyps base defs ++ hyps) stdPFormRules prev steps = true →
      (∀ k < prev.length, idxMap.getD k 0 < b.steps.length ∧
        b.lines.getD (idxMap.getD k 0) pformLang.botForm =
          PForm.subst (pefUnwind base defs) (prev.getD k pformLang.botForm)) →
      idxMap.length = prev.length →
      { p : GFBuilder pformLang stdPFormRules hyps × List Nat //
        b.steps.length ≤ p.1.steps.length ∧
        p.2.length = prev.length + steps.length ∧
        (∀ k < prev.length + steps.length, p.2.getD k 0 < p.1.steps.length ∧
          p.1.lines.getD (p.2.getD k 0) pformLang.botForm =
            PForm.subst (pefUnwind base defs)
              ((genFregeRun stdPFormRules prev steps).getD k pformLang.botForm)) ∧
        p.1.linesSize ≤ b.linesSize +
          bbpIffReflSchema.treeSize *
            (@langListFormSize pformLang (genFregeRun stdPFormRules prev steps) -
              @langListFormSize pformLang prev) * M ∧
        (steps = [] → p.1 = b ∧ p.2 = idxMap) ∧
        (steps ≠ [] → p.2.getD (prev.length + steps.length - 1) 0 = p.1.steps.length - 1) }
  | [], prev, b, idxMap, _, hmap, hlen =>
      ⟨(b, idxMap), Nat.le_refl _, by simpa using hlen, fun k hk => by
        simpa only [genFregeRun] using hmap k (by omega), by simp [genFregeRun],
        fun _ => ⟨rfl, rfl⟩, fun h => False.elim (h rfl)⟩
  | s :: ss, prev, b, idxMap, hv, hmap, hlen => by
      dsimp only [genFregeStepsValid] at hv
      rw [Bool.and_eq_true] at hv
      rcases hv with ⟨hsv, hssv⟩
      let σ := pefUnwind base defs
      have hreflPos : 1 ≤ bbpIffReflSchema.treeSize := bbpIffReflSchema.treeSize_pos
      have hstep : { b' : GFBuilder pformLang stdPFormRules hyps //
          b.steps.length < b'.steps.length ∧
          (∀ j < b.steps.length, b'.lines.getD j pformLang.botForm = b.lines.getD j pformLang.botForm) ∧
          b'.lines.getD (b'.steps.length - 1) pformLang.botForm = PForm.subst σ (s.formula stdPFormRules) ∧
          b'.linesSize ≤ b.linesSize +
            bbpIffReflSchema.treeSize * PForm.formSize (s.formula stdPFormRules) * M } := by
        cases s with
        | hyp φ =>
            let φ' : PForm := φ
            have hmem : φ' ∈ pefExtHyps base defs ++ hyps := by
              dsimp only [GenFregeStep.isValid, pformLang] at hsv
              exact of_decide_eq_true hsv
            if hH : φ' ∈ hyps then
              have hvalH : (GenFregeStep.hyp (L := pformLang) φ').isValid hyps stdPFormRules b.lines = true := by
                change decide (φ' ∈ hyps) = true
                exact decide_eq_true hH
              refine ⟨b.pushHyp φ' hH, by simp [GFBuilder.pushHyp, GFBuilder.push],
                fun j hj => b.push_getD_old (.hyp φ') _ hj, ?_, ?_⟩
              · rw [show (b.pushHyp φ' hH).steps.length - 1 = b.steps.length by
                    simp [GFBuilder.pushHyp, GFBuilder.push]]
                have hgn := b.push_getD_new (.hyp φ') hvalH
                change (b.push (.hyp φ') hvalH).lines.getD b.steps.length pformLang.botForm = PForm.subst σ φ'
                simpa only [GenFregeStep.formula, σ, hHypsFix φ' hH] using hgn
              · change (b.push (.hyp φ') _).linesSize ≤ _
                rw [b.push_linesSize]
                have h1 : PForm.formSize φ' ≤ bbpIffReflSchema.treeSize * PForm.formSize φ' * M := by
                  calc PForm.formSize φ' = 1 * PForm.formSize φ' * 1 := by ring
                    _ ≤ bbpIffReflSchema.treeSize * PForm.formSize φ' * M :=
                      Nat.mul_le_mul (Nat.mul_le_mul_right _ hreflPos) hM
                exact Nat.add_le_add_left h1 _
            else
              have hExt : φ' ∈ pefExtHyps base defs :=
                (List.mem_append.mp hmem).resolve_right hH
              let A := σ (base + pefExtIndex base defs φ')
              have hAeq : PForm.subst σ φ' = A.iff A :=
                pefUnwind_ext_refl defs base PForm.var hExtValid φ' hExt
              have hAsz : A.formSize ≤ M := hσ (base + pefExtIndex base defs φ')
              let d := bbpIffReflDeriv hyps A
              refine ⟨b.pushFDeriv d, b.pushFDeriv_steps_gt d,
                fun j hj => b.pushFDeriv_getD_old d hj, ?_, ?_⟩
              · have hl := b.pushFDeriv_getD_last d
                change (b.pushFDeriv d).lines.getD ((b.pushFDeriv d).steps.length - 1) pformLang.botForm =
                  PForm.subst σ φ'
                rw [hl, hAeq]
              · rw [b.pushFDeriv_linesSize d]
                have h1 : d.treeSize ≤ bbpIffReflSchema.treeSize * PForm.formSize φ' * M := by
                  calc d.treeSize ≤ bbpIffReflSchema.treeSize * A.formSize :=
                        bbpIffReflDeriv_treeSize_le hyps A
                    _ ≤ bbpIffReflSchema.treeSize * M := Nat.mul_le_mul_left _ hAsz
                    _ = bbpIffReflSchema.treeSize * 1 * M := by ring
                    _ ≤ bbpIffReflSchema.treeSize * PForm.formSize φ' * M :=
                      Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ (PForm.formSize_pos φ'))
                exact Nat.add_le_add_left h1 _
        | rule idx premIdxs τ =>
            dsimp only [GenFregeStep.isValid] at hsv
            if hidx : idx < stdPFormRules.length then
              simp only [hidx, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hsv
              have hval' := pform_subst_isValid_rule σ hidx hsv.1 hsv.2 hmap
              let s' : GenFregeStep pformLang :=
                .rule idx (premIdxs.map fun k => idxMap.getD k 0) (fun v => (τ v).subst σ)
              refine ⟨b.push s' hval', by simp [GFBuilder.push],
                fun j hj => b.push_getD_old s' hval' hj, ?_, ?_⟩
              · rw [show (b.push s' hval').steps.length - 1 = b.steps.length by simp [GFBuilder.push]]
                rw [b.push_getD_new s' hval']
                dsimp only [s', GenFregeStep.formula]
                simp only [hidx, ↓reduceDIte]; exact (PForm.subst_comp τ σ _).symm
              · rw [b.push_linesSize s' hval']
                have hfeq : s'.formula stdPFormRules =
                    PForm.subst σ ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules) := by
                  dsimp only [s', GenFregeStep.formula]
                  simp only [hidx, ↓reduceDIte]; exact (PForm.subst_comp τ σ _).symm
                change b.linesSize + PForm.formSize (s'.formula stdPFormRules) ≤ _
                rw [hfeq]
                have h1 : (PForm.subst σ ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules)).formSize ≤
                    bbpIffReflSchema.treeSize *
                      PForm.formSize ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules) * M := by
                  have hsub := PForm.formSize_subst_le σ
                    ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules) M hM (fun v _ => hσ v)
                  calc _ ≤ PForm.formSize ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules) * M := hsub
                    _ = 1 * PForm.formSize ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules) * M := by ring
                    _ ≤ bbpIffReflSchema.treeSize *
                          PForm.formSize ((GenFregeStep.rule idx premIdxs τ).formula stdPFormRules) * M :=
                      Nat.mul_le_mul_right M (Nat.mul_le_mul_right _ hreflPos)
                exact Nat.add_le_add_left h1 _
            else
              simp only [hidx, ↓reduceDIte] at hsv; cases hsv
      rcases hstep with ⟨b', hblt, hbold, hblast, hbsz⟩
      let idxMap' := idxMap ++ [b'.steps.length - 1]
      have hg1_last : idxMap'.getD prev.length 0 = b'.steps.length - 1 := by
        simp only [idxMap', List.getD_eq_getElem?_getD, ← hlen,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
      have hmap' : ∀ k < (prev ++ [s.formula stdPFormRules]).length,
          idxMap'.getD k 0 < b'.steps.length ∧
          b'.lines.getD (idxMap'.getD k 0) pformLang.botForm =
            PForm.subst σ ((prev ++ [s.formula stdPFormRules]).getD k pformLang.botForm) := by
        intro k hk
        by_cases hk0 : k < prev.length
        · have hk1 : k < idxMap.length := hlen.symm ▸ hk0
          have hm := hmap k hk0
          have hg1 : idxMap'.getD k 0 = idxMap.getD k 0 := by
            simp only [idxMap', List.getD_eq_getElem?_getD, List.getElem?_append_left hk1]
          have hg2 : (prev ++ [s.formula stdPFormRules]).getD k pformLang.botForm =
              prev.getD k pformLang.botForm := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk0]
          rw [hg1, hg2]; exact ⟨Nat.lt_trans hm.1 hblt, by rw [hbold _ hm.1, hm.2]⟩
        · have hkeq : k = prev.length := by simp at hk; omega
          subst hkeq
          have hg2 : (prev ++ [s.formula stdPFormRules]).getD prev.length pformLang.botForm =
              s.formula stdPFormRules := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hg1_last, hg2]; exact ⟨by omega, hblast⟩
      obtain ⟨⟨bFin, mapFin⟩, hlenFin, hmapLen, hmapFin, hszFin, hNilFin, hLastFin⟩ :=
        replayPEFSteps base defs M hM hσ hHypsFix hExtValid ss (prev ++ [s.formula stdPFormRules])
          b' idxMap' hssv hmap' (by simp [idxMap', hlen])
      refine ⟨(bFin, mapFin), Nat.le_trans (Nat.le_of_lt hblt) hlenFin, ?_, ?_, ?_,
        ⟨fun h => False.elim (List.cons_ne_nil _ _ h), ?_⟩⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hmapLen ⊢; omega
      · intro k hk
        have hk' : k < (prev ++ [s.formula stdPFormRules]).length + ss.length := by simp at hk ⊢; omega
        simpa only [genFregeRun] using hmapFin k hk'
      · have hmono : @langListFormSize pformLang (prev ++ [s.formula stdPFormRules]) ≤
            @langListFormSize pformLang (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss) :=
          pformListFormSize_le_genFregeRun ss (prev ++ [s.formula stdPFormRules])
        have hprev : @langListFormSize pformLang (prev ++ [s.formula stdPFormRules]) =
            @langListFormSize pformLang prev + PForm.formSize (s.formula stdPFormRules) := by
          simp [langListFormSize]; rfl
        dsimp only [genFregeRun]
        have hadd : bbpIffReflSchema.treeSize * PForm.formSize (s.formula stdPFormRules) * M +
            bbpIffReflSchema.treeSize *
              (@langListFormSize pformLang (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss) -
                @langListFormSize pformLang (prev ++ [s.formula stdPFormRules])) * M =
            bbpIffReflSchema.treeSize *
              (@langListFormSize pformLang (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss) -
                @langListFormSize pformLang prev) * M := by
          rw [← Nat.add_mul, ← Nat.mul_add]; congr 2; omega
        calc bFin.linesSize
            ≤ b'.linesSize + bbpIffReflSchema.treeSize *
                (@langListFormSize pformLang (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss) -
                  @langListFormSize pformLang (prev ++ [s.formula stdPFormRules])) * M := hszFin
          _ ≤ (b.linesSize + bbpIffReflSchema.treeSize * PForm.formSize (s.formula stdPFormRules) * M) +
                bbpIffReflSchema.treeSize *
                  (@langListFormSize pformLang (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss) -
                    @langListFormSize pformLang (prev ++ [s.formula stdPFormRules])) * M :=
              Nat.add_le_add_right hbsz _
          _ = b.linesSize + bbpIffReflSchema.treeSize *
                (@langListFormSize pformLang (genFregeRun stdPFormRules (prev ++ [s.formula stdPFormRules]) ss) -
                  @langListFormSize pformLang prev) * M := by
              rw [Nat.add_assoc, hadd]
      · intro _
        by_cases hss : ss = []
        · obtain ⟨hbEq, hmEq⟩ := hNilFin hss
          rw [hbEq, hmEq, hss]
          simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
          exact hg1_last
        · have hl := hLastFin hss
          have hidx : prev.length + (s :: ss).length - 1 =
              (prev ++ [s.formula stdPFormRules]).length + ss.length - 1 := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          rw [hidx]; exact hl

/-- **Constructive Depth-`D` Extension Unwinding (`pefUnwind_to_genFrege`):**
Every Extended Frege proof `π : PEFDeriv hyps goal` whose extension definitions have size `≤ S`
(`1 ≤ S`) and maximum dependency depth `D = pefMaxExtDepth π.base π.defs` unwinds into an
extension-free Frege proof `GenFregeDeriv stdPFormRules hyps goal` of size
`≤ bbpIffReflSchema.treeSize * π.proof.proofSize * S ^ D`. -/
def pefUnwind_to_genFrege {hyps : List PForm} {goal : PForm} (π : PEFDeriv hyps goal)
    (S : Nat) (hS : 1 ≤ S) (hDsz : ∀ D ∈ π.defs, D.formSize ≤ S) :
    { π' : GenFregeDeriv stdPFormRules hyps goal //
      π'.proofSize ≤
        bbpIffReflSchema.treeSize * π.proof.proofSize * S ^ (pefMaxExtDepth π.base π.defs) } := by
  let M := S ^ (pefMaxExtDepth π.base π.defs)
  have hM : 1 ≤ M := Nat.one_le_pow _ S hS
  have hσ : ∀ v, (pefUnwind π.base π.defs v).formSize ≤ M :=
    pefUnwind_formSize_le π.base π.defs hS hDsz
  have hHypsFix : ∀ h ∈ hyps, h.subst (pefUnwind π.base π.defs) = h :=
    fun h hh => pefUnwind_base_fixed π.base π.defs h (π.hyps_lt h hh)
  obtain ⟨⟨bFin, mapFin⟩, _, _, hmapFin, hszFin, _, hLastFin⟩ :=
    replayPEFSteps π.base π.defs M hM hσ hHypsFix π.extValid π.proof.steps []
      (GFBuilder.empty pformLang stdPFormRules hyps) [] π.proof.valid
      (fun _ hk => by cases hk) rfl
  have hpos : 0 < π.proof.steps.length := List.length_pos_of_ne_nil π.proof.nonempty
  have hlast := hmapFin (π.proof.steps.length - 1) (by omega)
  have hidxEq : mapFin.getD (π.proof.steps.length - 1) 0 = bFin.steps.length - 1 := by
    simpa using hLastFin π.proof.nonempty
  have hgoalFix : goal.subst (pefUnwind π.base π.defs) = goal :=
    pefUnwind_base_fixed π.base π.defs goal π.goal_lt
  have hlastEq : bFin.lines.getD (bFin.steps.length - 1) pformLang.botForm = goal := by
    rw [← hidxEq, hlast.2, π.proof.last_eq, hgoalFix]
  have hne : bFin.steps ≠ [] := by
    intro heq; rw [heq, List.length_nil] at hlast; exact Nat.not_lt_zero _ hlast.1
  refine ⟨{ steps := bFin.steps
            valid := bFin.valid
            nonempty := hne
            last_eq := hlastEq }, ?_⟩
  have h0 : (GFBuilder.empty pformLang stdPFormRules hyps).linesSize = 0 := rfl
  have h0' : @langListFormSize pformLang [] = 0 := rfl
  rw [h0, h0', Nat.zero_add, Nat.sub_zero] at hszFin
  exact hszFin

/-- **Constructive Depth-`D` Extension Unwinding to Tree-Like Hilbert Frege (`pefUnwind_to_fDeriv`):**
For closed Extended Frege proofs (`hyps = []`), unwinding extensions of depth `D` and size `≤ S`
followed by cubic DAG-to-tree compilation (`dagPFormToFDeriv`) produces a tree-like Hilbert proof
`FDeriv [] goal` of size `≤ dagToTreePFormConst * (bbpIffReflSchema.treeSize * π.proof.proofSize * S ^ D + 1) ^ 3`. -/
def pefUnwind_to_fDeriv {goal : PForm} (π : PEFDeriv [] goal)
    (S : Nat) (hS : 1 ≤ S) (hDsz : ∀ D ∈ π.defs, D.formSize ≤ S) :
    { τ : FDeriv [] goal //
      τ.treeSize ≤ dagToTreePFormConst *
        (bbpIffReflSchema.treeSize * π.proof.proofSize * S ^ (pefMaxExtDepth π.base π.defs) + 1) ^ 3 } := by
  obtain ⟨π', hπ'⟩ := pefUnwind_to_genFrege π S hS hDsz
  refine ⟨dagPFormToFDeriv π', (dagPFormToFDeriv_treeSize_le π').trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hπ' 1) 3)

/-- **`NC²`-Provability Barrier Against Exponential `EF` vs. `Frege` Separation
(`nc2_pef_no_exp_ef_frege_separation`):**
If a family of propositional tautologies `φ : Nat → PForm` admits polynomial-size Extended Frege
proofs `π n : PEFDeriv [] (φ n)` whose extension definitions have bounded size `≤ c_s` (`1 ≤ c_s`,
e.g. fan-in-2 circuit gate definitions) and `NC²` dependency depth `≤ c_d * (log₂(n + 2) + 1)²`,
then `φ n` admits both extension-free DAG Frege proofs and tree-like Hilbert Frege proofs of
quasipolynomial size `poly(n) · 2^{O(log² n)}`. Hence `NC²`-provable matrix identities cannot
separate Extended Frege from unrestricted Frege exponentially. -/
theorem nc2_pef_no_exp_ef_frege_separation (φ : Nat → PForm) (c_s c_d C_p k_p : Nat)
    (hcs : 1 ≤ c_s)
    (hPEF : ∀ n : Nat, ∃ π : PEFDeriv [] (φ n),
      π.proof.proofSize ≤ C_p * (n + 2) ^ k_p ∧
      (∀ D ∈ π.defs, D.formSize ≤ c_s) ∧
      pefMaxExtDepth π.base π.defs ≤ c_d * (Nat.log2 (n + 2) + 1) ^ 2) :
    ∀ n : Nat,
      (∃ π' : GenFregeDeriv stdPFormRules [] (φ n),
        π'.proofSize ≤ bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
          2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2))) ∧
      (∃ τ : FDeriv [] (φ n),
        τ.treeSize ≤ dagToTreePFormConst *
          (bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
            2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2)) + 1) ^ 3) := by
  intro n
  obtain ⟨π, hP, hSz, hDep⟩ := hPEF n
  have hcs_pow : c_s ≤ 2 ^ (Nat.log2 c_s + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hPow : c_s ^ (pefMaxExtDepth π.base π.defs) ≤
      2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2)) := by
    calc c_s ^ (pefMaxExtDepth π.base π.defs)
        ≤ c_s ^ (c_d * (Nat.log2 (n + 2) + 1) ^ 2) := Nat.pow_le_pow_right hcs hDep
      _ ≤ (2 ^ (Nat.log2 c_s + 1)) ^ (c_d * (Nat.log2 (n + 2) + 1) ^ 2) :=
          Nat.pow_le_pow_left hcs_pow _
      _ = 2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2)) :=
          (Nat.pow_mul 2 _ _).symm
  obtain ⟨π', hπ'⟩ := pefUnwind_to_genFrege π c_s hcs hSz
  have hBound : π'.proofSize ≤ bbpIffReflSchema.treeSize * (C_p * (n + 2) ^ k_p) *
      2 ^ ((Nat.log2 c_s + 1) * (c_d * (Nat.log2 (n + 2) + 1) ^ 2)) :=
    hπ'.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hPow)
  refine ⟨⟨π', hBound⟩, ⟨dagPFormToFDeriv π', (dagPFormToFDeriv_treeSize_le π').trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hBound 1) 3))⟩⟩

/-- **Matrix-Identity & Cryptographic Non-Interpolation Barrier Synthesis
(`bbp_matrix_barrier_synthesis`):**
Bundles the four complementary pillars around `AB = I → BA = I` and `EF` vs. `Frege`:
1. `detF2_quasipoly_pform`: Berkowitz's `NC²` determinant yields `2^{O(log² n)}`-size propositional
   formulas;
2. `nc2_pef_no_exp_ef_frege_separation`: every `O(log² n)`-depth Extended Frege proof family
   unwinds to `2^{O(log² n)}`-size unrestricted DAG Frege and tree-like Hilbert Frege proofs;
3. `matInv_frege_compiles_to_nc1_frege`: any polynomial-size Frege proof of `matInvF2CNF` compiles
   to polynomial-size `O(log n)`-depth `NC¹`-Frege and tree-like Frege proofs;
4. `bonet_pitassi_raz_{frege,treeFrege,nc1_frege}_non_interpolation_barrier`: Diffie–Hellman bit
   hardness rules out feasible interpolation as a lower-bound technique for `DAGFrege`, `TreeFrege`,
   and `NC¹`-Frege. -/
theorem bbp_matrix_barrier_synthesis :
    (∃ φ : Nat → PForm,
      (∀ (n : Nat) (ρ : Nat → Bool), (φ n).eval ρ = detF2Bool n (fun v => ρ v.val)) ∧
      (∀ n : Nat, (φ n).formSize ≤ 8 * 2 ^ (30 * (Nat.log2 (n + 2) + 1) ^ 2))) ∧
    (∀ (n : Nat) (i₀ j₀ : Fin n) (π : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀)))),
      (∃ π' : DAGFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
        π'.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
        π'.dagMaxDepth ≤ 13 * Nat.log2 (π.dagSize + n + 2) + 195) ∧
      (∃ τ' : TreeFregeProof (.neg (cnfToBalBForm (matInvF2CNF n i₀ j₀))),
        τ'.treeSize ≤ 10 ^ 38 * (π.dagSize + 1) ^ 30 ∧
        τ'.treeMaxDepth ≤ 33 * Nat.log2 (π.dagSize + n + 2) + 310)) ∧
    ((AdmitsPolyFeasibleInterpolation dagFregeCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
     (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation dagFregeCNFSystem)) ∧
    ((AdmitsPolyFeasibleInterpolation treeFregeCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
     (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation treeFregeCNFSystem)) ∧
    (∃ C₁ C₂ C_sz d_sz : Nat,
      (∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
        ∃ π : (logDepthFregeCNFSystem C₁ C₂).Proof (dhSplitCNF k m g idx).toCNF,
          (logDepthFregeCNFSystem C₁ C₂).size π ≤ C_sz * (k + 2) ^ d_sz) ∧
      (AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂) →
        DiffieHellmanBitComputableInPPoly) ∧
      (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation (logDepthFregeCNFSystem C₁ C₂))) :=
  ⟨detF2_quasipoly_pform, matInv_frege_compiles_to_nc1_frege,
   bonet_pitassi_raz_frege_non_interpolation_barrier,
   bonet_pitassi_raz_treeFrege_non_interpolation_barrier,
   bonet_pitassi_raz_nc1_frege_non_interpolation_barrier⟩

/-! ## Section 6: Frankl's Set-Trace / `VC`-Dimension Candidate (`k = 1` UB & Open Frontiers) -/

private theorem finsetToSortedList_singleton {n : Nat} (c : Fin n) :
    finsetToSortedList ({c} : Finset (Fin n)) = [c] := by
  have hlen : (finsetToSortedList ({c} : Finset (Fin n))).length = 1 := by
    rw [length_finsetToSortedList]; simp
  have hmem : c ∈ finsetToSortedList ({c} : Finset (Fin n)) :=
    mem_finsetToSortedList.mpr (Finset.mem_singleton_self c)
  cases h : finsetToSortedList ({c} : Finset (Fin n)) with
  | nil => simp [h] at hlen
  | cons x xs =>
      cases xs with
      | nil =>
          rw [h] at hmem
          have hxc : c = x := List.mem_singleton.mp hmem
          subst hxc; rfl
      | cons _ _ => simp [h] at hlen

private theorem pkt_clause3_allNeg {V d w : Nat} {cnf : CNF V} {avail : List (PKTSequent V)}
    {x y z : Fin V} (hc : ([⟨x, false⟩, ⟨y, false⟩, ⟨z, false⟩] : Clause V) ∈ cnf)
    (hd : 1 ≤ d) (hw : 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.var x, .var y, .var z], []⟩ 16 := by
  have hhyp : PKTDerives cnf avail d w
      ⟨[], [.orList [.neg (.var x), .neg (.var y), .neg (.var z)]]⟩ 1 :=
    PKTDerives.hyp hc hd (by simp [clauseToPKT, litToPKT, PKTFormula.size, PKTFormula.size.sumSize]; omega)
  have hbr : ∀ u : Fin V, u ∈ ([x, y, z] : List (Fin V)) →
      PKTDerives cnf avail d w ⟨[.neg (.var u), .var x, .var y, .var z], []⟩ 3 := fun u hu =>
    PKTDerives.negL (.var u)
      (PKTDerives.ax (.var u)
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
            rcases hu with rfl | rfl | rfl <;> simp)
        (by simp) (by bbp_pkt_depth) (by bbp_pkt_size))
      (by bbp_pkt_depth) (by bbp_pkt_size)
  have h1 := PKTDerivesL.cons (hbr x (by simp))
    (PKTDerivesL.cons (hbr y (by simp))
      (PKTDerivesL.cons (hbr z (by simp)) PKTDerivesL.nil))
  have hor := PKTDerives.orL [.neg (.var x), .neg (.var y), .neg (.var z)] h1
    (by bbp_pkt_depth) (by bbp_pkt_size)
  exact (pkt_cut' (.orList [.neg (.var x), .neg (.var y), .neg (.var z)]) hhyp hor
    (Γ := [.var x, .var y, .var z]) (Δ := [])).steps_le (by omega)

private theorem pkt_clause3_neg_pos_pos {V d w : Nat} {cnf : CNF V} {avail : List (PKTSequent V)}
    {x y z : Fin V} (hc : ([⟨x, false⟩, ⟨y, true⟩, ⟨z, true⟩] : Clause V) ∈ cnf)
    (hd : 1 ≤ d) (hw : 16 ≤ w) :
    PKTDerives cnf avail d w ⟨[.var x], [.var y, .var z]⟩ 16 := by
  have hhyp : PKTDerives cnf avail d w
      ⟨[], [.orList [.neg (.var x), .var y, .var z]]⟩ 1 :=
    PKTDerives.hyp hc hd (by simp [clauseToPKT, litToPKT, PKTFormula.size, PKTFormula.size.sumSize]; omega)
  have hx := PKTDerives.negL (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [.var x]) (Δ := [.var y, .var z]) (.var x)
    (PKTDerives.ax (.var x) (by simp) (by simp) (by bbp_pkt_depth) (by bbp_pkt_size))
    (by bbp_pkt_depth) (by bbp_pkt_size)
  have hy := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [.var y, .var x]) (Δ := [.var y, .var z]) (.var y) (by simp) (by simp)
    (by bbp_pkt_depth) (by bbp_pkt_size)
  have hz := PKTDerives.ax (cnf := cnf) (avail := avail) (d := d) (w := w)
    (Γ := [.var z, .var x]) (Δ := [.var y, .var z]) (.var z) (by simp) (by simp)
    (by bbp_pkt_depth) (by bbp_pkt_size)
  have hor := PKTDerives.orL [.neg (.var x), .var y, .var z]
    (PKTDerivesL.cons hx (PKTDerivesL.cons hy (PKTDerivesL.cons hz PKTDerivesL.nil)))
    (by bbp_pkt_depth) (by bbp_pkt_size)
  exact (pkt_cut' (.orList [.neg (.var x), .var y, .var z]) hhyp hor
    (Γ := [.var x]) (Δ := [.var y, .var z])).steps_le (by omega)

/-- **Depth-`1` `PKT` Linear-Step Refutation of `franklVC_CNF n 1` (`frankl_vc1_pkt_refutation`):**
For every `n : Nat`, `franklVC_CNF n 1` admits a depth-`1` `PKT` refutation in at most `120 * n + 8`
steps and sequent width `w ≥ n + 24`. -/
theorem frankl_vc1_pkt_refutation (n : Nat) {d w : Nat}
    {avail : List (PKTSequent (franklNumVars n 1))} (hd : 1 ≤ d) (hw : n + 24 ≤ w) :
    PKTDerives (franklVC_CNF n 1) avail d w ⟨[], []⟩ (120 * n + 8) := by
  have hvc1 : vcBound n 1 = 1 := vcBound_one n
  let i0 : Fin (vcBound n 1 + 1) := ⟨0, by omega⟩
  let i1 : Fin (vcBound n 1 + 1) := ⟨1, by omega⟩
  have h01 : i0.val < i1.val := by dsimp only [i0, i1]; omega
  have hcDist : ((List.finRange n).map fun c => ⟨franklDiffVar i0 i1 c, true⟩ : Clause _) ∈
      franklVC_CNF n 1 := by
    simp only [franklVC_CNF, List.mem_append]
    exact Or.inl <| Or.inl <| Or.inr <| List.mem_map.mpr ⟨(i0, i1), mem_orderedPairs.mpr h01, rfl⟩
  let ds : List (PKTFormula (franklNumVars n 1)) :=
    (List.finRange n).map fun c => .var (franklDiffVar i0 i1 c)
  have hDistEq : clauseToPKT ((List.finRange n).map fun c => ⟨franklDiffVar i0 i1 c, true⟩) =
      .orList ds := by
    simp [clauseToPKT, litToPKT, ds, List.map_map, Function.comp_def]
  have hDsS : PKTFormula.size.sumSize ds ≤ n := by
    simpa [ds] using sumSize_map_le 1 (fun c => PKTFormula.var (franklDiffVar i0 i1 c))
      (List.finRange n) (fun _ _ => Nat.le_refl 1)
  have hDsD : PKTFormula.depth.maxDepth ds ≤ 0 :=
    maxDepth_map_le 0 (fun c => PKTFormula.var (franklDiffVar i0 i1 c))
      (List.finRange n) (fun _ _ => Nat.le_refl 0)
  have hHypDist : PKTDerives (franklVC_CNF n 1) avail d w ⟨[], [.orList ds]⟩ 1 := by
    rw [← hDistEq]
    exact PKTDerives.hyp hcDist hd (by rw [hDistEq]; dsimp only [PKTFormula.size]; omega)
  have hEach : ∀ f ∈ ds, PKTDerives (franklVC_CNF n 1) avail d w ⟨[f], []⟩ 120 := by
    intro f hf
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hf
    have hmemS : ({c} : Finset (Fin n)) ∈ kSubsetsList n 1 :=
      mem_kSubsetsList_iff.mpr (Finset.card_singleton c)
    obtain ⟨sIdx, hsLt, hsEq⟩ := List.mem_iff_getElem.mp hmemS
    let s : Fin (kSubsetsList n 1).length := ⟨sIdx, hsLt⟩
    let p0 : Fin (2 ^ 1) := ⟨0, by omega⟩
    let p1 : Fin (2 ^ 1) := ⟨1, by omega⟩
    let ks1 := kSubsetsList n 1
    have hsorted : finsetToSortedList ks1[s.val] = [c] := by
      dsimp only [ks1]; rw [hsEq]; exact finsetToSortedList_singleton c
    have hOmitTot : ([⟨franklOmitVar s p0, true⟩, ⟨franklOmitVar s p1, true⟩] : Clause _) ∈
        franklVC_CNF n 1 := by
      have hfr : List.finRange (2 ^ 1) = [p0, p1] := by simp [List.finRange, p0, p1]
      simp only [franklVC_CNF, List.mem_append]
      refine Or.inl <| Or.inr <| List.mem_map.mpr ⟨s, List.mem_finRange s, ?_⟩
      rw [hfr]; rfl
    have hMis0 : ∀ i : Fin (vcBound n 1 + 1),
        ([⟨franklOmitVar s p0, false⟩, ⟨franklMatVar i c, true⟩] : Clause _) ∈ franklVC_CNF n 1 := by
      intro i
      have hmem : franklMismatchClause s p0 i ∈ franklVC_CNF n 1 := by
        simp only [franklVC_CNF, List.mem_append]
        exact Or.inr <| List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
          List.mem_flatMap.mpr ⟨p0, List.mem_finRange p0,
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩⟩
      have hL : ∀ L : List (Fin n), L = [c] →
          ({ var := franklOmitVar s p0, sign := false } ::
            (List.finRange L.length).map (fun pos =>
              { var := franklMatVar i L[pos.val], sign := !(p0.val.testBit pos.val) }) : Clause _) =
          [⟨franklOmitVar s p0, false⟩, ⟨franklMatVar i c, true⟩] := by
        rintro _ rfl; simp [p0, List.finRange]
      have heq : franklMismatchClause s p0 i =
          [⟨franklOmitVar s p0, false⟩, ⟨franklMatVar i c, true⟩] :=
        hL _ hsorted
      rwa [heq] at hmem
    have hMis1 : ∀ i : Fin (vcBound n 1 + 1),
        ([⟨franklOmitVar s p1, false⟩, ⟨franklMatVar i c, false⟩] : Clause _) ∈ franklVC_CNF n 1 := by
      intro i
      have hmem : franklMismatchClause s p1 i ∈ franklVC_CNF n 1 := by
        simp only [franklVC_CNF, List.mem_append]
        exact Or.inr <| List.mem_flatMap.mpr ⟨s, List.mem_finRange s,
          List.mem_flatMap.mpr ⟨p1, List.mem_finRange p1,
            List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩⟩
      have hL : ∀ L : List (Fin n), L = [c] →
          ({ var := franklOmitVar s p1, sign := false } ::
            (List.finRange L.length).map (fun pos =>
              { var := franklMatVar i L[pos.val], sign := !(p1.val.testBit pos.val) }) : Clause _) =
          [⟨franklOmitVar s p1, false⟩, ⟨franklMatVar i c, false⟩] := by
        rintro _ rfl; simp [p1, List.finRange]
      have heq : franklMismatchClause s p1 i =
          [⟨franklOmitVar s p1, false⟩, ⟨franklMatVar i c, false⟩] :=
        hL _ hsorted
      rwa [heq] at hmem
    have hXorMem : ∀ cl ∈ xorDefClauses (franklDiffVar i0 i1 c) (franklMatVar i0 c) (franklMatVar i1 c),
        cl ∈ franklVC_CNF n 1 := fun cl hcl => by
      simp only [franklVC_CNF, List.mem_append]
      exact Or.inl <| Or.inl <| Or.inl <| List.mem_flatMap.mpr ⟨(i0, i1), mem_orderedPairs.mpr h01,
        List.mem_flatMap.mpr ⟨c, List.mem_finRange c, hcl⟩⟩
    have hAllNeg := pkt_clause3_allNeg (avail := avail) (d := d) (w := w)
      (x := franklDiffVar i0 i1 c) (y := franklMatVar i0 c) (z := franklMatVar i1 c)
      (hXorMem _ (by simp [xorDefClauses])) hd (by omega)
    have hNegPP := pkt_clause3_neg_pos_pos (avail := avail) (d := d) (w := w)
      (x := franklDiffVar i0 i1 c) (y := franklMatVar i0 c) (z := franklMatVar i1 c)
      (hXorMem _ (by simp [xorDefClauses])) hd (by omega)
    have hp0a := pkt_clause_imp (avail := avail) (d := d) (w := w) (hMis0 i0) hd (by omega)
    have hp0b := pkt_clause_imp (avail := avail) (d := d) (w := w) (hMis0 i1) hd (by omega)
    have hp1a := pkt_clause_conflict (avail := avail) (d := d) (w := w) (hMis1 i0) hd (by omega)
    have hp1b := pkt_clause_conflict (avail := avail) (d := d) (w := w) (hMis1 i1) hd (by omega)
    have hRef0 : PKTDerives (franklVC_CNF n 1) avail d w
        ⟨[.var (franklOmitVar s p0), .var (franklDiffVar i0 i1 c)], []⟩ 44 :=
      (pkt_cut' (.var (franklMatVar i1 c)) hp0b
        (pkt_cut' (.var (franklMatVar i0 c)) hp0a hAllNeg
          (Γ := [.var (franklOmitVar s p0), .var (franklDiffVar i0 i1 c), .var (franklMatVar i1 c)])
          (Δ := []))
        (Γ := [.var (franklOmitVar s p0), .var (franklDiffVar i0 i1 c)]) (Δ := [])).steps_le (by omega)
    have hRef1 : PKTDerives (franklVC_CNF n 1) avail d w
        ⟨[.var (franklOmitVar s p1), .var (franklDiffVar i0 i1 c)], []⟩ 44 :=
      (pkt_cut' (.var (franklMatVar i1 c))
        (pkt_cut' (.var (franklMatVar i0 c)) hNegPP hp1a
          (Γ := [.var (franklOmitVar s p1), .var (franklDiffVar i0 i1 c)])
          (Δ := [.var (franklMatVar i1 c)]))
        hp1b
        (Γ := [.var (franklOmitVar s p1), .var (franklDiffVar i0 i1 c)]) (Δ := [])).steps_le (by omega)
    have hTot : PKTDerives (franklVC_CNF n 1) avail d w
        ⟨[], [.orList [.var (franklOmitVar s p0), .var (franklOmitVar s p1)]]⟩ 1 :=
      PKTDerives.hyp hOmitTot hd
        (by simp [clauseToPKT, litToPKT, PKTFormula.size, PKTFormula.size.sumSize]; omega)
    have hOrOmit := PKTDerives.orL [.var (franklOmitVar s p0), .var (franklOmitVar s p1)]
      (PKTDerivesL.cons hRef0 (PKTDerivesL.cons hRef1 PKTDerivesL.nil))
      (by bbp_pkt_depth) (by bbp_pkt_size)
    exact (pkt_cut' (.orList [.var (franklOmitVar s p0), .var (franklOmitVar s p1)]) hTot hOrOmit
      (Γ := [.var (franklDiffVar i0 i1 c)]) (Δ := [])).steps_le (by omega)
  have hOrAll := PKTDerives.orL ds (PKTDerivesL.of_forall_mem ds (fun f => ⟨[f], []⟩) 120 hEach)
    (by bbp_pkt_depth) (by bbp_pkt_size)
  have hlen : ds.length = n := by simp [ds]
  refine (pkt_cut' (.orList ds) hHypDist hOrAll (Γ := []) (Δ := [])).steps_le ?_
  rw [hlen]; omega

/-- **Depth-`1` `TC⁰`-Frege Polynomial Upper Bound for Frankl `k = 1` (`tc0Frege_proves_frankl_vc1_poly`):**
`franklVC_CNF n 1` admits a depth-`1` `PKTRefutation` of quadratic symbol size
`≤ (120 * n + 9) * (n + 24) + 1`. -/
theorem tc0Frege_proves_frankl_vc1_poly (n : Nat) :
    ∃ π : PKTRefutation (franklVC_CNF n 1) 1,
      π.symbolSize ≤ (120 * n + 9) * (n + 24) + 1 := by
  have hRef := frankl_vc1_pkt_refutation n (avail := []) (d := 1) (w := n + 24)
    (Nat.le_refl 1) (Nat.le_refl _)
  obtain ⟨π, _, hSym⟩ := hRef.toRefutation (by omega)
  exact ⟨π, hSym⟩

/-- **Unrestricted `Frege` Polynomial Upper Bound for Frankl `k = 1` (`frege_proves_frankl_vc1_poly`):**
Compiling `tc0Frege_proves_frankl_vc1_poly` via `tc0_frege_to_frege` yields an explicit
polynomial-size unrestricted `FregeRefutation` of `franklVC_CNF n 1`. -/
theorem frege_proves_frankl_vc1_poly (n : Nat) :
    ∃ π : FregeRefutation (franklVC_CNF n 1),
      π.symbolSize ≤ 2 ^ 51 * 8192 * ((120 * n + 9) * (n + 24) + 3) ^ 26 := by
  obtain ⟨π0, hπ0⟩ := tc0Frege_proves_frankl_vc1_poly n
  obtain ⟨π, hπ⟩ := tc0_frege_to_frege π0
  have h1 : π0.symbolSize + 2 ≤ (120 * n + 9) * (n + 24) + 3 := by omega
  have h2 := Nat.le_trans hπ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 26))
  exact ⟨π, by simpa using h2⟩

/-! ### Subsection 6.2: Open Frontiers & Oddtown Hard-Example Profile -/

/-- **Open Frontier (`OddtownFregeOpenFrontier`):** whether the propositional Oddtown tautology
`¬ oddtownCNF n` admits polynomial-size unrestricted Frege (`FregeRefutation`) proofs. BBP (1995)
highlight Oddtown as a prime candidate hard example for Frege systems; no claim of resolution is
made here. -/
def OddtownFregeOpenFrontier : Prop :=
  ∃ C k : Nat, ∀ n : Nat, ∃ π : FregeRefutation (oddtownCNF n), π.symbolSize ≤ C * (n + 2) ^ k

/-- **Open Frontier (`FranklFregeOpenFrontier`):** whether the propositional Frankl / Sauer–Shelah
VC-dimension tautology `franklVC_CNF n k` admits polynomial-size unrestricted Frege refutations for
every fixed `k ≥ 3` (or uniformly for all `k`). BBP (1995) highlight Frankl's theorem as a candidate
hard example for Frege systems; no claim of resolution is made here. -/
def FranklFregeOpenFrontier : Prop :=
  ∀ k : Nat, ∃ C e : Nat, ∀ n : Nat, ∃ π : FregeRefutation (franklVC_CNF n k), π.symbolSize ≤ C * (n + 2) ^ e

/-- Every Frege refutation of Oddtown certifies its unsatisfiability (soundness). -/
theorem oddtownCNF_unsat_of_frege (n : Nat) (π : FregeRefutation (oddtownCNF n)) :
    (oddtownCNF n).Unsatisfiable :=
  frege_refutation_sound π

/-- **Oddtown Hard-Example Profile (`oddtown_hard_example_profile`):**
Oddtown is unconditionally exponentially hard for every constant-depth `AC⁰`-Frege system and for
DAG Resolution, yet admits polynomial-size Extended Frege and `O(log² n)`-depth polynomial-size
`IPS_{𝔽₂}` refutations. -/
theorem oddtown_hard_example_profile :
    (∀ d m n : Nat, 4 ≤ m → m ^ (5 ^ (d + 4)) ≤ n → ∀ π : AC0FregeRefutation (oddtownCNF n) d,
      2 ^ m ≤ π.symbolSize * (1024 * (n + 2) ^ 2)) ∧
    (∀ m n : Nat, 4 ≤ m → m ^ (5 ^ 5) ≤ n → ∀ π : DAGResProof (oddtownCNF n),
      2 ^ m ≤ ((π.size * (3 * 4 + 4) + 1) * (2 * oddtownNumVars n + 2 * 4 + 5) + 1) *
        (1024 * (n + 2) ^ 2)) ∧
    (∃ C k : Nat, ∀ n : Nat, ∃ π : EFProof (oddtownCNF n),
      π.size ≤ C * (n + 2) ^ k ∧ π.symbolSize ≤ C * (n + 2) ^ k) ∧
    (∀ n : Nat, ∃ π : IPSProof (ZMod 2) (cnfToPolySystem (ZMod 2) (oddtownCNF n)),
      π.size ≤ 36 * (n + 3) ^ 5 ∧ π.cert.depth ≤ 18 * (Nat.log2 (n + 3) + 1) ^ 2 ∧
      π.formalDegree ≤ 8 * (n + 3) ^ 2) :=
  ⟨fun d m n hm hn π => ac0Frege_oddtown_exponential_lower_bound d m n hm hn π,
   fun m n hm hn π => dagRes_oddtown_exponential_lower_bound m n hm hn π,
   extendedFrege_refutes_oddtown_poly, ips_refutes_oddtown_poly⟩

end PNP.BBPOddtownMatrixAndFranklBarrier
