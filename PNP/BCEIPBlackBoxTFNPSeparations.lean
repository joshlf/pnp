/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.RazborovPCPHPLowerBound
import PNP.BCEIPBlackBoxPLSSeparationsCore
import PNP.BCEIPBlackBoxTseitinModQCore
import PNP.BCEIPBlackBoxSoDLowerBound

/-!
# Black-Box Query-`TFNP` ↔ Proof-Complexity Dictionary and Complete Pentagram Separations

This module synthesizes the Beame–Cook–Edmonds–Impagliazzo–Pitassi (*JCSS* 1998), Morioka (*EC* 2001),
Buss–Johnson (*APAL* 2012), and Göös–Hollender–Jain–Maystre–Pires–Robere–Tao (*FOCS* 2022 /
*JACM* 2024) black-box Query-`TFNP` proof-complexity dictionary and unconditional oracle-class
separations:

1. **Query-`TFNP` Containment & Class-Relation Helpers:**
   Canonical memberships (`EndOfLine ∈ PPAD`, `SinkOfLine ∈ PPADS`, `Lonely ∈ PPA`,
   `ModPCount_p ∈ PPA_p`, `gridTseitinModQ_q ∈ PPA_q`, `Pigeon ∈ PPP`, `Iter ∈ PLS`), inclusion chains
   (`PPAD ⊆ PPADS ⊆ PPP`, `PPAD ⊆ PPA = PPA_2`, `PWPP ⊆ PPP`, `PPAD ∩ PLS ⊆ PPAD, PLS`), and
   transparent predicates `QueryClassNotSubset`, `QueryClassStrictSubset`, and
   `QueryClassIncomparable`.

2. **Quantitative Query-`TFNP` ↔ Propositional Proof-Complexity Dictionary (`bceip_query_tfnp_dictionary`):**
   - `PPA_p` → `NS_{𝔽_p}` (`queryRed_to_modPCount_yields_ns_domain`, `pigeon_queryRed_to_modPCount_yields_ns_deg`,
     `cnf_queryRed_to_modPCount_yields_ns_deg`).
   - `PPAD` → `NS_R` (`queryRed_to_endOfLine_yields_ns_domain`).
   - `PPADS` / `PPAD` → Static Sherali–Adams (`queryRed_to_sinkOfLine_yields_saPoly`,
     `queryRed_to_sinkOfLine_yields_bounded_saPoly`, `pigeon_queryRed_to_ppads_lower_bound`,
     `pigeon_queryRed_to_ppad_lower_bound`).
   - `PLS` → `DAGRes` (`cnf_queryRed_to_pls_yields_dagRes`, `pigeon_queryRed_to_pls_yields_dagRes`).
   - `FP` (`SolvesDT`) ↔ `TreeRes` depth (`solvesDT_to_treeRes`, `treeRes_depth_iff_solvesDT`).

3. **Unconditional Black-Box `TFNP` Pentagram Separations (`tfnp_blackbox_pentagram_separations`):**
   - `PPAD ⊊ PPADS ⊊ PPP` (`SinkOfLine ∈ PPADS \ PPAD` via `NS_ℚ` degree `Ω(n)`;
     `Pigeon ∈ PPP \ PPADS` via `SA` degree `Ω(n)`).
   - `PPAD ⊊ PPA` and `PPA ⋈ PPP`, `PPA ⋈ PPADS`, `PPP ⊈ PPA_p` for every prime `p`
     (`Lonely ∈ PPA \ PPP` via glueability + `Lonely` `SA` degree `≥ n / 2`;
     `Pigeon ∉ PPA_p` via Razborov `NS_{𝔽_p}` degree `> n / 2`).
   - `PPA_p ⋈ PPA_q` for all distinct primes `p ≠ q`, and `PPA ⋈ PPA_q` for every odd prime `q`
     (`gridTseitinModQ_q ∈ PPA_q \ PPA_p` via `Ω(m³)` `ZMod p` Nullstellensatz lower bound).
   - `PLS ⋈ {PPAD, PPADS, PPA, PPP}`, `PLS ⊈ PPA_p` for every prime `p`, and `PPAD ∩ PLS ⊊ {PPAD, PLS}`
     (`sodProblem ∈ PLS \ PPP` via GHJMPRT Lemma 13 glueability + `(8 / 5)^{n}` unary-SA lower bound;
     `pyrSearchProblem ∈ PLS \ PPA_p` via arbitrary-ring `Ω(h)` Nullstellensatz bound;
     Morioka `{EndOfLine, SinkOfLine, Lonely, Pigeon} ⊈ PLS`).

Note on prior art: `cslib-frontier` (`TFNP/Subclasses/*`) mechanizes white-box Turing-machine
collapses (`SOPLCollapse`, `PotentialLineCollapse`, `PPADS`, `Sperner`); the present module
combines the chain's black-box decision-tree proof-complexity compilers and lower bounds into the
unconditional query-`TFNP` separation pentagram.
-/

set_option maxHeartbeats 1600000

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.PolynomialCalculusPHP
open PNP.IdealProofSystem
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Class Relations & Canonical Memberships -/

/-- Strict non-inclusion (`C₁ ⊈ C₂`) of black-box `TFNP` classes: some problem family `F`
lies in `C₁` and outside `C₂`. -/
abbrev QueryClassNotSubset (C₁ C₂ : (Nat → QueryTFNPProblem) → Prop) : Prop :=
  ∃ F : Nat → QueryTFNPProblem, C₁ F ∧ ¬ C₂ F

/-- Strict inclusion (`C₁ ⊊ C₂`) of black-box `TFNP` classes: every family in `C₁` belongs to
`C₂`, and some witness family lies in `C₂ \ C₁`. -/
abbrev QueryClassStrictSubset (C₁ C₂ : (Nat → QueryTFNPProblem) → Prop) : Prop :=
  (∀ F, C₁ F → C₂ F) ∧ QueryClassNotSubset C₂ C₁

/-- Incomparability (`C₁ ⋈ C₂`) of black-box `TFNP` classes: neither class is contained in the
other. -/
abbrev QueryClassIncomparable (C₁ C₂ : (Nat → QueryTFNPProblem) → Prop) : Prop :=
  QueryClassNotSubset C₁ C₂ ∧ QueryClassNotSubset C₂ C₁

/-- Every canonical complete problem belongs to its defining Query-`TFNP` class. -/
theorem endOfLine_in_ppad : InPPAD endOfLineProblem :=
  polylogReduces_refl endOfLineProblem

/-- `sinkOfLineProblem` belongs to `PPADS`. -/
theorem sinkOfLine_in_ppads : InPPADS sinkOfLineProblem :=
  polylogReduces_refl sinkOfLineProblem

/-- `lonelyProblem` belongs to `PPA`. -/
theorem lonely_in_ppa : InPPA lonelyProblem :=
  polylogReduces_refl lonelyProblem

/-- `modPCountProblem p · hp` belongs to `PPA_p`. -/
theorem modPCount_in_ppap {p : Nat} (hp : 2 ≤ p) :
    InPPAP p hp (fun m => modPCountProblem p m hp) :=
  polylogReduces_refl (fun m => modPCountProblem p m hp)

/-- `pigeonProblem` belongs to `PPP`. -/
theorem pigeon_in_ppp : InPPP pigeonProblem :=
  polylogReduces_refl pigeonProblem

/-- `iterProblem` belongs to `PLS`. -/
theorem iter_in_pls : InPLS iterProblem :=
  polylogReduces_refl iterProblem

/-- Every `endOfLineProblem` also lies in `PPADS`, `PPA`, and `PPP`. -/
theorem endOfLine_in_superclasses :
    InPPADS endOfLineProblem ∧ InPPA endOfLineProblem ∧ InPPP endOfLineProblem :=
  ⟨ppad_subset_ppads endOfLine_in_ppad,
   ppad_subset_ppa endOfLine_in_ppad,
   ppads_subset_ppp (ppad_subset_ppads endOfLine_in_ppad)⟩

/-- Every `sinkOfLineProblem` lies in `PPP`. -/
theorem sinkOfLine_in_ppp : InPPP sinkOfLineProblem :=
  ppads_subset_ppp sinkOfLine_in_ppads

private theorem grid4Graph_numE_le' (m : Nat) (hm : 2 ≤ m) :
    (DAGResolutionWidthSize.grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
  dsimp only [DAGResolutionWidthSize.grid4Graph, DAGResolutionWidthSize.grid4NumE]
  have h1 : m * (m * (m * (m - 1))) ≤ m ^ 4 := by
    have h2 := Nat.mul_le_mul_left (m * (m * m)) (Nat.sub_le m 1)
    have hpow : m * (m * m) * m = m ^ 4 := by ring
    have hassoc : m * (m * (m * (m - 1))) = m * (m * m) * (m - 1) := by ring
    omega
  omega

/-- For every integer `q ≥ 2`, the 4D grid Tseitin mod-`q` search family belongs to `PPA_q`
(witnessed by `(8, 0)`-depth reductions into `modPCountProblem q (2 * (tseitinGrid m).numE)`). -/
theorem gridTseitinModQ_in_ppap {q : Nat} (hq : 2 ≤ q) :
    InPPAP q hq (fun m => gridTseitinModQProblem q m hq) := by
  refine ⟨8, 1, fun m => ?_⟩
  dsimp only
  let L := Nat.log 2 (m + 2) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  have hm_lt : m + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (m + 2)
  have hnumE : (tseitinGrid m).numE ≤ 4 * (m + 2) ^ 4 :=
    grid4Graph_numE_le' (m + 2) (by omega)
  have hm4 : (m + 2) ^ 4 ≤ (2 ^ L) ^ 4 := Nat.pow_le_pow_left (Nat.le_of_lt hm_lt) 4
  have h8 : 8 ≤ 2 ^ (3 * L) := by
    have h3 : 3 ≤ 3 * L := by omega
    exact le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) h3)
  have hM : 2 * (tseitinGrid m).numE ≤ 2 ^ (8 * L ^ 1) := by
    have h1 : 2 * (tseitinGrid m).numE ≤ 8 * (m + 2) ^ 4 := by omega
    have h2 : 8 * (m + 2) ^ 4 ≤ 2 ^ (3 * L) * (2 ^ L) ^ 4 := Nat.mul_le_mul h8 hm4
    have h3 : 2 ^ (3 * L) * (2 ^ L) ^ 4 = 2 ^ (7 * L) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    have h78 : 7 * L ≤ 8 * L ^ 1 := by rw [Nat.pow_one]; omega
    exact le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) (Nat.pow_le_pow_right (by decide) h78)))
  obtain ⟨r⟩ := gridTseitinModQ_reduces_to_modQCount q m hq
  have hb8 : 8 ≤ 8 * L ^ 1 := by rw [Nat.pow_one]; omega
  let r' : QueryReduces (8 * L ^ 1) (8 * L ^ 1) (gridTseitinModQProblem q m hq)
      (modPCountProblem q (2 * (tseitinGrid m).numE) hq) :=
    r.mono hb8 (Nat.zero_le _)
  exact ⟨2 * (tseitinGrid m).numE, hM, ⟨r'⟩⟩

/-! ## Section 2: BCEIP Query-`TFNP` ↔ Propositional Proof-Complexity Degree Dictionary -/

/-- **BCEIP Query-`TFNP` ↔ Propositional Proof-Complexity Degree Dictionary (`bceip_query_tfnp_dictionary`):**
Collects every verified constructive compilation and equivalence linking decision-tree `TFNP`
reductions to propositional proof-complexity degree/depth/size bounds:
1. `PPA_p → NS_{𝔽_p}` over any `NSQueryDomain (ZMod p)` (plus `FPHP` and `CNF` specializations);
2. `PPAD → NS_R` over any `NSQueryDomain R`;
3. `PPADS` / `PPAD → SA` over any `SAQueryDomain` (with junta-weight bounds under `NoJunta`, plus
   `Ω(n)` pigeonhole lower bounds);
4. `PLS → DAGRes` over `CNF` and `FPHP` domains;
5. `FP` (`SolvesDT d`) ↔ `TreeRes` depth `≤ d`. -/
theorem bceip_query_tfnp_dictionary :
    ((∀ {p m qd sd V : Nat} (hp : 2 ≤ p) {axioms : List (AlgCircuit (ZMod p) V)}
        {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
        (dom : NSQueryDomain (ZMod p) axioms P)
        (_r : QueryReduces qd sd P (modPCountProblem p m hp)),
        ∃ π : NSProof (ZMod p) axioms, π.degree ≤ (p + 1) * qd + sd + dom.degMul) ∧
     (∀ {p m n qd sd : Nat} (hp : 2 ≤ p), 1 ≤ n →
        QueryReduces qd sd (pigeonProblem n) (modPCountProblem p m hp) →
        ∃ π : NSProof (ZMod p) (fphpAxioms (ZMod p) (n + 1) n),
          π.degree ≤ (p + 1) * qd + sd + 2) ∧
     (∀ {p m n qd sd : Nat} (hp : 2 ≤ p) {cnf : CNF n} (hunsat : cnf.Unsatisfiable),
        QueryReduces qd sd (cnfSearchProblem cnf hunsat) (modPCountProblem p m hp) →
        ∃ π : NSProof (ZMod p) (cnfToPolySystem (ZMod p) cnf),
          π.degree ≤ (p + 1) * qd + sd + cnfMaxWidth cnf + 2)) ∧
    ((∀ {R : Type} [CommRing R] {V qd sd m : Nat} {axioms : List (AlgCircuit R V)}
        {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
        (dom : NSQueryDomain R axioms P),
        QueryReduces qd sd P (endOfLineProblem m) →
        ∃ π : NSProof R axioms, π.degree ≤ 4 * qd + sd + dom.degMul) ∧
     (∀ {V qd sd m : Nat} {axioms : List (MLPoly V)} {P : QueryTFNPProblem}
        [DecidableEq P.Q] [DecidableEq P.Ans]
        (dom : SAQueryDomain axioms P), dom.NoJunta →
        QueryReduces qd sd P (sinkOfLineProblem m) →
        ∃ π : SAPolyProof axioms,
          π.degree ≤ 4 * qd + sd + 2 ∧ π.denom = 1 ∧
          (π.juntaTerms.map SAJuntaTerm.coeff).sum ≤
            5 * (m + 2) ^ 3 * (max dom.ansList.length 2) ^ (4 * qd)) ∧
     (∀ {n qd sd m : Nat}, 1 ≤ n →
        QueryReduces qd sd (pigeonProblem n) (sinkOfLineProblem m) →
        n ≤ 4 * qd + sd + 2)) ∧
    ((∀ {n qd sd M : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable),
        QueryReduces qd sd (cnfSearchProblem cnf hunsat) (iterProblem M) →
        ∃ π : DAGResProof cnf, π.size ≤ (M + 2) * 5 * 2 ^ (2 * qd + sd)) ∧
     (∀ {n qd sd M : Nat}, 1 ≤ n →
        QueryReduces qd sd (pigeonProblem n) (iterProblem M) →
        ∃ π : DAGResProof (phpCNF n),
          π.size ≤ (M + 2) * (2 * n + 10) * (max n 2) ^ (2 * qd + sd)) ∧
     (∀ {n d : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable),
        (∃ p : TreeResProof cnf, treeResDepth p.tree ≤ d) ↔
          SolvesDT d (cnfSearchProblem cnf hunsat))) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p m qd sd V hp axioms P _ _ dom r
    obtain ⟨π, hπ⟩ := queryRed_to_modPCount_yields_ns_domain hp dom r
    exact ⟨π, hπ⟩
  · intro p m n qd sd hp hn r
    exact pigeon_queryRed_to_modPCount_yields_ns_deg hp hn r
  · intro p m n qd sd hp cnf hunsat r
    exact cnf_queryRed_to_modPCount_yields_ns_deg hp hunsat r
  · intro R _ V qd sd m axioms P _ _ dom r
    obtain ⟨π, hπ⟩ := queryRed_to_endOfLine_yields_ns_domain dom r
    exact ⟨π, hπ⟩
  · intro V qd sd m axioms P _ _ dom hnoj r
    obtain ⟨π, hπ⟩ := queryRed_to_sinkOfLine_yields_bounded_saPoly dom hnoj r
    exact ⟨π, hπ⟩
  · intro n qd sd m hn r
    exact pigeon_queryRed_to_ppads_lower_bound hn r
  · intro n qd sd M cnf hunsat r
    obtain ⟨π, hπ⟩ := cnf_queryRed_to_pls_yields_dagRes hunsat r
    exact ⟨π, hπ⟩
  · intro n qd sd M hn r
    obtain ⟨π, hπ⟩ := pigeon_queryRed_to_pls_yields_dagRes hn r
    exact ⟨π, hπ⟩
  · intro n d cnf hunsat
    exact treeRes_depth_iff_solvesDT hunsat

/-! ## Section 3: `PPP`, `PPADS`, `PPAD`, `PPA`, and `PPA_p` Black-Box Separations -/

private theorem polylog_add_const_lt {C k c₀ : Nat} (n : Nat) :
    let L := Nat.log 2 (n + 2) + 1
    C * L ^ k + c₀ ≤ (C + c₀) * L ^ k := by
  dsimp only
  have hL : 1 ≤ (Nat.log 2 (n + 2) + 1) ^ k :=
    Nat.one_le_pow k _ (Nat.le_add_left 1 _)
  calc
    C * (Nat.log 2 (n + 2) + 1) ^ k + c₀
        ≤ C * (Nat.log 2 (n + 2) + 1) ^ k + c₀ * (Nat.log 2 (n + 2) + 1) ^ k :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right c₀ hL) _
    _ = (C + c₀) * (Nat.log 2 (n + 2) + 1) ^ k := by ring

/-- **Unconditional Separation `PPP ⊈ PPA_p` for Every Prime `p` (`pigeon_not_in_ppap`):**
`pigeonProblem ∉ InPPAP p` by combining `pigeon_queryRed_to_modPCount_yields_ns_deg` with
Razborov's `ns_fphp_degree_lower_bound` over `ZMod p`. -/
theorem pigeon_not_in_ppap {p : Nat} (hp : Nat.Prime p) :
    ¬ InPPAP p hp.two_le pigeonProblem := by
  rintro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 2 ((p + 2) * c + 2) k (by decide)
  let n := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have htail := hN₀ n (le_max_left _ _)
  rcases hck n with ⟨M, _, ⟨r⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨π, hdeg⟩ := pigeon_queryRed_to_modPCount_yields_ns_deg hp.two_le hn1 r
  have hlb := PNP.RazborovPCPHPLowerBound.ns_fphp_degree_lower_bound (ZMod p) hn1 π
  let L := Nat.log 2 (n + 2) + 1
  have hlin : (p + 1) * (c * L ^ k) + (c * L ^ k) + 2 = (p + 2) * c * L ^ k + 2 := by ring
  have hup : n / 2 < ((p + 2) * c + 2) * L ^ k :=
    lt_of_lt_of_le (lt_of_lt_of_le hlb hdeg) (hlin ▸ polylog_add_const_lt n)
  exact Nat.lt_irrefl _ (lt_trans hup htail)

/-- **Unconditional Separation `PPP ⊈ PPA` (`pigeon_not_in_ppa`):** -/
theorem pigeon_not_in_ppa : ¬ InPPA pigeonProblem :=
  fun h => pigeon_not_in_ppap Nat.prime_two (ppa_subset_ppa2 h)

/-- **Unconditional Separation `PPP ⊈ PPADS` (`pigeon_not_in_ppads`):**
`pigeonProblem ∉ InPPADS` via the Sherali–Adams degree lower bound `pigeon_queryRed_to_ppads_lower_bound`. -/
theorem pigeon_not_in_ppads : ¬ InPPADS pigeonProblem := by
  rintro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 1 (5 * c + 2) k (by decide)
  let n := max N₀ 1
  have hn1 : 1 ≤ n := le_max_right _ _
  have htail := hN₀ n (le_max_left _ _)
  rcases hck n with ⟨M, _, ⟨r⟩⟩
  have hlb := pigeon_queryRed_to_ppads_lower_bound hn1 r
  let L := Nat.log 2 (n + 2) + 1
  have hlin : 4 * (c * L ^ k) + (c * L ^ k) + 2 = (5 * c) * L ^ k + 2 := by ring
  have hup : n ≤ (5 * c + 2) * L ^ k :=
    le_trans hlb (hlin ▸ polylog_add_const_lt n)
  rw [Nat.div_one] at htail
  exact absurd (lt_of_le_of_lt hup htail) (Nat.lt_irrefl n)

/-- **Unconditional Separation `PPP ⊈ PPAD` (`pigeon_not_in_ppad`):** -/
theorem pigeon_not_in_ppad : ¬ InPPAD pigeonProblem :=
  fun h => pigeon_not_in_ppads (ppad_subset_ppads h)

/-- **Unconditional Separation `PPADS ⊈ PPAD` (`sinkOfLine_not_in_ppad`, BCEIP 1998):**
`sinkOfLineProblem ∉ InPPAD` by compiling any putative polylog `EndOfLine` reduction through
`sinkLineNSQueryDomain` (`degMul = 2`) into `NSProof ℚ (sinkLineNSAxioms n)` of degree
`≤ 5 * b + 2`, contradicting `sinkLine_ns_degree_lower_bound` (`n ≤ π.degree`). -/
theorem sinkOfLine_not_in_ppad : ¬ InPPAD sinkOfLineProblem := by
  rintro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 1 (5 * c + 2) k (by decide)
  let n := N₀
  have htail := hN₀ n (le_refl n)
  rcases hck n with ⟨M, _, ⟨r⟩⟩
  let _ : DecidableEq (sinkOfLineProblem n).Q := inferInstanceAs (DecidableEq (Bool × Fin (n + 1)))
  let _ : DecidableEq (sinkOfLineProblem n).Ans := inferInstanceAs (DecidableEq (Option (Fin (n + 1))))
  obtain ⟨π, hdeg⟩ := queryRed_to_endOfLine_yields_ns_domain (sinkLineNSQueryDomain n) r
  have hlb := sinkLine_ns_degree_lower_bound π
  let L := Nat.log 2 (n + 2) + 1
  have hdm : (sinkLineNSQueryDomain n).degMul = 2 := rfl
  have hlin : 4 * (c * L ^ k) + (c * L ^ k) + (sinkLineNSQueryDomain n).degMul =
      (5 * c) * L ^ k + 2 := by
    rw [hdm]; ring
  have hup : n ≤ (5 * c + 2) * L ^ k :=
    le_trans (le_trans hlb hdeg) (hlin ▸ polylog_add_const_lt n)
  rw [Nat.div_one] at htail
  exact absurd (lt_of_le_of_lt hup htail) (Nat.lt_irrefl n)

/-- Strict inclusion `PPAD ⊊ PPADS` (`ppad_strict_subset_ppads`). -/
theorem ppad_strict_subset_ppads : QueryClassStrictSubset InPPAD InPPADS :=
  ⟨fun _ => ppad_subset_ppads, sinkOfLineProblem, sinkOfLine_in_ppads, sinkOfLine_not_in_ppad⟩

/-- Strict inclusion `PPADS ⊊ PPP` (`ppads_strict_subset_ppp`). -/
theorem ppads_strict_subset_ppp : QueryClassStrictSubset InPPADS InPPP :=
  ⟨fun _ => ppads_subset_ppp, pigeonProblem, pigeon_in_ppp, pigeon_not_in_ppads⟩

private theorem pigeon_target_pos {P : QueryTFNPProblem} {qd sd M : Nat}
    (f₀ : P.Q → P.Ans) (r : QueryReduces qd sd P (pigeonProblem M)) : 1 ≤ M :=
  Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _)
    ((r.queryMap ⟨0, Nat.zero_lt_succ M⟩).eval f₀).isLt)

/-- **Unconditional Separation `PPA ⊈ PPP` (`lonely_not_in_ppp`, BECR / GHJMPRT):**
`lonelyProblem ∉ InPPP` via `lonely_glueable_to_sinkOfLine`, `lonelySAQueryDomain`, and
`lonely_saPoly_degree_lower_bound` (`n / 2 ≤ π.degree`). -/
theorem lonely_not_in_ppp : ¬ InPPP lonelyProblem := by
  rintro ⟨c, k, hck⟩
  let C₁ := c + 1
  let C_deg := 16 * C₁ ^ 2 + 2 * C₁ + 5 * C₁ + 5
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 2 C_deg (2 * k) (by decide)
  let n := N₀
  have htail := hN₀ n (le_refl n)
  rcases hck n with ⟨M, _, ⟨r⟩⟩
  let f₀ : (lonelyProblem n).Q → (lonelyProblem n).Ans := fun _ => ⟨0, by omega⟩
  have hM : 1 ≤ M := pigeon_target_pos f₀ r
  let L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  let b := c * L ^ k
  let qd' := b + 1
  have hqd' : 1 ≤ qd' := Nat.le_add_left 1 b
  have hLk_le : L ^ k ≤ L ^ (2 * k) := Nat.pow_le_pow_right hL (by omega)
  have hL2k_pos : 1 ≤ L ^ (2 * k) := Nat.one_le_pow _ _ hL
  have hqd_bound : qd' ≤ C₁ * L ^ k := by
    have h1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ hL
    dsimp only [qd', b, C₁]
    nlinarith
  have h2b_lt : 2 * qd' + b < n := by
    have h3 : 2 * qd' + b ≤ (3 * C₁) * L ^ (2 * k) := by
      have hb_le : b ≤ C₁ * L ^ k := by dsimp only [b, C₁]; nlinarith
      calc 2 * qd' + b ≤ 2 * (C₁ * L ^ k) + C₁ * L ^ k := by omega
        _ = (3 * C₁) * L ^ k := by ring
        _ ≤ (3 * C₁) * L ^ (2 * k) := Nat.mul_le_mul_left _ hLk_le
    have hC3 : 3 * C₁ ≤ C_deg := by dsimp only [C_deg]; omega
    have hle : 2 * qd' + b ≤ C_deg * L ^ (2 * k) :=
      le_trans h3 (Nat.mul_le_mul_right _ hC3)
    have hdiv : n / 2 ≤ n := Nat.div_le_self n 2
    exact lt_of_le_of_lt hle (lt_of_lt_of_le htail hdiv)
  let r' : QueryReduces qd' b (lonelyProblem n) (pigeonProblem M) :=
    r.mono (Nat.le_add_right b 1) (le_refl b)
  let rSink := lonely_glueable_to_sinkOfLine hqd' hM h2b_lt r'
  let _ : DecidableEq (lonelyProblem n).Q := inferInstanceAs (DecidableEq (Fin (2 * n + 1)))
  let _ : DecidableEq (lonelyProblem n).Ans := inferInstanceAs (DecidableEq (Fin (2 * n + 1)))
  obtain ⟨π, hdeg⟩ := queryRed_to_sinkOfLine_yields_saPoly (lonelySAQueryDomain n) rSink
  have hlb := lonely_saPoly_degree_lower_bound n π
  have hqdSq : qd' * qd' ≤ C₁ ^ 2 * L ^ (2 * k) := by
    calc qd' * qd' ≤ (C₁ * L ^ k) * (C₁ * L ^ k) := Nat.mul_le_mul hqd_bound hqd_bound
      _ = C₁ ^ 2 * (L ^ k * L ^ k) := by ring
      _ = C₁ ^ 2 * L ^ (2 * k) := by rw [← Nat.pow_add, two_mul]
  have hsd_bound : max b (2 * qd') ≤ 2 * C₁ * L ^ (2 * k) := by
    have h1 : b ≤ 2 * C₁ * L ^ (2 * k) := by
      have hb1 : b ≤ C₁ * L ^ k := by dsimp only [b, C₁]; nlinarith
      calc b ≤ C₁ * L ^ k := hb1
        _ ≤ 2 * (C₁ * L ^ k) := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
        _ = 2 * C₁ * L ^ k := (mul_assoc _ _ _).symm
        _ ≤ 2 * C₁ * L ^ (2 * k) := Nat.mul_le_mul_left (2 * C₁) hLk_le
    have h2 : 2 * qd' ≤ 2 * C₁ * L ^ (2 * k) := by
      calc 2 * qd' ≤ 2 * (C₁ * L ^ k) := Nat.mul_le_mul_left 2 hqd_bound
        _ = 2 * C₁ * L ^ k := (mul_assoc _ _ _).symm
        _ ≤ 2 * C₁ * L ^ (2 * k) := Nat.mul_le_mul_left (2 * C₁) hLk_le
    exact max_le h1 h2
  have hup : n / 2 ≤ C_deg * L ^ (2 * k) := by
    calc n / 2 ≤ π.degree := hlb
      _ ≤ 4 * (4 * qd' * qd') + max b (2 * qd') + 2 := hdeg
      _ = 16 * (qd' * qd') + max b (2 * qd') + 2 := by ring
      _ ≤ 16 * (C₁ ^ 2 * L ^ (2 * k)) + 2 * C₁ * L ^ (2 * k) + 2 := by omega
      _ ≤ (16 * C₁ ^ 2 + 2 * C₁) * L ^ (2 * k) + 2 * L ^ (2 * k) := by
        have h2L : 2 ≤ 2 * L ^ (2 * k) := by omega
        calc 16 * (C₁ ^ 2 * L ^ (2 * k)) + 2 * C₁ * L ^ (2 * k) + 2
            = (16 * C₁ ^ 2 + 2 * C₁) * L ^ (2 * k) + 2 := by ring
          _ ≤ (16 * C₁ ^ 2 + 2 * C₁) * L ^ (2 * k) + 2 * L ^ (2 * k) := by omega
      _ = (16 * C₁ ^ 2 + 2 * C₁ + 2) * L ^ (2 * k) := by ring
      _ ≤ C_deg * L ^ (2 * k) := Nat.mul_le_mul_right _ (by dsimp only [C_deg]; omega)
  exact absurd (lt_of_le_of_lt hup htail) (Nat.lt_irrefl _)

/-- `lonelyProblem ∉ InPPADS`. -/
theorem lonely_not_in_ppads : ¬ InPPADS lonelyProblem :=
  fun h => lonely_not_in_ppp (ppads_subset_ppp h)

/-- `lonelyProblem ∉ InPPAD`. -/
theorem lonely_not_in_ppad : ¬ InPPAD lonelyProblem :=
  fun h => lonely_not_in_ppads (ppad_subset_ppads h)

/-- Strict inclusion `PPAD ⊊ PPA` (`ppad_strict_subset_ppa`). -/
theorem ppad_strict_subset_ppa : QueryClassStrictSubset InPPAD InPPA :=
  ⟨fun _ => ppad_subset_ppa, lonelyProblem, lonely_in_ppa, lonely_not_in_ppad⟩

/-- Incomparability `PPA ⋈ PPP` (`ppa_incomparable_ppp`). -/
theorem ppa_incomparable_ppp : QueryClassIncomparable InPPA InPPP :=
  ⟨⟨lonelyProblem, lonely_in_ppa, lonely_not_in_ppp⟩,
   ⟨pigeonProblem, pigeon_in_ppp, pigeon_not_in_ppa⟩⟩

/-- Non-inclusion `PPA ⊈ PPADS` (`ppa_not_subset_ppads`). -/
theorem ppa_not_subset_ppads : QueryClassNotSubset InPPA InPPADS :=
  ⟨lonelyProblem, lonely_in_ppa, lonely_not_in_ppads⟩

/-- **Unconditional Separation `PPA_q ⊈ PPA_p` for Distinct Primes `p ≠ q` (`gridTseitinModQ_not_in_ppap`,
BCEIP 1998):**
For any distinct primes `p ≠ q`, `gridTseitinModQProblem q ∉ InPPAP p` by compiling any putative
polylog `ModPCount p` reduction through `gridTseitinNSQueryDomain` (`degMul = 9`) into
`NSProof (ZMod p) (gridTseitinNSAxioms p q m)`, contradicting `gridTseitinModQ_ns_degree_lower_bound`
(`(m + 2)^3 / 9 ≤ π.degree`). -/
theorem gridTseitinModQ_not_in_ppap {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) :
    ¬ InPPAP p hp.two_le (fun m => gridTseitinModQProblem q m hq.two_le) := by
  rintro ⟨c, k, hck⟩
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 9 ((p + 2) * c + 9) k (by decide)
  let m := N₀
  have htail := hN₀ m (le_refl m)
  rcases hck m with ⟨M, _, ⟨r⟩⟩
  let dom := gridTseitinNSQueryDomain p q m hp.two_le hq.two_le
  let _ : DecidableEq (gridTseitinModQProblem q m hq.two_le).Q :=
    inferInstanceAs (DecidableEq (Fin (tseitinGrid m).numE))
  let _ : DecidableEq (gridTseitinModQProblem q m hq.two_le).Ans := inferInstanceAs (DecidableEq (Fin q))
  obtain ⟨π, hdeg⟩ := queryRed_to_modPCount_yields_ns_domain hp.two_le dom r
  have hlb := gridTseitinModQ_ns_degree_lower_bound hp hq hne π
  let L := Nat.log 2 (m + 2) + 1
  have hdm : dom.degMul = 9 := rfl
  have hm_le_cube : m ≤ (m + 2) ^ 3 := by
    have h1 : m + 2 ≤ (m + 2) ^ 3 :=
      Nat.le_self_pow (by decide : 3 ≠ 0) (m + 2)
    omega
  have hm_div : m / 9 ≤ (m + 2) ^ 3 / 9 := Nat.div_le_div_right hm_le_cube
  have hlin : (p + 1) * (c * L ^ k) + (c * L ^ k) + dom.degMul =
      (p + 2) * c * L ^ k + 9 := by
    rw [hdm]; ring
  have hup : m / 9 ≤ ((p + 2) * c + 9) * L ^ k :=
    le_trans hm_div (le_trans (le_trans hlb hdeg) (hlin ▸ polylog_add_const_lt m))
  exact absurd (lt_of_le_of_lt hup htail) (Nat.lt_irrefl _)

/-- **Unconditional Modular Incomparability `PPA_p ⋈ PPA_q` (`ppap_incomparable_of_ne_prime`,
BCEIP 1998):**
For all distinct primes `p ≠ q`, `gridTseitinModQProblem q ∈ PPA_q \ PPA_p` and
`gridTseitinModQProblem p ∈ PPA_p \ PPA_q`. -/
theorem ppap_incomparable_of_ne_prime {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hne : p ≠ q) :
    QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le) :=
  ⟨⟨fun m => gridTseitinModQProblem p m hp.two_le,
     gridTseitinModQ_in_ppap hp.two_le,
     gridTseitinModQ_not_in_ppap hq hp hne.symm⟩,
   ⟨fun m => gridTseitinModQProblem q m hq.two_le,
     gridTseitinModQ_in_ppap hq.two_le,
     gridTseitinModQ_not_in_ppap hp hq hne⟩⟩

/-- **Unconditional Separation `PPA ⋈ PPA_p` for Every Odd Prime `p ≠ 2` (`ppa_incomparable_ppap_odd_prime`):** -/
theorem ppa_incomparable_ppap_odd_prime {p : Nat} (hp : Nat.Prime p) (hne : p ≠ 2) :
    QueryClassIncomparable InPPA (InPPAP p hp.two_le) :=
  ⟨⟨fun m => gridTseitinModQProblem 2 m (by decide),
     ppa2_subset_ppa (gridTseitinModQ_in_ppap (by decide)),
     gridTseitinModQ_not_in_ppap hp Nat.prime_two hne⟩,
   ⟨fun m => gridTseitinModQProblem p m hp.two_le,
     gridTseitinModQ_in_ppap hp.two_le,
     fun h => gridTseitinModQ_not_in_ppap Nat.prime_two hp hne.symm (ppa_subset_ppa2 h)⟩⟩

/-! ## Section 4: `SoD` Exponential Unary-SA Bound (`PLS ⊈ PPP`) & Full `PLS` Pentagram -/

private theorem sod_polylog_bound_helper (b L k C_d c : Nat)
    (hL : 1 ≤ L) (hLk : L ^ k ≤ L ^ (2 * k + 1)) (hL2k : L ^ (2 * k) * L = L ^ (2 * k + 1))
    (hb : b = c * L ^ k) (hqd_le : (3 * b + 2 * (b + 4) + 1) ^ 2 ≤ C_d * L ^ (2 * k))
    (hd_le : 4 * (3 * b + 2 * (b + 4) + 1) ^ 2 + max b (3 * b + 2 * (b + 4) + 1) + 2 ≤
      C_d * L ^ (2 * k)) :
    let qd' := (3 * b + 2 * (b + 4) + 1) ^ 2
    let d := 4 * qd' + max b (3 * b + 2 * (b + 4) + 1) + 2
    3 * b + 9 + 48 * qd' * L + 36 * d * L + 1 ≤
      (3 * c + 9 + 48 * C_d + 36 * C_d + 1) * L ^ (2 * k + 1) := by
  dsimp only
  have h1 : 1 ≤ L ^ (2 * k + 1) := Nat.one_le_pow _ _ hL
  have h3b : 3 * b + 9 ≤ (3 * c + 9) * L ^ (2 * k + 1) := by
    have h1' : 1 ≤ L ^ k := Nat.one_le_pow _ _ hL
    calc 3 * b + 9 = 3 * c * L ^ k + 9 := by rw [hb]; ring
      _ ≤ 3 * c * L ^ k + 9 * L ^ k := Nat.add_le_add_left (Nat.le_mul_of_pos_right 9 h1') _
      _ = (3 * c + 9) * L ^ k := by ring
      _ ≤ (3 * c + 9) * L ^ (2 * k + 1) := Nat.mul_le_mul_left _ hLk
  have hqdL : 48 * (3 * b + 2 * (b + 4) + 1) ^ 2 * L ≤ 48 * C_d * L ^ (2 * k + 1) := by
    calc 48 * (3 * b + 2 * (b + 4) + 1) ^ 2 * L
        ≤ 48 * (C_d * L ^ (2 * k)) * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_left 48 hqd_le)
      _ = 48 * C_d * (L ^ (2 * k) * L) := by ring
      _ = 48 * C_d * L ^ (2 * k + 1) := by rw [hL2k]
  have hdL : 36 * (4 * (3 * b + 2 * (b + 4) + 1) ^ 2 +
      max b (3 * b + 2 * (b + 4) + 1) + 2) * L ≤ 36 * C_d * L ^ (2 * k + 1) := by
    calc 36 * (4 * (3 * b + 2 * (b + 4) + 1) ^ 2 + max b (3 * b + 2 * (b + 4) + 1) + 2) * L
        ≤ 36 * (C_d * L ^ (2 * k)) * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_left 36 hd_le)
      _ = 36 * C_d * (L ^ (2 * k) * L) := by ring
      _ = 36 * C_d * L ^ (2 * k + 1) := by rw [hL2k]
  calc 3 * b + 9 + 48 * (3 * b + 2 * (b + 4) + 1) ^ 2 * L +
        36 * (4 * (3 * b + 2 * (b + 4) + 1) ^ 2 + max b (3 * b + 2 * (b + 4) + 1) + 2) * L + 1
      ≤ (3 * c + 9) * L ^ (2 * k + 1) + 48 * C_d * L ^ (2 * k + 1) +
        36 * C_d * L ^ (2 * k + 1) + 1 * L ^ (2 * k + 1) := by omega
    _ = (3 * c + 9 + 48 * C_d + 36 * C_d + 1) * L ^ (2 * k + 1) := by ring

/-- **Unconditional Separation `PLS ⊈ PPP` (`sod_not_in_ppp`, GHJMPRT 2022 / 2024):**
The split-activity Sink-of-DAG problem `sodProblem` lies in `PLS \ PPP`. Every putative
polylogarithmic reduction to `pigeonProblem M` (`M ≤ 2^b`) compiles via
`sod_glueable_to_sinkOfLine` (`GHJMPRT Lemma 13`) and `queryRed_to_sinkOfLine_yields_bounded_saPoly`
over `sodSAQueryDomain` (`NoJunta`) into a unary Sherali–Adams refutation of degree `d = O(b^2)`
and junta weight sum `≤ 2^{polylog n}`, contradicting the exponential `(8 / 5) ^ (sodSub n - 1)`
lower bound `sod_saPoly_degree_lower_bound_one`. -/
theorem sod_not_in_ppp : ¬ InPPP sodProblem := by
  rintro ⟨c, k, hck⟩
  let C₁ := 5 * c + 9
  let C_d := 5 * C₁ ^ 2 + 2
  let C_E := 3 * c + 9 + 48 * C_d + 36 * C_d + 1
  let C_big := 2 * C_E + (1 + 32 * (3 * C_d + 2) ^ 2) + (12 * c + 25) + 1
  let K_big := 4 * k + 1
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 1 C_big K_big (by decide)
  let n := N₀
  have htail : C_big * (Nat.log 2 (n + 2) + 1) ^ K_big < n := by
    have h0 := hN₀ n (le_refl n)
    rwa [Nat.div_one] at h0
  rcases hck n with ⟨M, hM_le, ⟨r⟩⟩
  let f₀ : (sodProblem n).Q → (sodProblem n).Ans :=
    fun _ => ⟨0, lt_of_lt_of_le (by omega) (sodSide_ge n)⟩
  have hM : 1 ≤ M := pigeon_target_pos f₀ r
  let L := Nat.log 2 (n + 2) + 1
  have hL : 1 ≤ L := Nat.le_add_left 1 _
  let b := c * L ^ k
  have htailL : C_big * L ^ K_big < n := htail
  have hMb : M ≤ 2 ^ b := hM_le
  have hLk_2k : L ^ k ≤ L ^ (2 * k) := Nat.pow_le_pow_right hL (by omega)
  have hL2k_4k : L ^ (2 * k) ≤ L ^ K_big := Nat.pow_le_pow_right hL (by dsimp only [K_big]; omega)
  have hL4k_K : L ^ (4 * k) ≤ L ^ K_big := Nat.pow_le_pow_right hL (by dsimp only [K_big]; omega)
  have hL2k1_K : L ^ (2 * k + 1) ≤ L ^ K_big := Nat.pow_le_pow_right hL (by dsimp only [K_big]; omega)
  have hLk_K : L ^ k ≤ L ^ K_big := le_trans hLk_2k hL2k_4k
  have hLk_2k1 : L ^ k ≤ L ^ (2 * k + 1) := Nat.pow_le_pow_right hL (by omega)
  have hL2k_mul : L ^ (2 * k) * L = L ^ (2 * k + 1) := by rw [Nat.pow_succ]
  have h1_Lk : 1 ≤ L ^ k := Nat.one_le_pow _ _ hL
  have h1_L2k : 1 ≤ L ^ (2 * k) := Nat.one_le_pow _ _ hL
  have h1_L4k : 1 ≤ L ^ (4 * k) := Nat.one_le_pow _ _ hL
  have h1_LK : 1 ≤ L ^ K_big := Nat.one_le_pow _ _ hL
  have hn_lt_side : n ≤ sodSide n := by
    have hsub : n ≤ sodSub n := by dsimp only [sodSub]; omega
    have hge1 : 1 ≤ sodSub n := le_trans (by omega : 1 ≤ 32) (sodSub_ge n)
    have : sodSub n ≤ sodSub n * sodSub n := Nat.le_mul_of_pos_right _ hge1
    dsimp only [sodSide]
    omega
  have hsmall : 6 * b + 6 * b + 25 ≤ sodSide n := by
    have h1 : 6 * b + 6 * b + 25 = 12 * c * L ^ k + 25 := by dsimp only [b]; ring
    have h2 : 12 * c * L ^ k + 25 ≤ (12 * c + 25) * L ^ K_big := by
      calc 12 * c * L ^ k + 25 ≤ 12 * c * L ^ K_big + 25 * L ^ K_big := by
            exact Nat.add_le_add (Nat.mul_le_mul_left (12 * c) hLk_K) (Nat.mul_le_mul_left 25 h1_LK)
        _ = (12 * c + 25) * L ^ K_big := by ring
    have h3 : (12 * c + 25) * L ^ K_big ≤ C_big * L ^ K_big :=
      Nat.mul_le_mul_right _ (by dsimp only [C_big]; omega)
    have hC_le : C_big * L ^ K_big ≤ sodSide n :=
      le_trans (Nat.le_of_lt (by simpa [L] using htail)) hn_lt_side
    omega
  let rSink := sod_glueable_to_sinkOfLine hM hsmall r
  obtain ⟨π, hdeg_pi, _, hjw⟩ :=
    queryRed_to_sinkOfLine_yields_bounded_saPoly (sodSAQueryDomain n) (sodSAQueryDomain_noJunta n) rSink
  let qd' := (3 * b + 2 * (b + 4) + 1) ^ 2
  let sd' := max b (3 * b + 2 * (b + 4) + 1)
  let d := 4 * qd' + sd' + 2
  have h5b : 3 * b + 2 * (b + 4) + 1 ≤ C₁ * L ^ k := by
    have : 3 * b + 2 * (b + 4) + 1 = 5 * c * L ^ k + 9 := by dsimp only [b]; ring
    calc 3 * b + 2 * (b + 4) + 1 = 5 * c * L ^ k + 9 := this
      _ ≤ 5 * c * L ^ k + 9 * L ^ k := Nat.add_le_add_left (Nat.le_mul_of_pos_right 9 h1_Lk) _
      _ = C₁ * L ^ k := by dsimp only [C₁]; ring
  have hqd_le : qd' ≤ C_d * L ^ (2 * k) := by
    have hsq : qd' ≤ (C₁ * L ^ k) ^ 2 := Nat.pow_le_pow_left h5b 2
    have heq : (C₁ * L ^ k) ^ 2 = C₁ ^ 2 * L ^ (2 * k) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm k 2]
    have hc1 : C₁ ^ 2 ≤ C_d := by dsimp only [C_d]; omega
    exact le_trans hsq (le_trans (le_of_eq heq) (Nat.mul_le_mul_right (L ^ (2 * k)) hc1))
  have hsd_le : sd' ≤ C₁ * L ^ k := by
    refine max_le ?_ h5b
    have hbc : b ≤ C₁ * L ^ k := by dsimp only [b, C₁]; nlinarith
    exact hbc
  have hd_le : d ≤ C_d * L ^ (2 * k) := by
    have hsd2 : sd' ≤ C₁ ^ 2 * L ^ (2 * k) := by
      have hC1 : C₁ ≤ C₁ ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) C₁
      exact le_trans hsd_le (Nat.mul_le_mul hC1 hLk_2k)
    have hqd_le' : qd' ≤ C₁ ^ 2 * L ^ (2 * k) := by
      have hsq : qd' ≤ (C₁ * L ^ k) ^ 2 := Nat.pow_le_pow_left h5b 2
      have heq : (C₁ * L ^ k) ^ 2 = C₁ ^ 2 * L ^ (2 * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm k 2]
      exact le_trans hsq (le_of_eq heq)
    calc d = 4 * qd' + sd' + 2 := rfl
      _ ≤ 4 * (C₁ ^ 2 * L ^ (2 * k)) + C₁ ^ 2 * L ^ (2 * k) + 2 * L ^ (2 * k) := by
          have h2L : 2 ≤ 2 * L ^ (2 * k) := by omega
          omega
      _ = C_d * L ^ (2 * k) := by dsimp only [C_d]; ring
  have hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1 := by
    have h3d : 3 * d + 2 ≤ (3 * C_d + 2) * L ^ (2 * k) := by
      calc 3 * d + 2 ≤ 3 * (C_d * L ^ (2 * k)) + 2 * L ^ (2 * k) := by omega
        _ = (3 * C_d + 2) * L ^ (2 * k) := by ring
    have h3dSq : (3 * d + 2) ^ 2 ≤ (3 * C_d + 2) ^ 2 * L ^ (4 * k) := by
      have hsq := Nat.pow_le_pow_left h3d 2
      have heq : ((3 * C_d + 2) * L ^ (2 * k)) ^ 2 = (3 * C_d + 2) ^ 2 * L ^ (4 * k) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
        congr 1; congr 1; ring
      exact le_trans hsq (le_of_eq heq)
    have htot : 1 + 32 * (3 * d + 2) ^ 2 ≤ (1 + 32 * (3 * C_d + 2) ^ 2) * L ^ (4 * k) := by
      calc 1 + 32 * (3 * d + 2) ^ 2
          ≤ 1 * L ^ (4 * k) + 32 * ((3 * C_d + 2) ^ 2 * L ^ (4 * k)) := by omega
        _ = (1 + 32 * (3 * C_d + 2) ^ 2) * L ^ (4 * k) := by ring
    have htotK : 1 + 32 * (3 * d + 2) ^ 2 ≤ C_big * L ^ K_big := by
      refine le_trans htot (Nat.mul_le_mul ?_ hL4k_K)
      dsimp only [C_big]; omega
    have hsub1 : sodSub n - 1 = n + 31 := by dsimp only [sodSub]; omega
    exact le_trans htotK (by omega)
  have hlb := sod_saPoly_degree_lower_bound_one n d π hdeg_pi hd_side
  have hn_lt : n + 2 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have hsub_pow : sodSub n ≤ 2 ^ (6 * L) := by
    have h1 : sodSub n ≤ 32 * (n + 2) := by dsimp only [sodSub]; omega
    have h2 : 32 * (n + 2) ≤ 2 ^ 5 * 2 ^ L := Nat.mul_le_mul_left 32 (Nat.le_of_lt hn_lt)
    have h3 : 2 ^ 5 * 2 ^ L = 2 ^ (5 + L) := (Nat.pow_add 2 5 L).symm
    have h4 : 5 + L ≤ 6 * L := by omega
    exact le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) (Nat.pow_le_pow_right (by decide) h4)))
  have hside_pow : sodSide n ≤ 2 ^ (12 * L) := by
    have h1 : sodSide n ≤ 2 ^ (6 * L) * 2 ^ (6 * L) := by
      dsimp only [sodSide]; exact Nat.mul_le_mul hsub_pow hsub_pow
    have h2 : 2 ^ (6 * L) * 2 ^ (6 * L) = 2 ^ (12 * L) := by
      rw [← Nat.pow_add]; congr 1; omega
    exact le_trans h1 (le_of_eq h2)
  have hans_pow : max (sodSAQueryDomain n).ansList.length 2 ≤ 2 ^ (12 * L) := by
    have hans_eq : (sodSAQueryDomain n).ansList.length = sodSide n := List.length_finRange
    rw [hans_eq, max_eq_left (le_trans (by decide : 2 ≤ 1024) (sodSide_ge n))]
    exact hside_pow
  have hjw_pow : (π.juntaTerms.map SAJuntaTerm.coeff).sum ≤ 2 ^ (3 * b + 9 + 48 * qd' * L) := by
    have h2M : 2 * M + 2 ≤ 2 ^ (b + 2) := by
      have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
      have hp2 : 2 ^ (b + 2) = 4 * 2 ^ b := by
        rw [Nat.pow_add 2 b 2]; norm_num; exact Nat.mul_comm _ 4
      omega
    have h5M : 5 * (2 * M + 2) ^ 3 ≤ 2 ^ (3 * b + 9) := by
      have h5 : 5 ≤ 2 ^ 3 := by decide
      have hc : (2 * M + 2) ^ 3 ≤ (2 ^ (b + 2)) ^ 3 := Nat.pow_le_pow_left h2M 3
      have hmul : 5 * (2 * M + 2) ^ 3 ≤ 2 ^ 3 * (2 ^ (b + 2)) ^ 3 := Nat.mul_le_mul h5 hc
      have heq : 2 ^ 3 * (2 ^ (b + 2)) ^ 3 = 2 ^ (3 * b + 9) := by
        rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
      exact le_trans hmul (le_of_eq heq)
    have hans_qd : (max (sodSAQueryDomain n).ansList.length 2) ^ (4 * qd') ≤ 2 ^ (48 * qd' * L) := by
      have h1 := Nat.pow_le_pow_left hans_pow (4 * qd')
      have heq : (2 ^ (12 * L)) ^ (4 * qd') = 2 ^ (48 * qd' * L) := by
        rw [← Nat.pow_mul]; congr 1; ring
      exact le_trans h1 (le_of_eq heq)
    have hmul : 5 * (2 * M + 2) ^ 3 * (max (sodSAQueryDomain n).ansList.length 2) ^ (4 * qd') ≤
        2 ^ (3 * b + 9) * 2 ^ (48 * qd' * L) :=
      Nat.mul_le_mul h5M hans_qd
    have heq : 2 ^ (3 * b + 9) * 2 ^ (48 * qd' * L) = 2 ^ (3 * b + 9 + 48 * qd' * L) :=
      (Nat.pow_add 2 _ _).symm
    exact le_trans hjw (le_trans hmul (le_of_eq heq))
  have hside_3d : sodSide n ^ (3 * d) ≤ 2 ^ (36 * d * L) := by
    have h1 := Nat.pow_le_pow_left hside_pow (3 * d)
    have heq : (2 ^ (12 * L)) ^ (3 * d) = 2 ^ (36 * d * L) := by
      rw [← Nat.pow_mul]; congr 1; ring
    exact le_trans h1 (le_of_eq heq)
  let E_act := 3 * b + 9 + 48 * qd' * L + 36 * d * L
  have hrhs_nat : 1 + (π.juntaTerms.map SAJuntaTerm.coeff).sum * sodSide n ^ (3 * d) ≤
      2 ^ (E_act + 1) := by
    have hmul : (π.juntaTerms.map SAJuntaTerm.coeff).sum * sodSide n ^ (3 * d) ≤ 2 ^ E_act := by
      calc (π.juntaTerms.map SAJuntaTerm.coeff).sum * sodSide n ^ (3 * d)
          ≤ 2 ^ (3 * b + 9 + 48 * qd' * L) * 2 ^ (36 * d * L) := Nat.mul_le_mul hjw_pow hside_3d
        _ = 2 ^ E_act := (Nat.pow_add 2 _ _).symm
    have h1_pow : 1 ≤ 2 ^ E_act := Nat.one_le_two_pow
    have hpow : 2 ^ E_act + 2 ^ E_act = 2 ^ (E_act + 1) := by
      rw [Nat.pow_succ 2 E_act, Nat.mul_two]
    omega
  have hE_bound : E_act + 1 ≤ C_E * L ^ (2 * k + 1) :=
    sod_polylog_bound_helper b L k C_d c hL hLk_2k1 hL2k_mul rfl hqd_le hd_le
  have hrhs_rat : 1 + ((π.juntaTerms.map SAJuntaTerm.coeff).sum : ℚ) * ((sodSide n : ℚ) ^ (3 * d)) ≤
      (2 : ℚ) ^ (E_act + 1) := by
    exact_mod_cast hrhs_nat
  have hpow_strict : (2 : ℚ) ^ (E_act + 1) < (8 / 5 : ℚ) ^ (2 * (E_act + 1)) := by
    have hlt2 : (2 : ℚ) < 64 / 25 := by norm_num
    have hpow1 : (2 : ℚ) ^ (E_act + 1) < (64 / 25 : ℚ) ^ (E_act + 1) :=
      pow_lt_pow_left₀ hlt2 (by norm_num) (Nat.succ_ne_zero _)
    have h64 : (64 / 25 : ℚ) = (8 / 5 : ℚ) ^ 2 := by norm_num
    have hpow2 : (64 / 25 : ℚ) ^ (E_act + 1) = (8 / 5 : ℚ) ^ (2 * (E_act + 1)) := by
      rw [h64, ← pow_mul]
    exact lt_of_lt_of_eq hpow1 hpow2
  have h2E_le : 2 * (E_act + 1) ≤ sodSub n - 1 := by
    have h1 : 2 * (E_act + 1) ≤ 2 * C_E * L ^ (2 * k + 1) := by
      calc 2 * (E_act + 1) ≤ 2 * (C_E * L ^ (2 * k + 1)) := Nat.mul_le_mul_left 2 hE_bound
        _ = 2 * C_E * L ^ (2 * k + 1) := by ring
    have h2 : 2 * C_E * L ^ (2 * k + 1) ≤ C_big * L ^ K_big := by
      refine Nat.mul_le_mul ?_ hL2k1_K
      dsimp only [C_big]; omega
    have hsub1 : sodSub n - 1 = n + 31 := by dsimp only [sodSub]; omega
    exact le_trans (le_trans h1 h2) (by omega)
  have hpow_mono : (8 / 5 : ℚ) ^ (2 * (E_act + 1)) ≤ (8 / 5 : ℚ) ^ (sodSub n - 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 8 / 5) h2E_le
  exact absurd (lt_of_le_of_lt (le_trans hlb hrhs_rat) (lt_of_lt_of_le hpow_strict hpow_mono))
    (lt_irrefl _)

/-- `sodProblem ∉ InPPADS` (hence `PLS ⊈ PPADS`). -/
theorem sod_not_in_ppads : ¬ InPPADS sodProblem :=
  fun h => sod_not_in_ppp (ppads_subset_ppp h)

/-- `sodProblem ∉ InPPAD` (hence `PLS ⊈ PPAD`). -/
theorem sod_not_in_ppad : ¬ InPPAD sodProblem :=
  fun h => sod_not_in_ppads (ppad_subset_ppads h)

/-- Incomparability `PLS ⋈ PPAD` (`pls_incomparable_ppad`). -/
theorem pls_incomparable_ppad : QueryClassIncomparable InPLS InPPAD :=
  ⟨⟨sodProblem, sod_in_pls, sod_not_in_ppad⟩,
   ⟨endOfLineProblem, endOfLine_in_ppad, endOfLine_not_in_pls⟩⟩

/-- Incomparability `PLS ⋈ PPADS` (`pls_incomparable_ppads`). -/
theorem pls_incomparable_ppads : QueryClassIncomparable InPLS InPPADS :=
  ⟨⟨sodProblem, sod_in_pls, sod_not_in_ppads⟩,
   ⟨sinkOfLineProblem, sinkOfLine_in_ppads, sinkOfLine_not_in_pls⟩⟩

/-- Incomparability `PLS ⋈ PPA` (`pls_incomparable_ppa`). -/
theorem pls_incomparable_ppa : QueryClassIncomparable InPLS InPPA :=
  ⟨⟨pyrSearchProblem, pyr_in_pls, pyr_not_in_ppa⟩,
   ⟨lonelyProblem, lonely_in_ppa, lonely_not_in_pls⟩⟩

/-- Incomparability `PLS ⋈ PPP` (`pls_incomparable_ppp`). -/
theorem pls_incomparable_ppp : QueryClassIncomparable InPLS InPPP :=
  ⟨⟨sodProblem, sod_in_pls, sod_not_in_ppp⟩,
   ⟨pigeonProblem, pigeon_in_ppp, pigeon_not_in_pls⟩⟩

/-- Non-inclusion `PLS ⊈ PPA_p` for every prime `p` (`pls_not_subset_ppap`). -/
theorem pls_not_subset_ppap {p : Nat} (hp : Nat.Prime p) :
    QueryClassNotSubset InPLS (InPPAP p hp.two_le) :=
  ⟨pyrSearchProblem, pyr_in_pls, pyr_not_in_ppap hp⟩

/-- Strict inclusion `PPAD ∩ PLS ⊊ PPAD` (`ppad_cap_pls_strict_subset_ppad`). -/
theorem ppad_cap_pls_strict_subset_ppad : QueryClassStrictSubset InPPADCapPLS InPPAD :=
  ⟨fun _ => ppad_cap_pls_subset_ppad, endOfLineProblem, endOfLine_in_ppad,
   fun h => endOfLine_not_in_pls (ppad_cap_pls_subset_pls h)⟩

/-- Strict inclusion `PPAD ∩ PLS ⊊ PLS` (`ppad_cap_pls_strict_subset_pls`). -/
theorem ppad_cap_pls_strict_subset_pls : QueryClassStrictSubset InPPADCapPLS InPLS :=
  ⟨fun _ => ppad_cap_pls_subset_pls, sodProblem, sod_in_pls,
   fun h => sod_not_in_ppad (ppad_cap_pls_subset_ppad h)⟩

/-! ## Section 5: Complete Black-Box `TFNP` Pentagram Synthesis -/

/-- **Complete Black-Box `TFNP` Pentagram Separations (`tfnp_blackbox_pentagram_separations`):**
Unifies every unconditional inclusion and oracle separation across the black-box `TFNP` pentagram
(`PPAD`, `PPADS`, `PPA`, `PPA_p`, `PPP`, `PWPP`, `PLS`, and `PPAD ∩ PLS`):
1. Strict chain `PPAD ⊊ PPADS ⊊ PPP`, plus `PWPP ⊆ PPP`;
2. Strict inclusion `PPAD ⊊ PPA` and equality `PPA = PPA_2`;
3. Incomparabilities `PPA ⋈ PPP`, `PPA ⊈ PPADS`, and `PPP ⊈ PPA_p` for all primes `p`;
4. Modular prime incomparabilities `PPA_p ⋈ PPA_q` for all distinct primes `p ≠ q`, and `PPA ⋈ PPA_p`
   for all odd primes `p ≠ 2`;
5. Full `PLS` pentagram incomparability `PLS ⋈ {PPAD, PPADS, PPA, PPP}`, `PLS ⊈ PPA_p` for all
   primes `p`, and strict inclusions `PPAD ∩ PLS ⊊ PPAD` and `PPAD ∩ PLS ⊊ PLS`. -/
theorem tfnp_blackbox_pentagram_separations :
    (QueryClassStrictSubset InPPAD InPPADS ∧
     QueryClassStrictSubset InPPADS InPPP ∧
     (∀ F, InPWPP F → InPPP F)) ∧
    (QueryClassStrictSubset InPPAD InPPA ∧
     (∀ F, InPPA F ↔ InPPAP 2 (by decide) F)) ∧
    (QueryClassIncomparable InPPA InPPP ∧
     QueryClassNotSubset InPPA InPPADS ∧
     (∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPPP (InPPAP p hp.two_le))) ∧
    ((∀ {p q : Nat} (hp : Nat.Prime p) (hq : Nat.Prime q), p ≠ q →
        QueryClassIncomparable (InPPAP p hp.two_le) (InPPAP q hq.two_le)) ∧
     (∀ {p : Nat} (hp : Nat.Prime p), p ≠ 2 →
        QueryClassIncomparable InPPA (InPPAP p hp.two_le))) ∧
    (QueryClassIncomparable InPLS InPPAD ∧
     QueryClassIncomparable InPLS InPPADS ∧
     QueryClassIncomparable InPLS InPPA ∧
     QueryClassIncomparable InPLS InPPP ∧
     (∀ {p : Nat} (hp : Nat.Prime p), QueryClassNotSubset InPLS (InPPAP p hp.two_le)) ∧
     QueryClassStrictSubset InPPADCapPLS InPPAD ∧
     QueryClassStrictSubset InPPADCapPLS InPLS) :=
  ⟨⟨ppad_strict_subset_ppads, ppads_strict_subset_ppp, fun _ => pwpp_subset_ppp⟩,
   ⟨ppad_strict_subset_ppa, ppa_eq_ppa2⟩,
   ⟨ppa_incomparable_ppp, ppa_not_subset_ppads,
     fun hp => ⟨pigeonProblem, pigeon_in_ppp, pigeon_not_in_ppap hp⟩⟩,
   ⟨fun hp hq hne => ppap_incomparable_of_ne_prime hp hq hne,
    fun hp hne => ppa_incomparable_ppap_odd_prime hp hne⟩,
   ⟨pls_incomparable_ppad, pls_incomparable_ppads, pls_incomparable_ppa, pls_incomparable_ppp,
    fun hp => pls_not_subset_ppap hp,
    ppad_cap_pls_strict_subset_ppad, ppad_cap_pls_strict_subset_pls⟩⟩

end PNP.BCEIPTFNP
