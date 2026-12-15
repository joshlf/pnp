/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bryant86OBDDCore
import PNP.Bryant86CanonicityAndApplyCore
import PNP.Bryant86OrderingSeparationTheorem
import PNP.ZhiR24CFLOBDDCore
import PNP.ZhiR24CanonicityAndQuasiOBDD
import PNP.ZhiR24SeparationTheorems

/-!
# Zhi–Reps (`ZhiR24`) CFLOBDD vs. OBDD Polynomial & Cubic Separation Atlas

Clean-anchor unifying atlas for Xusheng Zhi and Thomas Reps, *"Polynomial Bounds of CFLOBDDs against
BDDs"* (*ACM TOPLAS* 47(1), 2025, `doi:10.1145/3716313` / `arXiv:2406.01525v2`), importing zero
Mathlib modules directly and isolating strictly on top of `PNP.Bryant86OBDDCore`,
`PNP.Bryant86CanonicityAndApplyCore`, `PNP.Bryant86OrderingSeparationTheorem`, and the three
`ZhiR24*` modules:

1. **Packaged Upper & Lower Bound Interfaces:** `ZhiR24PolynomialBoundsPackage` (with
   constructive ROBDD-to-CFLOBDD packager `mkZhiR24PolynomialBoundsPackage` eliminating `[26, Thm
   3.2.3]` via `fillSkips`) and `ZhiR24TightCubicPackage` (with constructive `f_k` packager
   `mkZhiR24TightCubicPackage`).
2. **Constructive Foundations & Eliminations:** operational matched-path semantics
   (`L(l) = 5 * 2^l - 4`, `Var(l) = 2^l`), full CFLOBDD canonicity (`cflobdd_canonicity`) and
   `Bell(4) = 15` level-1 characterization (`allLevel1Protos_valid_nodup`, `mem_allLevel1Protos`),
   plus elimination of `[20, Thm 4.3]` (`thm43a_surj`, `thm43b_surj`) and `[26, Thm 3.2.3]`
   (`fillSkips_spec`, `thm410_phi_onto`, `cor411_level_locality`).
3. **Executable Witness & Negative-Control Suite (`decide` / proof-only):** `L(0..3)`, `Bell(4) =
   15`, all 5 Definition A.1 invariant rejections (`Inv (1)`, `(2a)`, `(2b)`, `(3)`, `(4)`), the
   exact `k = 6` half-open overlap negative control (`a_0(6) + 6 = 38 > 34 = a_1(6) - 6`) vs.
   `k = 7` disjointness (`2 * 7 = 14 < 16 = 2^(7 - 3)`), Footnote 11 quasi-reduced OBDD node counts
   (`1294` at `k = 7`, `2632` at `k = 8`), and the `k = 7` tight cubic + `Bryant86` separation
   witnesses.
4. **Unified Synthesis (`zhir24_unified_synthesis`):** single-entry theorem joining all
   operational, canonicity, quasi-OBDD, polynomial upper-bound, tight cubic lower-bound, negative-
   control, and `Bryant86` ordering-separation results.
-/

set_option autoImplicit false

namespace PNP.ZhiR24CFLOBDDAtlas

open PNP.Bryant86OBDDCore
open PNP.Bryant86OrderingSeparationTheorem
open PNP.ZhiR24CFLOBDDCore hiding numGroupings numVertices numEdges
open PNP.ZhiR24CanonicityAndQuasiOBDD
open PNP.ZhiR24SeparationTheorems

/-! ## Section 1: Packaged Polynomial Upper & Tight Cubic Lower Bound Structures -/

/-- Packaged polynomial size upper bounds for a canonical `CFLOBDD k Bool` matching any
well-ordered `OBDD (2 ^ k)` under variable permutation `π`, carrying both the constructive
`fillSkips` quasi-reduced OBDD `B` (Theorems 5.1/5.3/5.5) and Corollary 5.4 ROBDD bounds. -/
structure ZhiR24PolynomialBoundsPackage where
  -- Binary logarithm `k` of the `2 ^ k` Boolean variable count.
  k : Nat
  -- Variable permutation `π` over `Fin (2 ^ k)`.
  pi : Equiv.Perm (Fin (2 ^ k))
  -- Source well-ordered (in particular reduced) OBDD over `2 ^ k` variables.
  G : OBDD (2 ^ k)
  -- Equivalent canonical `CFLOBDD k Bool` under variable ordering `pi`.
  C : CFLOBDD k Bool
  -- Well-orderedness invariant for the source OBDD `G` under `pi`.
  well_ordered_G : WellOrdered pi G
  -- Full Definition A.1 structural validity of `C`.
  valid_C : IsCFLOBDD C
  -- Semantic equivalence between `G` and `C` under ordering `pi`.
  eval_eq : ∀ x : Fin (2 ^ k) → Bool, evalOBDD G x = evalWithOrder pi C x
  -- Constructive quasi-reduced OBDD `B = fillSkips pi G` eliminating `[26, Thm 3.2.3]`.
  quasi_B : IsQuasiReduced pi (fillSkips pi G)
  -- Constructive `fillSkips` size blowup bound `|(fillSkips pi G)| ≤ (2^k + 1) * |G|`.
  fillSkips_ub : (fillSkips pi G).size ≤ (2 ^ k + 1) * G.size
  -- Theorem 5.1 grouping upper bound against the quasi-reduced OBDD `fillSkips pi G`.
  quasi_groupings_ub :
    numGroupings C ≤ (k + 1) * (fillSkips pi G).size ∧
    numGroupings C ≤ (Nat.log2 (fillSkips pi G).size + 1) * (fillSkips pi G).size
  -- Theorem 5.3 vertex upper bound against the quasi-reduced OBDD `fillSkips pi G`.
  quasi_vertices_ub : numVertices C ≤ 3 * (fillSkips pi G).size ^ 2
  -- Theorem 5.5 edge upper bound against the quasi-reduced OBDD `fillSkips pi G`.
  quasi_edges_ub : numEdges C ≤ 8 * (fillSkips pi G).size ^ 3
  -- Corollary 5.4 grouping upper bound against the source ROBDD `G`.
  robdd_groupings_ub : numGroupings C ≤ (k + 1) * ((2 ^ k + 1) * G.size)
  -- Corollary 5.4 vertex upper bound against the source ROBDD `G`.
  robdd_vertices_ub : numVertices C ≤ 3 * ((2 ^ k + 1) * G.size) ^ 2
  -- Corollary 5.4 edge upper bound against the source ROBDD `G`.
  robdd_edges_ub : numEdges C ≤ 8 * ((2 ^ k + 1) * G.size) ^ 3

/-- Constructive packager: given any well-ordered OBDD `G` under ordering `pi`, constructs the
canonical CFLOBDD `C = foldCFLOBDD (fun y => evalOBDD G (y ∘ pi.symm))` and certifies all
quasi-reduced (`fillSkips`) and ROBDD polynomial bounds from Theorems 5.1, 5.3, 5.5 and Corollary
5.4. -/
def mkZhiR24PolynomialBoundsPackage {k : Nat} (pi : Equiv.Perm (Fin (2 ^ k)))
    (G : OBDD (2 ^ k)) (hG : WellOrdered pi G) : ZhiR24PolynomialBoundsPackage :=
  let f : (Fin (2 ^ k) → Bool) → Bool := fun y => evalOBDD G (y ∘ pi.symm)
  let C := foldCFLOBDD f
  have hfc := foldCFLOBDD_spec f
  have heq : ∀ x : Fin (2 ^ k) → Bool, evalOBDD G x = evalWithOrder pi C x := fun x => by
    unfold evalWithOrder
    rw [hfc.2 (x ∘ pi)]
    dsimp only [f]
    congr 1
    funext i
    simp
  have hfs := fillSkips_spec hG
  have heqB : ∀ x : Fin (2 ^ k) → Bool, evalOBDD (fillSkips pi G) x = evalWithOrder pi C x :=
    fun x => (hfs.2.2 x).trans (heq x)
  have h51 := thm51_groupings_bound hfs.1 hfc.1 heqB
  have h53 := thm53_vertices_bound hfs.1 hfc.1 heqB
  have h55 := thm55_edges_bound hfs.1 hfc.1 heqB
  have h54 := cor54_robdd_polynomial_bounds hG hfc.1 heq
  { k := k
    pi := pi
    G := G
    C := C
    well_ordered_G := hG
    valid_C := hfc.1
    eval_eq := heq
    quasi_B := hfs.1
    fillSkips_ub := hfs.2.1
    quasi_groupings_ub := h51
    quasi_vertices_ub := h53
    quasi_edges_ub := h55
    robdd_groupings_ub := h54.1
    robdd_vertices_ub := h54.2.1
    robdd_edges_ub := h54.2.2 }

/-- Packaged tight cubic separation witnesses on `f_k` for `k ≥ 7`: combines the canonical
CFLOBDD `foldCFLOBDD (fk k)`, the explicit Footnote 11 quasi-reduced OBDD `quasiFk k` (with exact
closed-form size `21 * 2 ^ (k - 1) - 6 * k - 8`), and Theorem 6.3's simultaneous `Ω(|B| log |B|)`
groupings, `Ω(|B|^2)` vertices, and `Ω(|B|^3)` edges lower bounds. -/
structure ZhiR24TightCubicPackage where
  -- Parameter `k ≥ 7` controlling the `2 ^ k` Boolean input width.
  k : Nat
  -- Threshold hypothesis `7 ≤ k` guaranteeing disjoint `[a_i(k) - k, a_i(k) + k)` intervals.
  hk : 7 ≤ k
  -- Witness quasi-reduced OBDD `quasiFk k` under identity ordering.
  B : OBDD (2 ^ k)
  -- Canonical CFLOBDD `foldCFLOBDD (fk k)` matching `B`.
  C : CFLOBDD k Bool
  -- Quasi-reducedness of `quasiFk k`.
  quasi_B : IsQuasiReduced (Equiv.refl (Fin (2 ^ k))) B
  -- Structural validity of `C`.
  valid_C : IsCFLOBDD C
  -- Semantic equivalence `evalOBDD B x = fk k x = evalCFLOBDD C x`.
  eval_eq : ∀ x : Fin (2 ^ k) → Bool, evalOBDD B x = fk k x ∧ evalCFLOBDD C x = fk k x
  -- Exact Footnote 11 node count in `ℕ`.
  footnote11_nat : B.size = 21 * 2 ^ (k - 1) - 6 * k - 8
  -- Linear upper bound `|B| ≤ 11 * 2 ^ k`.
  size_le_11_pow : B.size ≤ 11 * 2 ^ k
  -- Theorem 6.3 groupings lower bound `(k - clog 2 k) * 2 ^ k ≤ |G(C)|`.
  groupings_lb_pow : (k - Nat.clog 2 k) * 2 ^ k ≤ numGroupings C
  -- Theorem 6.3 groupings lower bound `(k - clog 2 k) * |B| ≤ 11 * |G(C)|`.
  groupings_lb_size : (k - Nat.clog 2 k) * B.size ≤ 11 * numGroupings C
  -- Theorem 6.3 quadratic vertex lower bound `2 ^ k * (2 * 2 ^ k + 3) ≤ |V(C)|`.
  vertices_lb_pow : 2 ^ k * (2 * 2 ^ k + 3) ≤ numVertices C
  -- Theorem 6.3 quadratic vertex lower bound `2 * |B|^2 ≤ 121 * |V(C)|`.
  vertices_lb_size : 2 * B.size ^ 2 ≤ 121 * numVertices C
  -- Theorem 6.3 cubic edge lower bound `2 ^ k * (2 ^ k * (2 ^ k + 1)) ≤ |E(C)|`.
  edges_lb_pow : 2 ^ k * (2 ^ k * (2 ^ k + 1)) ≤ numEdges C
  -- Theorem 6.3 cubic edge lower bound `|B|^3 ≤ 1331 * |E(C)|`.
  edges_lb_size : B.size ^ 3 ≤ 1331 * numEdges C

/-- Constructive packager instantiating `ZhiR24TightCubicPackage` for any `k ≥ 7`. -/
def mkZhiR24TightCubicPackage {k : Nat} (hk : 7 ≤ k) : ZhiR24TightCubicPackage :=
  let hqr := quasiFk_isQuasiReduced hk
  let hfc := foldCFLOBDD_spec (fk k)
  let hfn := (quasiFk_size_footnote11 hk).1
  let h63 := thm63_tight_cubic_bounds hk
  { k := k
    hk := hk
    B := quasiFk k
    C := foldCFLOBDD (fk k)
    quasi_B := hqr
    valid_C := hfc.1
    eval_eq := fun x => ⟨quasiFk_eval hk x, hfc.2 x⟩
    footnote11_nat := hfn
    size_le_11_pow := h63.2.2.2.1
    groupings_lb_pow := h63.1
    groupings_lb_size := h63.2.2.2.2.1
    vertices_lb_pow := h63.2.1
    vertices_lb_size := h63.2.2.2.2.2.1
    edges_lb_pow := h63.2.2.1
    edges_lb_size := h63.2.2.2.2.2.2 }

/-! ## Section 2: Constructive Eliminations & Foundational Re-Exports -/

/-- Operational matched-path semantics and Eq. (1) path-length recurrence (`L(0) = 1`,
`L(l + 1) = 2 * L(l) + 4`, `L(l) = 5 * 2^l - 4`, consuming exact variable block `2^l`). -/
theorem zhir24_matched_path_eval :
    (∀ l : Nat, matchedPathLen 0 = 1 ∧ matchedPathLen (l + 1) = 2 * matchedPathLen l + 4) ∧
    (∀ (l : Nat) (s : List CallFrame) (cur : MockProto), IsProtoCFLOBDD l cur →
      ∀ (x : Fin (2 ^ l) → Bool) (tail : List Bool),
        matchedRun (matchedPathLen l) ⟨l, s, cur, NodePos.entry⟩ (List.ofFn x ++ tail) =
          some (⟨l, s, cur, NodePos.exit (evalProto l cur x)⟩, tail)) :=
  ⟨fun l => matchedPathLen_recurrence l, fun l s cur hcur => matchedRun_evalProto l s cur hcur⟩

/-- Full CFLOBDD canonicity (Theorem 2.5), constructive canonical folding (`foldCFLOBDD`), and
exhaustive `Bell(4) = 15` enumeration of valid level-1 groupings. -/
theorem zhir24_canonicity_and_fold :
    (∀ (k : Nat) (α : Type) [Inhabited α] (C₁ C₂ : CFLOBDD k α),
      IsCFLOBDD C₁ → IsCFLOBDD C₂ → (∀ x, evalCFLOBDD C₁ x = evalCFLOBDD C₂ x) → C₁ = C₂) ∧
    (∀ (k : Nat) (α : Type) [DecidableEq α] [Inhabited α] (f : (Fin (2 ^ k) → Bool) → α),
      IsCFLOBDD (foldCFLOBDD f) ∧ ∀ x, evalCFLOBDD (foldCFLOBDD f) x = f x) ∧
    (allLevel1Protos.length = 15 ∧ allLevel1Protos.Nodup ∧
      allLevel1Protos.all (isProtoCFLOBDDBool 1) = true ∧
      ∀ g : MockProto, IsProtoCFLOBDD 1 g → g ∈ allLevel1Protos) :=
  ⟨fun _ _ _ _ _ h1 h2 heq => cflobdd_canonicity h1 h2 heq,
   fun _ _ _ _ f => foldCFLOBDD_spec f,
   ⟨allLevel1Protos_valid_nodup.1, allLevel1Protos_valid_nodup.2.1,
    allLevel1Protos_valid_nodup.2.2, fun _ hg => mem_allLevel1Protos hg⟩⟩

/-- Constructive eliminations replacing `[20, Thm 4.3]` (via operational matched-path /
reachability surjections `thm43a_surj`, `thm43b_surj`) and `[26, Thm 3.2.3]` (via constructive
`fillSkips_spec` quasi-reduction plus `thm410_phi_onto` and `cor411_level_locality`). -/
theorem zhir24_constructive_eliminations :
    (∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) (C : CFLOBDD k Bool),
      IsQuasiReduced π B → IsCFLOBDD C →
      ∀ l ≤ k, ∀ g ∈ collectSubProtos k C.proto l, ∃ u : Nat, SimRel π B C l g u) ∧
    (∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) (C : CFLOBDD k Bool),
      IsQuasiReduced π B → IsCFLOBDD C → ∀ u l : Nat, l ≤ k → u < B.size →
      idxRank π B.nodes u < 2 ^ k → 2 ^ l ∣ idxRank π B.nodes u →
      ∃ g ∈ collectSubProtos k C.proto l, SimRel π B C l g u) ∧
    (∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) (C : CFLOBDD k Bool),
      IsQuasiReduced π B → IsCFLOBDD C → (∀ x, evalOBDD B x = evalWithOrder π C x) →
      ∀ l ≤ k, (∀ g ∈ collectSubProtos k C.proto l, ∃ u : Nat, InNS π B u l ∧ phi π B C u l = g) ∧
        (collectSubProtos k C.proto l).length ≤ (nsLevel π B l).card ∧
        (nsLevel π B l).card ≤ B.size) ∧
    (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n), WellOrdered π G →
      IsQuasiReduced π (fillSkips π G) ∧ (fillSkips π G).size ≤ (n + 1) * G.size ∧
      (∀ x, evalOBDD (fillSkips π G) x = evalOBDD G x)) :=
  ⟨fun _ _ _ _ hB hC _ hlk _ hg => thm43a_surj hB hC hlk hg,
   fun _ _ _ _ hB hC _ _ hlk hu hr_lt hdvd => thm43b_surj hB hC hlk hu hr_lt hdvd,
   fun _ _ _ _ hB hC heq _ hlk =>
     ⟨fun _ hg => thm410_phi_onto hB hC heq hlk hg, cor411_level_locality hB hC heq hlk⟩,
   fun _ _ _ hG => fillSkips_spec hG⟩

/-! ## Section 3: Executable Witness & Negative-Control Suite (`decide` / Proof-Only) -/

/-- Negative control at `k = 6`: half-open intervals `[a_0(6) - 6, a_0(6) + 6)` and
`[a_1(6) - 6, a_1(6) + 6)` genuinely overlap (`a_0(6) + 6 = 38 > 34 = a_1(6) - 6`), establishing
necessity of the `k ≥ 7` threshold `2 * k ≤ 2 ^ (k - 3)`. -/
theorem nc_k6_intervals_overlap :
    a0 6 + 6 = 38 ∧ a1 6 - 6 = 34 ∧ a1 6 - 6 < a0 6 + 6 ∧ ¬ (2 * 6 ≤ 2 ^ (6 - 3)) := by
  decide

/-- Positive threshold witness at `k = 7`: strict gap margin `2 * 7 = 14 < 16 = 2 ^ (7 - 3)` and
all half-open intervals strictly separated. -/
theorem witness_k7_disjoint :
    2 * 7 < 2 ^ (7 - 3) ∧ a0 7 + 7 < a1 7 - 7 ∧ a1 7 + 7 < a2 7 - 7 ∧ a2 7 + 7 < 2 ^ 7 := by
  decide

/-- Executable matched-path length, `Bell(4) = 15`, level-0 validity, Definition A.1 negative-control
rejections (`Inv (1)`, `(2a)`, `(2b)`, `(3)`, `(4)`), and `k = 6`/`k = 7` boundary suite. -/
theorem zhir24_witness_and_negative_controls :
    (matchedPathLen 0 = 1 ∧ matchedPathLen 1 = 6 ∧ matchedPathLen 2 = 16 ∧
      matchedPathLen 3 = 36) ∧
    (allCanon4Lists.length = 15 ∧ isProtoCFLOBDDBool 0 .dc = true ∧
      isProtoCFLOBDDBool 0 .fork = true) ∧
    (¬ IsProtoCFLOBDD 1 nc_inv1_aReturn ∧ ¬ IsProtoCFLOBDD 1 nc_inv2a_dupBRet ∧
      ¬ IsProtoCFLOBDD 1 nc_inv2b_nonCompact ∧ ¬ IsProtoCFLOBDD 1 nc_inv3_dupBConn ∧
      ¬ IsProtoCFLOBDD 1 nc_inv4_badNumMiddle) ∧
    (a1 6 - 6 < a0 6 + 6 ∧ ¬ (2 * 6 ≤ 2 ^ (6 - 3)) ∧
      2 * 7 < 2 ^ (7 - 3) ∧ a0 7 + 7 < a1 7 - 7 ∧ a1 7 + 7 < a2 7 - 7 ∧ a2 7 + 7 < 2 ^ 7) ∧
    ((quasiFk 7).size = 1294 ∧ (quasiFk 8).size = 2632) := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩,
    ⟨allCanon4Lists_length, by decide, by decide⟩,
    ⟨nc_inv1_rejected, nc_inv2a_rejected, nc_inv2b_rejected, nc_inv3_rejected, nc_inv4_rejected⟩,
    ⟨nc_k6_intervals_overlap.2.2.1, nc_k6_intervals_overlap.2.2.2,
     witness_k7_disjoint.1, witness_k7_disjoint.2.1, witness_k7_disjoint.2.2.1,
     witness_k7_disjoint.2.2.2⟩,
    ⟨quasiFk_size_7, quasiFk_size_8⟩⟩

/-- Concrete `k = 7` packaged tight cubic separation witness on `f_7` (`|(quasiFk 7)| = 1294`). -/
def witness_k7_tight_package : ZhiR24TightCubicPackage :=
  mkZhiR24TightCubicPackage (k := 7) (by decide)

/-- Concrete `k = 7` (`n = 64`, `2 * n = 128`) polynomial CFLOBDD upper bound witness on `innerProd`
via `mkZhiR24PolynomialBoundsPackage`. -/
def witness_k7_innerProd_package : ZhiR24PolynomialBoundsPackage :=
  let hpow : 2 * 2 ^ (7 - 1) = 2 ^ 7 := by decide
  let G := castOBDD hpow (goodInnerProdROBDD (2 ^ (7 - 1)))
  let pi := castPerm hpow (interleavedOrder (2 ^ (7 - 1)))
  have hwo := (castOBDD_spec hpow (interleavedOrder (2 ^ (7 - 1)))
    (goodInnerProdROBDD (2 ^ (7 - 1))) (goodInnerProdROBDD_isReduced (2 ^ (7 - 1))).wellOrdered).1
  mkZhiR24PolynomialBoundsPackage pi G hwo

/-! ## Section 4: Unified Zhi–Reps (`ZhiR24`) Synthesis Theorem -/

/-- Unified synthesis theorem for Zhi–Reps (*ACM TOPLAS* 2025): joins in one clean-anchor entry
(1) matched-path semantics & Eq. (1) recurrence, (2) Theorem 2.5 canonicity + `foldCFLOBDD` +
`Bell(4) = 15`, (3) constructive `[20, Thm 4.3]` & `[26, Thm 3.2.3]` eliminations,
(4) Theorems 5.1/5.3/5.5 + Corollary 5.4 polynomial upper bounds, (5) Theorem 6.3 simultaneous
`Ω(|B| log |B|)` / `Ω(|B|^2)` / `Ω(|B|^3)` tight cubic lower bounds + Footnote 11 closed-form
sizes (`1294` at `k = 7`, `2632` at `k = 8`), (6) all Definition A.1 + `k = 6` negative controls,
and (7) cross-module `Bryant86` ordering-separation bridge. -/
theorem zhir24_unified_synthesis :
    -- (1) Matched-path semantics & Eq. (1) path lengths
    ((∀ l : Nat, matchedPathLen 0 = 1 ∧ matchedPathLen (l + 1) = 2 * matchedPathLen l + 4) ∧
      (∀ (l : Nat) (s : List CallFrame) (cur : MockProto), IsProtoCFLOBDD l cur →
        ∀ (x : Fin (2 ^ l) → Bool) (tail : List Bool),
          matchedRun (matchedPathLen l) ⟨l, s, cur, NodePos.entry⟩ (List.ofFn x ++ tail) =
            some (⟨l, s, cur, NodePos.exit (evalProto l cur x)⟩, tail))) ∧
    -- (2) Canonicity, constructive folding, and `Bell(4) = 15`
    ((∀ (k : Nat) (α : Type) [Inhabited α] (C₁ C₂ : CFLOBDD k α),
        IsCFLOBDD C₁ → IsCFLOBDD C₂ → (∀ x, evalCFLOBDD C₁ x = evalCFLOBDD C₂ x) → C₁ = C₂) ∧
      (allLevel1Protos.length = 15 ∧ allLevel1Protos.Nodup ∧
        allLevel1Protos.all (isProtoCFLOBDDBool 1) = true ∧
        ∀ g : MockProto, IsProtoCFLOBDD 1 g → g ∈ allLevel1Protos)) ∧
    -- (3) Constructive eliminations of `[20, Thm 4.3]` and `[26, Thm 3.2.3]`
    (∀ (n : Nat) (π : Equiv.Perm (Fin n)) (G : OBDD n), WellOrdered π G →
      IsQuasiReduced π (fillSkips π G) ∧ (fillSkips π G).size ≤ (n + 1) * G.size ∧
      (∀ x, evalOBDD (fillSkips π G) x = evalOBDD G x)) ∧
    -- (4) Polynomial upper bounds: quasi-reduced OBDD (Thms 5.1/5.3/5.5) and ROBDD (Cor 5.4)
    ((∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) (B : OBDD (2 ^ k)) (C : CFLOBDD k Bool),
        IsQuasiReduced π B → IsCFLOBDD C → (∀ x, evalOBDD B x = evalWithOrder π C x) →
        numGroupings C ≤ (k + 1) * B.size ∧
        numGroupings C ≤ (Nat.log2 B.size + 1) * B.size ∧
        numVertices C ≤ 3 * B.size ^ 2 ∧
        numEdges C ≤ 8 * B.size ^ 3) ∧
      (∀ (k : Nat) (π : Equiv.Perm (Fin (2 ^ k))) (G : OBDD (2 ^ k)) (C : CFLOBDD k Bool),
        WellOrdered π G → IsCFLOBDD C → (∀ x, evalOBDD G x = evalWithOrder π C x) →
        numGroupings C ≤ (k + 1) * ((2 ^ k + 1) * G.size) ∧
        numVertices C ≤ 3 * ((2 ^ k + 1) * G.size) ^ 2 ∧
        numEdges C ≤ 8 * ((2 ^ k + 1) * G.size) ^ 3)) ∧
    -- (5) Tight cubic lower bounds on `f_k` (`k ≥ 7`) & Footnote 11 closed-form sizes
    (∀ {k : Nat}, 7 ≤ k →
      let B := quasiFk k
      let C := foldCFLOBDD (fk k)
      B.size = 21 * 2 ^ (k - 1) - 6 * k - 8 ∧
      (k - Nat.clog 2 k) * B.size ≤ 11 * numGroupings C ∧
      2 * B.size ^ 2 ≤ 121 * numVertices C ∧
      B.size ^ 3 ≤ 1331 * numEdges C) ∧
    -- (6) Executable negative controls (`Inv (1)..(4)`, `k = 6` overlap) & `k = 7, 8` counts
    (¬ IsProtoCFLOBDD 1 nc_inv1_aReturn ∧ ¬ IsProtoCFLOBDD 1 nc_inv2a_dupBRet ∧
      ¬ IsProtoCFLOBDD 1 nc_inv2b_nonCompact ∧ ¬ IsProtoCFLOBDD 1 nc_inv3_dupBConn ∧
      ¬ IsProtoCFLOBDD 1 nc_inv4_badNumMiddle ∧ a1 6 - 6 < a0 6 + 6 ∧
      (quasiFk 7).size = 1294 ∧ (quasiFk 8).size = 2632) ∧
    -- (7) Cross-module `Bryant86` ordering-separation & `f_k` cubic separation bridge (`k ≥ 7`)
    (∀ {k : Nat}, 7 ≤ k →
      let n := 2 ^ (k - 1)
      let C_fk := foldCFLOBDD (fk k)
      (∃ (π_ip : Equiv.Perm (Fin (2 ^ k))) (G_ip : OBDD (2 ^ k)) (C_ip : CFLOBDD k Bool),
        WellOrdered π_ip G_ip ∧ IsCFLOBDD C_ip ∧
        (∀ x, evalOBDD G_ip x = evalWithOrder π_ip C_ip x) ∧
        G_ip.size ≤ 2 ^ k + 2 ∧
        numGroupings C_ip ≤ (k + 1) * ((2 ^ k + 1) * (2 ^ k + 2)) ∧
        numVertices C_ip ≤ 3 * ((2 ^ k + 1) * (2 ^ k + 2)) ^ 2 ∧
        numEdges C_ip ≤ 8 * ((2 ^ k + 1) * (2 ^ k + 2)) ^ 3) ∧
      (∀ G_sep : OBDD (2 * n), WellOrdered (separatedOrder n) G_sep →
        (∀ z, evalOBDD G_sep z = innerProd n z) → 2 ^ n ≤ G_sep.size) ∧
      ((quasiFk k).size = 21 * 2 ^ (k - 1) - 6 * k - 8 ∧
        (k - Nat.clog 2 k) * (quasiFk k).size ≤ 11 * numGroupings C_fk ∧
        2 * (quasiFk k).size ^ 2 ≤ 121 * numVertices C_fk ∧
        (quasiFk k).size ^ 3 ≤ 1331 * numEdges C_fk)) := by
  refine ⟨zhir24_matched_path_eval,
    ⟨zhir24_canonicity_and_fold.1, zhir24_canonicity_and_fold.2.2⟩,
    zhir24_constructive_eliminations.2.2.2,
    ⟨fun _ _ _ _ hB hC heq =>
        let h51 := thm51_groupings_bound hB hC heq
        ⟨h51.1, h51.2, thm53_vertices_bound hB hC heq, thm55_edges_bound hB hC heq⟩,
     fun _ _ _ _ hG hC heq => cor54_robdd_polynomial_bounds hG hC heq⟩,
    fun hk =>
      let h63 := thm63_tight_cubic_bounds hk
      ⟨(quasiFk_size_footnote11 hk).1, h63.2.2.2.2.1, h63.2.2.2.2.2.1, h63.2.2.2.2.2.2⟩,
    ⟨nc_inv1_rejected, nc_inv2a_rejected, nc_inv2b_rejected, nc_inv3_rejected,
      nc_inv4_rejected, nc_k6_intervals_overlap.2.2.1, quasiFk_size_7, quasiFk_size_8⟩,
    fun hk => zhir24_bryant86_bridge hk⟩

end PNP.ZhiR24CFLOBDDAtlas
