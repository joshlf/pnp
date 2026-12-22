/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.XCD12SDDCanonicityAndApplyCore
import PNP.NakamuraDN20VSSDDCore
import PNP.NakamuraDN20VSSDDExpSepTheorem
import PNP.NakamuraDN20VSSDDApplyTheorem
import PNP.NakamuraDN20VSSDDTrimCore
import PNP.NakamuraDN20VSSDDTrimApplyTheorem
import PNP.NakamuraDN20VSSDDQueriesTheorem

/-!
# Nakamura-Denzumi-Nishino (SEA 2020): Variable Shift SDD Complete Atlas

This standalone atlas unifies the complete formalization of Kengo Nakamura, Shuhei Denzumi, and
Masaaki Nishino, *Variable Shift SDD: A More Succinct Sentential Decision Diagram* (SEA 2020,
LIPIcs Vol. 160, pp. 22:1-22:13; full 21-page version with Appendices A-B, `arXiv:2004.02502v1`),
with zero direct `Mathlib` imports. It bundles all theorems, algorithms, concrete sanity witnesses,
and formal negative controls across the six upstream modules:

1. **Section 1 (`NakamuraDN20Atlas` and `nakamuraDN20_atlas`):**
   - Preorder vtree shift invariance and VS-SDD evaluation shift invariance (`M1`).
   - Lemma 9 (unique essential vtree), Lemma 10 (canonical offset), Theorem 11 (canonicity for
     both compressed trimmed VS-SDDs and compressed lightly trimmed normalized VS-SDDs), Theorem 6
     (substitution-equivalence sharing), and Proposition 12 (universal SDD dominance) (`M1`).
   - Claim 16 (universal-vtree SDD lower bound), explicit matching family `f_j`, and Theorem 13
     (exponential separation `20 * j - 21` vs `>= 2 ^ j - 1` over all valid vtrees, strict gap for
     all `j >= 7`) (`M2a`).
   - Repaired `Consistent` (Algorithm 6), linear negation `not C`, and Proposition 14 for
     normalized `Apply` (repaired Algorithm 1) (`M2b`).
   - Lemma 17 (isomorphism invariance), Claim 18 (ancestor-offset uniqueness), and Proposition 14
     for trimmed `Apply` (repaired Algorithms 4 and 5) (`M2c1`, `M2c2`).
   - Offset-free model counting (Algorithm 2), repaired conditioning (Algorithm 3), model
     enumeration (`ME`), singleton forgetting (`SFO`), and Proposition 15 (Table 1 positive
     queries and transformations) (`M2d`).
2. **Section 2 (Concrete Decidable Sanity Witnesses):**
   - Exact `matchingVSSDD` sizes, variable counts, and universal-vtree SDD gaps at
     `j = 1, 2, 3, 7, 20`, plus kernel-checked `vssddModelCount` values (`3, 15, 495`) at
     `j = 1, 2, 3`.
   - Exact Figure 1(a)-(d) witness for `f = (A && B) || (B && C) || (C && D)` over the 4-variable
     balanced vtree: compressed trimmed SDD of size `9` versus compressed trimmed VS-SDD of size
     `7` (`7 < 9`), exact semantic equivalence, `IdenticalVtreeRule`, and model count `8`.
3. **Section 3 (Seven Formal Negative Controls `[NDN20-E1..E7]`):**
   - `NC1` (`[NDN20-E1]`): Algorithm 1 Line 10 literal `op` on primes breaks `IsVSSDDPartition`
     and semantics for `Bool.or`.
   - `NC2` (`[NDN20-E2]`): Algorithm 6 Line 9 literal prime-only (`q_i`) check yields a false
     positive on an unsatisfiable VS-SDD, whereas repaired `vssddConsistent` returns `false`.
   - `NC3` (`[NDN20-E3]`): Algorithm 5 Line 2 dropping negation flag `f` breaks negated expansion,
     and Algorithm 4 Line 25 omitting the canonical isomorphism key `e(w)` merges nodes across
     non-isomorphic vtrees, violating `IdenticalVtreeRule`.
   - `NC4` (`[NDN20-E4]`): Theorem 11 proof omitting the `+ k` child-offset shift mis-evaluates a
     shifted literal at an internal root.
   - `NC5` (`[NDN20-E5]`): Algorithm 2 offset-free caching returns `16` instead of the true model
     count `8` on a 5-variable DAG violating `IdenticalVtreeRule`.
   - `NC6` (`[NDN20-E6]`): Exact `matchingVSSDD` size `20 * j - 21` (`19` at `j = 2`, `119` at
     `j = 7`) versus the paper's `20 * j - 19` formula, with exact strict-gap threshold `j = 7`.
   - `NC7` (`[NDN20-E7]`): Algorithm 3 unpruned conditioning retains a `const false` prime,
     violating `IsVSSDDPartition`, whereas repaired `vssddCond` preserves `IsVSSDDRespecting`.
-/

set_option autoImplicit false

namespace PNP.NakamuraDN20VSSDDAtlas

open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.NakamuraDN20VSSDDCore
open PNP.NakamuraDN20VSSDDExpSepTheorem
open PNP.NakamuraDN20VSSDDApplyTheorem
open PNP.NakamuraDN20VSSDDTrimCore
open PNP.NakamuraDN20VSSDDTrimApplyTheorem
open PNP.NakamuraDN20VSSDDQueriesTheorem

/-! ## Section 1: Unified `NakamuraDN20Atlas` -/

section Atlas

/-- Unified atlas bundling all 24 core theorems across the six upstream VS-SDD formalization
modules for Nakamura, Denzumi, and Nishino (SEA 2020). -/
structure NakamuraDN20Atlas : Type where
  -- Section 5: Preorder vtree shift invariance and VS-SDD evaluation shift invariance.
  sec5_shift_invariance :
    (forall {n : Nat} {v u w : Vtree n} {k l r : Nat},
      vtreeNodeAtId v k = some u -> vtreeNodeAtId v l = some w ->
      vtreeIsIso u w = true -> r < vtreeNodeCount u ->
      (exists u' w',
        vtreeNodeAtId v (k + r) = some u' /\
        vtreeNodeAtId v (l + r) = some w' /\
        vtreeIsIso u' w' = true) /\
      ((l + r : Int) - (k + r : Int) = (l : Int) - (k : Int))) /\
    (forall {n : Nat} {v u w : Vtree n} {nodes : List VSSDDNode}
      {idx k l : Nat} {pi : Equiv.Perm (Fin n)},
      vtreeNodeAtId v k = some u -> vtreeNodeAtId v l = some w ->
      vtreeIsIso u w = true -> IsIsoPerm u w pi ->
      VSSDDRespectsAt v nodes idx k ->
      VSSDDRespectsAt v nodes idx l /\
      forall x : Fin n -> Bool,
        evalVSSDDAt v nodes x idx k = evalVSSDDAt v nodes (fun i => x (pi i)) idx l)
  -- Section 6.1 and Section 5.2: Lemma 9, Lemma 10, Theorem 11 (trimmed and normalized
  -- canonicity), and Theorem 6 (substitution-equivalence sharing).
  sec6_canonicity_and_sharing :
    (forall {n : Nat} {v : Vtree n}, v.IsValid ->
      forall {f : (Fin n -> Bool) -> Bool}, (essVars f).Nonempty -> essVars f <= v.vars ->
      EssentiallyDependsOnVtree v f (v.lowestCover (essVars f)) /\
      forall w : Vtree n, EssentiallyDependsOnVtree v f w -> w = v.lowestCover (essVars f)) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      IsVSSDDRespecting v G -> IsCompressedVSSDD v G -> IsTrimmedVSSDD v G ->
      ((forall x, evalVSSDD v G x = false) -> G.nodes[G.root]? = some (.const false)) /\
      ((forall x, evalVSSDD v G x = true) -> G.nodes[G.root]? = some (.const true)) /\
      ((essVars (evalVSSDD v G)).Nonempty ->
        vtreeNodeAtId v G.offset = some (v.lowestCover (essVars (evalVSSDD v G))))) /\
    (forall {n : Nat} {v : Vtree n} {G1 G2 : VSSDD},
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      IsCompressedVSSDD v G1 -> IsCompressedVSSDD v G2 ->
      IsTrimmedVSSDD v G1 -> IsTrimmedVSSDD v G2 ->
      ((forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) <->
        (VSSDDCanonicalEquiv G1 G2 G1.root G2.root /\
          ((essVars (evalVSSDD v G1)).Nonempty -> G1.offset = G2.offset)))) /\
    (forall {n : Nat} {v : Vtree n} {G1 G2 : VSSDD},
      IsNormalizedVSSDD v G1 -> IsNormalizedVSSDD v G2 ->
      IsCompressedVSSDD v G1 -> IsCompressedVSSDD v G2 ->
      IsLightlyTrimmedVSSDD v G1 -> IsLightlyTrimmedVSSDD v G2 ->
      G1.offset = G2.offset ->
      ((forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) <->
        VSSDDCanonicalEquiv G1 G2 G1.root G2.root)) /\
    (forall {n : Nat} {v u w : Vtree n} {k l : Nat}
      {pi : Equiv.Perm (Fin n)} {f g : (Fin n -> Bool) -> Bool} {G1 G2 : VSSDD},
      v.IsValid ->
      vtreeNodeAtId v k = some u -> vtreeNodeAtId v l = some w ->
      vtreeIsIso u w = true -> IsIsoPerm u w pi ->
      EssentiallyDependsOnVtree v f u -> EssentiallyDependsOnVtree v g w ->
      SubstEquiv pi f g ->
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      IsCompressedVSSDD v G1 -> IsCompressedVSSDD v G2 ->
      IsTrimmedVSSDD v G1 -> IsTrimmedVSSDD v G2 ->
      (forall x, evalVSSDD v G1 x = f x) -> (forall x, evalVSSDD v G2 x = g x) ->
      VSSDDCanonicalEquiv G1 G2 G1.root G2.root /\
      G1.offset = k /\ G2.offset = l /\
      (G2.offset : Int) = (G1.offset : Int) + ((l : Int) - (k : Int)))
  -- Section 6.2 and Appendix A: Proposition 12 (SDD dominance), Claim 16 (universal-vtree SDD
  -- lower bound), strict gap threshold `j >= 7`, and Theorem 13 (exponential separation).
  sec6_dominance_and_exp_sep :
    (forall {n : Nat} {v : Vtree n} {G : SDD n},
      IsSDDRespecting v G ->
      let H := sddToVSSDD v G
      H.decompSize <= G.decompSize /\ H.decompSize = G.decompSize /\ H.size = G.size /\
      IsVSSDDRespecting v H /\ IdenticalVtreeRule v H /\
      (forall x : Fin n -> Bool, evalVSSDD v H x = evalSDD G x) /\
      (IsCompressedSDD G -> IsCompressedVSSDD v H) /\
      (IsTrimmedSDD G -> IsTrimmedVSSDD v H)) /\
    (forall {n : Nat} {v : Vtree n} {G : SDD n} {f : (Fin n -> Bool) -> Bool},
      IsSDDRespecting v G ->
      (forall x : Fin n -> Bool, evalSDD G x = f x) ->
      2 <= (essVars f).card ->
      (essVars f).card <= 2 * G.decompSize /\
      ((essVars f).card + 1) / 2 <= G.decompSize /\
      ((essVars f).card + 1) / 2 <= G.size) /\
    (forall {j : Nat}, 7 <= j -> 20 * j - 21 < 2 ^ j - 1) /\
    (forall (j : Nat), 1 <= j ->
      (forall (v : Vtree (matchingVars j)) (G : SDD (matchingVars j)),
        IsSDDRespecting v G ->
        (forall x : Fin (matchingVars j) -> Bool, evalSDD G x = matchingFn j x) ->
        2 ^ j - 1 <= G.decompSize /\ 2 ^ j - 1 <= G.size) /\
      (exists (v : Vtree (matchingVars j)) (H : VSSDD),
        v.IsFull /\
        IsVSSDDRespecting v H /\
        IsCompressedVSSDD v H /\
        IsTrimmedVSSDD v H /\
        IdenticalVtreeRule v H /\
        (forall x : Fin (matchingVars j) -> Bool, evalVSSDD v H x = matchingFn j x) /\
        (j = 1 -> H.decompSize = 2) /\
        (2 <= j -> H.decompSize = 20 * j - 21)))
  -- Section 7 and Algorithm 6: Consistent (`CO`), linear negation (`not C`), and Proposition 14
  -- for normalized `Apply` (repaired Algorithm 1).
  sec7_consistent_negation_and_norm_apply :
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      IsVSSDDRespecting v G ->
      (vssddConsistent G = true <-> exists x : Fin n -> Bool, evalVSSDD v G x = true)) /\
    (forall (nodes : List VSSDDNode),
      (vssddConsistentTable nodes).length = nodes.length /\
      forall j, j < nodes.length ->
        (vssddConsistentTable nodes)[j]? = some (vssddConsistentAt nodes j)) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      IsVSSDDRespecting v G ->
      IsVSSDDRespecting v (vssddNot G) /\
      (vssddNot G).size = 2 * G.size /\
      forall x : Fin n -> Bool, evalVSSDD v (vssddNot G) x = !evalVSSDD v G x) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      IsVSSDDRespecting v G ->
      (IdenticalVtreeRule v G -> IdenticalVtreeRule v (vssddNot G)) /\
      (IsCompressedVSSDD v G -> IsCompressedVSSDD v (vssddNot G)) /\
      (IsTrimmedVSSDD v G -> IsTrimmedVSSDD v (vssddNot G)) /\
      (IsLightlyTrimmedVSSDD v G -> IsLightlyTrimmedVSSDD v (vssddNot G))) /\
    (forall {n : Nat} {v : Vtree n} (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD},
      IsNormalizedVSSDD v G1 -> IsNormalizedVSSDD v G2 -> G1.offset = G2.offset ->
      let R := vssddApplyNorm op G1 G2
      IsNormalizedVSSDD v R /\
      R.decompSize <= 2 * G1.decompSize * G2.decompSize + 4 * G1.decompSize + 4 * G2.decompSize /\
      R.nodeCount <= 2 * (G1.decompSize + 4) * (G2.decompSize + 4) /\
      (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x)) /\
      (IdenticalVtreeRule v G1 -> IdenticalVtreeRule v G2 -> IdenticalVtreeRule v R))
  -- Appendix B: Lemma 17 (isomorphism invariance), Claim 18 (ancestor-offset uniqueness),
  -- soundness of trimmed `Apply`, and Proposition 14 for trimmed `Apply` (repaired Algs. 4-5).
  appB_trimmed_apply :
    (forall {n : Nat} {v : Vtree n} {G1 G2 : VSSDD},
      v.IsValid -> forall (op : Bool -> Bool -> Bool)
        (fuel : Nat) (a1 a2 : ApplyAtom) (f1 f2 : Bool) (k1 k2 k1' k2' : Nat) (isOp : Bool),
        ApplyAtomRespects v G1.nodes a1 f1 k1 ->
        ApplyAtomRespects v G2.nodes a2 f2 k2 ->
        ApplyAtomRespects v G1.nodes a1 f1 k1' ->
        ApplyAtomRespects v G2.nodes a2 f2 k2' ->
        (a1.isConst = true \/ k1 - vtreeLcaId v k1 k2 = k1' - vtreeLcaId v k1' k2') ->
        (a2.isConst = true \/ k2 - vtreeLcaId v k1 k2 = k2' - vtreeLcaId v k1' k2') ->
        ((vtreeLcaId v k1 k2 = 0 /\ vtreeLcaId v k1' k2' = 0) \/
          exists w w' : Vtree n,
            vtreeNodeAtId v (vtreeLcaId v k1 k2) = some w /\
            vtreeNodeAtId v (vtreeLcaId v k1' k2') = some w' /\
            vtreeIsIso w w' = true) ->
        let r1 := applyTrimmedSpec v G1 G2 op fuel a1 a2 f1 f2 k1 k2 isOp
        let r2 := applyTrimmedSpec v G1 G2 op fuel a1 a2 f1 f2 k1' k2' isOp
        r1.1 = r2.1 /\
        ((r1.2 = 0 /\ r2.2 = 0) \/
          (vtreeLcaId v k1 k2 <= r1.2 /\ vtreeLcaId v k1' k2' <= r2.2 /\
            r1.2 - vtreeLcaId v k1 k2 = r2.2 - vtreeLcaId v k1' k2'))) /\
    (forall {n : Nat} {v wp1 wp1' w2 w2' w1 w1' : Vtree n} {kp1 kp1' k2 k2' k1 k1' : Nat},
      v.IsValid ->
      vtreeNodeAtId v kp1 = some wp1 -> vtreeNodeAtId v kp1' = some wp1' ->
      vtreeNodeAtId v k2 = some w2 -> vtreeNodeAtId v k2' = some w2' ->
      vtreeNodeAtId v k1 = some w1 -> vtreeNodeAtId v k1' = some w1' ->
      w1.Subtree w2 -> w2.Subtree wp1 ->
      w1'.Subtree w2' -> w2'.Subtree wp1' ->
      vtreeIsIso wp1 wp1' = true -> vtreeIsIso w2 w2' = true ->
      k1 - kp1 = k1' - kp1' ->
      kp1 <= k2 /\ k2 <= k1 /\ kp1' <= k2' /\ k2' <= k1' /\
      k2 - kp1 = k2' - kp1' /\ k1 - k2 = k1' - k2') /\
    (forall {n : Nat} {v : Vtree n} (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD},
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      let R := vssddApplyTrimmed v op G1 G2
      IsVSSDDRespecting v R /\
      IdenticalVtreeRule v R /\
      (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x))) /\
    (forall {n : Nat} {v : Vtree n} (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD},
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      IdenticalVtreeRule v G1 -> IdenticalVtreeRule v G2 ->
      let R := vssddApplyTrimmed v op G1 G2
      IsVSSDDRespecting v R /\
      IdenticalVtreeRule v R /\
      R.decompSize <= 360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
      R.nodeCount <= 220 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
      (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x)))
  -- Appendix A and Table 1: Model counting (Algorithm 2), conditioning (repaired Algorithm 3),
  -- model enumeration, singleton forgetting, and unified Proposition 15.
  appA_queries_and_prop15 :
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      v.IsFull -> IsVSSDDRespecting v G -> IdenticalVtreeRule v G ->
      vssddModelCount v G =
        (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true)).card /\
      (vssddModelCountWithCache v G).1.length <= G.nodeCount) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD} (S : List (Prod (Fin n) Bool)),
      IsVSSDDRespecting v G -> IdenticalVtreeRule v G ->
      let R := vssddCond v G S
      IsVSSDDRespecting v R /\
      IdenticalVtreeRule v R /\
      (forall x : Fin n -> Bool, evalVSSDD v R x = evalVSSDD v G (applyTerm S x)) /\
      R.decompSize <= (S.length + 1) * G.decompSize /\
      R.nodeCount <= (S.length + 1) * G.nodeCount + 2) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      IsVSSDDRespecting v G -> IdenticalVtreeRule v G ->
      let ms := vssddEnumModels v G
      ms.Nodup /\
      (forall x : Fin n -> Bool, Membership.mem ms x <-> evalVSSDD v G x = true) /\
      ms.length = (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true)).card) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD} (var : Fin n),
      IsVSSDDRespecting v G -> IdenticalVtreeRule v G ->
      let R := vssddForgetVar v G var
      IsVSSDDRespecting v R /\
      IdenticalVtreeRule v R /\
      (forall x : Fin n -> Bool,
        evalVSSDD v R x =
          (evalVSSDD v G (Function.update x var false) ||
            evalVSSDD v G (Function.update x var true))) /\
      R.decompSize <= 360 * (2 * G.decompSize + 1) * (2 * G.decompSize + 1) /\
      R.nodeCount <= 220 * (2 * G.decompSize + 1) * (2 * G.decompSize + 1)) /\
    (forall {n : Nat} {v : Vtree n},
      v.IsFull -> forall {G1 G2 : VSSDD},
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      IdenticalVtreeRule v G1 -> IdenticalVtreeRule v G2 ->
      forall (C : List (Prod (Fin n) Bool)) (S : List (Prod (Fin n) Bool)) (var : Fin n),
      (vssddConsistent G1 = true <-> exists x : Fin n -> Bool, evalVSSDD v G1 x = true) /\
      (vssddValid G1 = true <-> forall x : Fin n -> Bool, evalVSSDD v G1 x = true) /\
      (vssddClausalEntailment v G1 C = true <->
        forall x : Fin n -> Bool, evalVSSDD v G1 x = true -> evalClause C x = true) /\
      (vssddImplicantCheck v G1 S = true <->
        forall x : Fin n -> Bool, evalTerm S x = true -> evalVSSDD v G1 x = true) /\
      (vssddEquiv v G1 G2 = true <->
        forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) /\
      (vssddModelCount v G1 =
        (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G1 x = true)).card /\
        (vssddModelCountWithCache v G1).1.length <= G1.nodeCount) /\
      (vssddEntails v G1 G2 = true <->
        forall x : Fin n -> Bool, evalVSSDD v G1 x = true -> evalVSSDD v G2 x = true) /\
      ((vssddEnumModels v G1).Nodup /\
        (forall x : Fin n -> Bool,
          Membership.mem (vssddEnumModels v G1) x <-> evalVSSDD v G1 x = true) /\
        (vssddEnumModels v G1).length = vssddModelCount v G1) /\
      (IsVSSDDRespecting v (vssddNot G1) /\ IdenticalVtreeRule v (vssddNot G1) /\
        (vssddNot G1).size = 2 * G1.size /\
        (forall x : Fin n -> Bool, evalVSSDD v (vssddNot G1) x = !evalVSSDD v G1 x)) /\
      (IsVSSDDRespecting v (vssddCond v G1 S) /\ IdenticalVtreeRule v (vssddCond v G1 S) /\
        (vssddCond v G1 S).decompSize <= (S.length + 1) * G1.decompSize /\
        (vssddCond v G1 S).nodeCount <= (S.length + 1) * G1.nodeCount + 2 /\
        (forall x : Fin n -> Bool,
          evalVSSDD v (vssddCond v G1 S) x = evalVSSDD v G1 (applyTerm S x))) /\
      (IsVSSDDRespecting v (vssddForgetVar v G1 var) /\
        IdenticalVtreeRule v (vssddForgetVar v G1 var) /\
        (vssddForgetVar v G1 var).decompSize <=
          360 * (2 * G1.decompSize + 1) * (2 * G1.decompSize + 1) /\
        (forall x : Fin n -> Bool,
          evalVSSDD v (vssddForgetVar v G1 var) x =
            (evalVSSDD v G1 (Function.update x var false) ||
              evalVSSDD v G1 (Function.update x var true)))) /\
      (IsVSSDDRespecting v (vssddApplyTrimmed v Bool.and G1 G2) /\
        IdenticalVtreeRule v (vssddApplyTrimmed v Bool.and G1 G2) /\
        (vssddApplyTrimmed v Bool.and G1 G2).decompSize <=
          360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
        (forall x : Fin n -> Bool,
          evalVSSDD v (vssddApplyTrimmed v Bool.and G1 G2) x =
            (evalVSSDD v G1 x && evalVSSDD v G2 x))) /\
      (IsVSSDDRespecting v (vssddApplyTrimmed v Bool.or G1 G2) /\
        IdenticalVtreeRule v (vssddApplyTrimmed v Bool.or G1 G2) /\
        (vssddApplyTrimmed v Bool.or G1 G2).decompSize <=
          360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
        (forall x : Fin n -> Bool,
          evalVSSDD v (vssddApplyTrimmed v Bool.or G1 G2) x =
            (evalVSSDD v G1 x || evalVSSDD v G2 x))))

/-- Canonical instantiation of `NakamuraDN20Atlas` assembling all 24 formalized results across
the six upstream VS-SDD modules. -/
def nakamuraDN20_atlas : NakamuraDN20Atlas where
  sec5_shift_invariance :=
    And.intro (@preorder_shift_invariance) (@vssdd_shift_invariance)
  sec6_canonicity_and_sharing :=
    And.intro (@lemma9_unique_essential_vtree)
      (And.intro (@lemma10_trimmed_compressed_vssdd_offset)
        (And.intro (@theorem11_compressed_trimmed_vssdd_canonicity)
          (And.intro (@theorem11_compressed_lightlyTrimmed_normalized_vssdd_canonicity)
            (@theorem6_substEquiv_vssdd_sharing))))
  sec6_dominance_and_exp_sep :=
    And.intro (@proposition12_sdd_to_vssdd)
      (And.intro (@claim16_sdd_universal_vtree_lb)
        (And.intro (@theorem13_strict_gap_ge_7) (@theorem13_vssdd_exp_separation)))
  sec7_consistent_negation_and_norm_apply :=
    And.intro (@vssddConsistent_iff_sat)
      (And.intro (@vssddConsistentTable_spec)
        (And.intro (@vssddNot_spec)
          (And.intro (@vssddNot_preserves_invariants) (@proposition14_normalized_apply))))
  appB_trimmed_apply :=
    And.intro (@lemma17_trimmed_apply_iso_invariance)
      (And.intro (@claim18_ancestor_offset_uniqueness)
        (And.intro (@vssddApplyTrimmed_sound) (@proposition14_trimmed_apply)))
  appA_queries_and_prop15 :=
    And.intro (@vssddModelCount_spec)
      (And.intro (@vssddCond_spec)
        (And.intro (@vssddEnumModels_spec)
          (And.intro (@vssddForgetVar_spec)
            (@proposition15_vssdd_queries_and_transformations))))

/-- Master headline theorem uniting canonicity (Theorem 11), substitution-equivalence sharing
(Theorem 6), universal SDD dominance (Proposition 12), exponential separation over all valid
vtrees (Theorem 13), polytime normalized and trimmed `Apply` (Proposition 14), and all positive
Table 1 queries and transformations (Proposition 15). -/
theorem nakamuraDN20_vssdd_headline_summary :
    (forall {n : Nat} {v : Vtree n} {G1 G2 : VSSDD},
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      IsCompressedVSSDD v G1 -> IsCompressedVSSDD v G2 ->
      IsTrimmedVSSDD v G1 -> IsTrimmedVSSDD v G2 ->
      ((forall x : Fin n -> Bool, evalVSSDD v G1 x = evalVSSDD v G2 x) <->
        (VSSDDCanonicalEquiv G1 G2 G1.root G2.root /\
          ((essVars (evalVSSDD v G1)).Nonempty -> G1.offset = G2.offset)))) /\
    (forall {n : Nat} {v : Vtree n} {G : SDD n},
      IsSDDRespecting v G ->
      (sddToVSSDD v G).decompSize <= G.decompSize /\
      IsVSSDDRespecting v (sddToVSSDD v G) /\
      IdenticalVtreeRule v (sddToVSSDD v G) /\
      (forall x : Fin n -> Bool, evalVSSDD v (sddToVSSDD v G) x = evalSDD G x)) /\
    (forall (j : Nat), 7 <= j ->
      (forall (v : Vtree (matchingVars j)) (G : SDD (matchingVars j)),
        IsSDDRespecting v G ->
        (forall x : Fin (matchingVars j) -> Bool, evalSDD G x = matchingFn j x) ->
        2 ^ j - 1 <= G.decompSize) /\
      (exists (v : Vtree (matchingVars j)) (H : VSSDD),
        v.IsFull /\ IsVSSDDRespecting v H /\ IsCompressedVSSDD v H /\
        IsTrimmedVSSDD v H /\ IdenticalVtreeRule v H /\
        (forall x : Fin (matchingVars j) -> Bool, evalVSSDD v H x = matchingFn j x) /\
        H.decompSize = 20 * j - 21 /\ H.decompSize < 2 ^ j - 1)) /\
    (forall {n : Nat} {v : Vtree n} (op : Bool -> Bool -> Bool) {G1 G2 : VSSDD},
      IsVSSDDRespecting v G1 -> IsVSSDDRespecting v G2 ->
      IdenticalVtreeRule v G1 -> IdenticalVtreeRule v G2 ->
      let R := vssddApplyTrimmed v op G1 G2
      IsVSSDDRespecting v R /\ IdenticalVtreeRule v R /\
      R.decompSize <= 360 * (G1.decompSize + 1) * (G2.decompSize + 1) /\
      (forall x : Fin n -> Bool, evalVSSDD v R x = op (evalVSSDD v G1 x) (evalVSSDD v G2 x))) /\
    (forall {n : Nat} {v : Vtree n} {G : VSSDD},
      v.IsFull -> IsVSSDDRespecting v G -> IdenticalVtreeRule v G ->
      vssddModelCount v G =
        (Finset.univ.filter (fun x : Fin n -> Bool => evalVSSDD v G x = true)).card /\
      (vssddModelCountWithCache v G).1.length <= G.nodeCount) := by
  refine And.intro nakamuraDN20_atlas.sec6_canonicity_and_sharing.2.2.1 ?_
  refine And.intro ?_ ?_
  . intro n v G hresp
    have hp12 := nakamuraDN20_atlas.sec6_dominance_and_exp_sep.1 hresp
    exact And.intro hp12.1 (And.intro hp12.2.2.2.1 (And.intro hp12.2.2.2.2.1 hp12.2.2.2.2.2.1))
  refine And.intro ?_ ?_
  . intro j hj
    have hsep := nakamuraDN20_atlas.sec6_dominance_and_exp_sep.2.2.2 j (by omega)
    have hgap := nakamuraDN20_atlas.sec6_dominance_and_exp_sep.2.2.1 hj
    refine And.intro (fun v G hG hev => (hsep.1 v G hG hev).1) ?_
    cases hsep.2 with | intro v hv =>
    cases hv with | intro H hH =>
    have hsz2 : H.decompSize = 20 * j - 21 := hH.2.2.2.2.2.2.2 (by omega)
    exact Exists.intro v (Exists.intro H
      (And.intro hH.1 (And.intro hH.2.1 (And.intro hH.2.2.1 (And.intro hH.2.2.2.1
        (And.intro hH.2.2.2.2.1 (And.intro hH.2.2.2.2.2.1 (And.intro hsz2 (by omega)))))))))
  refine And.intro ?_ nakamuraDN20_atlas.appA_queries_and_prop15.1
  intro n v op G1 G2 h1 h2 hIV1 hIV2
  have hp14 := nakamuraDN20_atlas.appB_trimmed_apply.2.2.2 op h1 h2 hIV1 hIV2
  exact And.intro hp14.1 (And.intro hp14.2.1 (And.intro hp14.2.2.1 hp14.2.2.2.2))

end Atlas

/-! ## Section 2: Concrete Decidable Sanity Witnesses & Figure 1(a)-(d) -/

section SanityWitnesses

-- Structural-fuel twin of `vssddCountGo` enabling pure kernel `rfl` evaluation of `vssddModelCount`.
private def vssddCountGoFuel {n : Nat} (v : Vtree n) (nodes : List VSSDDNode) :
    Nat -> Nat -> Nat -> List (Prod Nat Nat) -> Prod (List (Prod Nat Nat)) Nat
  | 0, _, _, cache => (cache, 0)
  | fuel + 1, idx, k, cache =>
    match cache.lookup idx with
    | some c => (cache, c)
    | none =>
      match nodes[idx]? with
      | some (.decomp elems) =>
        match vtreeNodeAtId v k with
        | some (.node wl wr) =>
          let step (st : Prod (List (Prod Nat Nat)) Nat) (e : VSSDDElem) :
              Prod (List (Prod Nat Nat)) Nat :=
            let pRes : Prod (List (Prod Nat Nat)) Nat :=
              if e.prime < idx then
                match nodes[e.prime]? with
                | some (.const false) => (st.1, 0)
                | some (.const true) => (st.1, 2 ^ vtreeLeafCount wl)
                | some (.lit _) => (st.1, 2 ^ (vtreeLeafCount wl - 1))
                | some (.decomp _) =>
                  let r1 := vssddCountGoFuel v nodes fuel e.prime (k + e.primeDelta) st.1
                  let cl := match vtreeNodeAtId v (k + e.primeDelta) with
                    | some wc => vtreeLeafCount wc
                    | none => 0
                  (r1.1, r1.2 * 2 ^ (vtreeLeafCount wl - cl))
                | none => (st.1, 0)
              else (st.1, 0)
            let sRes : Prod (List (Prod Nat Nat)) Nat :=
              if e.sub < idx then
                match nodes[e.sub]? with
                | some (.const false) => (pRes.1, 0)
                | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
                | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
                | some (.decomp _) =>
                  let r2 := vssddCountGoFuel v nodes fuel e.sub (k + e.subDelta) pRes.1
                  let cl := match vtreeNodeAtId v (k + e.subDelta) with
                    | some wc => vtreeLeafCount wc
                    | none => 0
                  (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
                | none => (pRes.1, 0)
              else (pRes.1, 0)
            (sRes.1, st.2 + pRes.2 * sRes.2)
          let fin := elems.foldl step (cache, 0)
          ((idx, fin.2) :: fin.1, fin.2)
        | _ => (cache, 0)
      | _ => (cache, 0)

private def vssddModelCountFuel {n : Nat} (v : Vtree n) (G : VSSDD) (fuel : Nat) : Nat :=
  match G.nodes[G.root]? with
  | none => 0
  | some (.const false) => 0
  | some (.const true) => 2 ^ n
  | some (.lit _) => 2 ^ (n - 1)
  | some (.decomp _) =>
    let res := vssddCountGoFuel v G.nodes fuel G.root G.offset []
    let rLeaves := match vtreeNodeAtId v G.offset with
      | some wr => vtreeLeafCount wr
      | none => 0
    res.2 * 2 ^ (n - rLeaves)

private theorem list_foldl_congr {alpha beta : Type} (f1 f2 : beta -> alpha -> beta)
    (l : List alpha) (init : beta)
    (h : forall b a, Membership.mem l a -> f1 b a = f2 b a) :
    l.foldl f1 init = l.foldl f2 init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rw [h init a (by simp)]
    exact ih _ (fun b x hx => h b x (by simp [hx]))

private theorem pair_cons_congr {a : Nat} {p1 p2 : Prod (List (Prod Nat Nat)) Nat}
    (h : p1 = p2) : ((a, p1.2) :: p1.1, p1.2) = ((a, p2.2) :: p2.1, p2.2) := by
  rw [h]

private theorem step_congr {a1 a2 : Prod (List (Prod Nat Nat)) Nat}
    (s1 s2 : Prod (List (Prod Nat Nat)) Nat -> Prod (List (Prod Nat Nat)) Nat)
    {acc : Nat} (ha : a1 = a2) (hb : forall p, s1 p = s2 p) :
    ((s1 a1).1, acc + a1.2 * (s1 a1).2) = ((s2 a2).1, acc + a2.2 * (s2 a2).2) := by
  rw [ha, hb a2]

private theorem vssddCountGo_eq_fuel {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (idx : Nat) : forall (fuel k : Nat) (cache : List (Prod Nat Nat)),
    idx < fuel -> vssddCountGo v nodes idx k cache = vssddCountGoFuel v nodes fuel idx k cache := by
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro fuel k cache hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [vssddCountGo, vssddCountGoFuel]
      cases cache.lookup idx with
      | some c => rfl
      | none =>
        cases nodes[idx]? with
        | none => rfl
        | some nd =>
          cases nd with
          | const _ | lit _ => rfl
          | decomp elems =>
            cases vtreeNodeAtId v k with
            | none => rfl
            | some w =>
              cases w with
              | leaf _ => rfl
              | node wl wr =>
                dsimp only
                apply pair_cons_congr
                apply list_foldl_congr
                intro st e _
                refine step_congr
                  (fun pRes =>
                    if _hs : e.sub < idx then
                      match nodes[e.sub]? with
                      | some (.const false) => (pRes.1, 0)
                      | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
                      | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
                      | some (.decomp _) =>
                        let r2 := vssddCountGo v nodes e.sub (k + e.subDelta) pRes.1
                        let cl := match vtreeNodeAtId v (k + e.subDelta) with
                          | some wc => vtreeLeafCount wc
                          | none => 0
                        (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
                      | none => (pRes.1, 0)
                    else (pRes.1, 0))
                  (fun pRes =>
                    if e.sub < idx then
                      match nodes[e.sub]? with
                      | some (.const false) => (pRes.1, 0)
                      | some (.const true) => (pRes.1, 2 ^ vtreeLeafCount wr)
                      | some (.lit _) => (pRes.1, 2 ^ (vtreeLeafCount wr - 1))
                      | some (.decomp _) =>
                        let r2 := vssddCountGoFuel v nodes fuel e.sub (k + e.subDelta) pRes.1
                        let cl := match vtreeNodeAtId v (k + e.subDelta) with
                          | some wc => vtreeLeafCount wc
                          | none => 0
                        (r2.1, r2.2 * 2 ^ (vtreeLeafCount wr - cl))
                      | none => (pRes.1, 0)
                    else (pRes.1, 0))
                  ?_ ?_
                . by_cases hlt : e.prime < idx
                  . simp only [hlt, dite_true, ite_true]
                    cases nodes[e.prime]? with
                    | none => rfl
                    | some ndp =>
                      cases ndp with
                      | const b => cases b <;> rfl
                      | lit _ => rfl
                      | decomp _ =>
                        dsimp only
                        rw [ih e.prime hlt fuel (k + e.primeDelta) st.1 (by omega)]
                        rfl
                  . simp only [hlt, dite_false, ite_false]
                . intro pRes
                  by_cases hlt : e.sub < idx
                  . simp only [hlt, dite_true, ite_true]
                    cases nodes[e.sub]? with
                    | none => rfl
                    | some nds =>
                      cases nds with
                      | const b => cases b <;> rfl
                      | lit _ => rfl
                      | decomp _ =>
                        dsimp only
                        rw [ih e.sub hlt fuel (k + e.subDelta) pRes.1 (by omega)]
                  . simp only [hlt, dite_false, ite_false]

private theorem vssddModelCount_eq_fuel {n : Nat} (v : Vtree n) (G : VSSDD) :
    vssddModelCount v G = vssddModelCountFuel v G (G.root + 1) := by
  unfold vssddModelCount vssddModelCountWithCache vssddModelCountFuel
  cases G.nodes[G.root]? with
  | none => rfl
  | some nd =>
    cases nd with
    | const b => cases b <;> rfl
    | lit _ => rfl
    | decomp _ =>
      dsimp only
      rw [vssddCountGo_eq_fuel v G.nodes G.root (G.root + 1) G.offset [] (by omega)]
      rfl

/-- Concrete matching-family sizes and universal-vtree SDD gaps at `j = 1, 2, 3, 7, 20`:
checks exact variable counts `2^(j+1) - 2`, exact `matchingVSSDD` decomposition sizes (`2`, `19`,
`39`, `119`, `379`), strict separation at `j = 7` (`119 < 127`) and `j = 20` (`379 < 1048575`,
exceeding a `2766x` compression ratio against any valid-vtree SDD). -/
theorem witness_matching_sizes_and_gaps :
    (matchingVars 1 = 2 /\ (matchingVSSDD 0).decompSize = 2 /\ 2 ^ 1 - 1 = 1) /\
    (matchingVars 2 = 6 /\ (matchingVSSDD 1).decompSize = 19 /\ 2 ^ 2 - 1 = 3) /\
    (matchingVars 3 = 14 /\ (matchingVSSDD 2).decompSize = 39 /\ 2 ^ 3 - 1 = 7) /\
    (matchingVars 7 = 254 /\ (matchingVSSDD 6).decompSize = 119 /\
      2 ^ 7 - 1 = 127 /\ (matchingVSSDD 6).decompSize < 2 ^ 7 - 1) /\
    (matchingVars 20 = 2097150 /\ (matchingVSSDD 19).decompSize = 379 /\
      2 ^ 20 - 1 = 1048575 /\ 2766 * (matchingVSSDD 19).decompSize < 2 ^ 20 - 1) /\
    (forall (v : Vtree (matchingVars 7)) (G : SDD (matchingVars 7)),
      IsSDDRespecting v G ->
      (forall x : Fin (matchingVars 7) -> Bool, evalSDD G x = matchingFn 7 x) ->
      (matchingVSSDD 6).decompSize < G.decompSize) /\
    (forall (v : Vtree (matchingVars 20)) (G : SDD (matchingVars 20)),
      IsSDDRespecting v G ->
      (forall x : Fin (matchingVars 20) -> Bool, evalSDD G x = matchingFn 20 x) ->
      2766 * (matchingVSSDD 19).decompSize < G.decompSize) := by
  have hs0 : (matchingVSSDD 0).decompSize = 2 := matchingVSSDD_decompSize.1
  have hs1 : (matchingVSSDD 1).decompSize = 19 := matchingVSSDD_decompSize.2 0
  have hs2 : (matchingVSSDD 2).decompSize = 39 := matchingVSSDD_decompSize.2 1
  have hs6 : (matchingVSSDD 6).decompSize = 119 := matchingVSSDD_decompSize.2 5
  have hs19 : (matchingVSSDD 19).decompSize = 379 := matchingVSSDD_decompSize.2 18
  refine And.intro (And.intro rfl (And.intro hs0 rfl)) ?_
  refine And.intro (And.intro rfl (And.intro hs1 rfl)) ?_
  refine And.intro (And.intro rfl (And.intro hs2 rfl)) ?_
  refine And.intro (And.intro rfl (And.intro hs6 (And.intro rfl (by omega)))) ?_
  refine And.intro (And.intro rfl (And.intro hs19 (And.intro rfl (by omega)))) ?_
  refine And.intro ?_ ?_
  . intro v G hG hev
    have hlb := (theorem13_vssdd_exp_separation 7 (by omega)).1 v G hG hev
    omega
  . intro v G hG hev
    have hlb := (theorem13_vssdd_exp_separation 20 (by omega)).1 v G hG hev
    omega

/-- Kernel-checked `vssddModelCount` witnesses on `matchingVSSDD` at `j = 1, 2, 3`, certifying
exact `#SAT` counts (`3`, `15`, `495`) both via computable structural-fuel evaluation (`rfl`) and
as exact cardinalities of satisfying assignments of `matchingFn 1`, `matchingFn 2`, `matchingFn 3`. -/
theorem witness_matching_modelCounts :
    vssddModelCount (matchingVtree 0) (matchingVSSDD 0) = 3 /\
    vssddModelCount (matchingVtree 1) (matchingVSSDD 1) = 15 /\
    vssddModelCount (matchingVtree 2) (matchingVSSDD 2) = 495 /\
    (Finset.univ.filter (fun x : Fin (matchingVars 1) -> Bool => matchingFn 1 x = true)).card = 3 /\
    (Finset.univ.filter (fun x : Fin (matchingVars 2) -> Bool => matchingFn 2 x = true)).card = 15 /\
    (Finset.univ.filter (fun x : Fin (matchingVars 3) -> Bool => matchingFn 3 x = true)).card =
      495 := by
  have hc0 : vssddModelCount (matchingVtree 0) (matchingVSSDD 0) = 3 := by
    rw [vssddModelCount_eq_fuel]; rfl
  have hc1 : vssddModelCount (matchingVtree 1) (matchingVSSDD 1) = 15 := by
    rw [vssddModelCount_eq_fuel]; rfl
  have hc2 : vssddModelCount (matchingVtree 2) (matchingVSSDD 2) = 495 := by
    rw [vssddModelCount_eq_fuel]; rfl
  have hspec0 := (vssddModelCount_spec (matchingVtree_isFull 0)
    (matchingVSSDD_respects_and_eval 0).1 (matchingVSSDD_identicalVtreeRule 0)).1
  have hspec1 := (vssddModelCount_spec (matchingVtree_isFull 1)
    (matchingVSSDD_respects_and_eval 1).1 (matchingVSSDD_identicalVtreeRule 1)).1
  have hspec2 := (vssddModelCount_spec (matchingVtree_isFull 2)
    (matchingVSSDD_respects_and_eval 2).1 (matchingVSSDD_identicalVtreeRule 2)).1
  have hf0 : (Finset.univ.filter
      (fun x : Fin (matchingVars 1) -> Bool =>
        evalVSSDD (matchingVtree 0) (matchingVSSDD 0) x = true)) =
      Finset.univ.filter (fun x : Fin (matchingVars 1) -> Bool => matchingFn 1 x = true) := by
    congr 1; funext x; rw [(matchingVSSDD_respects_and_eval 0).2 x]
  have hf1 : (Finset.univ.filter
      (fun x : Fin (matchingVars 2) -> Bool =>
        evalVSSDD (matchingVtree 1) (matchingVSSDD 1) x = true)) =
      Finset.univ.filter (fun x : Fin (matchingVars 2) -> Bool => matchingFn 2 x = true) := by
    congr 1; funext x; rw [(matchingVSSDD_respects_and_eval 1).2 x]
  have hf2 : (Finset.univ.filter
      (fun x : Fin (matchingVars 3) -> Bool =>
        evalVSSDD (matchingVtree 2) (matchingVSSDD 2) x = true)) =
      Finset.univ.filter (fun x : Fin (matchingVars 3) -> Bool => matchingFn 3 x = true) := by
    congr 1; funext x; rw [(matchingVSSDD_respects_and_eval 2).2 x]
  rw [hf0] at hspec0; rw [hf1] at hspec1; rw [hf2] at hspec2
  exact And.intro hc0 (And.intro hc1 (And.intro hc2
    (And.intro (by omega) (And.intro (by omega) (by omega)))))

/-- Left subtree `(B, A)` (preorder ID `2`) of Figure 1(a) with `0 = A, 1 = B, 2 = C, 3 = D`. -/
def fig1Left : Vtree 4 := .node (.leaf 1) (.leaf 0)

/-- Right subtree `(D, C)` (preorder ID `5`) of Figure 1(a) with `0 = A, 1 = B, 2 = C, 3 = D`. -/
def fig1Right : Vtree 4 := .node (.leaf 3) (.leaf 2)

/-- Full balanced 4-variable vtree of Figure 1(a) (preorder IDs `1=root, 2=(B,A), 3=B, 4=A,
5=(D,C), 6=D, 7=C`). -/
def fig1Vtree : Vtree 4 := .node fig1Left fig1Right

/-- Boolean function `f = (A && B) || (B && C) || (C && D)` of Figure 1(b)-(d). -/
def fig1Fn (x : Fin 4 -> Bool) : Bool :=
  (x 0 && x 1) || (x 1 && x 2) || (x 2 && x 3)

/-- Exact SDD of Figure 1(b) (4 decomposition nodes, `decompSize = 2 + 2 + 2 + 3 = 9`). -/
def fig1SDD : SDD 4 :=
  SDD.mk
    [ .const false,
      .const true,
      .lit 0 true,
      .lit 0 false,
      .lit 1 true,
      .lit 1 false,
      .lit 2 true,
      .lit 3 true,
      .lit 3 false,
      .decomp fig1Left [(4, 3), (5, 0)],
      .decomp fig1Left [(4, 2), (5, 0)],
      .decomp fig1Right [(7, 6), (8, 0)],
      .decomp fig1Vtree [(9, 6), (10, 1), (5, 11)] ]
    12

/-- Exact reduced VS-SDD of Figure 1(d) (3 decomposition nodes, `decompSize = 2 + 2 + 3 = 7`,
sharing vertex `5` for `B && A` at offset `1 + 1 = 2` and `D && C` at offset `1 + 4 = 5`). -/
def fig1VSSDD : VSSDD :=
  VSSDD.mk
    [ .const false,
      .const true,
      .lit true,
      .lit false,
      .decomp [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 0 0],
      .decomp [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0],
      .decomp [VSSDDElem.mk 4 1 2 6, VSSDDElem.mk 5 1 1 0, VSSDDElem.mk 3 2 5 4] ]
    6 1

/-- `fig1Vtree` is a full valid vtree over `Fin 4`. -/
theorem fig1Vtree_isFull : fig1Vtree.IsFull := by
  refine And.intro ?_ (by unfold Vtree.CoversAll; decide)
  refine And.intro ?_ (And.intro ?_ (by decide))
  . exact And.intro trivial (And.intro trivial (by decide))
  . exact And.intro trivial (And.intro trivial (by decide))

private theorem fig1SDD_eval_9 (x : Fin 4 -> Bool) :
    evalSDDAt fig1SDD.nodes x 9 = (x 1 && !x 0) := by
  rw [evalSDDAt_decomp (u := fig1Left) (elems := [(4, 3), (5, 0)]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl, evalSDDAt_lit _ _ (v := 0) (pos := false) rfl,
    evalSDDAt_lit _ _ (v := 1) (pos := false) rfl, evalSDDAt_const _ _ (b := false) rfl]
  cases x 0 <;> cases x 1 <;> rfl

private theorem fig1SDD_eval_10 (x : Fin 4 -> Bool) :
    evalSDDAt fig1SDD.nodes x 10 = (x 1 && x 0) := by
  rw [evalSDDAt_decomp (u := fig1Left) (elems := [(4, 2), (5, 0)]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl, evalSDDAt_lit _ _ (v := 0) (pos := true) rfl,
    evalSDDAt_lit _ _ (v := 1) (pos := false) rfl, evalSDDAt_const _ _ (b := false) rfl]
  cases x 0 <;> cases x 1 <;> rfl

private theorem fig1SDD_eval_11 (x : Fin 4 -> Bool) :
    evalSDDAt fig1SDD.nodes x 11 = (x 3 && x 2) := by
  rw [evalSDDAt_decomp (u := fig1Right) (elems := [(7, 6), (8, 0)]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalSDDAt_lit _ _ (v := 3) (pos := true) rfl, evalSDDAt_lit _ _ (v := 2) (pos := true) rfl,
    evalSDDAt_lit _ _ (v := 3) (pos := false) rfl, evalSDDAt_const _ _ (b := false) rfl]
  cases x 2 <;> cases x 3 <;> rfl

/-- Figure 1(b) SDD computes `fig1Fn` identically on every assignment. -/
theorem fig1SDD_eval (x : Fin 4 -> Bool) : evalSDD fig1SDD x = fig1Fn x := by
  unfold evalSDD fig1Fn
  change evalSDDAt fig1SDD.nodes x 12 = _
  rw [evalSDDAt_decomp (u := fig1Vtree) (elems := [(9, 6), (10, 1), (5, 11)]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [fig1SDD_eval_9, evalSDDAt_lit _ _ (v := 2) (pos := true) rfl,
    fig1SDD_eval_10, evalSDDAt_const _ _ (b := true) rfl,
    evalSDDAt_lit _ _ (v := 1) (pos := false) rfl, fig1SDD_eval_11]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

private theorem fig1SDD_respects_9 : RespectsSubtree fig1SDD.nodes fig1Left 9 := by
  rw [RespectsSubtree]
  refine And.intro (Vtree.Subtree.refl fig1Left)
    (Exists.intro (.leaf 1) (Exists.intro (.leaf 0) (And.intro rfl (And.intro ?_ ?_))))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 1
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 0
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 1
      . rw [RespectsSubtree]; trivial
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb
      dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl] at h1
      rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl] at h2
      cases hx : x 1 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 1
      . exact Exists.intro (5, 0) (And.intro (by simp)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl]; simp [hx]))
      . exact Exists.intro (4, 3) (And.intro (by simp)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl]; simp [hx]))

private theorem fig1SDD_respects_10 : RespectsSubtree fig1SDD.nodes fig1Left 10 := by
  rw [RespectsSubtree]
  refine And.intro (Vtree.Subtree.refl fig1Left)
    (Exists.intro (.leaf 1) (Exists.intro (.leaf 0) (And.intro rfl (And.intro ?_ ?_))))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 1
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 0
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 1
      . rw [RespectsSubtree]; trivial
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb
      dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl] at h1
      rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl] at h2
      cases hx : x 1 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 1
      . exact Exists.intro (5, 0) (And.intro (by simp)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl]; simp [hx]))
      . exact Exists.intro (4, 2) (And.intro (by simp)
          (by rw [evalSDDAt_lit _ _ (v := 1) (pos := true) rfl]; simp [hx]))

private theorem fig1SDD_respects_11 : RespectsSubtree fig1SDD.nodes fig1Right 11 := by
  rw [RespectsSubtree]
  refine And.intro (Vtree.Subtree.refl fig1Right)
    (Exists.intro (.leaf 3) (Exists.intro (.leaf 2) (And.intro rfl (And.intro ?_ ?_))))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 3
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 2
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . rw [RespectsSubtree]; exact Finset.mem_singleton_self 3
      . rw [RespectsSubtree]; trivial
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalSDDAt_lit _ _ (v := 3) (pos := true) rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalSDDAt_lit _ _ (v := 3) (pos := false) rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb
      dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalSDDAt_lit _ _ (v := 3) (pos := true) rfl] at h1
      rw [evalSDDAt_lit _ _ (v := 3) (pos := false) rfl] at h2
      cases hx : x 3 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 3
      . exact Exists.intro (8, 0) (And.intro (by simp)
          (by rw [evalSDDAt_lit _ _ (v := 3) (pos := false) rfl]; simp [hx]))
      . exact Exists.intro (7, 6) (And.intro (by simp)
          (by rw [evalSDDAt_lit _ _ (v := 3) (pos := true) rfl]; simp [hx]))

/-- Figure 1(b) SDD respects `fig1Vtree`, is compressed and trimmed, and has size `9`. -/
theorem fig1SDD_respects_and_size :
    IsSDDRespecting fig1Vtree fig1SDD /\
    IsCompressedSDD fig1SDD /\
    IsTrimmedSDD fig1SDD /\
    fig1SDD.decompSize = 9 := by
  have hwf : fig1SDD.WellFormed := by
    refine And.intro (by decide) ?_
    intro i u elems hnd e he
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [fig1SDD] at hnd
    | 9 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | 10 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | 11 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | 12 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    | k + 13 =>
      have hge : fig1SDD.nodes.length <= k + 13 := by simp [fig1SDD]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hresp : RespectsSubtree fig1SDD.nodes fig1Vtree 12 := by
    rw [RespectsSubtree]
    refine And.intro (Vtree.Subtree.refl fig1Vtree)
      (Exists.intro fig1Left (Exists.intro fig1Right (And.intro rfl (And.intro ?_ ?_))))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro fig1SDD_respects_9 ?_))
        rw [RespectsSubtree]; change Membership.mem fig1Right.vars 2; decide
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro fig1SDD_respects_10 ?_))
        rw [RespectsSubtree]; trivial
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ fig1SDD_respects_11))
        rw [RespectsSubtree]; change Membership.mem fig1Left.vars 1; decide
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        . exact Exists.intro (fun i => i == 1) (by rw [fig1SDD_eval_9]; rfl)
        . exact Exists.intro (fun _ => true) (by rw [fig1SDD_eval_10]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb
        dsimp only at hab
        match av, bv with
        | 0, 1 =>
          have h1 : evalSDDAt fig1SDD.nodes x 9 = true := hboth.1
          have h2 : evalSDDAt fig1SDD.nodes x 10 = true := hboth.2
          rw [fig1SDD_eval_9] at h1; rw [fig1SDD_eval_10] at h2
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h1 h2
        | 0, 2 =>
          have h1 : evalSDDAt fig1SDD.nodes x 9 = true := hboth.1
          have h2 : evalSDDAt fig1SDD.nodes x 5 = true := hboth.2
          rw [fig1SDD_eval_9] at h1; rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl] at h2
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h1 h2
        | 1, 2 =>
          have h1 : evalSDDAt fig1SDD.nodes x 10 = true := hboth.1
          have h2 : evalSDDAt fig1SDD.nodes x 5 = true := hboth.2
          rw [fig1SDD_eval_10] at h1; rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl] at h2
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h1 h2
        | 0, 0 | 1, 0 | 1, 1 | 2, _ | _ + 3, _ | _, _ + 3 => omega
      . intro x
        cases hx1 : x 1
        . exact Exists.intro (5, 11) (And.intro (by simp)
            (by rw [evalSDDAt_lit _ _ (v := 1) (pos := false) rfl]; simp [hx1]))
        . cases hx0 : x 0
          . exact Exists.intro (9, 6) (And.intro (by simp)
              (by rw [fig1SDD_eval_9]; simp [hx0, hx1]))
          . exact Exists.intro (10, 1) (And.intro (by simp)
              (by rw [fig1SDD_eval_10]; simp [hx0, hx1]))
  have hcomp : IsCompressedSDD fig1SDD := by
    intro i u elems hnd a b hab
    cases a with | mk av ha => cases b with | mk bv hb =>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [fig1SDD] at hnd
    | 9 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      exact Exists.intro (fun _ => false) (by
        rw [evalSDDAt_lit _ _ (v := 0) (pos := false) rfl, evalSDDAt_const _ _ (b := false) rfl]
        decide)
    | 10 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      exact Exists.intro (fun _ => true) (by
        rw [evalSDDAt_lit _ _ (v := 0) (pos := true) rfl, evalSDDAt_const _ _ (b := false) rfl]
        decide)
    | 11 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      exact Exists.intro (fun _ => true) (by
        rw [evalSDDAt_lit _ _ (v := 2) (pos := true) rfl, evalSDDAt_const _ _ (b := false) rfl]
        decide)
    | 12 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      match av, bv with
      | 0, 1 =>
        exact Exists.intro (fun _ => false) (by
          rw [evalSDDAt_lit _ _ (v := 2) (pos := true) rfl, evalSDDAt_const _ _ (b := true) rfl]
          decide)
      | 0, 2 =>
        exact Exists.intro (fun i => i == 2) (by
          change Ne (evalSDDAt fig1SDD.nodes (fun i => i == 2) 6)
            (evalSDDAt fig1SDD.nodes (fun i => i == 2) 11)
          rw [evalSDDAt_lit _ _ (v := 2) (pos := true) rfl, fig1SDD_eval_11]; decide)
      | 1, 2 =>
        exact Exists.intro (fun _ => false) (by
          change Ne (evalSDDAt fig1SDD.nodes (fun _ => false) 1)
            (evalSDDAt fig1SDD.nodes (fun _ => false) 11)
          rw [evalSDDAt_const _ _ (b := true) rfl, fig1SDD_eval_11]; decide)
      | 0, 0 | 1, 0 | 1, 1 | 2, _ | _ + 3, _ | _, _ + 3 => omega
    | k + 13 =>
      have hge : fig1SDD.nodes.length <= k + 13 := by simp [fig1SDD]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have htrim : IsTrimmedSDD fig1SDD := by
    intro i u elems hnd
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp [fig1SDD] at hnd
    | 9 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      refine And.intro (by decide) (Exists.intro (4, 3) (And.intro (by simp)
        (Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_))))
      dsimp only
      rw [evalSDDAt_lit _ _ (v := 0) (pos := false) rfl,
        evalSDDAt_lit _ _ (v := 0) (pos := false) rfl]
      decide
    | 10 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      refine And.intro (by decide) (Exists.intro (4, 2) (And.intro (by simp)
        (Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_))))
      dsimp only
      rw [evalSDDAt_lit _ _ (v := 0) (pos := true) rfl,
        evalSDDAt_lit _ _ (v := 0) (pos := true) rfl]
      decide
    | 11 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      refine And.intro (by decide) (Exists.intro (7, 6) (And.intro (by simp)
        (Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_))))
      dsimp only
      rw [evalSDDAt_lit _ _ (v := 2) (pos := true) rfl,
        evalSDDAt_lit _ _ (v := 2) (pos := true) rfl]
      decide
    | 12 =>
      simp [fig1SDD] at hnd; have h2 := hnd.2; subst h2
      refine And.intro (by decide) (Exists.intro (9, 6) (And.intro (by simp)
        (Exists.intro (fun _ => false) (Exists.intro (fun _ => true) ?_))))
      dsimp only
      rw [evalSDDAt_lit _ _ (v := 2) (pos := true) rfl,
        evalSDDAt_lit _ _ (v := 2) (pos := true) rfl]
      decide
    | k + 13 =>
      have hge : fig1SDD.nodes.length <= k + 13 := by simp [fig1SDD]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  exact And.intro (And.intro fig1Vtree_isFull.1 (And.intro hwf hresp))
    (And.intro hcomp (And.intro htrim rfl))

private theorem fig1VSSDD_eval_4_at2 (x : Fin 4 -> Bool) :
    evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 4 2 = (x 1 && !x 0) := by
  rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 3 2, VSSDDElem.mk 3 1 0 0]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := false) rfl]
  cases x 0 <;> cases x 1 <;> rfl

private theorem fig1VSSDD_eval_5_at2 (x : Fin 4 -> Bool) :
    evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 5 2 = (x 1 && x 0) := by
  rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl,
    evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := false) rfl]
  cases x 0 <;> cases x 1 <;> rfl

private theorem fig1VSSDD_eval_5_at5 (x : Fin 4 -> Bool) :
    evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 5 5 = (x 3 && x 2) := by
  rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl,
    evalVSSDDAt_lit _ _ _ (pos := true) (var := 2) rfl rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := false) rfl]
  cases x 2 <;> cases x 3 <;> rfl

/-- Figure 1(d) VS-SDD computes `fig1Fn` identically on every assignment. -/
theorem fig1VSSDD_eval (x : Fin 4 -> Bool) : evalVSSDD fig1Vtree fig1VSSDD x = fig1Fn x := by
  unfold evalVSSDD fig1Fn
  change evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 6 1 = _
  rw [evalVSSDDAt_decomp
    (elems := [VSSDDElem.mk 4 1 2 6, VSSDDElem.mk 5 1 1 0, VSSDDElem.mk 3 2 5 4]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [fig1VSSDD_eval_4_at2, evalVSSDDAt_lit _ _ _ (pos := true) (var := 2) rfl rfl,
    fig1VSSDD_eval_5_at2, evalVSSDDAt_const _ _ _ (b := true) rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl, fig1VSSDD_eval_5_at5]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

private theorem fig1VSSDD_respects_4_at2 : VSSDDRespectsAt fig1Vtree fig1VSSDD.nodes 4 2 := by
  rw [VSSDDRespectsAt]
  refine Exists.intro (.leaf 1) (Exists.intro (.leaf 0) (And.intro rfl (And.intro ?_ ?_)))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . exact Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 1 rfl)))
      . exact Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl)))
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . exact Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 1 rfl)))
      . exact Or.inl (Exists.intro false rfl)
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl] at h1
      rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl] at h2
      cases hx : x 1 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 1
      . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]; simp [hx]))
      . exact Exists.intro (VSSDDElem.mk 2 1 3 2) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl]; simp [hx]))

private theorem fig1VSSDD_respects_5_at2 : VSSDDRespectsAt fig1Vtree fig1VSSDD.nodes 5 2 := by
  rw [VSSDDRespectsAt]
  refine Exists.intro (.leaf 1) (Exists.intro (.leaf 0) (And.intro rfl (And.intro ?_ ?_)))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . exact Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 1 rfl)))
      . exact Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl)))
    . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
      . exact Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 1 rfl)))
      . exact Or.inl (Exists.intro false rfl)
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl] at h1
      rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl] at h2
      cases hx : x 1 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 1
      . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]; simp [hx]))
      . exact Exists.intro (VSSDDElem.mk 2 1 2 2) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl]; simp [hx]))

private theorem fig1VSSDD_respects_5_at5 : VSSDDRespectsAt fig1Vtree fig1VSSDD.nodes 5 5 := by
  have hperm := isoPerm_spec (v := fig1Vtree) (u := fig1Left) (w := fig1Right)
    fig1Vtree_isFull.1 (Or.inr (Or.inl (Vtree.Subtree.refl fig1Left)))
    (Or.inr (Or.inr (Vtree.Subtree.refl fig1Right))) rfl
  exact (vssdd_shift_invariance (v := fig1Vtree) (u := fig1Left) (w := fig1Right)
    rfl rfl rfl hperm fig1VSSDD_respects_5_at2).1

private theorem fig1VSSDD_reachable_char {idx k : Nat} (hr : ReachableAt fig1VSSDD idx k) :
    (idx = 6 /\ k = 1) \/
    (idx = 4 /\ k = 2) \/
    (idx = 5 /\ (k = 2 \/ k = 5)) \/
    ((idx = 2 \/ idx = 3) /\ (k = 3 \/ k = 4 \/ k = 6 \/ k = 7)) := by
  induction hr with
  | root => exact Or.inl (And.intro rfl rfl)
  | prime _ hnd he _ ih =>
    rcases ih with ih1 | ih2 | ih3 | ih4
    . cases ih1 with | intro h1 h2 =>
      subst h1; subst h2
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      . exact Or.inr (Or.inl (And.intro rfl rfl))
      . exact Or.inr (Or.inr (Or.inl (And.intro rfl (Or.inl rfl))))
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inl rfl))))
    . cases ih2 with | intro h1 h2 =>
      subst h1; subst h2
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inl rfl))))
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inl rfl))))
    . cases ih3 with | intro h1 hk =>
      subst h1
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases hk with rfl | rfl <;> rcases he with rfl | rfl
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inl rfl))))
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inl rfl))))
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))))))
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl))))))
    . cases ih4 with | intro hidx _ =>
      rcases hidx with rfl | rfl <;> simp [fig1VSSDD] at hnd
  | sub _ hnd he hnc ih =>
    rcases ih with ih1 | ih2 | ih3 | ih4
    . cases ih1 with | intro h1 h2 =>
      subst h1; subst h2
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))))
      . exact absurd rfl (hnc true)
      . exact Or.inr (Or.inr (Or.inl (And.intro rfl (Or.inr rfl))))
    . cases ih2 with | intro h1 h2 =>
      subst h1; subst h2
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inr (Or.inl rfl)))))
      . exact absurd rfl (hnc false)
    . cases ih3 with | intro h1 hk =>
      subst h1
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases hk with rfl | rfl <;> rcases he with rfl | rfl
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inr (Or.inl rfl)))))
      . exact absurd rfl (hnc false)
      . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))))))
      . exact absurd rfl (hnc false)
    . cases ih4 with | intro hidx _ =>
      rcases hidx with rfl | rfl <;> simp [fig1VSSDD] at hnd

/-- Complete certification of Figure 1(a)-(d) (p. 4): both `fig1SDD` and `fig1VSSDD` compute
`f = (A && B) || (B && C) || (C && D)` respecting `fig1Vtree`, `fig1VSSDD` satisfies
`IdenticalVtreeRule`, strictly shrinks decomposition size from `9` to `7`, and `vssddModelCount`
computes the exact model count `8`. -/
theorem witness_fig1_size_reduction :
    fig1Vtree.IsFull /\
    IsSDDRespecting fig1Vtree fig1SDD /\
    fig1SDD.decompSize = 9 /\
    IsVSSDDRespecting fig1Vtree fig1VSSDD /\
    IdenticalVtreeRule fig1Vtree fig1VSSDD /\
    fig1VSSDD.decompSize = 7 /\
    fig1VSSDD.decompSize < fig1SDD.decompSize /\
    (forall x : Fin 4 -> Bool, evalSDD fig1SDD x = fig1Fn x) /\
    (forall x : Fin 4 -> Bool, evalVSSDD fig1Vtree fig1VSSDD x = fig1Fn x) /\
    vssddModelCount fig1Vtree fig1VSSDD = 8 /\
    (Finset.univ.filter (fun x : Fin 4 -> Bool => fig1Fn x = true)).card = 8 := by
  have hwf : fig1VSSDD.WellFormed := by
    refine And.intro (by decide) ?_
    intro idx elems hnd e he
    match idx with
    | 0 | 1 | 2 | 3 => simp [fig1VSSDD] at hnd
    | 4 | 5 =>
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | 6 =>
      simp [fig1VSSDD] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> decide
    | k + 7 =>
      have hge : fig1VSSDD.nodes.length <= k + 7 := by simp [fig1VSSDD]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hrespRoot : VSSDDRespectsAt fig1Vtree fig1VSSDD.nodes 6 1 := by
    rw [VSSDDRespectsAt]
    refine Exists.intro fig1Left (Exists.intro fig1Right (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro (by decide) (And.intro (by decide) fig1VSSDD_respects_4_at2))
        . exact Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 2 rfl)))
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro (by decide) (And.intro (by decide) fig1VSSDD_respects_5_at2))
        . exact Or.inl (Exists.intro true rfl)
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 1 rfl)))
        . exact Or.inr (And.intro (by decide) (And.intro (by decide) fig1VSSDD_respects_5_at5))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        . exact Exists.intro (fun i => i == 1) (by dsimp only; rw [fig1VSSDD_eval_4_at2]; rfl)
        . exact Exists.intro (fun _ => true) (by dsimp only; rw [fig1VSSDD_eval_5_at2]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        match av, bv with
        | 0, 1 =>
          have h1 : evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 4 2 = true := hboth.1
          have h2 : evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 5 2 = true := hboth.2
          rw [fig1VSSDD_eval_4_at2] at h1; rw [fig1VSSDD_eval_5_at2] at h2
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h1 h2
        | 0, 2 =>
          have h1 : evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 4 2 = true := hboth.1
          have h2 : evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 3 3 = true := hboth.2
          rw [fig1VSSDD_eval_4_at2] at h1
          rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl] at h2
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h1 h2
        | 1, 2 =>
          have h1 : evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 5 2 = true := hboth.1
          have h2 : evalVSSDDAt fig1Vtree fig1VSSDD.nodes x 3 3 = true := hboth.2
          rw [fig1VSSDD_eval_5_at2] at h1
          rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl] at h2
          cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [hx0, hx1] at h1 h2
        | 0, 0 | 1, 0 | 1, 1 | 2, _ | _ + 3, _ | _, _ + 3 => omega
      . intro x
        cases hx1 : x 1
        . exact Exists.intro (VSSDDElem.mk 3 2 5 4) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]; simp [hx1]))
        . cases hx0 : x 0
          . exact Exists.intro (VSSDDElem.mk 4 1 2 6) (And.intro (by simp)
              (by dsimp only; rw [fig1VSSDD_eval_4_at2]; simp [hx0, hx1]))
          . exact Exists.intro (VSSDDElem.mk 5 1 1 0) (And.intro (by simp)
              (by dsimp only; rw [fig1VSSDD_eval_5_at2]; simp [hx0, hx1]))
  have hVresp : IsVSSDDRespecting fig1Vtree fig1VSSDD :=
    And.intro fig1Vtree_isFull.1 (And.intro hwf hrespRoot)
  have hIV : IdenticalVtreeRule fig1Vtree fig1VSSDD := by
    intro idx k1 k2 hr1 hr2 _
    have hc1 := fig1VSSDD_reachable_char hr1
    have hc2 := fig1VSSDD_reachable_char hr2
    rcases hc1 with h1 | h1 | h1 | h1
    . cases h1 with | intro hi1 hk1 =>
      subst hi1; subst hk1
      rcases hc2 with h2 | h2 | h2 | h2
      . cases h2 with | intro _ hk2 =>
        subst hk2
        exact Exists.intro fig1Vtree (Exists.intro fig1Vtree (And.intro rfl (And.intro rfl rfl)))
      . omega
      . omega
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hi1 hk1 =>
      subst hi1; subst hk1
      rcases hc2 with h2 | h2 | h2 | h2
      . omega
      . cases h2 with | intro _ hk2 =>
        subst hk2
        exact Exists.intro fig1Left (Exists.intro fig1Left (And.intro rfl (And.intro rfl rfl)))
      . omega
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hi1 hk1 =>
      subst hi1
      rcases hc2 with h2 | h2 | h2 | h2
      . omega
      . omega
      . cases h2 with | intro _ hk2 =>
        rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl
        . exact Exists.intro fig1Left (Exists.intro fig1Left (And.intro rfl (And.intro rfl rfl)))
        . exact Exists.intro fig1Left (Exists.intro fig1Right (And.intro rfl (And.intro rfl rfl)))
        . exact Exists.intro fig1Right (Exists.intro fig1Left (And.intro rfl (And.intro rfl rfl)))
        . exact Exists.intro fig1Right (Exists.intro fig1Right (And.intro rfl (And.intro rfl rfl)))
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hidx hk1 =>
      rcases hc2 with h2 | h2 | h2 | h2
      . rcases hidx with rfl | rfl <;> omega
      . rcases hidx with rfl | rfl <;> omega
      . rcases hidx with rfl | rfl <;> omega
      . cases h2 with | intro _ hk2 =>
        rcases hk1 with rfl | rfl | rfl | rfl <;> rcases hk2 with rfl | rfl | rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro rfl rfl)))
  have hmc : vssddModelCount fig1Vtree fig1VSSDD = 8 := by
    rw [vssddModelCount_eq_fuel]; rfl
  have hcard : (Finset.univ.filter (fun x : Fin 4 -> Bool => fig1Fn x = true)).card = 8 := by
    have hsp := (vssddModelCount_spec fig1Vtree_isFull hVresp hIV).1
    have hfeq : Finset.univ.filter (fun x : Fin 4 -> Bool => evalVSSDD fig1Vtree fig1VSSDD x = true) =
        Finset.univ.filter (fun x : Fin 4 -> Bool => fig1Fn x = true) := by
      congr 1; funext x; rw [fig1VSSDD_eval x]
    rw [hfeq] at hsp; omega
  exact And.intro fig1Vtree_isFull
    (And.intro fig1SDD_respects_and_size.1
      (And.intro fig1SDD_respects_and_size.2.2.2
        (And.intro hVresp
          (And.intro hIV
            (And.intro rfl
              (And.intro (by decide)
                (And.intro fig1SDD_eval
                  (And.intro fig1VSSDD_eval (And.intro hmc hcard)))))))))

end SanityWitnesses

/-! ## Section 3: Seven Formal Negative Controls (`[NDN20-E1..E7]`) -/

section NegativeControls

/-- Two-variable vtree `.node (.leaf 0) (.leaf 1)` shared across `NC1`, `NC2`, `NC3`, and `NC7`. -/
def ncVtree2 : Vtree 2 := .node (.leaf 0) (.leaf 1)

/-- `ncVtree2` is a full valid vtree over `Fin 2`. -/
theorem ncVtree2_isFull : ncVtree2.IsFull := by
  refine And.intro (And.intro trivial (And.intro trivial (by decide))) ?_
  unfold Vtree.CoversAll; decide

/-- Normalized VS-SDD for `f(x) = x 0 && x 1` over `ncVtree2`. -/
def nc1G1 : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0] ]
    4 1

/-- Normalized VS-SDD for `g(x) = !x 0 && !x 1` over `ncVtree2`. -/
def nc1G2 : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 3 2] ]
    4 1

/-- Literal Algorithm 1 Line 10 output for `Bool.or` applied to `nc1G1` and `nc1G2`, computing
primes `p_i || q_j` (`x 0`, `true`, `true`, `!x 0`) and subs `s_i || r_j` (`x 1`, `true`, `false`,
`!x 1`). -/
def nc1BuggyOr : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp
        [ VSSDDElem.mk 2 1 2 2,
          VSSDDElem.mk 1 0 1 0,
          VSSDDElem.mk 1 0 0 0,
          VSSDDElem.mk 3 1 3 2 ] ]
    4 1

private theorem nc1G1_normalized_and_eval :
    IsNormalizedVSSDD ncVtree2 nc1G1 /\
    IdenticalVtreeRule ncVtree2 nc1G1 /\
    forall x : Fin 2 -> Bool, evalVSSDD ncVtree2 nc1G1 x = (x 0 && x 1) := by
  have hwf : nc1G1.WellFormed := by
    refine And.intro (by decide) ?_
    intro idx elems hnd e he
    match idx with
    | 0 | 1 | 2 | 3 => simp [nc1G1] at hnd
    | 4 =>
      simp [nc1G1] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | k + 5 =>
      have hge : nc1G1.nodes.length <= k + 5 := by simp [nc1G1]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hnorm : IsNormalizedVSSDDAt ncVtree2 nc1G1.nodes 4 1 := by
    rw [IsNormalizedVSSDDAt]
    refine Exists.intro (.leaf 0) (Exists.intro (.leaf 1) (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro rfl (by rw [IsNormalizedVSSDDAt]; exact Exists.intro 0 rfl))
        . exact Or.inr (And.intro rfl (by rw [IsNormalizedVSSDDAt]; exact Exists.intro 1 rfl))
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro rfl (by rw [IsNormalizedVSSDDAt]; exact Exists.intro 0 rfl))
        . exact Or.inl (Exists.intro false rfl)
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 := hboth.1; have h2 := hboth.2
        rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
        cases hx : x 0 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 0
        . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 2 1 2 2) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; simp [hx]))
  have hreach : forall {idx k : Nat}, ReachableAt nc1G1 idx k ->
      (idx = 4 /\ k = 1) \/ ((idx = 2 \/ idx = 3) /\ (k = 2 \/ k = 3)) := by
    intro idx k hr
    induction hr with
    | root => exact Or.inl (And.intro rfl rfl)
    | prime _ hnd he _ ih =>
      rcases ih with ih1 | ih2
      . cases ih1 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc1G1] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Or.inr (And.intro (Or.inl rfl) (Or.inl rfl))
        . exact Or.inr (And.intro (Or.inr rfl) (Or.inl rfl))
      . cases ih2 with | intro hidx _ =>
        rcases hidx with rfl | rfl <;> simp [nc1G1] at hnd
    | sub _ hnd he hnc ih =>
      rcases ih with ih1 | ih2
      . cases ih1 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc1G1] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Or.inr (And.intro (Or.inl rfl) (Or.inr rfl))
        . exact absurd rfl (hnc false)
      . cases ih2 with | intro hidx _ =>
        rcases hidx with rfl | rfl <;> simp [nc1G1] at hnd
  have hIV : IdenticalVtreeRule ncVtree2 nc1G1 := by
    intro idx k1 k2 hr1 hr2 _
    rcases hreach hr1 with h1 | h1
    . cases h1 with | intro hi1 hk1 =>
      subst hi1; subst hk1
      rcases hreach hr2 with h2 | h2
      . cases h2 with | intro _ hk2 =>
        subst hk2
        exact Exists.intro ncVtree2 (Exists.intro ncVtree2 (And.intro rfl (And.intro rfl rfl)))
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hi1 hk1 =>
      rcases hreach hr2 with h2 | h2
      . rcases hi1 with rfl | rfl <;> omega
      . cases h2 with | intro _ hk2 =>
        rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro rfl rfl)))
  have hev : forall x : Fin 2 -> Bool, evalVSSDD ncVtree2 nc1G1 x = (x 0 && x 1) := by
    intro x; unfold evalVSSDD
    change evalVSSDDAt ncVtree2 nc1G1.nodes x 4 1 = _
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 3 1 0 0]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl,
      evalVSSDDAt_lit _ _ _ (pos := true) (var := 1) rfl rfl,
      evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl,
      evalVSSDDAt_const _ _ _ (b := false) rfl]
    cases x 0 <;> cases x 1 <;> rfl
  exact And.intro (And.intro ncVtree2_isFull.1 (And.intro hwf hnorm)) (And.intro hIV hev)

private theorem nc1G2_normalized_and_eval :
    IsNormalizedVSSDD ncVtree2 nc1G2 /\
    forall x : Fin 2 -> Bool, evalVSSDD ncVtree2 nc1G2 x = (!x 0 && !x 1) := by
  have hwf : nc1G2.WellFormed := by
    refine And.intro (by decide) ?_
    intro idx elems hnd e he
    match idx with
    | 0 | 1 | 2 | 3 => simp [nc1G2] at hnd
    | 4 =>
      simp [nc1G2] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | k + 5 =>
      have hge : nc1G2.nodes.length <= k + 5 := by simp [nc1G2]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hnorm : IsNormalizedVSSDDAt ncVtree2 nc1G2.nodes 4 1 := by
    rw [IsNormalizedVSSDDAt]
    refine Exists.intro (.leaf 0) (Exists.intro (.leaf 1) (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro rfl (by rw [IsNormalizedVSSDDAt]; exact Exists.intro 0 rfl))
        . exact Or.inl (Exists.intro false rfl)
      . refine Exists.intro (by decide) (Exists.intro (by decide) (And.intro ?_ ?_))
        . exact Or.inr (And.intro rfl (by rw [IsNormalizedVSSDDAt]; exact Exists.intro 0 rfl))
        . exact Or.inr (And.intro rfl (by rw [IsNormalizedVSSDDAt]; exact Exists.intro 1 rfl))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 := hboth.1; have h2 := hboth.2
        rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
        cases hx : x 0 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 0
        . exact Exists.intro (VSSDDElem.mk 3 1 3 2) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 2 1 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; simp [hx]))
  have hev : forall x : Fin 2 -> Bool, evalVSSDD ncVtree2 nc1G2 x = (!x 0 && !x 1) := by
    intro x; unfold evalVSSDD
    change evalVSSDDAt ncVtree2 nc1G2.nodes x 4 1 = _
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 3 2]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl,
      evalVSSDDAt_const _ _ _ (b := false) rfl,
      evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl,
      evalVSSDDAt_lit _ _ _ (pos := false) (var := 1) rfl rfl]
    cases x 0 <;> cases x 1 <;> rfl
  exact And.intro (And.intro ncVtree2_isFull.1 (And.intro hwf hnorm)) hev

/-- **`NC1` (`[NDN20-E1]` - Algorithm 1 Line 10 literal `op` on primes fails for `Bool.or`):**
combining primes via `p_i || q_j` instead of `p_i && q_j` violates `IsVSSDDPartition` (non-disjoint
primes `x 0` and `true`) and evaluates to `true` at `(true, false)` where `(f || g) (true, false)`
is `false`, whereas repaired `vssddApplyNorm Bool.or nc1G1 nc1G2` preserves `IsNormalizedVSSDD` and
evaluates to `false` at `(true, false)`. -/
theorem nc1_alg1_literal_op_on_primes_fails :
    Not (IsVSSDDPartition ncVtree2 nc1BuggyOr.nodes 1
      [ VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 1 0 1 0,
        VSSDDElem.mk 1 0 0 0, VSSDDElem.mk 3 1 3 2 ]) /\
    evalVSSDD ncVtree2 nc1BuggyOr (fun i => i == 0) = true /\
    (evalVSSDD ncVtree2 nc1G1 (fun i => i == 0) ||
      evalVSSDD ncVtree2 nc1G2 (fun i => i == 0)) = false /\
    IsNormalizedVSSDD ncVtree2 (vssddApplyNorm Bool.or nc1G1 nc1G2) /\
    evalVSSDD ncVtree2 (vssddApplyNorm Bool.or nc1G1 nc1G2) (fun i => i == 0) = false := by
  have hnotPart : Not (IsVSSDDPartition ncVtree2 nc1BuggyOr.nodes 1
      [ VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 1 0 1 0,
        VSSDDElem.mk 1 0 0 0, VSSDDElem.mk 3 1 3 2 ]) := by
    intro hpart
    have hdisj := hpart.2.1 (Fin.mk 0 (by decide)) (Fin.mk 1 (by decide)) (by decide)
      (fun i => i == 0)
    apply hdisj
    refine And.intro ?_ ?_
    . rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; rfl
    . rw [evalVSSDDAt_const _ _ _ (b := true) rfl]
  have hbugEval : evalVSSDD ncVtree2 nc1BuggyOr (fun i => i == 0) = true := by
    unfold evalVSSDD
    change evalVSSDDAt ncVtree2 nc1BuggyOr.nodes (fun i => i == 0) 4 1 = true
    rw [evalVSSDDAt_decomp
      (elems := [ VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 1 0 1 0,
                  VSSDDElem.mk 1 0 0 0, VSSDDElem.mk 3 1 3 2 ]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalVSSDDAt_const _ _ _ (idx := 1) (b := true) rfl]
    simp only [Bool.and_self, Bool.true_or, Bool.or_true]
  have hspec := proposition14_normalized_apply Bool.or
    nc1G1_normalized_and_eval.1 nc1G2_normalized_and_eval.1 rfl
  have htrueOr : (evalVSSDD ncVtree2 nc1G1 (fun i => i == 0) ||
      evalVSSDD ncVtree2 nc1G2 (fun i => i == 0)) = false := by
    rw [nc1G1_normalized_and_eval.2.2, nc1G2_normalized_and_eval.2]; rfl
  have hrepEval :
      evalVSSDD ncVtree2 (vssddApplyNorm Bool.or nc1G1 nc1G2) (fun i => i == 0) = false := by
    rw [hspec.2.2.2.1]; exact htrueOr
  exact And.intro hnotPart (And.intro hbugEval (And.intro htrueOr (And.intro hspec.1 hrepEval)))

/-- Buggy prime-only consistency check with structural fuel (modeling Algorithm 6 Line 9's unbound
`q_i` typo by checking only prime consistency and omitting sub consistency). -/
def nc2BuggyPrimeOnlyConsistentFuel (nodes : List VSSDDNode) : Nat -> Nat -> Bool
  | 0, _ => false
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => false
    | some (.const b) => b
    | some (.lit _) => true
    | some (.decomp elems) =>
      elems.any fun e =>
        if e.prime < idx then nc2BuggyPrimeOnlyConsistentFuel nodes fuel e.prime else false

/-- Unsatisfiable vtree-respecting VS-SDD `(x 0 && false) || (!x 0 && false)` over `ncVtree2`. -/
def nc2UnsatG : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 0 0] ]
    4 1

/-- **`NC2` (`[NDN20-E2]` - Algorithm 6 Line 9 literal `q_i` / prime-only typo vs repaired `s_i`):**
on `nc2UnsatG`, prime-only consistency returns a false positive `true`, whereas `nc2UnsatG`
respects `ncVtree2`, evaluates to `false` on every assignment, and repaired `vssddConsistent`
returns `false`. -/
theorem nc2_alg6_prime_only_false_positive :
    IsVSSDDRespecting ncVtree2 nc2UnsatG /\
    nc2BuggyPrimeOnlyConsistentFuel nc2UnsatG.nodes nc2UnsatG.nodes.length nc2UnsatG.root = true /\
    (forall x : Fin 2 -> Bool, evalVSSDD ncVtree2 nc2UnsatG x = false) /\
    vssddConsistent nc2UnsatG = false := by
  have hwf : nc2UnsatG.WellFormed := by
    refine And.intro (by decide) ?_
    intro idx elems hnd e he
    match idx with
    | 0 | 1 | 2 | 3 => simp [nc2UnsatG] at hnd
    | 4 =>
      simp [nc2UnsatG] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | k + 5 =>
      have hge : nc2UnsatG.nodes.length <= k + 5 := by simp [nc2UnsatG]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hresp : VSSDDRespectsAt ncVtree2 nc2UnsatG.nodes 4 1 := by
    rw [VSSDDRespectsAt]
    refine Exists.intro (.leaf 0) (Exists.intro (.leaf 1) (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;>
        exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
            (Or.inl (Exists.intro false rfl))))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 := hboth.1; have h2 := hboth.2
        rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
        cases hx : x 0 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 0
        . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 2 1 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; simp [hx]))
  have hfullResp : IsVSSDDRespecting ncVtree2 nc2UnsatG :=
    And.intro ncVtree2_isFull.1 (And.intro hwf hresp)
  have hev : forall x : Fin 2 -> Bool, evalVSSDD ncVtree2 nc2UnsatG x = false := by
    intro x; unfold evalVSSDD
    change evalVSSDDAt ncVtree2 nc2UnsatG.nodes x 4 1 = false
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 0 0, VSSDDElem.mk 3 1 0 0]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalVSSDDAt_const _ _ _ (idx := 0) (b := false) rfl]
    simp only [Bool.and_false, Bool.or_self]
  have hcons : vssddConsistent nc2UnsatG = false := by
    cases hc : vssddConsistent nc2UnsatG
    . rfl
    . cases (vssddConsistent_iff_sat hfullResp).1 hc with | intro x hx =>
      rw [hev x] at hx; cases hx
  exact And.intro hfullResp (And.intro rfl (And.intro hev hcons))

/-- Left asymmetric 3-leaf subtree `u1` (preorder ID `2`, `nodeCount = 5`) of `ncVtree5`. -/
def nc5Left : Vtree 5 := .node (.leaf 0) (.node (.leaf 1) (.leaf 2))

/-- Right 2-leaf subtree `u2` (preorder ID `7`, `nodeCount = 3`) of `ncVtree5`. -/
def nc5Right : Vtree 5 := .node (.leaf 3) (.leaf 4)

/-- Asymmetric 5-variable full vtree `ncVtree5` whose left child `nc5Left` (`3` leaves, ID `2`)
and right child `nc5Right` (`2` leaves, ID `7`) are non-isomorphic. -/
def ncVtree5 : Vtree 5 := .node nc5Left nc5Right

/-- `ncVtree5` is a full valid vtree over `Fin 5`. -/
theorem ncVtree5_isFull : ncVtree5.IsFull := by
  refine And.intro ?_ (by unfold Vtree.CoversAll; decide)
  refine And.intro ?_ (And.intro ?_ (by decide))
  . exact And.intro trivial (And.intro (And.intro trivial (And.intro trivial (by decide))) (by decide))
  . exact And.intro trivial (And.intro trivial (by decide))

/-- Shared 5-variable VS-SDD violating `IdenticalVtreeRule`: vertex `4` (`gamma = [mk 2 1 1 0,
mk 3 1 0 0]`) is shared across non-isomorphic subtrees `nc5Left` (ID `2`) and `nc5Right` (ID `7`),
computing `x 0 && x 3`. -/
def nc5SharedG : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0],
      .decomp [VSSDDElem.mk 4 1 4 6, VSSDDElem.mk 3 2 0 0] ]
    5 1

/-- Unshared 5-variable VS-SDD computing the exact same function `x 0 && x 3` as `nc5SharedG` while
respecting `IdenticalVtreeRule` via separate vertices `4` (at ID `2`) and `5` (at ID `7`). -/
def nc5UnsharedG : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0],
      .decomp [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0],
      .decomp [VSSDDElem.mk 4 1 5 6, VSSDDElem.mk 3 2 0 0] ]
    6 1

/-- Evaluates a list of `ExpandedElem`s returned by Algorithm 5 (`trimmedExpand`). -/
def evalExpandedElems {n : Nat} (v : Vtree n) (nodes : List VSSDDNode)
    (elems : List ExpandedElem) (x : Fin n -> Bool) : Bool :=
  elems.any fun e =>
    evalApplyAtom v nodes x e.pAtom e.pf e.kp && evalApplyAtom v nodes x e.sAtom e.sf e.ks

private theorem nc5SharedG_eval_4_at2 (x : Fin 5 -> Bool) :
    evalVSSDDAt ncVtree5 nc5SharedG.nodes x 4 2 = x 0 := by
  rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := true) rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := false) rfl]
  cases x 0 <;> rfl

private theorem nc5SharedG_eval_4_at7 (x : Fin 5 -> Bool) :
    evalVSSDDAt ncVtree5 nc5SharedG.nodes x 4 7 = x 3 := by
  rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0]) rfl
    (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide)]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := true) rfl,
    evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl,
    evalVSSDDAt_const _ _ _ (b := false) rfl]
  cases x 3 <;> rfl

private theorem nc5SharedG_respects_4_at2 : VSSDDRespectsAt ncVtree5 nc5SharedG.nodes 4 2 := by
  rw [VSSDDRespectsAt]
  refine Exists.intro (.leaf 0) (Exists.intro (.node (.leaf 1) (.leaf 2))
    (And.intro rfl (And.intro ?_ ?_)))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . exact Exists.intro (by decide) (Exists.intro (by decide)
        (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
          (Or.inl (Exists.intro true rfl))))
    . exact Exists.intro (by decide) (Exists.intro (by decide)
        (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
          (Or.inl (Exists.intro false rfl))))
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl] at h1
      rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
      cases hx : x 0 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 0
      . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
      . exact Exists.intro (VSSDDElem.mk 2 1 1 0) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; simp [hx]))

private theorem nc5SharedG_respects_4_at7 : VSSDDRespectsAt ncVtree5 nc5SharedG.nodes 4 7 := by
  rw [VSSDDRespectsAt]
  refine Exists.intro (.leaf 3) (Exists.intro (.leaf 4) (And.intro rfl (And.intro ?_ ?_)))
  . intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    . exact Exists.intro (by decide) (Exists.intro (by decide)
        (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 3 rfl))))
          (Or.inl (Exists.intro true rfl))))
    . exact Exists.intro (by decide) (Exists.intro (by decide)
        (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
          (by rw [VSSDDRespectsAt]; exact Exists.intro 3 rfl))))
          (Or.inl (Exists.intro false rfl))))
  . refine And.intro ?_ (And.intro ?_ ?_)
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (fun _ => true)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl]; rfl)
      . exact Exists.intro (fun _ => false)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl]; rfl)
    . intro a b hab x hboth
      cases a with | mk av ha => cases b with | mk bv hb =>
      simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
      have hav : av = 0 := by omega
      have hbv : bv = 1 := by omega
      subst hav; subst hbv
      have h1 := hboth.1; have h2 := hboth.2
      rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl] at h1
      rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl] at h2
      cases hx : x 3 <;> simp [hx] at h1 h2
    . intro x
      cases hx : x 3
      . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl]; simp [hx]))
      . exact Exists.intro (VSSDDElem.mk 2 1 1 0) (And.intro (by simp)
          (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl]; simp [hx]))

private theorem nc5SharedG_respects_and_violates_iv :
    IsVSSDDRespecting ncVtree5 nc5SharedG /\
    Not (IdenticalVtreeRule ncVtree5 nc5SharedG) /\
    forall x : Fin 5 -> Bool, evalVSSDD ncVtree5 nc5SharedG x = (x 0 && x 3) := by
  have hwf : nc5SharedG.WellFormed := by
    refine And.intro (by decide) ?_
    intro idx elems hnd e he
    match idx with
    | 0 | 1 | 2 | 3 => simp [nc5SharedG] at hnd
    | 4 =>
      simp [nc5SharedG] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | 5 =>
      simp [nc5SharedG] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | k + 6 =>
      have hge : nc5SharedG.nodes.length <= k + 6 := by simp [nc5SharedG]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hresp : VSSDDRespectsAt ncVtree5 nc5SharedG.nodes 5 1 := by
    rw [VSSDDRespectsAt]
    refine Exists.intro nc5Left (Exists.intro nc5Right (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide) nc5SharedG_respects_4_at2)))
            (Or.inr (And.intro (by decide) (And.intro (by decide) nc5SharedG_respects_4_at7)))))
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
            (Or.inl (Exists.intro false rfl))))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true) (by dsimp only; rw [nc5SharedG_eval_4_at2])
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 : evalVSSDDAt ncVtree5 nc5SharedG.nodes x 4 2 = true := hboth.1
        have h2 : evalVSSDDAt ncVtree5 nc5SharedG.nodes x 3 3 = true := hboth.2
        rw [nc5SharedG_eval_4_at2] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
        cases hx : x 0 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 0
        . exact Exists.intro (VSSDDElem.mk 3 2 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 4 1 4 6) (And.intro (by simp)
            (by dsimp only; rw [nc5SharedG_eval_4_at2]; simp [hx]))
  have hnotIV : Not (IdenticalVtreeRule ncVtree5 nc5SharedG) := by
    intro hIV
    have hnc4 : IsNonConstNode nc5SharedG.nodes 4 := fun b hb => by cases hb
    have hr1 : ReachableAt nc5SharedG 4 2 :=
      ReachableAt.prime (elems := [VSSDDElem.mk 4 1 4 6, VSSDDElem.mk 3 2 0 0])
        (e := VSSDDElem.mk 4 1 4 6) ReachableAt.root rfl (by simp) hnc4
    have hr2 : ReachableAt nc5SharedG 4 7 :=
      ReachableAt.sub (elems := [VSSDDElem.mk 4 1 4 6, VSSDDElem.mk 3 2 0 0])
        (e := VSSDDElem.mk 4 1 4 6) ReachableAt.root rfl (by simp) hnc4
    cases hIV 4 2 7 hr1 hr2 hnc4 with | intro u1 hu1' =>
    cases hu1' with | intro u2 hu2' =>
    have hu1 := hu2'.1; have hu2 := hu2'.2.1; have hiso := hu2'.2.2
    have h1 : vtreeNodeAtId ncVtree5 2 = some nc5Left := rfl
    have h2 : vtreeNodeAtId ncVtree5 7 = some nc5Right := rfl
    rw [h1] at hu1; rw [h2] at hu2
    cases hu1; cases hu2
    exact absurd hiso (by decide)
  have hev : forall x : Fin 5 -> Bool, evalVSSDD ncVtree5 nc5SharedG x = (x 0 && x 3) := by
    intro x; unfold evalVSSDD
    change evalVSSDDAt ncVtree5 nc5SharedG.nodes x 5 1 = _
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 4 1 4 6, VSSDDElem.mk 3 2 0 0]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [nc5SharedG_eval_4_at2, nc5SharedG_eval_4_at7,
      evalVSSDDAt_const _ _ _ (idx := 0) (b := false) rfl]
    simp only [Bool.and_false, Bool.or_false]
  exact And.intro (And.intro ncVtree5_isFull.1 (And.intro hwf hresp)) (And.intro hnotIV hev)

/-- **`NC3` (`[NDN20-E3]` - Algorithm 5 Line 2 literal `f_alpha` typo & Algorithm 4 Line 25 missing
`e(w)` unique-table key):**
- Part A: dropping negation flag `f = true` in `Expand` on `nc1G1` (`x 0 && x 1`) evaluates to
  `false` at `(false, false)` instead of `true = !(false && false)`, whereas repaired
  `trimmedExpand` with `f = true` evaluates to `true`.
- Part B: on asymmetric `ncVtree5`, the same element list `gamma = [mk 2 1 1 0, mk 3 1 0 0]`
  respects both non-isomorphic subtrees `nc5Left` (ID `2`) and `nc5Right` (ID `7`), so merging
  without the canonical isomorphism key `e(w) = vtreeMinIsoId` (`2 != 7`) violates
  `IdenticalVtreeRule`. -/
theorem nc3_alg5_falpha_and_alg4_uniqtable_key :
    evalExpandedElems ncVtree2 nc1G1.nodes
      (trimmedExpand nc1G1.nodes (.decomp 4) true 1 1 1) (fun _ => false) = true /\
    evalExpandedElems ncVtree2 nc1G1.nodes
      (trimmedExpand nc1G1.nodes (.decomp 4) false 1 1 1) (fun _ => false) = false /\
    (!evalVSSDD ncVtree2 nc1G1 (fun _ => false)) = true /\
    VSSDDRespectsAt ncVtree5 nc5SharedG.nodes 4 2 /\
    VSSDDRespectsAt ncVtree5 nc5SharedG.nodes 4 7 /\
    Ne (vtreeMinIsoId ncVtree5 2) (vtreeMinIsoId ncVtree5 7) /\
    Not (IdenticalVtreeRule ncVtree5 nc5SharedG) := by
  have hneg : (!evalVSSDD ncVtree2 nc1G1 (fun _ => false)) = true := by
    rw [nc1G1_normalized_and_eval.2.2]; rfl
  exact And.intro rfl
    (And.intro rfl
      (And.intro hneg
        (And.intro nc5SharedG_respects_4_at2
          (And.intro nc5SharedG_respects_4_at7
            (And.intro (by decide) nc5SharedG_respects_and_violates_iv.2.1)))))

/-- **`NC4` (`[NDN20-E4]` - Theorem 11 proof missing `+ k` child-offset shift):**
in `fig1VSSDD` at parent offset `k = 5` (`fig1Right`), child literal `idx = 2` (`.lit true`) with
relative delta `primeDelta = 1` respects `fig1Vtree` at the shifted ID `5 + 1 = 6` (`leaf 3`) and
evaluates to `true` on `fun _ => true`, whereas omitting `+ k` evaluates at unshifted ID `1`
(internal root `fig1Vtree`), violating `VSSDDRespectsAt` and yielding `false`. -/
theorem nc4_thm11_missing_child_offset_shift :
    VSSDDRespectsAt fig1Vtree fig1VSSDD.nodes 2 (5 + 1) /\
    Not (VSSDDRespectsAt fig1Vtree fig1VSSDD.nodes 2 1) /\
    evalVSSDDAt fig1Vtree fig1VSSDD.nodes (fun _ => true) 2 (5 + 1) = true /\
    evalVSSDDAt fig1Vtree fig1VSSDD.nodes (fun _ => true) 2 1 = false := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [VSSDDRespectsAt]; exact Exists.intro 3 rfl
  . intro h; rw [VSSDDRespectsAt] at h
    cases h with | intro var hvar =>
    have h1 : vtreeNodeAtId fig1Vtree 1 = some fig1Vtree := rfl
    rw [h1] at hvar; cases hvar
  . rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl]; rfl
  . rw [evalVSSDDAt]; rfl

private theorem nc5UnsharedG_respects_iv_and_eval :
    IsVSSDDRespecting ncVtree5 nc5UnsharedG /\
    IdenticalVtreeRule ncVtree5 nc5UnsharedG /\
    forall x : Fin 5 -> Bool, evalVSSDD ncVtree5 nc5UnsharedG x = (x 0 && x 3) := by
  have hwf : nc5UnsharedG.WellFormed := by
    refine And.intro (by decide) ?_
    intro idx elems hnd e he
    match idx with
    | 0 | 1 | 2 | 3 => simp [nc5UnsharedG] at hnd
    | 4 | 5 =>
      simp [nc5UnsharedG] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | 6 =>
      simp [nc5UnsharedG] at hnd; subst hnd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> decide
    | k + 7 =>
      have hge : nc5UnsharedG.nodes.length <= k + 7 := by simp [nc5UnsharedG]
      rw [List.getElem?_eq_none hge] at hnd; cases hnd
  have hev4 : forall x : Fin 5 -> Bool, evalVSSDDAt ncVtree5 nc5UnsharedG.nodes x 4 2 = x 0 := by
    intro x
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl,
      evalVSSDDAt_const _ _ _ (b := true) rfl,
      evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl,
      evalVSSDDAt_const _ _ _ (b := false) rfl]
    cases x 0 <;> rfl
  have hev5 : forall x : Fin 5 -> Bool, evalVSSDDAt ncVtree5 nc5UnsharedG.nodes x 5 7 = x 3 := by
    intro x
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 2 1 1 0, VSSDDElem.mk 3 1 0 0]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl,
      evalVSSDDAt_const _ _ _ (b := true) rfl,
      evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl,
      evalVSSDDAt_const _ _ _ (b := false) rfl]
    cases x 3 <;> rfl
  have hresp4 : VSSDDRespectsAt ncVtree5 nc5UnsharedG.nodes 4 2 := by
    rw [VSSDDRespectsAt]
    refine Exists.intro (.leaf 0) (Exists.intro (.node (.leaf 1) (.leaf 2))
      (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
            (Or.inl (Exists.intro true rfl))))
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
            (Or.inl (Exists.intro false rfl))))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 := hboth.1; have h2 := hboth.2
        rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
        cases hx : x 0 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 0
        . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 2 1 1 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 0) rfl rfl]; simp [hx]))
  have hresp5 : VSSDDRespectsAt ncVtree5 nc5UnsharedG.nodes 5 7 := by
    rw [VSSDDRespectsAt]
    refine Exists.intro (.leaf 3) (Exists.intro (.leaf 4) (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 3 rfl))))
            (Or.inl (Exists.intro true rfl))))
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 3 rfl))))
            (Or.inl (Exists.intro false rfl))))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl]; rfl)
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 := hboth.1; have h2 := hboth.2
        rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl] at h2
        cases hx : x 3 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 3
        . exact Exists.intro (VSSDDElem.mk 3 1 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 3) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 2 1 1 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := true) (var := 3) rfl rfl]; simp [hx]))
  have hresp6 : VSSDDRespectsAt ncVtree5 nc5UnsharedG.nodes 6 1 := by
    rw [VSSDDRespectsAt]
    refine Exists.intro nc5Left (Exists.intro nc5Right (And.intro rfl (And.intro ?_ ?_)))
    . intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide) hresp4)))
            (Or.inr (And.intro (by decide) (And.intro (by decide) hresp5)))))
      . exact Exists.intro (by decide) (Exists.intro (by decide)
          (And.intro (Or.inr (And.intro (by decide) (And.intro (by decide)
            (by rw [VSSDDRespectsAt]; exact Exists.intro 0 rfl))))
            (Or.inl (Exists.intro false rfl))))
    . refine And.intro ?_ (And.intro ?_ ?_)
      . intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Exists.intro (fun _ => true) (by dsimp only; rw [hev4])
        . exact Exists.intro (fun _ => false)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; rfl)
      . intro a b hab x hboth
        cases a with | mk av ha => cases b with | mk bv hb =>
        simp only [List.length_cons, List.length_nil] at ha hb; dsimp only at hab
        have hav : av = 0 := by omega
        have hbv : bv = 1 := by omega
        subst hav; subst hbv
        have h1 : evalVSSDDAt ncVtree5 nc5UnsharedG.nodes x 4 2 = true := hboth.1
        have h2 : evalVSSDDAt ncVtree5 nc5UnsharedG.nodes x 3 3 = true := hboth.2
        rw [hev4] at h1
        rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl] at h2
        cases hx : x 0 <;> simp [hx] at h1 h2
      . intro x
        cases hx : x 0
        . exact Exists.intro (VSSDDElem.mk 3 2 0 0) (And.intro (by simp)
            (by rw [evalVSSDDAt_lit _ _ _ (pos := false) (var := 0) rfl rfl]; simp [hx]))
        . exact Exists.intro (VSSDDElem.mk 4 1 5 6) (And.intro (by simp)
            (by dsimp only; rw [hev4]; simp [hx]))
  have hreach : forall {idx k : Nat}, ReachableAt nc5UnsharedG idx k ->
      (idx = 6 /\ k = 1) \/ (idx = 4 /\ k = 2) \/ (idx = 5 /\ k = 7) \/
      ((idx = 2 \/ idx = 3) /\ (k = 3 \/ k = 8)) := by
    intro idx k hr
    induction hr with
    | root => exact Or.inl (And.intro rfl rfl)
    | prime _ hnd he _ ih =>
      rcases ih with ih1 | ih2 | ih3 | ih4
      . cases ih1 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc5UnsharedG] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Or.inr (Or.inl (And.intro rfl rfl))
        . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inl rfl))))
      . cases ih2 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc5UnsharedG] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inl rfl))))
        . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inl rfl))))
      . cases ih3 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc5UnsharedG] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inl rfl) (Or.inr rfl))))
        . exact Or.inr (Or.inr (Or.inr (And.intro (Or.inr rfl) (Or.inr rfl))))
      . cases ih4 with | intro hidx _ =>
        rcases hidx with rfl | rfl <;> simp [nc5UnsharedG] at hnd
    | sub _ hnd he hnc ih =>
      rcases ih with ih1 | ih2 | ih3 | ih4
      . cases ih1 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc5UnsharedG] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact Or.inr (Or.inr (Or.inl (And.intro rfl rfl)))
        . exact absurd rfl (hnc false)
      . cases ih2 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc5UnsharedG] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact absurd rfl (hnc true)
        . exact absurd rfl (hnc false)
      . cases ih3 with | intro h1 h2 =>
        subst h1; subst h2
        simp [nc5UnsharedG] at hnd; subst hnd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        . exact absurd rfl (hnc true)
        . exact absurd rfl (hnc false)
      . cases ih4 with | intro hidx _ =>
        rcases hidx with rfl | rfl <;> simp [nc5UnsharedG] at hnd
  have hIV : IdenticalVtreeRule ncVtree5 nc5UnsharedG := by
    intro idx k1 k2 hr1 hr2 _
    rcases hreach hr1 with h1 | h1 | h1 | h1
    . cases h1 with | intro hi1 hk1 =>
      subst hi1; subst hk1
      rcases hreach hr2 with h2 | h2 | h2 | h2
      . cases h2 with | intro _ hk2 =>
        subst hk2
        exact Exists.intro ncVtree5 (Exists.intro ncVtree5 (And.intro rfl (And.intro rfl rfl)))
      . omega
      . omega
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hi1 hk1 =>
      subst hi1; subst hk1
      rcases hreach hr2 with h2 | h2 | h2 | h2
      . omega
      . cases h2 with | intro _ hk2 =>
        subst hk2
        exact Exists.intro nc5Left (Exists.intro nc5Left (And.intro rfl (And.intro rfl rfl)))
      . omega
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hi1 hk1 =>
      subst hi1; subst hk1
      rcases hreach hr2 with h2 | h2 | h2 | h2
      . omega
      . omega
      . cases h2 with | intro _ hk2 =>
        subst hk2
        exact Exists.intro nc5Right (Exists.intro nc5Right (And.intro rfl (And.intro rfl rfl)))
      . cases h2 with | intro hi2 _ => rcases hi2 with hi2 | hi2 <;> omega
    . cases h1 with | intro hidx hk1 =>
      rcases hreach hr2 with h2 | h2 | h2 | h2
      . rcases hidx with rfl | rfl <;> omega
      . rcases hidx with rfl | rfl <;> omega
      . rcases hidx with rfl | rfl <;> omega
      . cases h2 with | intro _ hk2 =>
        rcases hk1 with rfl | rfl <;> rcases hk2 with rfl | rfl <;>
          exact Exists.intro _ (Exists.intro _ (And.intro rfl (And.intro rfl rfl)))
  have hev : forall x : Fin 5 -> Bool, evalVSSDD ncVtree5 nc5UnsharedG x = (x 0 && x 3) := by
    intro x; unfold evalVSSDD
    change evalVSSDDAt ncVtree5 nc5UnsharedG.nodes x 6 1 = _
    rw [evalVSSDDAt_decomp (elems := [VSSDDElem.mk 4 1 5 6, VSSDDElem.mk 3 2 0 0]) rfl
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [hev4, hev5, evalVSSDDAt_const _ _ _ (idx := 0) (b := false) rfl]
    simp only [Bool.and_false, Bool.or_false]
  exact And.intro (And.intro ncVtree5_isFull.1 (And.intro hwf hresp6)) (And.intro hIV hev)

/-- **`NC5` (`[NDN20-E5]` - Algorithm 2 offset-free caching fails without `IdenticalVtreeRule`):**
`nc5SharedG` respects the full 5-variable vtree `ncVtree5` and computes `x 0 && x 3` (true `#SAT`
cardinality `8`), yet violates `IdenticalVtreeRule` by sharing vertex `4` across `nc5Left` (`3`
leaves) and `nc5Right` (`2` leaves). Offset-free `vssddModelCount ncVtree5 nc5SharedG` reuses the
cached count `4` at offset `7` and returns `16 != 8`, whereas unsharing vertex `4` in
`nc5UnsharedG` restores `IdenticalVtreeRule` and yields the exact count `8`. -/
theorem nc5_alg2_offset_free_count_needs_identical_vtree_rule :
    IsVSSDDRespecting ncVtree5 nc5SharedG /\
    Not (IdenticalVtreeRule ncVtree5 nc5SharedG) /\
    (Finset.univ.filter (fun x : Fin 5 -> Bool => evalVSSDD ncVtree5 nc5SharedG x = true)).card = 8 /\
    vssddModelCount ncVtree5 nc5SharedG = 16 /\
    Ne (vssddModelCount ncVtree5 nc5SharedG)
      (Finset.univ.filter (fun x : Fin 5 -> Bool => evalVSSDD ncVtree5 nc5SharedG x = true)).card /\
    IdenticalVtreeRule ncVtree5 nc5UnsharedG /\
    vssddModelCount ncVtree5 nc5UnsharedG = 8 := by
  have hmcShared : vssddModelCount ncVtree5 nc5SharedG = 16 := by
    rw [vssddModelCount_eq_fuel]; rfl
  have hmcUnshared : vssddModelCount ncVtree5 nc5UnsharedG = 8 := by
    rw [vssddModelCount_eq_fuel]; rfl
  have hspec := (vssddModelCount_spec ncVtree5_isFull
    nc5UnsharedG_respects_iv_and_eval.1 nc5UnsharedG_respects_iv_and_eval.2.1).1
  have hfeq : Finset.univ.filter (fun x : Fin 5 -> Bool => evalVSSDD ncVtree5 nc5UnsharedG x = true) =
      Finset.univ.filter (fun x : Fin 5 -> Bool => evalVSSDD ncVtree5 nc5SharedG x = true) := by
    congr 1; funext x
    rw [nc5UnsharedG_respects_iv_and_eval.2.2 x, nc5SharedG_respects_and_violates_iv.2.2 x]
  rw [hfeq] at hspec
  have hcard : (Finset.univ.filter
      (fun x : Fin 5 -> Bool => evalVSSDD ncVtree5 nc5SharedG x = true)).card = 8 := by omega
  exact And.intro nc5SharedG_respects_and_violates_iv.1
    (And.intro nc5SharedG_respects_and_violates_iv.2.1
      (And.intro hcard
        (And.intro hmcShared
          (And.intro (by omega)
            (And.intro nc5UnsharedG_respects_iv_and_eval.2.1 hmcUnshared)))))

/-- **`NC6` (`[NDN20-E6]` - Exact `matchingVSSDD` size `20 * j - 21` vs `20 * j - 19` typo):**
certifies exact decomposition size `19 != 21 = 20 * 2 - 19` at `j = 2`, exact discrepancy `2` for
all `j >= 2`, non-crossing at `j = 6` (`99 >= 63`), and first strict crossing at `j = 7`
(`119 < 127 = 2 ^ 7 - 1`). -/
theorem nc6_matching_exact_size_20j_minus_21 :
    (matchingVSSDD 1).decompSize = 19 /\
    Ne 19 (20 * 2 - 19) /\
    (forall h : Nat, (matchingVSSDD (h + 1)).decompSize = 20 * (h + 2) - 21 /\
      Ne (matchingVSSDD (h + 1)).decompSize (20 * (h + 2) - 19)) /\
    (matchingVSSDD 5).decompSize = 99 /\
    2 ^ 6 - 1 <= (matchingVSSDD 5).decompSize /\
    (matchingVSSDD 6).decompSize = 119 /\
    (matchingVSSDD 6).decompSize < 2 ^ 7 - 1 := by
  have h1 : (matchingVSSDD 1).decompSize = 19 := matchingVSSDD_decompSize.2 0
  have h5 : (matchingVSSDD 5).decompSize = 99 := matchingVSSDD_decompSize.2 4
  have h6 : (matchingVSSDD 6).decompSize = 119 := matchingVSSDD_decompSize.2 5
  refine And.intro h1 (And.intro (by omega) (And.intro ?_ (And.intro h5 (And.intro (by omega)
    (And.intro h6 (by omega))))))
  intro h
  have hh := matchingVSSDD_decompSize.2 h
  exact And.intro hh (by omega)

/-- Output of Algorithm 3's unpruned conditioning loop on `nc1G1` (`x 0 && x 1`) under term
`[(0, false)]`, retaining the conditioned `const false` prime in element `0`. -/
def nc7UnprunedCond : VSSDD :=
  VSSDD.mk
    [ .const false, .const true, .lit true, .lit false,
      .decomp [VSSDDElem.mk 0 1 2 2, VSSDDElem.mk 1 1 0 0] ]
    4 1

/-- **`NC7` (`[NDN20-E7]` - Algorithm 3 unpruned conditioning violates `IsVSSDDPartition`):**
conditioning `nc1G1` (`x 0 && x 1`) on `[(0, false)]` without pruning inconsistent primes keeps a
`const false` prime, breaking `IsVSSDDPartition` and `IsVSSDDRespecting`, whereas repaired
`vssddCond ncVtree2 nc1G1 [(0, false)]` prunes bottom primes, preserves `IsVSSDDRespecting` and
`IdenticalVtreeRule`, and evaluates identically to `false`. -/
theorem nc7_alg3_unpruned_conditioning_violates_partition :
    Not (IsVSSDDPartition ncVtree2 nc7UnprunedCond.nodes 1
      [VSSDDElem.mk 0 1 2 2, VSSDDElem.mk 1 1 0 0]) /\
    Not (IsVSSDDRespecting ncVtree2 nc7UnprunedCond) /\
    IsVSSDDRespecting ncVtree2 (vssddCond ncVtree2 nc1G1 [(0, false)]) /\
    IdenticalVtreeRule ncVtree2 (vssddCond ncVtree2 nc1G1 [(0, false)]) /\
    (forall x : Fin 2 -> Bool,
      evalVSSDD ncVtree2 (vssddCond ncVtree2 nc1G1 [(0, false)]) x = false) := by
  have hnotPart : Not (IsVSSDDPartition ncVtree2 nc7UnprunedCond.nodes 1
      [VSSDDElem.mk 0 1 2 2, VSSDDElem.mk 1 1 0 0]) := by
    intro hpart
    cases hpart.1 (VSSDDElem.mk 0 1 2 2) (by simp) with | intro x hx =>
    rw [evalVSSDDAt_const _ _ _ (b := false) rfl] at hx
    cases hx
  have hnotResp : Not (IsVSSDDRespecting ncVtree2 nc7UnprunedCond) := by
    intro hresp
    have hr := hresp.2.2
    rw [VSSDDRespectsAt] at hr
    cases hr with | intro _ hr1 => cases hr1 with | intro _ hr2 => exact hnotPart hr2.2.2
  have hcond := vssddCond_spec [(0, false)]
    nc1G1_normalized_and_eval.1.isVSSDDRespecting nc1G1_normalized_and_eval.2.1
  have hev : forall x : Fin 2 -> Bool,
      evalVSSDD ncVtree2 (vssddCond ncVtree2 nc1G1 [(0, false)]) x = false := by
    intro x
    rw [hcond.2.2.1 x, nc1G1_normalized_and_eval.2.2]
    rfl
  exact And.intro hnotPart (And.intro hnotResp (And.intro hcond.1 (And.intro hcond.2.1 hev)))

/-- Unified receipt certifying all seven formal negative controls `[NDN20-E1..E7]` together with
the concrete matching-family and Figure 1(a)-(d) witnesses. -/
theorem nakamuraDN20_all_witnesses_and_negative_controls :
    (fig1VSSDD.decompSize = 7 /\ fig1VSSDD.decompSize < fig1SDD.decompSize /\
      vssddModelCount fig1Vtree fig1VSSDD = 8) /\
    (vssddModelCount (matchingVtree 0) (matchingVSSDD 0) = 3 /\
      vssddModelCount (matchingVtree 1) (matchingVSSDD 1) = 15 /\
      vssddModelCount (matchingVtree 2) (matchingVSSDD 2) = 495) /\
    Not (IsVSSDDPartition ncVtree2 nc1BuggyOr.nodes 1
      [ VSSDDElem.mk 2 1 2 2, VSSDDElem.mk 1 0 1 0,
        VSSDDElem.mk 1 0 0 0, VSSDDElem.mk 3 1 3 2 ]) /\
    (nc2BuggyPrimeOnlyConsistentFuel nc2UnsatG.nodes nc2UnsatG.nodes.length nc2UnsatG.root = true /\
      vssddConsistent nc2UnsatG = false) /\
    (evalExpandedElems ncVtree2 nc1G1.nodes
        (trimmedExpand nc1G1.nodes (.decomp 4) false 1 1 1) (fun _ => false) = false /\
      Ne (vtreeMinIsoId ncVtree5 2) (vtreeMinIsoId ncVtree5 7)) /\
    (evalVSSDDAt fig1Vtree fig1VSSDD.nodes (fun _ => true) 2 (5 + 1) = true /\
      evalVSSDDAt fig1Vtree fig1VSSDD.nodes (fun _ => true) 2 1 = false) /\
    (vssddModelCount ncVtree5 nc5SharedG = 16 /\ vssddModelCount ncVtree5 nc5UnsharedG = 8) /\
    ((matchingVSSDD 1).decompSize = 19 /\ (matchingVSSDD 6).decompSize = 119 /\
      (matchingVSSDD 6).decompSize < 2 ^ 7 - 1) /\
    (Not (IsVSSDDRespecting ncVtree2 nc7UnprunedCond) /\
      IsVSSDDRespecting ncVtree2 (vssddCond ncVtree2 nc1G1 [(0, false)])) :=
  And.intro
    (And.intro witness_fig1_size_reduction.2.2.2.2.2.1
      (And.intro witness_fig1_size_reduction.2.2.2.2.2.2.1
        witness_fig1_size_reduction.2.2.2.2.2.2.2.2.2.1))
    (And.intro witness_matching_modelCounts.1
      (And.intro witness_matching_modelCounts.2.1 witness_matching_modelCounts.2.2.1))
    |> fun h0 => And.intro h0.1 (And.intro h0.2
      (And.intro nc1_alg1_literal_op_on_primes_fails.1
        (And.intro (And.intro nc2_alg6_prime_only_false_positive.2.1
            nc2_alg6_prime_only_false_positive.2.2.2)
          (And.intro (And.intro nc3_alg5_falpha_and_alg4_uniqtable_key.2.1
              nc3_alg5_falpha_and_alg4_uniqtable_key.2.2.2.2.2.1)
            (And.intro (And.intro nc4_thm11_missing_child_offset_shift.2.2.1
                nc4_thm11_missing_child_offset_shift.2.2.2)
              (And.intro (And.intro nc5_alg2_offset_free_count_needs_identical_vtree_rule.2.2.2.1
                  nc5_alg2_offset_free_count_needs_identical_vtree_rule.2.2.2.2.2.2)
                (And.intro (And.intro nc6_matching_exact_size_20j_minus_21.1
                    (And.intro nc6_matching_exact_size_20j_minus_21.2.2.2.2.2.1
                      nc6_matching_exact_size_20j_minus_21.2.2.2.2.2.2))
                  (And.intro nc7_alg3_unpruned_conditioning_violates_partition.2.1
                    nc7_alg3_unpruned_conditioning_violates_partition.2.2.1))))))))

end NegativeControls

end PNP.NakamuraDN20VSSDDAtlas
