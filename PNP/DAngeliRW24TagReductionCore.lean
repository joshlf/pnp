/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Minsky61PostTagUndecidabilityTheorem

/-!
# Tag-to-MPCP and MPCP-to-PCP Reductions (`DAngeliRW24TagReductionCore`)

This module formalizes the `TwoTagHalting <=_m MPCP <=_m PCP` core of the D'Angeli, Rodaro,
and Wachter (MFCS 2024, `doi:10.4230/LIPIcs.MFCS.2024.44`) undecidability reduction:

1. **MPCP & PCP Problem Encodings (`MPCPInstance`, `PCPInstance`, `Primcodable`):**
   Explicit `Nat`/`List` tile encodings, `WellFormed` invariants, and solvability predicates.
2. **Constructive `TwoTagHalting <=_m MPCP` (`compile2TagToMPCP`, `twoTagHalting_iff_mpcp`):**
   Single-head and ack-bounce simulation of deterministic `TagSystem 2` halting.
3. **Constructive `MPCP <=_m PCP` (`compileMPCPToPCP`, `mpcp_iff_pcp`):**
   Star-interleaving reduction with even `leftStar` and odd `bothStar` opening tiles.
-/

set_option autoImplicit false

namespace PNP.DAngeliRW24TagReductionCore

open PNP.Minsky61
open Encodable

/-! ## Section 1: MPCP and PCP Problem Definitions -/

/-- Modified Post Correspondence Problem (`MPCP`) instance over alphabet `Fin numAlpha`. -/
structure MPCPInstance where
  -- Alphabet size bound.
  numAlpha : Nat
  -- List of `(top, bot)` tiles; index `0` is the required opening tile.
  tiles : List (Prod (List Nat) (List Nat))
  deriving DecidableEq, Repr

/-- Top word concatenation for an `MPCPInstance` along tile index sequence `w`. -/
def mpcpTop (inst : MPCPInstance) (w : List Nat) : List Nat :=
  w.flatMap fun i => (inst.tiles[i]?.getD ([], [])).1

/-- Bottom word concatenation for an `MPCPInstance` along tile index sequence `w`. -/
def mpcpBot (inst : MPCPInstance) (w : List Nat) : List Nat :=
  w.flatMap fun i => (inst.tiles[i]?.getD ([], [])).2

/-- Well-formedness of an `MPCPInstance`: non-empty tile list, non-empty tile halves, and
symbols bounded below `inst.numAlpha`. -/
def MPCPInstance.WellFormed (inst : MPCPInstance) : Prop :=
  Ne inst.tiles [] /\
    forall p, Membership.mem inst.tiles p ->
      Ne p.1 [] /\ Ne p.2 [] /\
        (forall a, Membership.mem p.1 a -> a < inst.numAlpha) /\
        (forall a, Membership.mem p.2 a -> a < inst.numAlpha)

/-- Solvability of an `MPCPInstance`: a non-empty tile sequence starting at index `0` whose
top and bottom concatenations are equal. -/
def MPCPHasSolution : Set MPCPInstance :=
  fun inst => Exists fun w : List Nat =>
    w.head? = some 0 /\ (forall i, Membership.mem w i -> i < inst.tiles.length) /\
      mpcpTop inst w = mpcpBot inst w

/-- Equivalence between `MPCPInstance` and its raw tuple representation. -/
def mpcpInstanceEquiv : Equiv MPCPInstance (Prod Nat (List (Prod (List Nat) (List Nat)))) where
  toFun inst := Prod.mk inst.numAlpha inst.tiles
  invFun p := MPCPInstance.mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `MPCPInstance`. -/
instance instPrimcodableMPCPInstance : Primcodable MPCPInstance :=
  Primcodable.ofEquiv (Prod Nat (List (Prod (List Nat) (List Nat)))) mpcpInstanceEquiv

/-- Post Correspondence Problem (`PCP`) instance over alphabet `Fin numAlpha`. -/
structure PCPInstance where
  -- Alphabet size bound.
  numAlpha : Nat
  -- List of `(top, bot)` tiles.
  tiles : List (Prod (List Nat) (List Nat))
  deriving DecidableEq, Repr

/-- Top word concatenation for a `PCPInstance` along tile index sequence `w`. -/
def pcpTop (inst : PCPInstance) (w : List Nat) : List Nat :=
  w.flatMap fun i => (inst.tiles[i]?.getD ([], [])).1

/-- Bottom word concatenation for a `PCPInstance` along tile index sequence `w`. -/
def pcpBot (inst : PCPInstance) (w : List Nat) : List Nat :=
  w.flatMap fun i => (inst.tiles[i]?.getD ([], [])).2

/-- Well-formedness of a `PCPInstance`: `2 <= numAlpha`, non-empty tile list, and symbols bounded
below `inst.numAlpha`. -/
def PCPInstance.WellFormed (inst : PCPInstance) : Prop :=
  2 <= inst.numAlpha /\ Ne inst.tiles [] /\
    forall p, Membership.mem inst.tiles p ->
      (forall a, Membership.mem p.1 a -> a < inst.numAlpha) /\
      (forall a, Membership.mem p.2 a -> a < inst.numAlpha)

/-- Solvability of a `PCPInstance`: a non-empty valid tile sequence with equal top and bottom. -/
def PCPHasSolution : Set PCPInstance :=
  fun inst => Exists fun w : List Nat =>
    Ne w [] /\ (forall i, Membership.mem w i -> i < inst.tiles.length) /\
      pcpTop inst w = pcpBot inst w

/-- Equivalence between `PCPInstance` and its raw tuple representation. -/
def pcpInstanceEquiv : Equiv PCPInstance (Prod Nat (List (Prod (List Nat) (List Nat)))) where
  toFun inst := Prod.mk inst.numAlpha inst.tiles
  invFun p := PCPInstance.mk p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance for `PCPInstance`. -/
instance instPrimcodablePCPInstance : Primcodable PCPInstance :=
  Primcodable.ofEquiv (Prod Nat (List (Prod (List Nat) (List Nat)))) pcpInstanceEquiv

/-! ## Section 2: Constructive `TwoTagHalting <=_m MPCP` Reduction -/

/-- Maximum element of a `List Nat` (returning `0` on `[]`). -/
def maxNatList : List Nat -> Nat
  | [] => 0
  | a :: as => Nat.max a (maxNatList as)

/-- Maximum symbol appearing anywhere in a list of lists `List (List Nat)`. -/
def maxNatListList : List (List Nat) -> Nat
  | [] => 0
  | l :: ls => Nat.max (maxNatList l) (maxNatListList ls)

/-- Every element of `l` is `<= maxNatList l`. -/
theorem mem_le_maxNatList {l : List Nat} {a : Nat} (ha : Membership.mem l a) : a <= maxNatList l := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    . exact Nat.le_max_left _ _
    . exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

/-- Every element of any list inside `ls` is `<= maxNatListList ls`. -/
theorem mem_le_maxNatListList {ls : List (List Nat)} {l : List Nat} {a : Nat}
    (hl : Membership.mem ls l) (ha : Membership.mem l a) : a <= maxNatListList ls := by
  induction ls with
  | nil => cases hl
  | cons x xs ih =>
    rcases List.mem_cons.mp hl with rfl | hxs
    . exact Nat.le_trans (mem_le_maxNatList ha) (Nat.le_max_left _ _)
    . exact Nat.le_trans (ih hxs) (Nat.le_max_right _ _)

/-- Finite alphabet upper bound `K` strictly exceeding all symbols in `(T, w0)` and
`T.prod.length`. -/
def tagAlphabetBound (T : TagSystem 2) (w0 : List Nat) : Nat :=
  1 + Nat.max T.prod.length (Nat.max (maxNatList w0) (maxNatListList T.prod))

/-- Every symbol of `w0` is strictly below `tagAlphabetBound T w0`. -/
theorem mem_w0_lt_bound (T : TagSystem 2) (w0 : List Nat) {a : Nat}
    (ha : Membership.mem w0 a) : a < tagAlphabetBound T w0 := by
  have h1 := mem_le_maxNatList ha
  have h2 : maxNatList w0 <= Nat.max (maxNatList w0) (maxNatListList T.prod) := Nat.le_max_left _ _
  have h3 : Nat.max (maxNatList w0) (maxNatListList T.prod) <=
      Nat.max T.prod.length (Nat.max (maxNatList w0) (maxNatListList T.prod)) := Nat.le_max_right _ _
  unfold tagAlphabetBound
  omega

/-- Every symbol of `tagRule T a` is strictly below `tagAlphabetBound T w0`. -/
theorem mem_tagRule_lt_bound (T : TagSystem 2) (w0 : List Nat) (a b : Nat)
    (hb : Membership.mem (tagRule T a) b) : b < tagAlphabetBound T w0 := by
  unfold tagRule at hb
  cases hget : T.prod[a]? with
  | none => rw [hget] at hb; cases hb
  | some l =>
    rw [hget, Option.getD_some] at hb
    have h1 := mem_le_maxNatListList (List.mem_of_getElem? hget) hb
    have h2 : maxNatListList T.prod <= Nat.max (maxNatList w0) (maxNatListList T.prod) := Nat.le_max_right _ _
    have h3 : Nat.max (maxNatList w0) (maxNatListList T.prod) <=
      Nat.max T.prod.length (Nat.max (maxNatList w0) (maxNatListList T.prod)) := Nat.le_max_right _ _
    unfold tagAlphabetBound; omega

/-- Encoded `head(a)` symbol for `a < K`. -/
abbrev mpcpSymHead (K a : Nat) : Nat := K + a
/-- Opening delimiter `$` (`2 * K`). -/
abbrev mpcpSymDol (K : Nat) : Nat := 2 * K
/-- Left round scanner `L` (`2 * K + 1`). -/
abbrev mpcpSymL (K : Nat) : Nat := 2 * K + 1
/-- Right boundary marker `R` (`2 * K + 2`). -/
abbrev mpcpSymR (K : Nat) : Nat := 2 * K + 2
/-- Active sweep marker `M` (`2 * K + 3`). -/
abbrev mpcpSymM (K : Nat) : Nat := 2 * K + 3
/-- Leftward acknowledgment marker `ack` (`2 * K + 4`). -/
abbrev mpcpSymAck (K : Nat) : Nat := 2 * K + 4
/-- Halting marker `stop` (`2 * K + 5`). -/
abbrev mpcpSymStop (K : Nat) : Nat := 2 * K + 5
/-- Final closing marker `fin` (`2 * K + 6`). -/
abbrev mpcpSymFin (K : Nat) : Nat := 2 * K + 6

/-- Opening tile `([dol], [dol, L] ++ w0 ++ [R])` of the `2-Tag -> MPCP` reduction. -/
def tagMPCPFirstTile (w0 : List Nat) (K : Nat) : Prod (List Nat) (List Nat) :=
  ([mpcpSymDol K], [mpcpSymDol K, mpcpSymL K] ++ w0 ++ [mpcpSymR K])

/-- Remaining non-opening tiles of the `2-Tag -> MPCP` reduction for `T` and bound `K`. -/
def tagMPCPRestTiles (T : TagSystem 2) (K : Nat) : List (Prod (List Nat) (List Nat)) :=
  (List.range K).map (fun c => ([c], [c])) ++
  [ ([mpcpSymR K], [mpcpSymR K]),
    ([mpcpSymL K, mpcpSymR K], [mpcpSymStop K]),
    ([mpcpSymM K, mpcpSymAck K], [mpcpSymL K]),
    ([mpcpSymStop K, mpcpSymFin K], [mpcpSymFin K]) ] ++
  (List.range K).flatMap (fun a =>
    (List.range K).map fun b => ([mpcpSymL K, a, b], [mpcpSymM K, mpcpSymHead K a])) ++
  (List.range K).map (fun c => ([mpcpSymL K, c, mpcpSymR K], [mpcpSymStop K])) ++
  (List.range K).map (fun c => ([mpcpSymM K, c], [mpcpSymM K, c])) ++
  (List.range K).map (fun c => ([mpcpSymM K, c, mpcpSymAck K], [mpcpSymL K, c])) ++
  (List.range K).map (fun c => ([c, mpcpSymAck K], [mpcpSymAck K, c])) ++
  (List.range K).flatMap (fun a =>
    (List.range K).map fun c =>
      ([mpcpSymM K, mpcpSymHead K a, c], [mpcpSymM K, c, mpcpSymHead K a])) ++
  (List.range K).map (fun a =>
    ([mpcpSymM K, mpcpSymHead K a, mpcpSymR K],
      [mpcpSymM K] ++ tagRule T a ++ [mpcpSymAck K, mpcpSymR K])) ++
  (List.range K).flatMap (fun a =>
    (List.range K).map fun c => ([mpcpSymHead K a, c], [c, mpcpSymHead K a])) ++
  (List.range K).map (fun a =>
    ([mpcpSymHead K a, mpcpSymR K], tagRule T a ++ [mpcpSymAck K, mpcpSymR K]))

/-- Constructive `2-Tag -> MPCP` compiler. -/
def compile2TagToMPCP (T : TagSystem 2) (w0 : List Nat) : MPCPInstance :=
  let K := tagAlphabetBound T w0
  MPCPInstance.mk (2 * K + 7) (tagMPCPFirstTile w0 K :: tagMPCPRestTiles T K)

-- Structural specification of tiles in `tagMPCPRestTiles T K`.
private inductive TagTileSpec (T : TagSystem 2) (K : Nat) : List Nat -> List Nat -> Prop where
  | copyChar (c : Nat) (hc : c < K) : TagTileSpec T K [c] [c]
  | copyR : TagTileSpec T K [mpcpSymR K] [mpcpSymR K]
  | haltEmpty : TagTileSpec T K [mpcpSymL K, mpcpSymR K] [mpcpSymStop K]
  | mAck : TagTileSpec T K [mpcpSymM K, mpcpSymAck K] [mpcpSymL K]
  | stopFin : TagTileSpec T K [mpcpSymStop K, mpcpSymFin K] [mpcpSymFin K]
  | startStep (a b : Nat) (ha : a < K) (hb : b < K) :
      TagTileSpec T K [mpcpSymL K, a, b] [mpcpSymM K, mpcpSymHead K a]
  | haltOne (c : Nat) (hc : c < K) :
      TagTileSpec T K [mpcpSymL K, c, mpcpSymR K] [mpcpSymStop K]
  | copyM (c : Nat) (hc : c < K) : TagTileSpec T K [mpcpSymM K, c] [mpcpSymM K, c]
  | mCharAck (c : Nat) (hc : c < K) :
      TagTileSpec T K [mpcpSymM K, c, mpcpSymAck K] [mpcpSymL K, c]
  | charAck (c : Nat) (hc : c < K) :
      TagTileSpec T K [c, mpcpSymAck K] [mpcpSymAck K, c]
  | mHeadChar (a c : Nat) (ha : a < K) (hc : c < K) :
      TagTileSpec T K [mpcpSymM K, mpcpSymHead K a, c]
        [mpcpSymM K, c, mpcpSymHead K a]
  | mHeadR (a : Nat) (ha : a < K) :
      TagTileSpec T K [mpcpSymM K, mpcpSymHead K a, mpcpSymR K]
        ([mpcpSymM K] ++ tagRule T a ++ [mpcpSymAck K, mpcpSymR K])
  | headChar (a c : Nat) (ha : a < K) (hc : c < K) :
      TagTileSpec T K [mpcpSymHead K a, c] [c, mpcpSymHead K a]
  | headR (a : Nat) (ha : a < K) :
      TagTileSpec T K [mpcpSymHead K a, mpcpSymR K]
        (tagRule T a ++ [mpcpSymAck K, mpcpSymR K])

private theorem mem_tagMPCPRestTiles_spec (T : TagSystem 2) (K : Nat) {u v : List Nat}
    (hp : Membership.mem (tagMPCPRestTiles T K) (u, v)) : TagTileSpec T K u v := by
  unfold tagMPCPRestTiles at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_flatMap, List.mem_range] at hp
  rcases hp with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  . match h with | Exists.intro c (And.intro hc heq) => cases heq; exact .copyChar c hc
  . cases h with
    | inl heq => cases heq; exact .copyR
    | inr h => cases h with
      | inl heq => cases heq; exact .haltEmpty
      | inr h => cases h with
        | inl heq => cases heq; exact .mAck
        | inr heq => cases heq; exact .stopFin
  . match h with
    | Exists.intro a (And.intro ha (Exists.intro b (And.intro hb heq))) =>
      cases heq; exact .startStep a b ha hb
  . match h with | Exists.intro c (And.intro hc heq) => cases heq; exact .haltOne c hc
  . match h with | Exists.intro c (And.intro hc heq) => cases heq; exact .copyM c hc
  . match h with | Exists.intro c (And.intro hc heq) => cases heq; exact .mCharAck c hc
  . match h with | Exists.intro c (And.intro hc heq) => cases heq; exact .charAck c hc
  . match h with
    | Exists.intro a (And.intro ha (Exists.intro c (And.intro hc heq))) =>
      cases heq; exact .mHeadChar a c ha hc
  . match h with | Exists.intro a (And.intro ha heq) => cases heq; exact .mHeadR a ha
  . match h with
    | Exists.intro a (And.intro ha (Exists.intro c (And.intro hc heq))) =>
      cases heq; exact .headChar a c ha hc
  . match h with | Exists.intro a (And.intro ha heq) => cases heq; exact .headR a ha

-- Classify membership in `tagMPCPRestTiles T K`.
private theorem mem_tagMPCPRestTiles_bounds (T : TagSystem 2) (w0 : List Nat)
    {p : Prod (List Nat) (List Nat)}
    (hp : Membership.mem (tagMPCPRestTiles T (tagAlphabetBound T w0)) p) :
    Ne p.1 [] /\ Ne p.2 [] /\
      (forall x, Membership.mem p.1 x -> x < 2 * tagAlphabetBound T w0 + 7) /\
      (forall x, Membership.mem p.2 x -> x < 2 * tagAlphabetBound T w0 + 7) /\
      Not (Membership.mem p.1 (mpcpSymDol (tagAlphabetBound T w0))) /\
      Not (Membership.mem p.2 (mpcpSymDol (tagAlphabetBound T w0))) /\
      p.1.head? != some (mpcpSymAck (tagAlphabetBound T w0)) := by
  set K := tagAlphabetBound T w0
  cases p with
  | mk u v =>
    cases mem_tagMPCPRestTiles_spec T K hp with
    | mHeadR _ ha =>
      refine And.intro (by simp) (And.intro (by simp)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      . simp [mpcpSymM, mpcpSymHead, mpcpSymR]; omega
      . intro x hx
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | hr) | (rfl | rfl)
        . simp [mpcpSymM]
        . have hlt := mem_tagRule_lt_bound T w0 _ x hr; change x < K at hlt; omega
        . simp [mpcpSymAck]
        . simp [mpcpSymR]
      . simp [mpcpSymM, mpcpSymHead, mpcpSymR, mpcpSymDol]; omega
      . simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
        rintro ((h0 | hr) | (h1 | h2))
        . simp [mpcpSymM, mpcpSymDol] at h0
        . have hlt := mem_tagRule_lt_bound T w0 _ (mpcpSymDol K) hr
          change mpcpSymDol K < K at hlt; simp [mpcpSymDol] at hlt; omega
        . simp [mpcpSymAck, mpcpSymDol] at h1
        . simp [mpcpSymR, mpcpSymDol] at h2
      . simp [mpcpSymM, mpcpSymAck]
    | headR _ ha =>
      refine And.intro (by simp) (And.intro (by simp)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))
      . simp [mpcpSymHead, mpcpSymR]; omega
      . intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hr | rfl | rfl
        . have hlt := mem_tagRule_lt_bound T w0 _ x hr; change x < K at hlt; omega
        . simp [mpcpSymAck]
        . simp [mpcpSymR]
      . simp [mpcpSymHead, mpcpSymR, mpcpSymDol]; omega
      . simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro (hr | h1 | h2)
        . have hlt := mem_tagRule_lt_bound T w0 _ (mpcpSymDol K) hr
          change mpcpSymDol K < K at hlt; simp [mpcpSymDol] at hlt; omega
        . simp [mpcpSymAck, mpcpSymDol] at h1
        . simp [mpcpSymR, mpcpSymDol] at h2
      . simp [mpcpSymHead, mpcpSymAck]; omega
    | _ =>
      refine And.intro (by simp) (And.intro (by simp)
        (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))) <;>
        simp [mpcpSymHead, mpcpSymDol, mpcpSymL, mpcpSymR, mpcpSymM, mpcpSymAck,
          mpcpSymStop, mpcpSymFin] <;> try omega

/-- Every compiled `compile2TagToMPCP T w0` instance is well-formed. -/
theorem compile2TagToMPCP_wellFormed (T : TagSystem 2) (w0 : List Nat) :
    (compile2TagToMPCP T w0).WellFormed := by
  refine And.intro (by simp [compile2TagToMPCP]) ?_
  intro p hp
  simp only [compile2TagToMPCP, List.mem_cons] at hp
  rcases hp with rfl | hrest
  . refine And.intro (by simp [tagMPCPFirstTile])
      (And.intro (by simp [tagMPCPFirstTile]) (And.intro ?_ ?_))
    . intro x hx
      simp only [tagMPCPFirstTile, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; dsimp [compile2TagToMPCP, mpcpSymDol]; omega
    . intro x hx
      simp only [tagMPCPFirstTile, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hw) | rfl
      . dsimp [compile2TagToMPCP, mpcpSymDol]; omega
      . dsimp [compile2TagToMPCP, mpcpSymL]; omega
      . have := mem_w0_lt_bound T w0 hw; dsimp [compile2TagToMPCP]; omega
      . dsimp [compile2TagToMPCP, mpcpSymR]; omega
  . have hb := mem_tagMPCPRestTiles_bounds T w0 hrest
    exact And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1 hb.2.2.2.1))

-- Reachability relation between unmatched bottom-remainders `rem1 -> rem2` using non-zero tiles.
private def MPCPReach (inst : MPCPInstance) (rem1 rem2 : List Nat) : Prop :=
  Exists fun ts : List Nat =>
    (forall i, Membership.mem ts i -> i < inst.tiles.length /\ Ne i 0) /\
      mpcpTop inst ts ++ rem2 = rem1 ++ mpcpBot inst ts

private theorem mpcpReach_refl (inst : MPCPInstance) (rem : List Nat) :
    MPCPReach inst rem rem :=
  Exists.intro [] (And.intro (fun _ h => by cases h) (by simp [mpcpTop, mpcpBot]))

private theorem mpcpReach_trans {inst : MPCPInstance} {r1 r2 r3 : List Nat}
    (h12 : MPCPReach inst r1 r2) (h23 : MPCPReach inst r2 r3) :
    MPCPReach inst r1 r3 := by
  match h12 with
  | Exists.intro ts1 (And.intro hts1 heq1) =>
  match h23 with
  | Exists.intro ts2 (And.intro hts2 heq2) =>
  refine Exists.intro (ts1 ++ ts2) (And.intro ?_ ?_)
  . intro i hi
    rcases List.mem_append.mp hi with h1 | h2
    . exact hts1 i h1
    . exact hts2 i h2
  . simp only [mpcpTop, mpcpBot] at heq1 heq2
    simp only [mpcpTop, mpcpBot, List.flatMap_append]
    rw [List.append_assoc, heq2, <- List.append_assoc, heq1, List.append_assoc]

private theorem mem_rest_of_spec (T : TagSystem 2) (K : Nat) {u v : List Nat}
    (h : TagTileSpec T K u v) : Membership.mem (tagMPCPRestTiles T K) (u, v) := by
  cases h <;> simp [tagMPCPRestTiles, *]

private theorem mpcpReach_spec (T : TagSystem 2) (w0 : List Nat)
    {u v : List Nat} (tail : List Nat)
    (hs : TagTileSpec T (tagAlphabetBound T w0) u v) :
    MPCPReach (compile2TagToMPCP T w0) (u ++ tail) (tail ++ v) := by
  match List.mem_iff_getElem.mp (mem_rest_of_spec T _ hs) with
  | Exists.intro j (Exists.intro hjlt hjget) =>
    refine Exists.intro [j + 1] (And.intro (fun i hi => by
      rw [List.mem_singleton] at hi; subst hi
      exact And.intro (by dsimp [compile2TagToMPCP]; omega) (Nat.succ_ne_zero j)) ?_)
    simp only [mpcpTop, mpcpBot, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hget : (compile2TagToMPCP T w0).tiles[j + 1]? = some (u, v) := by
      dsimp [compile2TagToMPCP]; rw [List.getElem?_eq_getElem hjlt, hjget]
    rw [hget, Option.getD_some]; simp only [List.append_assoc]

private theorem mpcpReach_copy (T : TagSystem 2) (w0 : List Nat) (xs tail : List Nat)
    (hxs : forall c, Membership.mem xs c -> c < tagAlphabetBound T w0) :
    MPCPReach (compile2TagToMPCP T w0) (xs ++ tail) (tail ++ xs) := by
  induction xs generalizing tail with
  | nil => simpa using mpcpReach_refl _ tail
  | cons c cs ih =>
    have h1 := mpcpReach_spec T w0 (cs ++ tail) (.copyChar c (hxs c List.mem_cons_self))
    have h2 := ih (tail ++ [c]) (fun x hx => hxs x (List.mem_cons_of_mem c hx))
    simp only [List.append_assoc] at h1 h2
    exact mpcpReach_trans h1 h2

private theorem mpcpReach_copyR (T : TagSystem 2) (w0 : List Nat) (tail : List Nat) :
    MPCPReach (compile2TagToMPCP T w0) ([mpcpSymR (tagAlphabetBound T w0)] ++ tail)
      (tail ++ [mpcpSymR (tagAlphabetBound T w0)]) :=
  mpcpReach_spec T w0 tail .copyR

private theorem mpcpReach_sweep_head (T : TagSystem 2) (w0 : List Nat) (a : Nat)
    (ha : a < tagAlphabetBound T w0) (prefixW suffixW : List Nat)
    (hpre : forall c, Membership.mem prefixW c -> c < tagAlphabetBound T w0)
    (hsuf : forall c, Membership.mem suffixW c -> c < tagAlphabetBound T w0) :
    let K := tagAlphabetBound T w0
    MPCPReach (compile2TagToMPCP T w0)
      ([mpcpSymM K] ++ prefixW ++ [mpcpSymHead K a] ++ suffixW ++ [mpcpSymR K])
      ([mpcpSymM K] ++ prefixW ++ suffixW ++ tagRule T a ++ [mpcpSymAck K, mpcpSymR K]) := by
  intro K
  induction suffixW generalizing prefixW with
  | nil =>
    cases prefixW with
    | nil => simpa using mpcpReach_spec T w0 [] (.mHeadR a ha)
    | cons p0 pre' =>
      have s1 := mpcpReach_spec T w0 (pre' ++ [mpcpSymHead K a, mpcpSymR K])
        (.copyM p0 (hpre p0 List.mem_cons_self))
      have s2 := mpcpReach_copy T w0 pre' [mpcpSymHead K a, mpcpSymR K, mpcpSymM K, p0]
        (fun c hc => hpre c (List.mem_cons_of_mem p0 hc))
      have s3 := mpcpReach_spec T w0 ([mpcpSymM K, p0] ++ pre') (.headR a ha)
      simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact mpcpReach_trans s1 (mpcpReach_trans s2 s3)
  | cons c suf' ih =>
    have hc : c < K := hsuf c List.mem_cons_self
    have hsuf' : forall x, Membership.mem suf' x -> x < K := fun x hx => hsuf x (List.mem_cons_of_mem c hx)
    cases prefixW with
    | nil =>
      have s1 := mpcpReach_spec T w0 (suf' ++ [mpcpSymR K]) (.mHeadChar a c ha hc)
      have s2 := mpcpReach_copy T w0 suf' [mpcpSymR K, mpcpSymM K, c, mpcpSymHead K a] hsuf'
      have s3 := mpcpReach_copyR T w0 ([mpcpSymM K, c, mpcpSymHead K a] ++ suf')
      have s4 := ih [c] (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hc) hsuf'
      simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 s4
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact mpcpReach_trans s1 (mpcpReach_trans s2 (mpcpReach_trans s3 s4))
    | cons p0 pre' =>
      have hp0 : p0 < K := hpre p0 List.mem_cons_self
      have hpre' : forall x, Membership.mem pre' x -> x < K := fun x hx => hpre x (List.mem_cons_of_mem p0 hx)
      have s1 := mpcpReach_spec T w0 (pre' ++ [mpcpSymHead K a, c] ++ suf' ++ [mpcpSymR K]) (.copyM p0 hp0)
      have s2 := mpcpReach_copy T w0 pre' ([mpcpSymHead K a, c] ++ suf' ++ [mpcpSymR K, mpcpSymM K, p0]) hpre'
      have s3 := mpcpReach_spec T w0 (suf' ++ [mpcpSymR K, mpcpSymM K, p0] ++ pre') (.headChar a c ha hc)
      have s4 := mpcpReach_copy T w0 suf' ([mpcpSymR K, mpcpSymM K, p0] ++ pre' ++ [c, mpcpSymHead K a]) hsuf'
      have s5 := mpcpReach_copyR T w0 ([mpcpSymM K, p0] ++ pre' ++ [c, mpcpSymHead K a] ++ suf')
      have s6 := ih (p0 :: pre' ++ [c]) (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        . exact hp0
        . rcases List.mem_append.mp hx1 with hx2 | hx3
          . exact hpre' x hx2
          . rw [List.mem_singleton] at hx3; subst hx3; exact hc) hsuf'
      simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 s4 s5 s6
      simp only [List.append_assoc, List.cons_append, List.nil_append]
      exact mpcpReach_trans s1 (mpcpReach_trans s2 (mpcpReach_trans s3 (mpcpReach_trans s4 (mpcpReach_trans s5 s6))))

private theorem mpcp_list_split_last {A : Type} (l : List A) (hne : Ne l []) :
    Exists fun pre : List A => Exists fun z : A => l = pre ++ [z] := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons a as ih =>
    cases as with
    | nil => exact Exists.intro [] (Exists.intro a rfl)
    | cons b bs =>
      match ih (by simp) with
      | Exists.intro pre (Exists.intro z hz) =>
        exact Exists.intro (a :: pre) (Exists.intro z (by rw [hz]; rfl))

private theorem mpcpReach_bounce_ack (T : TagSystem 2) (w0 : List Nat) :
    forall (n : Nat) (leftW rightW : List Nat),
      leftW.length <= n ->
      (forall c, Membership.mem leftW c -> c < tagAlphabetBound T w0) ->
      (forall c, Membership.mem rightW c -> c < tagAlphabetBound T w0) ->
      let K := tagAlphabetBound T w0
      MPCPReach (compile2TagToMPCP T w0)
        ([mpcpSymM K] ++ leftW ++ [mpcpSymAck K] ++ rightW ++ [mpcpSymR K])
        ([mpcpSymL K] ++ leftW ++ rightW ++ [mpcpSymR K]) := by
  have hnilCase : forall (rightW : List Nat),
      (forall c, Membership.mem rightW c -> c < tagAlphabetBound T w0) ->
      MPCPReach (compile2TagToMPCP T w0)
        ([mpcpSymM (tagAlphabetBound T w0)] ++ [] ++ [mpcpSymAck (tagAlphabetBound T w0)] ++
          rightW ++ [mpcpSymR (tagAlphabetBound T w0)])
        ([mpcpSymL (tagAlphabetBound T w0)] ++ [] ++ rightW ++ [mpcpSymR (tagAlphabetBound T w0)]) :=
    fun rightW hright => by
    let K := tagAlphabetBound T w0
    have s1 := mpcpReach_spec T w0 (rightW ++ [mpcpSymR K]) .mAck
    have s2 := mpcpReach_copy T w0 rightW [mpcpSymR K, mpcpSymL K] hright
    have s3 := mpcpReach_copyR T w0 ([mpcpSymL K] ++ rightW)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3
    simp only [List.cons_append, List.nil_append]
    exact mpcpReach_trans s1 (mpcpReach_trans s2 s3)
  intro n
  induction n with
  | zero =>
    intro leftW rightW hlen _ hright K
    have hnil : leftW = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hnil; exact hnilCase rightW hright
  | succ n ih =>
    intro leftW rightW hlen hleft hright K
    cases leftW with
    | nil => exact hnilCase rightW hright
    | cons l0 ls =>
      have hl0 : l0 < K := hleft l0 List.mem_cons_self
      have hls : forall x, Membership.mem ls x -> x < K := fun x hx => hleft x (List.mem_cons_of_mem l0 hx)
      cases ls with
      | nil =>
        have s1 := mpcpReach_spec T w0 (rightW ++ [mpcpSymR K]) (.mCharAck l0 hl0)
        have s2 := mpcpReach_copy T w0 rightW [mpcpSymR K, mpcpSymL K, l0] hright
        have s3 := mpcpReach_copyR T w0 ([mpcpSymL K, l0] ++ rightW)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3
        simp only [List.cons_append, List.nil_append]
        exact mpcpReach_trans s1 (mpcpReach_trans s2 s3)
      | cons l1 ls' =>
        match mpcp_list_split_last (l1 :: ls') (by simp) with
        | Exists.intro mid (Exists.intro lk hsplit) =>
          have hlk : lk < K := hls lk (by rw [hsplit]; simp)
          have hmid : forall x, Membership.mem mid x -> x < K :=
            fun x hx => hls x (by rw [hsplit]; exact List.mem_append_left [lk] hx)
          have s1 := mpcpReach_spec T w0 (mid ++ [lk, mpcpSymAck K] ++ rightW ++ [mpcpSymR K]) (.copyM l0 hl0)
          have s2 := mpcpReach_copy T w0 mid ([lk, mpcpSymAck K] ++ rightW ++ [mpcpSymR K, mpcpSymM K, l0]) hmid
          have s3 := mpcpReach_spec T w0 (rightW ++ [mpcpSymR K, mpcpSymM K, l0] ++ mid) (.charAck lk hlk)
          have s4 := mpcpReach_copy T w0 rightW ([mpcpSymR K, mpcpSymM K, l0] ++ mid ++ [mpcpSymAck K, lk]) hright
          have s5 := mpcpReach_copyR T w0 ([mpcpSymM K, l0] ++ mid ++ [mpcpSymAck K, lk] ++ rightW)
          have hs : (l1 :: ls').length = mid.length + 1 := by rw [hsplit, List.length_append, List.length_singleton]
          have s6 := ih (l0 :: mid) (lk :: rightW)
            (by simp only [List.length_cons] at hlen hs; simp only [List.length_cons]; omega)
            (fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; exact hl0) (hmid x))
            (fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; exact hlk) (hright x))
          rw [hsplit]
          simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 s4 s5 s6
          simp only [List.append_assoc, List.cons_append, List.nil_append]
          exact mpcpReach_trans s1 (mpcpReach_trans s2 (mpcpReach_trans s3
            (mpcpReach_trans s4 (mpcpReach_trans s5 s6))))

private theorem mpcpReach_tagStep (T : TagSystem 2) (w0 w w' : List Nat)
    (hw : forall c, Membership.mem w c -> c < tagAlphabetBound T w0)
    (hstep : tagStep T w = some w') :
    (forall c, Membership.mem w' c -> c < tagAlphabetBound T w0) /\
      let K := tagAlphabetBound T w0
      MPCPReach (compile2TagToMPCP T w0)
        ([mpcpSymL K] ++ w ++ [mpcpSymR K])
        ([mpcpSymL K] ++ w' ++ [mpcpSymR K]) := by
  let K := tagAlphabetBound T w0
  match w with
  | [] => simp [tagStep] at hstep
  | [a] => simp [tagStep] at hstep
  | a :: b :: rest =>
    rw [tagStep2_cons_cons, Option.some.injEq] at hstep
    subst hstep
    have ha : a < K := hw a List.mem_cons_self
    have hb : b < K := hw b (List.mem_cons_of_mem a List.mem_cons_self)
    have hrest : forall c, Membership.mem rest c -> c < K :=
      fun c hc => hw c (List.mem_cons_of_mem a (List.mem_cons_of_mem b hc))
    have hw' : forall c, Membership.mem (rest ++ tagRule T a) c -> c < K := fun c hc =>
      (List.mem_append.mp hc).elim (hrest c) (mem_tagRule_lt_bound T w0 a c)
    refine And.intro hw' ?_
    have s1 := mpcpReach_spec T w0 (rest ++ [mpcpSymR K]) (.startStep a b ha hb)
    have s2 := mpcpReach_copy T w0 rest [mpcpSymR K, mpcpSymM K, mpcpSymHead K a] hrest
    have s3 := mpcpReach_copyR T w0 ([mpcpSymM K, mpcpSymHead K a] ++ rest)
    have s4 := mpcpReach_sweep_head T w0 a ha [] rest (fun _ h => by cases h) hrest
    have s5 := mpcpReach_bounce_ack T w0 (rest ++ tagRule T a).length (rest ++ tagRule T a) []
      (Nat.le_refl _) hw' (fun _ h => by cases h)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 s4 s5
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact mpcpReach_trans s1 (mpcpReach_trans s2 (mpcpReach_trans s3 (mpcpReach_trans s4 s5)))

/-- Forward soundness of `compile2TagToMPCP`: if `T` halts from `w0`, then `compile2TagToMPCP T w0`
has a solution. -/
theorem twoTagHalts_imp_mpcp (T : TagSystem 2) (w0 : List Nat)
    (hhalt : TagHaltsFrom T w0) : MPCPHasSolution (compile2TagToMPCP T w0) := by
  let K := tagAlphabetBound T w0
  have hgen : forall t (w w_end : List Nat),
      (forall c, Membership.mem w c -> c < K) -> TagHaltsIn T t w w_end ->
      MPCPReach (compile2TagToMPCP T w0) ([mpcpSymL K] ++ w ++ [mpcpSymR K]) [] := by
    intro t
    induction t with
    | zero =>
      intro w w_end hw htr
      simp only [TagHaltsIn, DetHaltsIn, detStepN_zero, Option.some.injEq] at htr
      cases htr with
      | intro htr1 hnone =>
        subst htr1
        have hfin : MPCPReach (compile2TagToMPCP T w0) [mpcpSymStop K] [] := by
          match List.mem_iff_getElem.mp (mem_rest_of_spec T K .stopFin) with
          | Exists.intro j (Exists.intro hjlt hjget) =>
            dsimp only [K] at hjlt hjget
            refine Exists.intro [j + 1] (And.intro (fun i hi => by
              rw [List.mem_singleton] at hi; subst hi
              exact And.intro (by dsimp [compile2TagToMPCP]; omega) (Nat.succ_ne_zero j)) ?_)
            simp [mpcpTop, mpcpBot, compile2TagToMPCP, List.getElem?_eq_getElem hjlt, hjget]; rfl
        cases w with
        | nil =>
          have s1 := mpcpReach_spec T w0 [] .haltEmpty
          simpa [K] using mpcpReach_trans s1 hfin
        | cons c cs =>
          cases cs with
          | nil =>
            have s1 := mpcpReach_spec T w0 [] (.haltOne c (hw c List.mem_cons_self))
            simpa [K] using mpcpReach_trans s1 hfin
          | cons d rest => simp [tagStep] at hnone
    | succ t ih =>
      intro w w_end hw htr
      cases htr with
      | intro htn hnone =>
        rw [detStepN_succ] at htn
        cases hs : tagStep T w with
        | none => rw [hs] at htn; cases htn
        | some w1 =>
          rw [hs, Option.bind_some] at htn
          match mpcpReach_tagStep T w0 w w1 hw hs with
          | And.intro hw1 hstep =>
            exact mpcpReach_trans hstep (ih w1 w_end hw1 (And.intro htn hnone))
  match hhalt with
  | Exists.intro t (Exists.intro w_end htr) =>
  match hgen t w0 w_end (fun c hc => mem_w0_lt_bound T w0 hc) htr with
  | Exists.intro ts (And.intro hts heq) =>
  refine Exists.intro (0 :: ts) (And.intro rfl (And.intro (fun i hi =>
    (List.mem_cons.mp hi).elim (fun h => by subst h; simp [compile2TagToMPCP]) (fun h => (hts i h).1)) ?_))
  simp only [mpcpTop, mpcpBot] at heq
  simp only [mpcpTop, mpcpBot, List.flatMap_cons]
  have h0 : (compile2TagToMPCP T w0).tiles[0]? = some (tagMPCPFirstTile w0 K) := rfl
  rw [h0, Option.getD_some]
  simp only [tagMPCPFirstTile, List.cons_append, List.append_assoc]
  exact congrArg (fun l => mpcpSymDol K :: l) (by simpa [List.append_assoc] using heq)

private theorem not_mem_prefix_split_eq {A : Type} {x : A} {p1 s1 p2 s2 : List A}
    (hp1 : Not (Membership.mem p1 x)) (hp2 : Not (Membership.mem p2 x))
    (heq : p1 ++ [x] ++ s1 = p2 ++ [x] ++ s2) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons c cs =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact False.elim (hp2 (by rw [heq.1]; exact List.mem_cons_self))
  | cons a as ih =>
    cases p2 with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact False.elim (hp1 (by rw [<- heq.1]; exact List.mem_cons_self))
    | cons c cs =>
      simp only [List.cons_append, List.cons.injEq] at heq; rw [heq.1]
      exact congrArg (fun l => c :: l)
        (ih (fun h => hp1 (List.mem_cons_of_mem a h)) (fun h => hp2 (List.mem_cons_of_mem c h)) heq.2)

private theorem split_at_first (k : Nat) (ts : List Nat) :
    (Not (Membership.mem ts k)) \/
      (Exists fun pre : List Nat => Exists fun post : List Nat =>
        ts = pre ++ [k] ++ post /\ Not (Membership.mem pre k)) := by
  induction ts with
  | nil => exact Or.inl (fun h => by cases h)
  | cons x xs ih =>
    by_cases hkx : x = k
    . subst hkx; exact Or.inr (Exists.intro [] (Exists.intro xs (And.intro rfl (fun h => by cases h))))
    . cases ih with
      | inl hno => exact Or.inl fun h => (List.mem_cons.mp h).elim (fun h' => hkx h'.symm) hno
      | inr hex =>
        match hex with
        | Exists.intro pre (Exists.intro post (And.intro hsp hpre)) =>
          exact Or.inr (Exists.intro (x :: pre) (Exists.intro post
            (And.intro (by rw [hsp]; rfl) (fun h => (List.mem_cons.mp h).elim (fun h' => hkx h'.symm) hpre))))

private theorem mem_rest_get (T : TagSystem 2) (w0 : List Nat) (i : Nat)
    (hi : i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) :
    Membership.mem (tagMPCPRestTiles T (tagAlphabetBound T w0))
      ((compile2TagToMPCP T w0).tiles[i]?.getD ([], [])) := by
  cases i with
  | zero => exact False.elim (hi.2 rfl)
  | succ j =>
    have hjlt : j < (tagMPCPRestTiles T (tagAlphabetBound T w0)).length := by dsimp [compile2TagToMPCP] at hi; omega
    have hget : (compile2TagToMPCP T w0).tiles[j + 1]? =
        some ((tagMPCPRestTiles T (tagAlphabetBound T w0))[j]'hjlt) := by
      dsimp [compile2TagToMPCP]; exact List.getElem?_eq_getElem hjlt
    rw [hget, Option.getD_some]; exact List.getElem_mem hjlt

private theorem mpcp_not_mem_dol_of_nonzero (T : TagSystem 2) (w0 : List Nat) (ts : List Nat)
    (hts : forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) :
    Not (Membership.mem (mpcpTop (compile2TagToMPCP T w0) ts) (mpcpSymDol (tagAlphabetBound T w0))) /\
    Not (Membership.mem (mpcpBot (compile2TagToMPCP T w0) ts) (mpcpSymDol (tagAlphabetBound T w0))) := by
  induction ts with
  | nil => simp [mpcpTop, mpcpBot]
  | cons i is ih =>
    have hb := mem_tagMPCPRestTiles_bounds T w0 (mem_rest_get T w0 i (hts i List.mem_cons_self))
    have ih' := ih (fun x hx => hts x (List.mem_cons_of_mem i hx))
    simp only [mpcpTop, mpcpBot, List.flatMap_cons, List.mem_append]
    exact And.intro (fun h => h.elim hb.2.2.2.2.1 ih'.1) (fun h => h.elim hb.2.2.2.2.2.1 ih'.2)

private theorem mpcp_strip_first_dol (T : TagSystem 2) (w0 : List Nat) (w : List Nat)
    (hwhead : w.head? = some 0)
    (hwlen : forall i, Membership.mem w i -> i < (compile2TagToMPCP T w0).tiles.length)
    (hsol : mpcpTop (compile2TagToMPCP T w0) w = mpcpBot (compile2TagToMPCP T w0) w) :
    let K := tagAlphabetBound T w0
    Exists fun ts : List Nat =>
      (forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
        mpcpTop (compile2TagToMPCP T w0) ts =
          ([mpcpSymL K] ++ w0 ++ [mpcpSymR K]) ++ mpcpBot (compile2TagToMPCP T w0) ts := by
  intro K
  cases w with
  | nil => cases hwhead
  | cons i0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hwhead; subst hwhead
    have h0 : (compile2TagToMPCP T w0).tiles[0]? = some (tagMPCPFirstTile w0 K) := rfl
    cases split_at_first 0 rest with
    | inl hno =>
      have hts : forall i, Membership.mem rest i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0 :=
        fun i hi => And.intro (hwlen i (List.mem_cons_of_mem 0 hi)) (fun h0' => hno (by subst h0'; exact hi))
      refine Exists.intro rest (And.intro hts ?_)
      simp only [mpcpTop, mpcpBot, List.flatMap_cons, h0, Option.getD_some, tagMPCPFirstTile,
        List.cons_append, List.append_assoc] at hsol
      simp only [mpcpTop, mpcpBot, List.append_assoc]
      simpa [List.append_assoc] using (List.cons.inj hsol).2
    | inr hex =>
      match hex with
      | Exists.intro pre (Exists.intro post (And.intro hsplit hpre)) =>
        subst hsplit
        have hts : forall i, Membership.mem pre i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0 :=
          fun i hi => And.intro (hwlen i (List.mem_cons_of_mem 0 (List.mem_append_left _ (List.mem_append_left _ hi))))
            (fun h0' => hpre (by subst h0'; exact hi))
        have hnodol := mpcp_not_mem_dol_of_nonzero T w0 pre hts
        refine Exists.intro pre (And.intro hts ?_)
        simp only [mpcpTop, mpcpBot, List.flatMap_cons, List.flatMap_append, h0, Option.getD_some,
          tagMPCPFirstTile, List.cons_append, List.nil_append, List.append_assoc] at hsol
        have hnodol2 : Not (Membership.mem ([mpcpSymL K] ++ w0 ++ [mpcpSymR K] ++
            mpcpBot (compile2TagToMPCP T w0) pre) (mpcpSymDol K)) := by
          simp only [List.mem_cons, List.mem_append]
          rintro (((hL | hw0) | hR) | hbot)
          . simp [K, mpcpSymL, mpcpSymDol] at hL
          . have hlt := mem_w0_lt_bound T w0 hw0; dsimp [K, mpcpSymDol] at hlt; omega
          . simp [K, mpcpSymR, mpcpSymDol] at hR
          . exact hnodol.2 hbot
        have h1' : mpcpTop (compile2TagToMPCP T w0) pre ++ [mpcpSymDol K] ++
              mpcpTop (compile2TagToMPCP T w0) post =
            ([mpcpSymL K] ++ w0 ++ [mpcpSymR K] ++ mpcpBot (compile2TagToMPCP T w0) pre) ++
              [mpcpSymDol K] ++
              ([mpcpSymL K] ++ w0 ++ [mpcpSymR K] ++ mpcpBot (compile2TagToMPCP T w0) post) := by
          simpa [mpcpTop, mpcpBot, List.append_assoc] using (List.cons.inj hsol).2
        simpa [List.append_assoc] using not_mem_prefix_split_eq hnodol.1 hnodol2 h1'

private theorem mpcp_no_ack_start (T : TagSystem 2) (w0 : List Nat)
    (ts rem : List Nat)
    (hts : forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0)
    (hack : rem.head? = some (mpcpSymAck (tagAlphabetBound T w0)))
    (heq : mpcpTop (compile2TagToMPCP T w0) ts = rem ++ mpcpBot (compile2TagToMPCP T w0) ts) :
    False := by
  cases rem with
  | nil => cases hack
  | cons r rs =>
    simp only [List.head?_cons, Option.some.injEq] at hack
    subst hack
    cases ts with
    | nil => simp [mpcpTop] at heq
    | cons i ts' =>
      have hi := hts i List.mem_cons_self
      have hmem := mem_rest_get T w0 i hi
      have hb := mem_tagMPCPRestTiles_bounds T w0 hmem
      simp only [mpcpTop, List.flatMap_cons] at heq
      cases hu : ((compile2TagToMPCP T w0).tiles[i]?.getD ([], [])).1 with
      | nil => exact hb.1 hu
      | cons u0 us =>
        rw [hu, List.cons_append, List.cons_append, List.cons.injEq] at heq
        have hhd := hb.2.2.2.2.2.2
        rw [hu, List.head?_cons, heq.1] at hhd
        simp at hhd

private theorem mem_rest_len_le_three (T : TagSystem 2) (w0 : List Nat)
    {u v : List Nat} (hp : Membership.mem (tagMPCPRestTiles T (tagAlphabetBound T w0)) (u, v)) :
    u.length <= 3 /\
      (u.length = 3 ->
        Ne u[1]? (some (mpcpSymR (tagAlphabetBound T w0))) /\
        Ne u[0]? (some (mpcpSymR (tagAlphabetBound T w0)))) := by
  set K := tagAlphabetBound T w0
  cases mem_tagMPCPRestTiles_spec T K hp with
  | _ =>
    refine And.intro (by simp) (fun h => And.intro ?_ ?_) <;>
      simp [mpcpSymHead, mpcpSymL, mpcpSymM, mpcpSymR, mpcpSymAck, mpcpSymStop, mpcpSymFin] at h <;>
      (try simp [mpcpSymHead, mpcpSymL, mpcpSymM, mpcpSymR, mpcpSymAck]; try omega)

private theorem mpcp_match_head (T : TagSystem 2) (w0 : List Nat)
    (i : Nat) (ts' rem : List Nat)
    (hts : forall x, Membership.mem (i :: ts') x -> x < (compile2TagToMPCP T w0).tiles.length /\ Ne x 0)
    (hrem_len : 2 <= rem.length)
    (hrem_two : rem.length = 2 ->
      rem[1]? = some (mpcpSymR (tagAlphabetBound T w0)) \/
      rem[0]? = some (mpcpSymR (tagAlphabetBound T w0)))
    (heq : mpcpTop (compile2TagToMPCP T w0) (i :: ts') =
      rem ++ mpcpBot (compile2TagToMPCP T w0) (i :: ts')) :
    Exists fun u : List Nat => Exists fun v : List Nat =>
      TagTileSpec T (tagAlphabetBound T w0) u v /\ Ne u [] /\
        u.length <= rem.length /\ rem.take u.length = u /\
        mpcpTop (compile2TagToMPCP T w0) ts' =
          (rem.drop u.length ++ v) ++ mpcpBot (compile2TagToMPCP T w0) ts' := by
  have hi := hts i List.mem_cons_self
  have hmem := mem_rest_get T w0 i hi
  have hne := (mem_tagMPCPRestTiles_bounds T w0 hmem).1
  have hlen3 := mem_rest_len_le_three T w0 hmem
  set p := (compile2TagToMPCP T w0).tiles[i]?.getD ([], [])
  simp only [mpcpTop, mpcpBot, List.flatMap_cons] at heq
  change p.1 ++ mpcpTop (compile2TagToMPCP T w0) ts' =
    rem ++ (p.2 ++ mpcpBot (compile2TagToMPCP T w0) ts') at heq
  have hle : p.1.length <= rem.length := by
    apply Classical.byContradiction
    intro hgt
    have hp3max : p.1.length <= 3 := hlen3.1
    have hr2 : rem.length = 2 := by omega
    have hp3 : p.1.length = 3 := by omega
    cases hrem_two hr2 with
    | inl hR1 =>
      have h1 := congrArg (fun l => l[1]?) heq
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), hR1] at h1
      exact (hlen3.2 hp3).1 h1
    | inr hR0 =>
      have h0 := congrArg (fun l => l[0]?) heq
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), hR0] at h0
      exact (hlen3.2 hp3).2 h0
  have htake := congrArg (List.take p.1.length) heq
  rw [List.take_left' rfl, List.take_append_of_le_length hle] at htake
  have hsplit : p.1 ++ rem.drop p.1.length = rem :=
    (congrArg (fun l => l ++ rem.drop p.1.length) htake).trans (List.take_append_drop p.1.length rem)
  have heq' : p.1 ++ mpcpTop (compile2TagToMPCP T w0) ts' =
      p.1 ++ (rem.drop p.1.length ++ p.2 ++ mpcpBot (compile2TagToMPCP T w0) ts') := by
    rw [<- List.append_assoc, <- List.append_assoc, hsplit]
    simpa [List.append_assoc] using heq
  exact Exists.intro p.1 (Exists.intro p.2
    (And.intro (mem_tagMPCPRestTiles_spec T (tagAlphabetBound T w0) hmem)
      (And.intro hne (And.intro hle (And.intro htake.symm (List.append_cancel_left heq'))))))

-- Helper: match `rem.take u.length = u` against `rem = x :: a`.
private theorem take_eq_cons_head_eq {A : Type} {u a : List A} {x : A}
    (htake : (x :: a).take u.length = u) (hne : Ne u []) : u.head? = some x := by
  cases u with
  | nil => exact False.elim (hne rfl)
  | cons u0 us => simp only [List.length_cons, List.take_succ_cons, List.cons.injEq] at htake; rw [htake.1]; rfl

private inductive TagMatchStep (T : TagSystem 2) (w0 : List Nat)
    (x : Nat) (xs : List Nat) (n : Nat) : Prop where
  | mk (u v ts' : List Nat)
      (hspec : TagTileSpec T (tagAlphabetBound T w0) u v)
      (hlt : ts'.length < n) (hhd : u.head? = some x) (htake : (x :: xs).take u.length = u)
      (hts : forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0)
      (hnext : mpcpTop (compile2TagToMPCP T w0) ts' =
        ((x :: xs).drop u.length ++ v) ++ mpcpBot (compile2TagToMPCP T w0) ts') :
      TagMatchStep T w0 x xs n

private theorem mpcp_match_cons (T : TagSystem 2) (w0 : List Nat) (x : Nat) (xs ts : List Nat)
    (hts : forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0)
    (hlen : 1 <= xs.length)
    (htwo : xs.length = 1 -> xs[0]? = some (mpcpSymR (tagAlphabetBound T w0)) \/
      x = mpcpSymR (tagAlphabetBound T w0))
    (heq : mpcpTop (compile2TagToMPCP T w0) ts = (x :: xs) ++ mpcpBot (compile2TagToMPCP T w0) ts) :
    TagMatchStep T w0 x xs ts.length := by
  cases ts with
  | nil => simp [mpcpTop] at heq
  | cons i ts' =>
    have hm := mpcp_match_head T w0 i ts' (x :: xs) hts (by simp; omega) (fun h => by
      simp only [List.length_cons] at h
      cases htwo (by omega) with
      | inl h1 => left; simpa using h1
      | inr h0 => right; simp [h0]) heq
    match hm with
    | Exists.intro u (Exists.intro v (And.intro hs (And.intro hune (And.intro _ (And.intro htk hnx))))) =>
      exact .mk u v ts' hs (Nat.lt_succ_self _) (take_eq_cons_head_eq htk hune) htk
        (fun y hy => hts y (List.mem_cons_of_mem i hy)) hnx

private theorem mpcp_back_copy (T : TagSystem 2) (w0 : List Nat) (w mid : List Nat)
    (hw : forall c, Membership.mem w c -> c < tagAlphabetBound T w0)
    (hmid_len : 2 <= mid.length)
    (hmid_noack : Ne mid.head? (some (mpcpSymAck (tagAlphabetBound T w0)))) :
    forall ts : List Nat,
      (forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) ->
      mpcpTop (compile2TagToMPCP T w0) ts = (w ++ mid) ++ mpcpBot (compile2TagToMPCP T w0) ts ->
      Exists fun ts' : List Nat => ts'.length <= ts.length /\
        (forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
        mpcpTop (compile2TagToMPCP T w0) ts' = (mid ++ w) ++ mpcpBot (compile2TagToMPCP T w0) ts' := by
  set K := tagAlphabetBound T w0
  induction w generalizing mid with
  | nil => exact fun ts hts heq => Exists.intro ts (And.intro (Nat.le_refl _) (And.intro hts (by simpa using heq)))
  | cons c cs ih =>
    intro ts hts heq
    have hc : c < K := hw c List.mem_cons_self
    have hcs : forall x, Membership.mem cs x -> x < K := fun x hx => hw x (List.mem_cons_of_mem c hx)
    cases mpcp_match_cons T w0 c (cs ++ mid) ts hts (by simp; omega)
      (fun h => by simp only [List.length_append] at h; omega) (by simpa [List.append_assoc] using heq) with
    | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
      cases hspec with
      | copyChar c' _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhd
        simp only [List.length_singleton, List.drop_succ_cons, List.drop_zero] at hnext
        rw [hhd] at hnext
        have hmid1_hd : Ne (mid ++ [c]).head? (some (mpcpSymAck K)) := by
          cases mid with | nil => simp at hmid_len | cons m ms => simpa using hmid_noack
        match ih (mid ++ [c]) (by simp; omega) hcs hmid1_hd ts1 hts1
            (by simpa [List.append_assoc] using hnext) with
        | Exists.intro ts' (And.intro hle' (And.intro hts' heq')) =>
          exact Exists.intro ts' (And.intro (by omega) (And.intro hts' (by simpa [List.append_assoc] using heq')))
      | charAck _ _ =>
        cases cs with
        | nil =>
          cases mid with | nil => simp at hmid_len | cons m ms =>
            simp [mpcpSymAck] at htake; exact False.elim (hmid_noack (by simp [htake.2, K, mpcpSymAck]))
        | cons d ds =>
          have hd : d < K := hcs d List.mem_cons_self
          simp [mpcpSymAck] at htake; dsimp [K] at hd; omega
      | _ =>
        simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
          mpcpSymR, mpcpSymStop] at hhd; omega

private theorem mpcp_back_copyR (T : TagSystem 2) (w0 : List Nat) (mid : List Nat)
    (hmid : Ne mid []) {ts : List Nat}
    (hts : forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0)
    (heq : mpcpTop (compile2TagToMPCP T w0) ts =
      ([mpcpSymR (tagAlphabetBound T w0)] ++ mid) ++ mpcpBot (compile2TagToMPCP T w0) ts) :
    Exists fun ts' : List Nat => ts'.length < ts.length /\
      (forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
      mpcpTop (compile2TagToMPCP T w0) ts' =
        (mid ++ [mpcpSymR (tagAlphabetBound T w0)]) ++ mpcpBot (compile2TagToMPCP T w0) ts' := by
  have hmidlen : 1 <= mid.length := Nat.pos_of_ne_zero (fun h => hmid (List.length_eq_zero_iff.mp h))
  cases mpcp_match_cons T w0 (mpcpSymR (tagAlphabetBound T w0)) mid ts hts hmidlen (fun _ => Or.inr rfl)
      (by simpa [List.append_assoc] using heq) with
  | mk u v ts' hspec hlt hhd _ hts' hnext =>
    cases hspec with
    | copyR => exact Exists.intro ts' (And.intro hlt (And.intro hts' (by simpa [List.append_assoc] using hnext)))
    | _ =>
      simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
        mpcpSymR, mpcpSymStop] at hhd; try omega

-- Move `[M] ++ (c :: acc') ++ suf` across `c :: acc'` to `suf ++ [M] ++ (c :: acc')`.
private theorem mpcp_back_M_acc (T : TagSystem 2) (w0 : List Nat) (c : Nat) (acc' suf : List Nat)
    (hc : c < tagAlphabetBound T w0)
    (hacc' : forall x, Membership.mem acc' x -> x < tagAlphabetBound T w0)
    (hsuf_len : 2 <= suf.length)
    (hsuf_noack : Ne suf.head? (some (mpcpSymAck (tagAlphabetBound T w0)))) :
    forall ts : List Nat,
      (forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) ->
      mpcpTop (compile2TagToMPCP T w0) ts =
        ([mpcpSymM (tagAlphabetBound T w0)] ++ (c :: acc') ++ suf) ++
          mpcpBot (compile2TagToMPCP T w0) ts ->
      Exists fun ts' : List Nat => ts'.length < ts.length /\
        (forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
        mpcpTop (compile2TagToMPCP T w0) ts' =
          (suf ++ [mpcpSymM (tagAlphabetBound T w0)] ++ (c :: acc')) ++
            mpcpBot (compile2TagToMPCP T w0) ts' := by
  intro ts hts heq
  cases mpcp_match_cons T w0 (mpcpSymM (tagAlphabetBound T w0)) (c :: (acc' ++ suf)) ts hts (by simp)
      (fun h => by simp only [List.length_cons, List.length_append] at h; omega)
      (by simpa [List.append_assoc] using heq) with
  | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
    cases hspec with
    | copyM c' _ =>
      simp at htake; have hceq : c' = c := htake.symm; subst hceq
      have hmid_hd : Ne (suf ++ [mpcpSymM (tagAlphabetBound T w0), c']).head?
          (some (mpcpSymAck (tagAlphabetBound T w0))) := by
        cases suf with | nil => simp at hsuf_len | cons s ss => simpa using hsuf_noack
      match mpcp_back_copy T w0 acc' (suf ++ [mpcpSymM (tagAlphabetBound T w0), c']) hacc' (by simp)
          hmid_hd ts1 hts1 (by simpa [List.append_assoc] using hnext) with
      | Exists.intro ts2 (And.intro hle2 (And.intro hts2 heq2)) =>
        exact Exists.intro ts2 (And.intro (by omega) (And.intro hts2 (by simpa [List.append_assoc] using heq2)))
    | mCharAck _ _ =>
      cases acc' with
      | nil => cases suf with
        | nil => simp at hsuf_len
        | cons s ss => simp [mpcpSymAck] at htake; exact False.elim (hsuf_noack (by simp [htake.2]))
      | cons d _ => have hd : d < tagAlphabetBound T w0 := hacc' d List.mem_cons_self; simp [mpcpSymAck] at htake; omega
    | mAck | mHeadChar _ _ _ _ | mHeadR _ _ => simp [mpcpSymHead, mpcpSymAck] at htake; try omega
    | _ =>
      simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
        mpcpSymR, mpcpSymStop] at hhd; omega

private theorem mpcp_back_sweep_head (T : TagSystem 2) (w0 : List Nat)
    (a : Nat) (ha : a < tagAlphabetBound T w0) :
    forall (w1 acc ts : List Nat),
      (forall c, Membership.mem acc c -> c < tagAlphabetBound T w0) ->
      (forall c, Membership.mem w1 c -> c < tagAlphabetBound T w0) ->
      (forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) ->
      mpcpTop (compile2TagToMPCP T w0) ts =
        ([mpcpSymM (tagAlphabetBound T w0)] ++ acc ++
          [mpcpSymHead (tagAlphabetBound T w0) a] ++ w1 ++
          [mpcpSymR (tagAlphabetBound T w0)]) ++
          mpcpBot (compile2TagToMPCP T w0) ts ->
      Exists fun ts' : List Nat => ts'.length < ts.length /\
        (forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
        mpcpTop (compile2TagToMPCP T w0) ts' =
          ([mpcpSymM (tagAlphabetBound T w0)] ++ acc ++ w1 ++ tagRule T a ++
            [mpcpSymAck (tagAlphabetBound T w0), mpcpSymR (tagAlphabetBound T w0)]) ++
            mpcpBot (compile2TagToMPCP T w0) ts' := by
  intro w1
  induction w1 with
  | nil =>
    intro acc ts hacc _ hts heq
    cases acc with
    | nil =>
      cases mpcp_match_cons T w0 (mpcpSymM (tagAlphabetBound T w0))
          [mpcpSymHead (tagAlphabetBound T w0) a, mpcpSymR (tagAlphabetBound T w0)]
          ts hts (by simp) (fun h => by simp at h) (by simpa [List.append_assoc] using heq) with
      | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
        cases hspec with
        | mHeadR a' _ =>
          simp [mpcpSymHead] at htake
          have haeq : a' = a := by omega
          subst haeq
          exact Exists.intro ts1 (And.intro hlt1 (And.intro hts1 (by simpa using hnext)))
        | copyM _ _ | mCharAck _ _ | mHeadChar _ _ _ _ | mAck =>
          simp [mpcpSymHead, mpcpSymAck, mpcpSymR] at htake; try omega
        | _ =>
          simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
            mpcpSymR, mpcpSymStop] at hhd; omega
    | cons c acc' =>
      match mpcp_back_M_acc T w0 c acc'
          [mpcpSymHead (tagAlphabetBound T w0) a, mpcpSymR (tagAlphabetBound T w0)]
          (hacc c List.mem_cons_self) (fun x hx => hacc x (List.mem_cons_of_mem c hx))
          (by simp) (by simp [mpcpSymHead, mpcpSymAck]; omega) ts hts (by simpa [List.append_assoc] using heq) with
      | Exists.intro ts2 (And.intro hlt2 (And.intro hts2 heq2)) =>
        cases mpcp_match_cons T w0 (mpcpSymHead (tagAlphabetBound T w0) a)
            (mpcpSymR (tagAlphabetBound T w0) :: mpcpSymM (tagAlphabetBound T w0) :: c :: acc')
            ts2 hts2 (by simp) (fun _ => Or.inl rfl) (by simpa [List.append_assoc] using heq2) with
        | mk u2 v2 ts3 hspec2 hlt3 hhd2 htake2 hts3 hnext2 =>
          cases hspec2 with
          | headR a' _ =>
            simp [mpcpSymHead] at htake2
            have haeq : a' = a := by omega
            subst haeq
            exact Exists.intro ts3 (And.intro (by omega)
              (And.intro hts3 (by simpa [List.append_assoc] using hnext2)))
          | headChar _ _ _ _ => simp [mpcpSymR] at htake2; omega
          | _ =>
            simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
              mpcpSymR, mpcpSymStop] at hhd2; omega
  | cons d w1' ih =>
    intro acc ts hacc hw1 hts heq
    have hd : d < tagAlphabetBound T w0 := hw1 d List.mem_cons_self
    have hw1' : forall x, Membership.mem w1' x -> x < tagAlphabetBound T w0 :=
      fun x hx => hw1 x (List.mem_cons_of_mem d hx)
    cases acc with
    | nil =>
      cases mpcp_match_cons T w0 (mpcpSymM (tagAlphabetBound T w0))
          (mpcpSymHead (tagAlphabetBound T w0) a :: d :: (w1' ++ [mpcpSymR (tagAlphabetBound T w0)]))
          ts hts (by simp) (fun h => by simp at h) (by simpa [List.append_assoc] using heq) with
      | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
        cases hspec with
        | mHeadChar a' c' _ _ =>
          simp [mpcpSymHead] at htake
          have haeq : a' = a := by omega
          have hceq : c' = d := htake.2.symm
          subst haeq; subst hceq
          match mpcp_back_copy T w0 w1'
              [mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), c',
                mpcpSymHead (tagAlphabetBound T w0) a'] hw1' (by simp)
              (by simp [mpcpSymR, mpcpSymAck]) ts1 hts1 (by simpa [List.append_assoc] using hnext) with
          | Exists.intro ts2 (And.intro hle2 (And.intro hts2 heq2)) =>
            match mpcp_back_copyR T w0
                ([mpcpSymM (tagAlphabetBound T w0), c', mpcpSymHead (tagAlphabetBound T w0) a'] ++ w1')
                (by simp) hts2 (by simpa [List.append_assoc] using heq2) with
            | Exists.intro ts3 (And.intro hlt3 (And.intro hts3 heq3)) =>
              match ih [c'] ts3 (fun x hx => by rw [List.mem_singleton] at hx; subst hx; exact hd)
                  hw1' hts3 (by simpa [List.append_assoc] using heq3) with
              | Exists.intro ts4 (And.intro hlt4 (And.intro hts4 heq4)) =>
                exact Exists.intro ts4 (And.intro (by omega)
                  (And.intro hts4 (by simpa [List.append_assoc] using heq4)))
        | copyM _ _ | mCharAck _ _ | mAck | mHeadR _ _ =>
          simp [mpcpSymHead, mpcpSymAck, mpcpSymR] at htake; try omega
        | _ =>
          simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
            mpcpSymR, mpcpSymStop] at hhd; omega
    | cons c acc' =>
      have hc : c < tagAlphabetBound T w0 := hacc c List.mem_cons_self
      have hacc' : forall x, Membership.mem acc' x -> x < tagAlphabetBound T w0 :=
        fun x hx => hacc x (List.mem_cons_of_mem c hx)
      match mpcp_back_M_acc T w0 c acc'
          ([mpcpSymHead (tagAlphabetBound T w0) a, d] ++ w1' ++ [mpcpSymR (tagAlphabetBound T w0)])
          hc hacc' (by simp) (by simp [mpcpSymHead, mpcpSymAck]; omega) ts hts
          (by simpa [List.append_assoc] using heq) with
      | Exists.intro ts2 (And.intro hlt2 (And.intro hts2 heq2)) =>
        cases mpcp_match_cons T w0 (mpcpSymHead (tagAlphabetBound T w0) a)
            (d :: (w1' ++ [mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), c] ++ acc'))
            ts2 hts2 (by simp) (fun h => by simp at h) (by simpa [List.append_assoc] using heq2) with
        | mk u2 v2 ts3 hspec2 hlt3 hhd2 htake2 hts3 hnext2 =>
          cases hspec2 with
          | headChar a' d' _ _ =>
            simp [mpcpSymHead] at htake2
            have haeq : a' = a := by omega
            have hdeq : d' = d := htake2.2.symm
            subst haeq; subst hdeq
            match mpcp_back_copy T w0 w1'
                ([mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), c] ++ acc' ++
                  [d', mpcpSymHead (tagAlphabetBound T w0) a']) hw1' (by simp)
                (by simp [mpcpSymR, mpcpSymAck]) ts3 hts3 (by simpa [List.append_assoc] using hnext2) with
            | Exists.intro ts4 (And.intro hle4 (And.intro hts4 heq4)) =>
              match mpcp_back_copyR T w0
                  ([mpcpSymM (tagAlphabetBound T w0), c] ++ acc' ++
                    [d', mpcpSymHead (tagAlphabetBound T w0) a'] ++ w1') (by simp) hts4
                  (by simpa [List.append_assoc] using heq4) with
              | Exists.intro ts5 (And.intro hlt5 (And.intro hts5 heq5)) =>
                have hacc1 : forall x, Membership.mem (c :: acc' ++ [d']) x -> x < tagAlphabetBound T w0 :=
                  fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; exact hc) fun hx1 =>
                    (List.mem_append.mp hx1).elim (hacc' x) fun hx3 => by
                      rw [List.mem_singleton] at hx3; subst hx3; exact hd
                match ih (c :: acc' ++ [d']) ts5 hacc1 hw1' hts5 (by simpa [List.append_assoc] using heq5) with
                | Exists.intro ts6 (And.intro hlt6 (And.intro hts6 heq6)) =>
                  exact Exists.intro ts6 (And.intro (by omega)
                    (And.intro hts6 (by simpa [List.append_assoc] using heq6)))
          | headR _ _ => simp [mpcpSymR] at htake2; omega
          | _ =>
            simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
              mpcpSymR, mpcpSymStop] at hhd2; omega

private theorem mpcp_back_bounce_ack_zero (T : TagSystem 2) (w0 : List Nat) (rightW ts : List Nat)
    (hright : forall c, Membership.mem rightW c -> c < tagAlphabetBound T w0)
    (hts : forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0)
    (heq : mpcpTop (compile2TagToMPCP T w0) ts =
      ([mpcpSymM (tagAlphabetBound T w0), mpcpSymAck (tagAlphabetBound T w0)] ++ rightW ++
        [mpcpSymR (tagAlphabetBound T w0)]) ++ mpcpBot (compile2TagToMPCP T w0) ts) :
    Exists fun ts' : List Nat => ts'.length < ts.length /\
      (forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
      mpcpTop (compile2TagToMPCP T w0) ts' =
        ([mpcpSymL (tagAlphabetBound T w0)] ++ rightW ++ [mpcpSymR (tagAlphabetBound T w0)]) ++
          mpcpBot (compile2TagToMPCP T w0) ts' := by
  cases mpcp_match_cons T w0 (mpcpSymM (tagAlphabetBound T w0))
      (mpcpSymAck (tagAlphabetBound T w0) :: (rightW ++ [mpcpSymR (tagAlphabetBound T w0)]))
      ts hts (by simp) (fun h => by simp at h) (by simpa [List.append_assoc] using heq) with
  | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
    cases hspec with
    | mAck =>
      match mpcp_back_copy T w0 rightW
          [mpcpSymR (tagAlphabetBound T w0), mpcpSymL (tagAlphabetBound T w0)] hright
          (by simp) (by simp [mpcpSymR, mpcpSymAck]) ts1 hts1 (by simpa [List.append_assoc] using hnext) with
      | Exists.intro ts2 (And.intro hle2 (And.intro hts2 heq2)) =>
        match mpcp_back_copyR T w0 ([mpcpSymL (tagAlphabetBound T w0)] ++ rightW)
            (by simp) hts2 (by simpa [List.append_assoc] using heq2) with
        | Exists.intro ts3 (And.intro hlt3 (And.intro hts3 heq3)) =>
          exact Exists.intro ts3 (And.intro (by omega)
            (And.intro hts3 (by simpa [List.append_assoc] using heq3)))
    | copyM _ _ | mCharAck _ _ => simp [mpcpSymAck] at htake; omega
    | mHeadChar _ _ _ _ | mHeadR _ _ => simp [mpcpSymHead, mpcpSymAck] at htake; omega
    | _ =>
      simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
        mpcpSymR, mpcpSymStop] at hhd; omega

private theorem mpcp_back_bounce_ack (T : TagSystem 2) (w0 : List Nat) :
    forall (n : Nat) (leftW rightW ts : List Nat),
      leftW.length <= n ->
      (forall c, Membership.mem leftW c -> c < tagAlphabetBound T w0) ->
      (forall c, Membership.mem rightW c -> c < tagAlphabetBound T w0) ->
      (forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) ->
      mpcpTop (compile2TagToMPCP T w0) ts =
        ([mpcpSymM (tagAlphabetBound T w0)] ++ leftW ++ [mpcpSymAck (tagAlphabetBound T w0)] ++
          rightW ++ [mpcpSymR (tagAlphabetBound T w0)]) ++ mpcpBot (compile2TagToMPCP T w0) ts ->
      Exists fun ts' : List Nat => ts'.length < ts.length /\
        (forall i, Membership.mem ts' i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) /\
        mpcpTop (compile2TagToMPCP T w0) ts' =
          ([mpcpSymL (tagAlphabetBound T w0)] ++ leftW ++ rightW ++
            [mpcpSymR (tagAlphabetBound T w0)]) ++ mpcpBot (compile2TagToMPCP T w0) ts' := by
  intro n
  induction n with
  | zero =>
    intro leftW rightW ts hlen _ hright hts heq
    have hnil : leftW = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
    subst hnil; exact mpcp_back_bounce_ack_zero T w0 rightW ts hright hts (by simpa using heq)
  | succ n ih =>
    intro leftW rightW ts hlen hleft hright hts heq
    cases leftW with
    | nil => exact mpcp_back_bounce_ack_zero T w0 rightW ts hright hts (by simpa using heq)
    | cons l0 ls =>
      have hl0 : l0 < tagAlphabetBound T w0 := hleft l0 List.mem_cons_self
      have hls : forall x, Membership.mem ls x -> x < tagAlphabetBound T w0 :=
        fun x hx => hleft x (List.mem_cons_of_mem l0 hx)
      cases ls with
      | nil =>
        cases mpcp_match_cons T w0 (mpcpSymM (tagAlphabetBound T w0))
            (l0 :: mpcpSymAck (tagAlphabetBound T w0) :: (rightW ++ [mpcpSymR (tagAlphabetBound T w0)]))
            ts hts (by simp) (fun h => by simp at h) (by simpa [List.append_assoc] using heq) with
        | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
          cases hspec with
          | mCharAck c' _ =>
            simp at htake; have hceq : c' = l0 := htake.symm; subst hceq
            match mpcp_back_copy T w0 rightW
                [mpcpSymR (tagAlphabetBound T w0), mpcpSymL (tagAlphabetBound T w0), c'] hright
                (by simp) (by simp [mpcpSymR, mpcpSymAck]) ts1 hts1 (by simpa [List.append_assoc] using hnext) with
            | Exists.intro ts2 (And.intro hle2 (And.intro hts2 heq2)) =>
              match mpcp_back_copyR T w0 ([mpcpSymL (tagAlphabetBound T w0), c'] ++ rightW)
                  (by simp) hts2 (by simpa [List.append_assoc] using heq2) with
              | Exists.intro ts3 (And.intro hlt3 (And.intro hts3 heq3)) =>
                exact Exists.intro ts3 (And.intro (by omega)
                  (And.intro hts3 (by simpa [List.append_assoc] using heq3)))
          | copyM _ _ =>
            exact False.elim (mpcp_no_ack_start T w0 ts1
              (mpcpSymAck (tagAlphabetBound T w0) ::
                (rightW ++ [mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), _]))
              hts1 rfl (by simpa [List.append_assoc] using hnext))
          | mAck | mHeadChar _ _ _ _ | mHeadR _ _ =>
            simp [mpcpSymHead, mpcpSymAck] at htake; try omega
          | _ =>
            simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
              mpcpSymR, mpcpSymStop] at hhd; omega
      | cons l1 ls' =>
        match mpcp_list_split_last (l1 :: ls') (by simp) with
        | Exists.intro mid (Exists.intro lk hsplit) =>
          have hlk : lk < tagAlphabetBound T w0 := hls lk (by rw [hsplit]; simp)
          have hmid : forall x, Membership.mem mid x -> x < tagAlphabetBound T w0 :=
            fun x hx => hls x (by rw [hsplit]; exact List.mem_append_left [lk] hx)
          rw [hsplit] at heq
          match mpcp_back_M_acc T w0 l0 mid
              ([lk, mpcpSymAck (tagAlphabetBound T w0)] ++ rightW ++ [mpcpSymR (tagAlphabetBound T w0)])
              hl0 hmid (by simp) (by simp [mpcpSymAck]; omega) ts hts
              (by simpa [List.append_assoc] using heq) with
          | Exists.intro ts1 (And.intro hlt1 (And.intro hts1 heq1)) =>
            cases mpcp_match_cons T w0 lk (mpcpSymAck (tagAlphabetBound T w0) ::
                (rightW ++ [mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), l0] ++ mid))
                ts1 hts1 (by simp) (fun h => by simp at h) (by simpa [List.append_assoc] using heq1) with
            | mk u v ts2 hspec hlt2 hhd htake hts2 hnext =>
              cases hspec with
              | copyChar _ _ =>
                exact False.elim (mpcp_no_ack_start T w0 ts2
                  (mpcpSymAck (tagAlphabetBound T w0) ::
                    (rightW ++ [mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), l0] ++ mid ++ [_]))
                  hts2 rfl (by simpa [List.append_assoc] using hnext))
              | charAck c' _ =>
                simp at htake; have hceq : c' = lk := htake.symm; subst hceq
                match mpcp_back_copy T w0 rightW
                    ([mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0), l0] ++ mid ++
                      [mpcpSymAck (tagAlphabetBound T w0), c']) hright (by simp)
                    (by simp [mpcpSymR, mpcpSymAck]) ts2 hts2 (by simpa [List.append_assoc] using hnext) with
                | Exists.intro ts3 (And.intro hle3 (And.intro hts3 heq3)) =>
                  match mpcp_back_copyR T w0
                      ([mpcpSymM (tagAlphabetBound T w0), l0] ++ mid ++
                        [mpcpSymAck (tagAlphabetBound T w0), c'] ++ rightW) (by simp) hts3
                      (by simpa [List.append_assoc] using heq3) with
                  | Exists.intro ts4 (And.intro hlt4 (And.intro hts4 heq4)) =>
                    have hs : (l1 :: ls').length = mid.length + 1 := by
                      rw [hsplit, List.length_append, List.length_singleton]
                    match ih (l0 :: mid) (c' :: rightW) ts4
                        (by simp only [List.length_cons] at hlen hs; simp only [List.length_cons]; omega)
                        (fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; exact hl0) (hmid x))
                        (fun x hx => (List.mem_cons.mp hx).elim (fun h => by subst h; exact hlk) (hright x))
                        hts4 (by simpa [List.append_assoc] using heq4) with
                    | Exists.intro ts5 (And.intro hlt5 (And.intro hts5 heq5)) =>
                      rw [hsplit]
                      exact Exists.intro ts5 (And.intro (by omega)
                        (And.intro hts5 (by simpa [List.append_assoc] using heq5)))
              | _ =>
                simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
                  mpcpSymR, mpcpSymStop] at hhd; omega

/-- Backward soundness of `compile2TagToMPCP`: if `compile2TagToMPCP T w0` has a solution, then
`T` halts from `w0`. -/
theorem mpcp_imp_twoTagHalts (T : TagSystem 2) (w0 : List Nat)
    (hsol : MPCPHasSolution (compile2TagToMPCP T w0)) : TagHaltsFrom T w0 := by
  have hgen : forall n ts w, ts.length <= n ->
      (forall i, Membership.mem ts i -> i < (compile2TagToMPCP T w0).tiles.length /\ Ne i 0) ->
      (forall c, Membership.mem w c -> c < tagAlphabetBound T w0) ->
      mpcpTop (compile2TagToMPCP T w0) ts =
        ([mpcpSymL (tagAlphabetBound T w0)] ++ w ++ [mpcpSymR (tagAlphabetBound T w0)]) ++
          mpcpBot (compile2TagToMPCP T w0) ts ->
      TagHaltsFrom T w := by
    intro n
    induction n with
    | zero =>
      intro ts w hlen _ _ heq
      have hnil : ts = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen)
      subst hnil; simp [mpcpTop] at heq
    | succ n ih =>
      intro ts w hlen hts hw heq
      cases mpcp_match_cons T w0 (mpcpSymL (tagAlphabetBound T w0))
          (w ++ [mpcpSymR (tagAlphabetBound T w0)]) ts hts
          (by simp) (fun h => by cases w <;> simp at h; simp) (by simpa [List.append_assoc] using heq) with
      | mk u v ts1 hspec hlt1 hhd htake hts1 hnext =>
        cases hspec with
        | haltEmpty =>
          cases w with
          | nil => exact Exists.intro 0 (Exists.intro [] (And.intro rfl (by simp [tagStep])))
          | cons a _ => have := hw a List.mem_cons_self; simp [mpcpSymR] at htake; omega
        | haltOne c _ =>
          cases w with
          | nil => simp at htake
          | cons a ws => cases ws with
            | nil => exact Exists.intro 0 (Exists.intro [a] (And.intro rfl (by simp [tagStep])))
            | cons b _ =>
              have := hw b (List.mem_cons_of_mem a List.mem_cons_self); simp [mpcpSymR] at htake; omega
        | startStep a' b' ha' hb' =>
          cases w with
          | nil => simp at htake
          | cons x ws => cases ws with
            | nil => simp [mpcpSymR] at htake; omega
            | cons y w_rest =>
              simp at htake
              cases htake with
              | intro hx hy =>
                subst hx; subst hy
                have hw_rest : forall c, Membership.mem w_rest c -> c < tagAlphabetBound T w0 :=
                  fun c hc => hw c (List.mem_cons_of_mem x (List.mem_cons_of_mem y hc))
                match mpcp_back_copy T w0 w_rest
                    [mpcpSymR (tagAlphabetBound T w0), mpcpSymM (tagAlphabetBound T w0),
                      mpcpSymHead (tagAlphabetBound T w0) x] hw_rest (by simp)
                    (by simp [mpcpSymR, mpcpSymAck]) ts1 hts1 (by simpa [List.append_assoc] using hnext) with
                | Exists.intro ts2 (And.intro hle2 (And.intro hts2 heq2)) =>
                  match mpcp_back_copyR T w0
                      ([mpcpSymM (tagAlphabetBound T w0), mpcpSymHead (tagAlphabetBound T w0) x] ++ w_rest)
                      (by simp) hts2 (by simpa [List.append_assoc] using heq2) with
                  | Exists.intro ts3 (And.intro hlt3 (And.intro hts3 heq3)) =>
                    match mpcp_back_sweep_head T w0 x ha' w_rest [] ts3
                        (fun _ h => by cases h) hw_rest hts3 (by simpa [List.append_assoc] using heq3) with
                    | Exists.intro ts4 (And.intro hlt4 (And.intro hts4 heq4)) =>
                      have hw1 : forall c, Membership.mem (w_rest ++ tagRule T x) c ->
                          c < tagAlphabetBound T w0 := fun c hc =>
                        (List.mem_append.mp hc).elim (hw_rest c) (mem_tagRule_lt_bound T w0 x c)
                      match mpcp_back_bounce_ack T w0
                          (w_rest ++ tagRule T x).length (w_rest ++ tagRule T x) [] ts4
                          (Nat.le_refl _) hw1 (fun _ h => by cases h) hts4
                          (by simpa [List.append_assoc] using heq4) with
                      | Exists.intro ts5 (And.intro hlt5 (And.intro hts5 heq5)) =>
                        match ih ts5 (w_rest ++ tagRule T x) (by omega) hts5 hw1
                            (by simpa [List.append_assoc] using heq5) with
                        | Exists.intro t (Exists.intro w_end (And.intro htn hnone)) =>
                          refine Exists.intro (t + 1) (Exists.intro w_end (And.intro ?_ hnone))
                          rw [detStepN_succ, tagStep2_cons_cons, Option.bind_some]; exact htn
        | _ =>
          simp only [List.head?_cons, Option.some.injEq, mpcpSymHead, mpcpSymL, mpcpSymM,
            mpcpSymR, mpcpSymStop] at hhd; omega
  match hsol with
  | Exists.intro w (And.intro hwhead (And.intro hwlen heq)) =>
    match mpcp_strip_first_dol T w0 w hwhead hwlen heq with
    | Exists.intro ts (And.intro hts hstrip) =>
      exact hgen ts.length ts w0 (Nat.le_refl _) hts (fun c hc => mem_w0_lt_bound T w0 hc) hstrip

/-- Exact soundness/completeness equivalence `TwoTagHalting (T, w0) <-> MPCPHasSolution (compile2TagToMPCP T w0)`. -/
theorem twoTagHalting_iff_mpcp (T : TagSystem 2) (w0 : List Nat) :
    TwoTagHalting (Prod.mk T w0) <-> MPCPHasSolution (compile2TagToMPCP T w0) :=
  Iff.intro (twoTagHalts_imp_mpcp T w0) (mpcp_imp_twoTagHalts T w0)

/-! ## Section 3: Constructive `MPCP <=_m PCP` Reduction -/

/-- Left-starred tile word encoding for `MPCP <=_m PCP`: maps `c` to `[0, c + 2]`. -/
def leftStar (u : List Nat) : List Nat := u.flatMap (fun c => [0, c + 2])

/-- Right-starred tile word encoding for `MPCP <=_m PCP`: maps `c` to `[c + 2, 0]`. -/
def rightStar (v : List Nat) : List Nat := v.flatMap (fun c => [c + 2, 0])

/-- Both-starred opening bottom word `0 :: rightStar v` for `MPCP <=_m PCP`. -/
def bothStar (v : List Nat) : List Nat := 0 :: rightStar v

/-- Inverse decoding of starred words: drops separator markers `< 2` and shifts `c + 2 -> c`. -/
def unstar (w : List Nat) : List Nat :=
  w.filterMap (fun x => if x < 2 then none else some (x - 2))

/-- Constructive `MPCP <=_m PCP` reduction adding left/right/both-starred tiles and closing tile
`([0, 1], [1])`. -/
def compileMPCPToPCP (inst : MPCPInstance) : PCPInstance :=
  PCPInstance.mk (Nat.max 2 (inst.numAlpha + 2))
    (match inst.tiles with
     | [] => []
     | p0 :: _ =>
       (leftStar p0.1, bothStar p0.2) ::
         (inst.tiles.map (fun p => Prod.mk (leftStar p.1) (rightStar p.2)) ++
           [Prod.mk [0, 1] [1]]))

private theorem leftStar_append_zero (w : List Nat) : leftStar w ++ [0] = 0 :: rightStar w := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    change [0, c + 2] ++ (leftStar cs ++ [0]) = 0 :: [c + 2, 0] ++ rightStar cs
    rw [ih]; rfl

private theorem unstar_leftStar (u : List Nat) : unstar (leftStar u) = u := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    simpa [unstar, leftStar, List.filterMap_append] using ih

private theorem unstar_rightStar (v : List Nat) : unstar (rightStar v) = v := by
  induction v with
  | nil => rfl
  | cons c cs ih =>
    simpa [unstar, rightStar, List.filterMap_append] using ih

private theorem not_mem_star_one (w : List Nat) :
    Not (Membership.mem (leftStar w) 1) /\
    Not (Membership.mem (rightStar w) 1) /\
    Not (Membership.mem (bothStar w) 1) := by
  simp [leftStar, rightStar, bothStar]

private theorem star_last_props {w : List Nat} (hne : Ne w []) :
    Ne (leftStar w) [] /\ Ne (leftStar w).getLast? (some 0) /\
    Ne (rightStar w) [] /\ (rightStar w).getLast? = some 0 /\
    (bothStar w).getLast? = some 0 := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    cases cs with
    | nil =>
      refine And.intro (by simp [leftStar]) (And.intro (by simp [leftStar])
        (And.intro (by simp [rightStar]) (And.intro (by simp [rightStar]) (by simp [bothStar, rightStar]))))
    | cons d ds =>
      have ih' := ih (by simp)
      have hl : leftStar (c :: d :: ds) = [0, c + 2] ++ leftStar (d :: ds) := rfl
      have hr : rightStar (c :: d :: ds) = [c + 2, 0] ++ rightStar (d :: ds) := rfl
      refine And.intro (by rw [hl]; simp) (And.intro ?_ (And.intro (by rw [hr]; simp) (And.intro ?_ ?_)))
      . rw [hl, List.getLast?_append_of_ne_nil _ ih'.1]; exact ih'.2.1
      . rw [hr, List.getLast?_append_of_ne_nil _ ih'.2.2.1]; exact ih'.2.2.2.1
      . rw [bothStar, show 0 :: rightStar (c :: d :: ds) = [0] ++ rightStar (c :: d :: ds) from rfl,
          List.getLast?_append_of_ne_nil _ (by rw [hr]; simp), hr,
          List.getLast?_append_of_ne_nil _ ih'.2.2.1]
        exact ih'.2.2.2.1

/-- Every well-formed `MPCPInstance` compiles to a well-formed `PCPInstance`. -/
theorem compileMPCPToPCP_wellFormed (inst : MPCPInstance) (hwf : inst.WellFormed) :
    (compileMPCPToPCP inst).WellFormed := by
  cases ht : inst.tiles with
  | nil => exact False.elim (hwf.1 ht)
  | cons p0 rest =>
    refine And.intro (Nat.le_max_left 2 _) (And.intro (by simp [compileMPCPToPCP, ht]) ?_)
    intro q hq
    simp only [compileMPCPToPCP, ht, List.mem_cons, List.mem_append, List.mem_map,
      List.not_mem_nil, or_false] at hq
    have hpBound : forall (l : List Nat), (forall a, Membership.mem l a -> a < inst.numAlpha) ->
        (forall x, Membership.mem (leftStar l) x -> x < Nat.max 2 (inst.numAlpha + 2)) /\
        (forall x, Membership.mem (rightStar l) x -> x < Nat.max 2 (inst.numAlpha + 2)) := fun l hl => by
      have hmax1 : 2 <= Nat.max 2 (inst.numAlpha + 2) := Nat.le_max_left 2 _
      have hmax2 : inst.numAlpha + 2 <= Nat.max 2 (inst.numAlpha + 2) := Nat.le_max_right 2 _
      simp only [leftStar, rightStar, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact And.intro
        (fun x hx => match hx with
          | Exists.intro c (And.intro hc h) =>
            h.elim (fun hx0 => by omega) (fun hxc => by have := hl c hc; omega))
        (fun x hx => match hx with
          | Exists.intro c (And.intro hc h) =>
            h.elim (fun hxc => by have := hl c hc; omega) (fun hx1 => by omega))
    rcases hq with rfl | hmap | rfl
    . have hp0 := hwf.2 p0 (by rw [ht]; exact List.mem_cons_self)
      have hmax1 : 2 <= Nat.max 2 (inst.numAlpha + 2) := Nat.le_max_left 2 _
      exact And.intro (hpBound p0.1 hp0.2.2.1).1 (fun x hx => (List.mem_cons.mp hx).elim
        (fun hx0 => by dsimp only [compileMPCPToPCP]; omega) ((hpBound p0.2 hp0.2.2.2).2 x))
    . match hmap with
      | Exists.intro p (And.intro hp heq) =>
        subst heq; have hp' := hwf.2 p (by rw [ht]; exact List.mem_cons.mpr hp)
        exact And.intro (hpBound p.1 hp'.2.2.1).1 (hpBound p.2 hp'.2.2.2).2
    . have hmax1 : 2 <= Nat.max 2 (inst.numAlpha + 2) := Nat.le_max_left 2 _
      dsimp only [compileMPCPToPCP]; simp

private theorem compileMPCPToPCP_tile0 (inst : MPCPInstance) {p0 : Prod (List Nat) (List Nat)}
    {rest : List (Prod (List Nat) (List Nat))} (ht : inst.tiles = p0 :: rest) :
    (compileMPCPToPCP inst).tiles[0]? = some (leftStar p0.1, bothStar p0.2) := by
  simp [compileMPCPToPCP, ht]

private theorem compileMPCPToPCP_tile_succ (inst : MPCPInstance) {p0 : Prod (List Nat) (List Nat)}
    {rest : List (Prod (List Nat) (List Nat))} (ht : inst.tiles = p0 :: rest)
    {k : Nat} (hk : k < inst.tiles.length) :
    (compileMPCPToPCP inst).tiles[k + 1]? =
      some (leftStar (inst.tiles[k]'hk).1, rightStar (inst.tiles[k]'hk).2) := by
  dsimp only [compileMPCPToPCP]
  conv_lhs =>
    rw [ht]; dsimp only
    rw [List.getElem?_cons_succ, <- ht, List.getElem?_append_left (by simp; exact hk),
      List.getElem?_map, List.getElem?_eq_getElem hk]
  rfl

private theorem compileMPCPToPCP_tile_last (inst : MPCPInstance) {p0 : Prod (List Nat) (List Nat)}
    {rest : List (Prod (List Nat) (List Nat))} (ht : inst.tiles = p0 :: rest) :
    (compileMPCPToPCP inst).tiles[inst.tiles.length + 1]? = some (Prod.mk [0, 1] [1]) := by
  dsimp only [compileMPCPToPCP]
  conv_lhs => rw [ht]; dsimp only
  rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
  simp

private theorem pcp_map_succ_eq (inst : MPCPInstance) {p0 : Prod (List Nat) (List Nat)}
    {rest : List (Prod (List Nat) (List Nat))} (ht : inst.tiles = p0 :: rest) (ts : List Nat)
    (hts : forall i, Membership.mem ts i -> i < inst.tiles.length) :
    pcpTop (compileMPCPToPCP inst) (ts.map (fun i => i + 1)) = leftStar (mpcpTop inst ts) /\
    pcpBot (compileMPCPToPCP inst) (ts.map (fun i => i + 1)) = rightStar (mpcpBot inst ts) := by
  induction ts with
  | nil => simp [pcpTop, pcpBot, mpcpTop, mpcpBot, leftStar, rightStar]
  | cons i is ih =>
    have hi : i < inst.tiles.length := hts i List.mem_cons_self
    have ih' := ih (fun x hx => hts x (List.mem_cons_of_mem i hx))
    have h1 := compileMPCPToPCP_tile_succ inst ht hi
    have h2 : inst.tiles[i]? = some (inst.tiles[i]'hi) := List.getElem?_eq_getElem hi
    have htopL : pcpTop (compileMPCPToPCP inst) ((i :: is).map (fun x => x + 1)) =
        leftStar (inst.tiles[i]'hi).1 ++ pcpTop (compileMPCPToPCP inst) (is.map (fun x => x + 1)) := by
      change (((compileMPCPToPCP inst).tiles[i + 1]?.getD ([], [])).1 ++
        pcpTop (compileMPCPToPCP inst) (is.map (fun x => x + 1))) = _
      rw [h1]; rfl
    have htopR : leftStar (mpcpTop inst (i :: is)) =
        leftStar (inst.tiles[i]'hi).1 ++ leftStar (mpcpTop inst is) := by
      have hm : mpcpTop inst (i :: is) = (inst.tiles[i]'hi).1 ++ mpcpTop inst is := by
        change (inst.tiles[i]?.getD ([], [])).1 ++ mpcpTop inst is = _
        rw [h2]; rfl
      rw [hm]; exact List.flatMap_append
    have hbotL : pcpBot (compileMPCPToPCP inst) ((i :: is).map (fun x => x + 1)) =
        rightStar (inst.tiles[i]'hi).2 ++ pcpBot (compileMPCPToPCP inst) (is.map (fun x => x + 1)) := by
      change (((compileMPCPToPCP inst).tiles[i + 1]?.getD ([], [])).2 ++
        pcpBot (compileMPCPToPCP inst) (is.map (fun x => x + 1))) = _
      rw [h1]; rfl
    have hbotR : rightStar (mpcpBot inst (i :: is)) =
        rightStar (inst.tiles[i]'hi).2 ++ rightStar (mpcpBot inst is) := by
      have hm : mpcpBot inst (i :: is) = (inst.tiles[i]'hi).2 ++ mpcpBot inst is := by
        change (inst.tiles[i]?.getD ([], [])).2 ++ mpcpBot inst is = _
        rw [h2]; rfl
      rw [hm]; exact List.flatMap_append
    exact And.intro (by rw [htopL, htopR, ih'.1]) (by rw [hbotL, hbotR, ih'.2])

/-- Exact soundness/completeness equivalence `MPCPHasSolution inst <-> PCPHasSolution (compileMPCPToPCP inst)`
for every well-formed `inst`. -/
theorem mpcp_iff_pcp (inst : MPCPInstance) (hwf : inst.WellFormed) :
    MPCPHasSolution inst <-> PCPHasSolution (compileMPCPToPCP inst) := by
  have hne := hwf.1
  have htiles := hwf.2
  cases ht : inst.tiles with
  | nil => exact False.elim (hne ht)
  | cons p0 rest =>
    constructor
    . intro hsol
      match hsol with
      | Exists.intro w (And.intro hwhead (And.intro hwlen heq)) =>
      cases w with
      | nil => cases hwhead
      | cons i0 ts =>
        simp only [List.head?_cons, Option.some.injEq] at hwhead; subst hwhead
        have hts : forall i, Membership.mem ts i -> i < inst.tiles.length :=
          fun i hi => hwlen i (List.mem_cons_of_mem 0 hi)
        have hmap := pcp_map_succ_eq inst ht ts hts
        refine Exists.intro (0 :: ts.map (fun i => i + 1) ++ [inst.tiles.length + 1])
          (And.intro (by simp) (And.intro ?_ ?_))
        . intro j hj
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hj
          have hclen : (compileMPCPToPCP inst).tiles.length = inst.tiles.length + 2 := by
            simp [compileMPCPToPCP, ht]
          rw [hclen]
          rcases hj with (rfl | hmid) | rfl
          . omega
          . match hmid with
            | Exists.intro i (And.intro hi hieq) =>
              subst hieq; have := hts i hi; omega
          . omega
        . have h0 := compileMPCPToPCP_tile0 inst ht
          have hlast := compileMPCPToPCP_tile_last inst ht
          have h0m : inst.tiles[0]? = some p0 := by simp [ht]
          have htop0 : pcpTop (compileMPCPToPCP inst)
                (0 :: ts.map (fun i => i + 1) ++ [inst.tiles.length + 1]) =
              leftStar p0.1 ++ pcpTop (compileMPCPToPCP inst) (ts.map (fun i => i + 1)) ++
                [0, 1] := by
            dsimp only [pcpTop]
            rw [List.flatMap_append, List.flatMap_cons, h0, Option.getD_some,
              List.flatMap_cons, hlast, Option.getD_some, List.flatMap_nil,
              List.append_nil, List.append_assoc]
          have hbot0 : pcpBot (compileMPCPToPCP inst)
                (0 :: ts.map (fun i => i + 1) ++ [inst.tiles.length + 1]) =
              bothStar p0.2 ++ pcpBot (compileMPCPToPCP inst) (ts.map (fun i => i + 1)) ++
                [1] := by
            dsimp only [pcpBot]
            rw [List.flatMap_append, List.flatMap_cons, h0, Option.getD_some,
              List.flatMap_cons, hlast, Option.getD_some, List.flatMap_nil,
              List.append_nil, List.append_assoc]
          rw [htop0, hbot0, hmap.1, hmap.2]
          have htop : leftStar p0.1 ++ leftStar (mpcpTop inst ts) ++ [0, 1] =
              0 :: rightStar (mpcpTop inst (0 :: ts)) ++ [1] := by
            have hl := congrArg (fun l => l ++ [1]) (leftStar_append_zero (p0.1 ++ mpcpTop inst ts))
            simp only [leftStar, rightStar, mpcpTop, List.flatMap_append, List.append_assoc] at hl
            simp only [leftStar, rightStar, mpcpTop, List.flatMap_cons, List.flatMap_append,
              h0m, Option.getD_some, List.cons_append, List.append_assoc]
            simpa [List.append_assoc] using hl
          have hbot : bothStar p0.2 ++ rightStar (mpcpBot inst ts) ++ [1] =
              0 :: rightStar (mpcpBot inst (0 :: ts)) ++ [1] := by
            simp only [bothStar, rightStar, mpcpBot, List.flatMap_cons, List.flatMap_append,
              h0m, Option.getD_some, List.cons_append, List.append_assoc]
          rw [htop, hbot, heq]
    . intro hsol
      match hsol with
      | Exists.intro ws (And.intro hwne (And.intro hwlen heq)) =>
      cases ws with
      | nil => exact False.elim (hwne rfl)
      | cons j0 ws' =>
        have hj0 : j0 = 0 := by
          cases j0 with
          | zero => rfl
          | succ k =>
            have hklt := hwlen (k + 1) List.mem_cons_self
            have hlenEq : (compileMPCPToPCP inst).tiles.length = inst.tiles.length + 2 := by
              simp [compileMPCPToPCP, ht]
            by_cases hk : k < inst.tiles.length
            . have htk := compileMPCPToPCP_tile_succ inst ht hk
              have hp := htiles (inst.tiles[k]'hk) (List.getElem_mem hk)
              have htop0 : (pcpTop (compileMPCPToPCP inst) ((k + 1) :: ws'))[0]? = some 0 := by
                cases h1 : (inst.tiles[k]'hk).1 with
                | nil => exact False.elim (hp.1 h1)
                | cons a as => simp [pcpTop, htk, leftStar, h1]
              have hbot0 : (pcpBot (compileMPCPToPCP inst) ((k + 1) :: ws'))[0]? =
                  some ((inst.tiles[k]'hk).2.headD 0 + 2) := by
                cases h2 : (inst.tiles[k]'hk).2 with
                | nil => exact False.elim (hp.2.1 h2)
                | cons b bs => simp [pcpBot, htk, rightStar, h2]
              rw [heq, hbot0] at htop0
              simp at htop0
            . have hkeq : k = inst.tiles.length := by omega
              subst hkeq
              have htl := compileMPCPToPCP_tile_last inst ht
              have htop0 : (pcpTop (compileMPCPToPCP inst) ((inst.tiles.length + 1) :: ws'))[0]? = some 0 := by
                simp [pcpTop, htl]
              have hbot0 : (pcpBot (compileMPCPToPCP inst) ((inst.tiles.length + 1) :: ws'))[0]? = some 1 := by
                simp [pcpBot, htl]
              rw [heq, hbot0] at htop0; cases htop0
        subst hj0
        let cidx := inst.tiles.length + 1
        have hlenEq : (compileMPCPToPCP inst).tiles.length = inst.tiles.length + 2 := by
          simp [compileMPCPToPCP, ht]
        have hlast_prop : forall ts, Ne ts [] -> (forall j, Membership.mem ts j -> j < cidx) ->
            Ne (pcpTop (compileMPCPToPCP inst) ts).getLast? (some 0) /\
            (pcpBot (compileMPCPToPCP inst) ts).getLast? = some 0 := by
          intro ts hts_ne hts_lt
          cases hsplit : mpcp_list_split_last ts hts_ne with
          | intro pre hrest =>
            cases hrest with
            | intro jl hjl =>
              have hjlt := hts_lt jl (by rw [hjl]; simp)
              rw [hjl]
              simp only [pcpTop, pcpBot, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]
              cases jl with
              | zero =>
                have h0 := compileMPCPToPCP_tile0 inst ht
                have hp0 := htiles p0 (by rw [ht]; exact List.mem_cons_self)
                have hs1 := star_last_props hp0.1
                have hs2 := star_last_props hp0.2.1
                rw [h0, Option.getD_some,
                  List.getLast?_append_of_ne_nil _ hs1.1,
                  List.getLast?_append_of_ne_nil _ (by simp [bothStar])]
                exact And.intro hs1.2.1 hs2.2.2.2.2
              | succ k =>
                have hk : k < inst.tiles.length := by dsimp [cidx] at hjlt; omega
                have htk := compileMPCPToPCP_tile_succ inst ht hk
                have hp := htiles (inst.tiles[k]'hk) (List.getElem_mem hk)
                have hs1 := star_last_props hp.1
                have hs2 := star_last_props hp.2.1
                rw [htk, Option.getD_some,
                  List.getLast?_append_of_ne_nil _ hs1.1,
                  List.getLast?_append_of_ne_nil _ hs2.2.2.1]
                exact And.intro hs1.2.1 hs2.2.2.2.1
        cases split_at_first cidx ws' with
        | inl hno =>
          have h0lt : forall j, Membership.mem (0 :: ws') j -> j < cidx := fun j hj =>
            (List.mem_cons.mp hj).elim (fun _ => by omega) (fun hj' => by
              have := hwlen j (List.mem_cons_of_mem 0 hj'); rw [hlenEq] at this
              have hne' : Ne j cidx := fun h => hno (by rw [<- h]; exact hj')
              omega)
          have hlp := hlast_prop (0 :: ws') (by simp) h0lt
          rw [heq] at hlp
          exact False.elim (hlp.1 hlp.2)
        | inr hyes =>
          cases hyes with
          | intro mid hrest => cases hrest with
            | intro tail hsp =>
              have hmid := hsp.2
              rw [hsp.1] at heq hwlen
              have hmid_lt : forall j, Membership.mem (0 :: mid) j -> j < cidx := fun j hj =>
                (List.mem_cons.mp hj).elim (fun _ => by omega) (fun hj' => by
                  have := hwlen j (List.mem_cons_of_mem 0 (List.mem_append_left _ (List.mem_append_left _ hj')))
                  rw [hlenEq] at this
                  have hne' : Ne j cidx := fun h => hmid (by rw [<- h]; exact hj')
                  omega)
              have hno1 : forall ts, (forall j, Membership.mem ts j -> j < cidx) ->
                  Not (Membership.mem (pcpTop (compileMPCPToPCP inst) ts) 1) /\
                  Not (Membership.mem (pcpBot (compileMPCPToPCP inst) ts) 1) := by
                intro ts hts; induction ts with
                | nil => simp [pcpTop, pcpBot]
                | cons j js ih =>
                  have hj := hts j List.mem_cons_self
                  have ih' := ih (fun x hx => hts x (List.mem_cons_of_mem j hx))
                  simp only [pcpTop, pcpBot, List.flatMap_cons, List.mem_append]
                  cases j with
                  | zero =>
                    rw [compileMPCPToPCP_tile0 inst ht, Option.getD_some]
                    exact And.intro (fun h => h.elim (not_mem_star_one p0.1).1 ih'.1)
                      (fun h => h.elim (not_mem_star_one p0.2).2.2 ih'.2)
                  | succ k =>
                    have hk : k < inst.tiles.length := by dsimp [cidx] at hj; omega
                    rw [compileMPCPToPCP_tile_succ inst ht hk, Option.getD_some]
                    exact And.intro (fun h => h.elim (not_mem_star_one _).1 ih'.1)
                      (fun h => h.elim (not_mem_star_one _).2.1 ih'.2)
              have hn1 := hno1 (0 :: mid) hmid_lt
              have hn1top : Not (Membership.mem (pcpTop (compileMPCPToPCP inst) (0 :: mid) ++ [0]) 1) := by
                simp only [List.mem_append, List.mem_singleton]
                intro h; exact h.elim hn1.1 (fun h1 => by cases h1)
              have hlast := compileMPCPToPCP_tile_last inst ht
              have heq1 : (pcpTop (compileMPCPToPCP inst) (0 :: mid) ++ [0]) ++ [1] ++
                    pcpTop (compileMPCPToPCP inst) tail =
                  pcpBot (compileMPCPToPCP inst) (0 :: mid) ++ [1] ++
                    pcpBot (compileMPCPToPCP inst) tail := by
                have h' := heq
                dsimp only [cidx] at h'
                simp only [pcpTop, pcpBot, List.flatMap_cons, List.flatMap_append,
                  hlast, Option.getD_some, List.flatMap_nil, List.append_nil] at h'
                simp only [List.cons_append, List.nil_append, List.append_assoc] at h'
                simp only [pcpTop, pcpBot, List.flatMap_cons, List.cons_append,
                  List.nil_append, List.append_assoc]
                exact h'
              have hpre := not_mem_prefix_split_eq hn1top hn1.2 heq1
              have hun := congrArg unstar hpre
              have hun_append : forall a b : List Nat, unstar (a ++ b) = unstar a ++ unstar b :=
                fun a b => List.filterMap_append
              have hun_list : forall ts, (forall j, Membership.mem ts j -> j < cidx) ->
                  unstar (pcpTop (compileMPCPToPCP inst) ts) = mpcpTop inst (ts.map (fun i => i - 1)) /\
                  unstar (pcpBot (compileMPCPToPCP inst) ts) = mpcpBot inst (ts.map (fun i => i - 1)) := by
                intro ts hts; induction ts with
                | nil => simp [unstar, pcpTop, pcpBot, mpcpTop, mpcpBot]
                | cons j js ih =>
                  have hj := hts j List.mem_cons_self
                  have ih' := ih (fun x hx => hts x (List.mem_cons_of_mem j hx))
                  cases j with
                  | zero =>
                    have hm0 : inst.tiles[0]? = some p0 := by simp [ht]
                    have hboth : unstar (bothStar p0.2) = p0.2 := by
                      dsimp only [bothStar, unstar]; rw [List.filterMap_cons]
                      exact unstar_rightStar p0.2
                    refine And.intro ?_ ?_
                    . change unstar (((compileMPCPToPCP inst).tiles[0]?.getD ([], [])).1 ++
                          pcpTop (compileMPCPToPCP inst) js) =
                        (inst.tiles[0]?.getD ([], [])).1 ++ mpcpTop inst (js.map (fun i => i - 1))
                      rw [compileMPCPToPCP_tile0 inst ht, Option.getD_some, hm0, Option.getD_some,
                        hun_append, unstar_leftStar, ih'.1]
                    . change unstar (((compileMPCPToPCP inst).tiles[0]?.getD ([], [])).2 ++
                          pcpBot (compileMPCPToPCP inst) js) =
                        (inst.tiles[0]?.getD ([], [])).2 ++ mpcpBot inst (js.map (fun i => i - 1))
                      rw [compileMPCPToPCP_tile0 inst ht, Option.getD_some, hm0, Option.getD_some,
                        hun_append, hboth, ih'.2]
                  | succ k =>
                    have hk : k < inst.tiles.length := by dsimp [cidx] at hj; omega
                    have hmk : inst.tiles[k]? = some (inst.tiles[k]'hk) := List.getElem?_eq_getElem hk
                    have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
                    refine And.intro ?_ ?_
                    . change unstar (((compileMPCPToPCP inst).tiles[k + 1]?.getD ([], [])).1 ++
                          pcpTop (compileMPCPToPCP inst) js) =
                        (inst.tiles[k + 1 - 1]?.getD ([], [])).1 ++
                          mpcpTop inst (js.map (fun i => i - 1))
                      rw [compileMPCPToPCP_tile_succ inst ht hk, Option.getD_some, hsub, hmk,
                        Option.getD_some, hun_append, unstar_leftStar, ih'.1]
                    . change unstar (((compileMPCPToPCP inst).tiles[k + 1]?.getD ([], [])).2 ++
                          pcpBot (compileMPCPToPCP inst) js) =
                        (inst.tiles[k + 1 - 1]?.getD ([], [])).2 ++
                          mpcpBot inst (js.map (fun i => i - 1))
                      rw [compileMPCPToPCP_tile_succ inst ht hk, Option.getD_some, hsub, hmk,
                        Option.getD_some, hun_append, unstar_rightStar, ih'.2]
              have hunm := hun_list (0 :: mid) hmid_lt
              change unstar (pcpTop (compileMPCPToPCP inst) (0 :: mid) ++ [0]) =
                unstar (pcpBot (compileMPCPToPCP inst) (0 :: mid)) at hun
              rw [hun_append, show unstar [0] = [] from rfl, List.append_nil, hunm.1, hunm.2] at hun
              refine Exists.intro ((0 :: mid).map (fun i => i - 1)) (And.intro rfl (And.intro ?_ hun))
              intro x hx
              match List.mem_map.mp hx with
              | Exists.intro j (And.intro hj hjeq) =>
                subst hjeq
                have hpos : 0 < inst.tiles.length := by rw [ht]; simp
                have := hmid_lt j hj; dsimp [cidx] at this; omega

end PNP.DAngeliRW24TagReductionCore
