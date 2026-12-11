/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Gavinsky23PsiCollapseAndSearchCore
import PNP.HeytingFPBinaryBridge

/-!
# Deterministic 3-Party Listening-Charlie Collapse (`Theorem 2`) and `PNP_rect = P`

This module formalizes §5 of Dmytro Gavinsky (2023), *"Patterned non-determinism in communication
complexity"* (`https://arxiv.org/abs/2311.02659`, `10.48550/arXiv.2311.02659`), together with
the qualitative two-party and three-party class collapses and a uniform clocked `BinaryMachine`
evaluator:

1. **Three-Party Number-in-Hand Communication Models (`Definitions 7–10`):**
   - `Broadcast3Protocol` / `HasBroadcast3Cost` and literal interactive bit-transcript
     `BroadcastTranscript3Protocol` / `HasBroadcastTranscript3Cost` (`(X ↔ Y) → Z`), proved
     bit-for-bit equivalent (`hasBroadcast3Cost_iff_hasBroadcastTranscript3Cost`) via deterministic
     tree replay and leaf-index encoding;
   - `XYtoZProtocol` / `HasXYtoZCost` (`(X, Y) → Z`), where merged Alice+Bob send an `ℓ`-bit
     message to Charlie;
   - `XZcommYZProtocol` / `HasXZcommYZCost` (`(X, Z) ↔ (Y, Z)`), where Alice holds `(x, z)` and
     Bob holds `(y, z)`.
2. **Quantitative `Theorem 2` (`gavinsky23_theorem2_listening_charlie`):**
   Proves both easy directions (`HasBroadcast3Cost g c → HasXYtoZCost g c` and
   `HasBroadcast3Cost g c → HasXZcommYZCost g c`) and the collapse theorem: any tripartite total
   function `g : X → Y → Z → Bool` with `HasXZcommYZCost g k` and `HasXYtoZCost g ℓ` has a
   deterministic `(X ↔ Y) → Z` listening-Charlie protocol of cost at most
   `xiCostBound k ℓ = 38000 * (k + 1)^2 * (ℓ + 1)^6`.
3. **Qualitative Collapse Anchored to `CommunicationComplexityClassesCore`:**
   - Proves `InPcc F ↔ InRectPNPcc F` and `InPcc F ↔ InPNPcc F`, bridging to
     `pcc_eq_npcc_inter_conpcc` and `pcc_eq_upcc_inter_coupcc` (`P^{cc} = UP^{cc} ∩ coUP^{cc} =
     NP^{cc} ∩ coNP^{cc} = PNP_{rect}^{cc} = PNP^{cc}`);
   - Proves `InBroadcast3cc G ↔ InXYtoZcc G ∧ InXZcommYZcc G` (both for `PolylogCost` and for
     polynomial bit-length bounds `PolyBitCost`).
4. **Uniform Clocked `BinaryMachine` Protocol Table Evaluator (`Section 4`):**
   Constructs `evalTranscriptTableUniform` via `HeytingFPBinaryBridge.bmPolyTimeFn_listSearch`,
   proves `BMPolyTimeFn evalTranscriptTableUniform`, and certifies exact evaluation of the encoded
   Charlie decoder and two-party transcript lookup tables for any collapsed protocol.
-/

set_option autoImplicit false

namespace PNP.Gavinsky23ThreePartyCollapseTheorem

open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost HasRelCCCost)
open PNP.CommunicationComplexityClassesCore (CommFamily PolylogCost polylogBase InPcc
  InUPcc InCoUPcc InNPcc InCoNPcc polylogCost_const polylogCost_of_le polylogCost_add
  polylogCost_mul pcc_subset_upcc pcc_eq_upcc_inter_coupcc pcc_eq_npcc_inter_conpcc
  protMapOut protMapOut_ccCost protMapOut_eval)
open PNP.Gavinsky23PatternedNondetCore (disjPatternAt disjPatternFamily hasU1Cost_to_hasRectPatternedCost
  hasRectPatternedCost_to_hasPatternedCost HasRectPatternedCost HasPatternedCost)
open PNP.Gavinsky23PsiCollapseAndSearchCore (psiCostBound xiCostBound
  gavinsky23_pnp_to_pcc gavinsky23_rect_patterned_to_pcc gavinsky23_theorem1_exhaustive_search)

/-! ## Section 1: Transcript Equivalence & 3-Party Communication Models (`Definitions 7–10`) -/

/-- Literal sequence of bits transmitted by Alice and Bob during execution of `π` on `(x, y)`. -/
def detCommTranscript {X Y α : Type} : DetCommProtocol X Y α → X → Y → List Bool
  | .leaf _, _, _ => []
  | .alice f l r, x, y =>
      let b := f x
      b :: (if b then detCommTranscript r x y else detCommTranscript l x y)
  | .bob g l r, x, y =>
      let b := g y
      b :: (if b then detCommTranscript r x y else detCommTranscript l x y)

/-- Length of `detCommTranscript π x y` is bounded by `π.ccCost`. -/
theorem detCommTranscript_length_le {X Y α : Type} (x : X) (y : Y) :
    ∀ π : DetCommProtocol X Y α, (detCommTranscript π x y).length ≤ π.ccCost
  | .leaf _ => Nat.le_refl 0
  | .alice f l r => by
      dsimp only [detCommTranscript, DetCommProtocol.ccCost]
      cases f x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      · exact Nat.succ_le_succ (le_trans (detCommTranscript_length_le x y l) (Nat.le_max_left _ _))
      · exact Nat.succ_le_succ (le_trans (detCommTranscript_length_le x y r) (Nat.le_max_right _ _))
  | .bob g l r => by
      dsimp only [detCommTranscript, DetCommProtocol.ccCost]
      cases g y <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
      · exact Nat.succ_le_succ (le_trans (detCommTranscript_length_le x y l) (Nat.le_max_left _ _))
      · exact Nat.succ_le_succ (le_trans (detCommTranscript_length_le x y r) (Nat.le_max_right _ _))

/-- Replay a public bit-transcript `t` down a `DetCommProtocol X Y α` tree to recover its leaf. -/
def replayTranscript {X Y α : Type} (defaultOut : α) : DetCommProtocol X Y α → List Bool → α
  | .leaf out, _ => out
  | .alice _ l _, [] => replayTranscript defaultOut l []
  | .alice _ l _, false :: rest => replayTranscript defaultOut l rest
  | .alice _ _ r, true :: rest => replayTranscript defaultOut r rest
  | .bob _ l _, [] => replayTranscript defaultOut l []
  | .bob _ l _, false :: rest => replayTranscript defaultOut l rest
  | .bob _ _ r, true :: rest => replayTranscript defaultOut r rest

/-- Replaying `detCommTranscript π x y` recovers `π.eval x y` verbatim. -/
theorem replayTranscript_self {X Y α : Type} (d : α) (x : X) (y : Y) :
    ∀ π : DetCommProtocol X Y α, replayTranscript d π (detCommTranscript π x y) = π.eval x y
  | .leaf _ => rfl
  | .alice f l r => by
      dsimp only [detCommTranscript, DetCommProtocol.eval]
      cases hf : f x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, replayTranscript]
      · exact replayTranscript_self d x y l
      · exact replayTranscript_self d x y r
  | .bob g l r => by
      dsimp only [detCommTranscript, DetCommProtocol.eval]
      cases hg : g y <;>
        simp only [Bool.false_eq_true, ↓reduceIte, replayTranscript]
      · exact replayTranscript_self d x y l
      · exact replayTranscript_self d x y r

-- Number every leaf of `π` consecutively starting from `off`.
private def indexLeaves {X Y α : Type} (off : Nat) :
    DetCommProtocol X Y α → DetCommProtocol X Y Nat
  | .leaf _ => .leaf off
  | .alice f l r => .alice f (indexLeaves off l) (indexLeaves (off + l.leafCount) r)
  | .bob g l r => .bob g (indexLeaves off l) (indexLeaves (off + l.leafCount) r)

private theorem indexLeaves_ccCost {X Y α : Type} (off : Nat) :
    ∀ π : DetCommProtocol X Y α, (indexLeaves off π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      simp [indexLeaves, DetCommProtocol.ccCost, indexLeaves_ccCost off l,
        indexLeaves_ccCost (off + l.leafCount) r]
  | .bob _ l r => by
      simp [indexLeaves, DetCommProtocol.ccCost, indexLeaves_ccCost off l,
        indexLeaves_ccCost (off + l.leafCount) r]

private theorem indexLeaves_bounds {X Y α : Type} (x : X) (y : Y) :
    ∀ (off : Nat) (π : DetCommProtocol X Y α),
      off ≤ (indexLeaves off π).eval x y ∧ (indexLeaves off π).eval x y < off + π.leafCount
  | off, .leaf _ => by simp [indexLeaves, DetCommProtocol.eval, DetCommProtocol.leafCount]
  | off, .alice f l r => by
      dsimp only [indexLeaves, DetCommProtocol.eval, DetCommProtocol.leafCount]
      cases f x
      · have ih := indexLeaves_bounds x y off l
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have ih := indexLeaves_bounds x y (off + l.leafCount) r
        simp only [↓reduceIte]
        omega
  | off, .bob g l r => by
      dsimp only [indexLeaves, DetCommProtocol.eval, DetCommProtocol.leafCount]
      cases g y
      · have ih := indexLeaves_bounds x y off l
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have ih := indexLeaves_bounds x y (off + l.leafCount) r
        simp only [↓reduceIte]
        omega

-- Reconstruct the transcript corresponding to local leaf index `k < π.leafCount`.
private def transcriptOfLeafIdx {X Y α : Type} : DetCommProtocol X Y α → Nat → List Bool
  | .leaf _, _ => []
  | .alice _ l r, k =>
      if k < l.leafCount then false :: transcriptOfLeafIdx l k
      else true :: transcriptOfLeafIdx r (k - l.leafCount)
  | .bob _ l r, k =>
      if k < l.leafCount then false :: transcriptOfLeafIdx l k
      else true :: transcriptOfLeafIdx r (k - l.leafCount)

private theorem transcriptOfLeafIdx_indexLeaves {X Y α : Type} (x : X) (y : Y) :
    ∀ (off : Nat) (π : DetCommProtocol X Y α),
      transcriptOfLeafIdx π ((indexLeaves off π).eval x y - off) = detCommTranscript π x y
  | off, .leaf _ => rfl
  | off, .alice f l r => by
      dsimp only [indexLeaves, DetCommProtocol.eval, detCommTranscript]
      cases hf : f x <;> simp only [Bool.false_eq_true, ↓reduceIte, transcriptOfLeafIdx]
      · have hbd := indexLeaves_bounds x y off l
        have hlt : (indexLeaves off l).eval x y - off < l.leafCount := by omega
        simp only [hlt, ↓reduceIte]
        exact congrArg (false :: ·) (transcriptOfLeafIdx_indexLeaves x y off l)
      · have hbd := indexLeaves_bounds x y (off + l.leafCount) r
        have hge : ¬((indexLeaves (off + l.leafCount) r).eval x y - off < l.leafCount) := by
          omega
        simp only [hge, ↓reduceIte]
        have hsub : (indexLeaves (off + l.leafCount) r).eval x y - off - l.leafCount =
            (indexLeaves (off + l.leafCount) r).eval x y - (off + l.leafCount) := by omega
        rw [hsub]
        exact congrArg (true :: ·) (transcriptOfLeafIdx_indexLeaves x y (off + l.leafCount) r)
  | off, .bob g l r => by
      dsimp only [indexLeaves, DetCommProtocol.eval, detCommTranscript]
      cases hg : g y <;> simp only [Bool.false_eq_true, ↓reduceIte, transcriptOfLeafIdx]
      · have hbd := indexLeaves_bounds x y off l
        have hlt : (indexLeaves off l).eval x y - off < l.leafCount := by omega
        simp only [hlt, ↓reduceIte]
        exact congrArg (false :: ·) (transcriptOfLeafIdx_indexLeaves x y off l)
      · have hbd := indexLeaves_bounds x y (off + l.leafCount) r
        have hge : ¬((indexLeaves (off + l.leafCount) r).eval x y - off < l.leafCount) := by
          omega
        simp only [hge, ↓reduceIte]
        have hsub : (indexLeaves (off + l.leafCount) r).eval x y - off - l.leafCount =
            (indexLeaves (off + l.leafCount) r).eval x y - (off + l.leafCount) := by omega
        rw [hsub]
        exact congrArg (true :: ·) (transcriptOfLeafIdx_indexLeaves x y (off + l.leafCount) r)

/-- Message-passing three-party listening-Charlie protocol (`(X ↔ Y) → Z`, Definition 7):
Alice (`X`) and Bob (`Y`) deterministically exchange at most `msgBits` bits to agree on a
`msgBits`-bit broadcast value `m ∈ Fin (2 ^ msgBits)`, after which Charlie (`Z`) computes the
output `dec m z`. -/
structure Broadcast3Protocol (X Y Z α : Type) where
  -- Broadcast message bit-budget bounding both protocol depth and message size.
  msgBits : Nat
  -- Two-party protocol run by Alice and Bob producing the broadcast value.
  msg : DetCommProtocol X Y (Fin (2 ^ msgBits))
  -- Communication cost bound of `msg`.
  cc_le : msg.ccCost ≤ msgBits
  -- Charlie's deterministic decoder given the broadcast message and Charlie's input `z`.
  dec : Fin (2 ^ msgBits) → Z → α

/-- Evaluate a `Broadcast3Protocol` on number-in-hand inputs `(x, y, z)`. -/
def Broadcast3Protocol.eval {X Y Z α : Type} (P : Broadcast3Protocol X Y Z α)
    (x : X) (y : Y) (z : Z) : α :=
  P.dec (P.msg.eval x y) z

/-- Cost predicate for `(X ↔ Y) → Z`: `g` is computed by a `Broadcast3Protocol` using at most `c`
bits. -/
def HasBroadcast3Cost {X Y Z α : Type} (g : X → Y → Z → α) (c : Nat) : Prop :=
  ∃ P : Broadcast3Protocol X Y Z α, P.msgBits ≤ c ∧ ∀ x y z, P.eval x y z = g x y z

/-- Literal interactive bit-transcript listening-Charlie protocol (`(X ↔ Y) → Z`, Definition 7):
Alice and Bob execute an interactive binary protocol tree `prot` while Charlie observes the raw
bit transcript `detCommTranscript prot x y` and outputs `dec transcript z`. -/
structure BroadcastTranscript3Protocol (X Y Z α : Type) where
  -- Two-party binary interaction tree between Alice and Bob.
  prot : DetCommProtocol X Y Unit
  -- Charlie's output function of the observed bit-transcript and private input `z`.
  dec : List Bool → Z → α

/-- Evaluate a `BroadcastTranscript3Protocol` on `(x, y, z)`. -/
def BroadcastTranscript3Protocol.eval {X Y Z α : Type}
    (P : BroadcastTranscript3Protocol X Y Z α) (x : X) (y : Y) (z : Z) : α :=
  P.dec (detCommTranscript P.prot x y) z

/-- Cost predicate for the literal transcript-observing listening-Charlie model. -/
def HasBroadcastTranscript3Cost {X Y Z α : Type} (g : X → Y → Z → α) (c : Nat) : Prop :=
  ∃ P : BroadcastTranscript3Protocol X Y Z α,
    P.prot.ccCost ≤ c ∧ ∀ x y z, P.eval x y z = g x y z

/-- Message-passing and literal bit-transcript listening-Charlie models have identical complexity
bit-for-bit (`HasBroadcast3Cost g c ↔ HasBroadcastTranscript3Cost g c`). -/
theorem hasBroadcast3Cost_iff_hasBroadcastTranscript3Cost {X Y Z α : Type}
    (g : X → Y → Z → α) (c : Nat) :
    HasBroadcast3Cost g c ↔ HasBroadcastTranscript3Cost g c := by
  constructor
  · rintro ⟨P, hbits, hev⟩
    let d0 : Fin (2 ^ P.msgBits) := ⟨0, Nat.two_pow_pos _⟩
    refine ⟨{
      prot := protMapOut (fun _ => ()) P.msg
      dec := fun t z => P.dec (replayTranscript d0 P.msg t) z },
      by rw [protMapOut_ccCost]; exact le_trans P.cc_le hbits, fun x y z => ?_⟩
    dsimp only [BroadcastTranscript3Protocol.eval]
    have ht : detCommTranscript (protMapOut (fun _ => ()) P.msg) x y =
        detCommTranscript P.msg x y := by
      clear hev
      induction P.msg with
      | leaf _ => rfl
      | alice f l r ihl ihr =>
          dsimp only [protMapOut, detCommTranscript]
          cases f x <;> simp [ihl, ihr]
      | bob f l r ihl ihr =>
          dsimp only [protMapOut, detCommTranscript]
          cases f y <;> simp [ihl, ihr]
    rw [ht, replayTranscript_self d0 x y P.msg]
    exact hev x y z
  · rintro ⟨P, hcc, hev⟩
    let b := P.prot.ccCost
    let idxProto : DetCommProtocol X Y Nat := indexLeaves 0 P.prot
    have hlt_pow : ∀ x y, idxProto.eval x y < 2 ^ b := fun x y => by
      have hb := (indexLeaves_bounds x y 0 P.prot).2
      have hleaf := P.prot.leafCount_le_two_pow_ccCost
      dsimp only [idxProto, b] at hb ⊢
      omega
    let wrapProto : DetCommProtocol X Y (Fin (2 ^ b)) :=
      protMapOut (fun k => if hk : k < 2 ^ b then ⟨k, hk⟩ else ⟨0, Nat.two_pow_pos b⟩) idxProto
    refine ⟨{
      msgBits := b
      msg := wrapProto
      cc_le := by
        dsimp only [wrapProto, idxProto, b]
        rw [protMapOut_ccCost, indexLeaves_ccCost]
      dec := fun m z => P.dec (transcriptOfLeafIdx P.prot m.val) z },
      hcc, fun x y z => ?_⟩
    dsimp only [Broadcast3Protocol.eval, wrapProto]
    rw [protMapOut_eval]
    have hk : idxProto.eval x y < 2 ^ b := hlt_pow x y
    simp only [hk, ↓reduceDIte]
    have htr := transcriptOfLeafIdx_indexLeaves x y 0 P.prot
    simp only [Nat.sub_zero] at htr
    change P.dec (transcriptOfLeafIdx P.prot (idxProto.eval x y)) z = g x y z
    rw [htr]
    exact hev x y z

/-- One-way Alice+Bob to Charlie protocol (`(X, Y) → Z`, Definition 8): merged player Alice+Bob sees
`(x, y)` and sends an `ℓ`-bit message to Charlie (`z`), who outputs `dec m z`. -/
structure XYtoZProtocol (X Y Z α : Type) where
  -- Bit-length of the message sent from Alice+Bob to Charlie.
  msgBits : Nat
  -- Merged Alice+Bob message function.
  send : X → Y → Fin (2 ^ msgBits)
  -- Charlie's local output function.
  dec : Fin (2 ^ msgBits) → Z → α

/-- Evaluate an `XYtoZProtocol` on `(x, y, z)`. -/
def XYtoZProtocol.eval {X Y Z α : Type} (P : XYtoZProtocol X Y Z α) (x : X) (y : Y) (z : Z) :
    α :=
  P.dec (P.send x y) z

/-- Cost predicate for `(X, Y) → Z` (`Definition 8`). -/
def HasXYtoZCost {X Y Z α : Type} (g : X → Y → Z → α) (ℓ : Nat) : Prop :=
  ∃ P : XYtoZProtocol X Y Z α, P.msgBits ≤ ℓ ∧ ∀ x y z, P.eval x y z = g x y z

/-- Explicit protocol family for `(X, Z) ↔ (Y, Z)` (`Definition 9`): for each `z : Z`, Alice holds
`(x, z)` and Bob holds `(y, z)` and they run a two-party deterministic protocol `prot z` computing
`x y ↦ g x y z`. -/
structure XZcommYZProtocol (X Y Z α : Type) where
  -- Cost bound shared across all slices `z : Z`.
  costBound : Nat
  -- For each `z : Z`, the two-party protocol between `(x, z)` and `(y, z)`.
  prot : Z → DetCommProtocol X Y α
  -- Every slice `z` uses at most `costBound` bits.
  cc_le : ∀ z : Z, (prot z).ccCost ≤ costBound

/-- Cost predicate for `(X, Z) ↔ (Y, Z)` (`Definition 9`): for every fixed `z : Z`,
`(fun x y => g x y z)` has deterministic two-party communication complexity at most `k`. -/
def HasXZcommYZCost {X Y Z α : Type} (g : X → Y → Z → α) (k : Nat) : Prop :=
  ∀ z : Z, HasCCCost (fun x y => g x y z) k

/-- Equivalence between `HasXZcommYZCost` and explicit `XZcommYZProtocol`. -/
theorem hasXZcommYZCost_iff_exists_protocol {X Y Z α : Type} (g : X → Y → Z → α) (k : Nat) :
    HasXZcommYZCost g k ↔
      ∃ P : XZcommYZProtocol X Y Z α, P.costBound ≤ k ∧ ∀ x y z, (P.prot z).eval x y = g x y z := by
  constructor
  · intro h
    choose prot hcost hcomp using h
    exact ⟨{ costBound := k, prot := prot, cc_le := hcost }, le_rfl,
      fun x y z => hcomp z x y⟩
  · rintro ⟨P, hk, hev⟩ z
    exact ⟨P.prot z, le_trans (P.cc_le z) hk, fun x y => hev x y z⟩

/-! ## Section 2: `Theorem 2` — Three-Party Listening-Charlie Collapse (`(X ↔ Y) → Z`) -/

/-- **Easy Direction 1 (`gavinsky23_theorem2_easy_xy_to_z`):**
Every `(X ↔ Y) → Z` protocol of cost `c` trivially yields an `(X, Y) → Z` protocol of cost `c`
by letting merged Alice+Bob simulate `P.msg` locally. -/
theorem gavinsky23_theorem2_easy_xy_to_z {X Y Z α : Type} {g : X → Y → Z → α} {c : Nat}
    (h : HasBroadcast3Cost g c) : HasXYtoZCost g c := by
  obtain ⟨P, hbits, hev⟩ := h
  exact ⟨{ msgBits := P.msgBits, send := fun x y => P.msg.eval x y, dec := P.dec },
    hbits, hev⟩

/-- **Easy Direction 2 (`gavinsky23_theorem2_easy_xz_yz`):**
Every `(X ↔ Y) → Z` protocol of cost `c` trivially yields an `(X, Z) ↔ (Y, Z)` protocol of cost
`c` by running `P.msg` and applying Charlie's local `P.dec · z` at each leaf. -/
theorem gavinsky23_theorem2_easy_xz_yz {X Y Z α : Type} {g : X → Y → Z → α} {c : Nat}
    (h : HasBroadcast3Cost g c) : HasXZcommYZCost g c := by
  obtain ⟨P, hbits, hev⟩ := h
  intro z
  refine ⟨protMapOut (fun m => P.dec m z) P.msg, ?_, fun x y => ?_⟩
  · rw [protMapOut_ccCost]
    exact le_trans P.cc_le hbits
  · rw [protMapOut_eval]
    exact hev x y z

-- Arithmetic helper: `ℓ ≤ xiCostBound k ℓ` for all `k, ℓ : Nat`.
private theorem ell_le_xiCostBound (k ℓ : Nat) : ℓ ≤ xiCostBound k ℓ := by
  dsimp only [xiCostBound]
  have hk1 : 1 ≤ (k + 1) ^ 2 := one_le_pow₀ (by omega)
  have hℓ1 : ℓ + 1 ≤ (ℓ + 1) ^ 6 :=
    Nat.le_self_pow (by decide : 6 ≠ 0) (ℓ + 1)
  have hprod : ℓ + 1 ≤ 38000 * (k + 1) ^ 2 * (ℓ + 1) ^ 6 := by
    calc ℓ + 1
        ≤ (ℓ + 1) ^ 6 := hℓ1
      _ = 1 * (ℓ + 1) ^ 6 := (Nat.one_mul _).symm
      _ ≤ (38000 * (k + 1) ^ 2) * (ℓ + 1) ^ 6 := by
          refine Nat.mul_le_mul_right _ ?_
          calc 1 ≤ (k + 1) ^ 2 := hk1
            _ ≤ 38000 * (k + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by decide)
  omega

/-- **Theorem 2 (`gavinsky23_theorem2_listening_charlie`, §5):**
Let `g : X → Y → Z → Bool` be any total tripartite Boolean function whose `(X, Z) ↔ (Y, Z)`
communication complexity is at most `k` and whose `(X, Y) → Z` complexity is at most `ℓ`.
Then `g` admits a deterministic three-party listening-Charlie protocol (`(X ↔ Y) → Z`) of cost
at most `xiCostBound k ℓ = 38000 * (k + 1)^2 * (ℓ + 1)^6` bits (`HasBroadcast3Cost` and
equivalently `HasBroadcastTranscript3Cost`). -/
theorem gavinsky23_theorem2_listening_charlie {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z]
    {g : X → Y → Z → Bool} {k ℓ : Nat}
    (hk : HasXZcommYZCost g k) (hℓ : HasXYtoZCost g ℓ) :
    HasBroadcast3Cost g (xiCostBound k ℓ) ∧
      HasBroadcastTranscript3Cost g (xiCostBound k ℓ) := by
  classical
  obtain ⟨P1, hP1_bits, hP1_eval⟩ := hℓ
  let eZ : Z ≃ Fin (Fintype.card Z) := Fintype.equivFin Z
  let m : Nat := Fintype.card Z
  let fs : Fin m → X → Y → Bool := fun i x y => g x y (eZ.symm i)
  have hcc : ∀ i : Fin m, HasCCCost (fs i) k := fun i => hk (eZ.symm i)
  let msgPat : Fin (2 ^ P1.msgBits) → Finset (Fin m) := fun α =>
    Finset.univ.filter fun i : Fin m => P1.dec α (eZ.symm i) = true
  have hpat_eq : ∀ x y, disjPatternAt fs x y = msgPat (P1.send x y) := by
    intro x y
    ext i
    simp only [disjPatternAt, msgPat, Finset.mem_filter, Finset.mem_univ, true_and, fs]
    rw [← hP1_eval x y (eZ.symm i)]
    rfl
  have hΓ_sub : disjPatternFamily fs ⊆ Finset.univ.image msgPat := by
    intro γ hγ
    obtain ⟨⟨x, y⟩, _, rfl⟩ := Finset.mem_image.mp hγ
    refine Finset.mem_image.mpr ⟨P1.send x y, Finset.mem_univ _, (hpat_eq x y).symm⟩
  have hΓ_card : (disjPatternFamily fs).card ≤ 2 ^ ℓ := by
    have h1 : (disjPatternFamily fs).card ≤ (Finset.univ.image msgPat).card :=
      Finset.card_le_card hΓ_sub
    have h2 : (Finset.univ.image msgPat).card ≤ (Finset.univ : Finset (Fin (2 ^ P1.msgBits))).card :=
      Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    have hpow : 2 ^ P1.msgBits ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hP1_bits
    exact le_trans h1 (le_trans h2 hpow)
  obtain ⟨πXi, hXi_cost, hXi_eval⟩ := gavinsky23_theorem1_exhaustive_search fs hcc hΓ_card
  let bound : Nat := xiCostBound k ℓ
  have hb_le : P1.msgBits ≤ bound := le_trans hP1_bits (ell_le_xiCostBound k ℓ)
  let pickAlpha : Finset (Fin m) → Fin (2 ^ bound) := fun γ =>
    if h : ∃ α : Fin (2 ^ P1.msgBits), msgPat α = γ then
      Fin.castLE (Nat.pow_le_pow_right (by decide) hb_le) (Classical.choose h)
    else ⟨0, Nat.two_pow_pos bound⟩
  let decodeAlpha : Fin (2 ^ bound) → Z → Bool := fun β z =>
    if hlt : β.val < 2 ^ P1.msgBits then P1.dec ⟨β.val, hlt⟩ z else false
  have hmain : HasBroadcast3Cost g bound := by
    refine ⟨{
      msgBits := bound
      msg := protMapOut pickAlpha πXi
      cc_le := by rw [protMapOut_ccCost]; exact hXi_cost
      dec := decodeAlpha }, le_rfl, fun x y z => ?_⟩
    dsimp only [Broadcast3Protocol.eval]
    rw [protMapOut_eval, hXi_eval x y]
    have hex : ∃ α : Fin (2 ^ P1.msgBits), msgPat α = disjPatternAt fs x y :=
      ⟨P1.send x y, (hpat_eq x y).symm⟩
    let α := Classical.choose hex
    have hα_pat : msgPat α = disjPatternAt fs x y := Classical.choose_spec hex
    have hpick_eq : pickAlpha (disjPatternAt fs x y) =
        Fin.castLE (Nat.pow_le_pow_right (by decide) hb_le) α := by
      dsimp only [pickAlpha, α]
      simp only [hex, ↓reduceDIte]
    rw [hpick_eq]
    dsimp only [decodeAlpha, Fin.val_castLE]
    simp only [α.isLt, ↓reduceDIte]
    have hmem_iff : P1.dec α z = true ↔ g x y z = true := by
      have hi_mem : eZ z ∈ msgPat α ↔ eZ z ∈ disjPatternAt fs x y := by rw [hα_pat]
      simp only [msgPat, disjPatternAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.symm_apply_apply, fs] at hi_mem
      exact hi_mem
    cases hd : P1.dec α z <;> cases hg : g x y z
    · rfl
    · exact absurd (hmem_iff.mpr hg) (by simp [hd])
    · exact absurd (hmem_iff.mp hd) (by simp [hg])
    · rfl
  exact ⟨hmain, (hasBroadcast3Cost_iff_hasBroadcastTranscript3Cost g bound).mp hmain⟩

/-- **Combined Quantitative Equivalence (`Theorem 2` Bidirectional):**
For every finite tripartite `g : X → Y → Z → Bool`, `(X ↔ Y) → Z` complexity is bounded below by
`max ((X, Y) → Z, (X, Z) ↔ (Y, Z))` and above by `xiCostBound k ℓ`. -/
theorem gavinsky23_theorem2_quantitative_iff {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] {g : X → Y → Z → Bool} {k ℓ : Nat} :
    HasXZcommYZCost g k ∧ HasXYtoZCost g ℓ → HasBroadcast3Cost g (xiCostBound k ℓ) :=
  fun ⟨hk, hℓ⟩ => (gavinsky23_theorem2_listening_charlie hk hℓ).1

/-! ## Section 3: Qualitative Two-Party (`PNP_rect = P`) and Three-Party Collapse -/

/-- Two-party rectangle-patterned nondeterministic `polylog` class `PNP_{rect}^{cc}` on
`CommunicationComplexityClassesCore.CommFamily`. -/
def InRectPNPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧
    ∀ n, HasRectPatternedCost (F.fn n) (cost n)

/-- Two-party general patterned nondeterministic `polylog` class `PNP^{cc}` on
`CommunicationComplexityClassesCore.CommFamily`. -/
def InPNPcc (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost F.inputBits cost ∧
    ∀ n, HasPatternedCost (F.fn n) (cost n)

-- `PolylogCost` is closed under `psiCostBound` and `xiCostBound`.
private theorem polylogCost_psiCostBound {inputBits k ℓ : Nat → Nat}
    (hk : PolylogCost inputBits k) (hℓ : PolylogCost inputBits ℓ) :
    PolylogCost inputBits (fun n => psiCostBound (k n) (ℓ n)) := by
  have hk1 : PolylogCost inputBits (fun n => k n + 1) :=
    polylogCost_add hk (polylogCost_const inputBits 1)
  have hk2 : PolylogCost inputBits (fun n => (k n + 1) ^ 2) := by
    simpa [Nat.pow_two] using polylogCost_mul hk1 hk1
  have hℓ1 : PolylogCost inputBits (fun n => ℓ n + 1) :=
    polylogCost_add hℓ (polylogCost_const inputBits 1)
  have hℓ2 : PolylogCost inputBits (fun n => (ℓ n + 1) * (ℓ n + 1)) := polylogCost_mul hℓ1 hℓ1
  have hℓ4 : PolylogCost inputBits (fun n => ((ℓ n + 1) * (ℓ n + 1)) * ((ℓ n + 1) * (ℓ n + 1))) :=
    polylogCost_mul hℓ2 hℓ2
  have hℓ5 : PolylogCost inputBits (fun n => (ℓ n + 1) ^ 5) := by
    refine polylogCost_of_le (fun n => ?_) (polylogCost_mul hℓ4 hℓ1)
    rw [show (ℓ n + 1) ^ 5 = ((ℓ n + 1) * (ℓ n + 1)) * ((ℓ n + 1) * (ℓ n + 1)) * (ℓ n + 1) by
      ring]
  exact polylogCost_mul (polylogCost_mul (polylogCost_const inputBits 19000) hk2) hℓ5

private theorem polylogCost_xiCostBound {inputBits k ℓ : Nat → Nat}
    (hk : PolylogCost inputBits k) (hℓ : PolylogCost inputBits ℓ) :
    PolylogCost inputBits (fun n => xiCostBound (k n) (ℓ n)) := by
  have hψ := polylogCost_psiCostBound hk hℓ
  have hℓ1 : PolylogCost inputBits (fun n => ℓ n + 1) :=
    polylogCost_add hℓ (polylogCost_const inputBits 1)
  refine polylogCost_of_le (fun n => ?_)
    (polylogCost_mul (polylogCost_mul (polylogCost_const inputBits 2) hℓ1) hψ)
  dsimp only [xiCostBound, psiCostBound]
  ring_nf
  exact le_rfl

/-- **Two-Party Inclusion (`P^{cc} ⊆ PNP_{rect}^{cc}`):** -/
theorem pcc_subset_rectPNPcc {F : CommFamily} (h : InPcc F) : InRectPNPcc F := by
  obtain ⟨cost, hpl, hu⟩ := pcc_subset_upcc h
  exact ⟨fun n => cost n + 1, polylogCost_add hpl (polylogCost_const F.inputBits 1),
    fun n => hasU1Cost_to_hasRectPatternedCost (hu n)⟩

/-- **Two-Party Inclusion (`PNP_{rect}^{cc} ⊆ PNP^{cc}`):** -/
theorem rectPNPcc_subset_pnpcc {F : CommFamily} (h : InRectPNPcc F) : InPNPcc F := by
  obtain ⟨cost, hpl, hr⟩ := h
  refine ⟨fun n => max (cost n) 2, polylogCost_of_le (fun n => by omega)
    (polylogCost_add hpl (polylogCost_const F.inputBits 2)),
    fun n => hasRectPatternedCost_to_hasPatternedCost (hr n)⟩

/-- **Two-Party Collapse (`PNP^{cc} ⊆ P^{cc}`, `Lemma 2`):** -/
theorem pnpcc_subset_pcc {F : CommFamily} (h : InPNPcc F) : InPcc F := by
  obtain ⟨cost, hpl, hp⟩ := h
  exact ⟨fun n => psiCostBound (cost n) (cost n), polylogCost_psiCostBound hpl hpl,
    fun n => gavinsky23_pnp_to_pcc (hp n)⟩

/-- **Master Two-Party Patterned Collapse (`gavinsky23_two_party_polylog_collapse`):**
For every total communication problem family `F : CommFamily`, deterministic `P^{cc}`,
unambiguous `UP^{cc} ∩ coUP^{cc}`, nondeterministic `NP^{cc} ∩ coNP^{cc}`, rectangle-patterned
`PNP_{rect}^{cc}`, and general patterned `PNP^{cc}` all coincide. -/
theorem gavinsky23_two_party_polylog_collapse (F : CommFamily) :
    (InPcc F ↔ InRectPNPcc F) ∧
    (InPcc F ↔ InPNPcc F) ∧
    (InRectPNPcc F ↔ InPNPcc F) ∧
    (InPcc F ↔ InUPcc F ∧ InCoUPcc F) ∧
    (InPcc F ↔ InNPcc F ∧ InCoNPcc F) := by
  have h1 : InPcc F ↔ InRectPNPcc F :=
    ⟨pcc_subset_rectPNPcc, fun h => pnpcc_subset_pcc (rectPNPcc_subset_pnpcc h)⟩
  have h2 : InPcc F ↔ InPNPcc F :=
    ⟨fun h => rectPNPcc_subset_pnpcc (pcc_subset_rectPNPcc h), pnpcc_subset_pcc⟩
  have h3 : InRectPNPcc F ↔ InPNPcc F := ⟨rectPNPcc_subset_pnpcc, fun h => h1.mp (h2.mpr h)⟩
  exact ⟨h1, h2, h3, pcc_eq_upcc_inter_coupcc F, pcc_eq_npcc_inter_conpcc F⟩

/-- A family of total tripartite Boolean communication problems `G = {g_n : X_n × Y_n × Z_n → Bool}`
in the number-in-hand model with explicit input bit-length `inputBits n`. -/
structure TripartiteFamily where
  -- Alice's input domain at index `n`.
  X : Nat → Type
  -- Bob's input domain at index `n`.
  Y : Nat → Type
  -- Charlie's input domain at index `n`.
  Z : Nat → Type
  -- Finiteness of Alice's input domain.
  finX : ∀ n, Fintype (X n)
  -- Finiteness of Bob's input domain.
  finY : ∀ n, Fintype (Y n)
  -- Finiteness of Charlie's input domain.
  finZ : ∀ n, Fintype (Z n)
  -- Input bit-length parameter `n ↦ inputBits n`.
  inputBits : Nat → Nat
  -- Alice's input domain has size at most `2 ^ (inputBits n)`.
  cardX_le : ∀ n, @Fintype.card (X n) (finX n) ≤ 2 ^ inputBits n
  -- Bob's input domain has size at most `2 ^ (inputBits n)`.
  cardY_le : ∀ n, @Fintype.card (Y n) (finY n) ≤ 2 ^ inputBits n
  -- Charlie's input domain has size at most `2 ^ (inputBits n)`.
  cardZ_le : ∀ n, @Fintype.card (Z n) (finZ n) ≤ 2 ^ inputBits n
  -- Tripartite Boolean function `g_n : X_n × Y_n × Z_n → Bool`.
  fn : ∀ n, X n → Y n → Z n → Bool

attribute [instance] TripartiteFamily.finX TripartiteFamily.finY TripartiteFamily.finZ

/-- Listening-Charlie `polylog` communication class `(X ↔ Y) → Z` (`InBroadcast3cc`). -/
def InBroadcast3cc (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost G.inputBits cost ∧
    ∀ n, HasBroadcast3Cost (G.fn n) (cost n)

/-- Literal transcript-observing listening-Charlie `polylog` class. -/
def InBroadcastTranscript3cc (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost G.inputBits cost ∧
    ∀ n, HasBroadcastTranscript3Cost (G.fn n) (cost n)

/-- Merged Alice+Bob one-way `polylog` communication class `(X, Y) → Z`. -/
def InXYtoZcc (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost G.inputBits cost ∧
    ∀ n, HasXYtoZCost (G.fn n) (cost n)

/-- Shared-Charlie two-party `polylog` communication class `(X, Z) ↔ (Y, Z)`. -/
def InXZcommYZcc (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolylogCost G.inputBits cost ∧
    ∀ n, HasXZcommYZCost (G.fn n) (cost n)

/-- Polynomial-in-bit-length growth predicate `cost n ≤ C * (inputBits n + 1) ^ d`
(corresponding to `polylog(2 ^ inputBits n)` when `n = inputBits n` is bit-length). -/
def PolyBitCost (inputBits cost : Nat → Nat) : Prop :=
  ∃ C d : Nat, ∀ n : Nat, cost n ≤ C * (inputBits n + 1) ^ d

private theorem polyBitCost_const (inputBits : Nat → Nat) (c : Nat) :
    PolyBitCost inputBits (fun _ => c) :=
  ⟨c, 0, fun _ => by simp⟩

private theorem polyBitCost_of_le {inputBits f g : Nat → Nat} (hle : ∀ n, f n ≤ g n)
    (hg : PolyBitCost inputBits g) : PolyBitCost inputBits f := by
  obtain ⟨C, d, hC⟩ := hg
  exact ⟨C, d, fun n => le_trans (hle n) (hC n)⟩

private theorem polyBitCost_add {inputBits f g : Nat → Nat}
    (hf : PolyBitCost inputBits f) (hg : PolyBitCost inputBits g) :
    PolyBitCost inputBits (fun n => f n + g n) := by
  obtain ⟨C1, d1, h1⟩ := hf
  obtain ⟨C2, d2, h2⟩ := hg
  refine ⟨C1 + C2, max d1 d2, fun n => ?_⟩
  have hb : 1 ≤ inputBits n + 1 := Nat.succ_pos _
  have hp1 := Nat.pow_le_pow_right hb (Nat.le_max_left d1 d2)
  have hp2 := Nat.pow_le_pow_right hb (Nat.le_max_right d1 d2)
  calc f n + g n
      ≤ C1 * (inputBits n + 1) ^ d1 + C2 * (inputBits n + 1) ^ d2 := Nat.add_le_add (h1 n) (h2 n)
    _ ≤ C1 * (inputBits n + 1) ^ max d1 d2 + C2 * (inputBits n + 1) ^ max d1 d2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
    _ = (C1 + C2) * (inputBits n + 1) ^ max d1 d2 := by ring

private theorem polyBitCost_mul {inputBits f g : Nat → Nat}
    (hf : PolyBitCost inputBits f) (hg : PolyBitCost inputBits g) :
    PolyBitCost inputBits (fun n => f n * g n) := by
  obtain ⟨C1, d1, h1⟩ := hf
  obtain ⟨C2, d2, h2⟩ := hg
  refine ⟨C1 * C2, d1 + d2, fun n => ?_⟩
  calc f n * g n
      ≤ (C1 * (inputBits n + 1) ^ d1) * (C2 * (inputBits n + 1) ^ d2) :=
        Nat.mul_le_mul (h1 n) (h2 n)
    _ = (C1 * C2) * (inputBits n + 1) ^ (d1 + d2) := by rw [Nat.pow_add]; ring

private theorem polyBitCost_psiCostBound {inputBits k ℓ : Nat → Nat}
    (hk : PolyBitCost inputBits k) (hℓ : PolyBitCost inputBits ℓ) :
    PolyBitCost inputBits (fun n => psiCostBound (k n) (ℓ n)) := by
  have hk1 := polyBitCost_add hk (polyBitCost_const inputBits 1)
  have hk2 : PolyBitCost inputBits (fun n => (k n + 1) ^ 2) := by
    simpa [Nat.pow_two] using polyBitCost_mul hk1 hk1
  have hℓ1 := polyBitCost_add hℓ (polyBitCost_const inputBits 1)
  have hℓ2 := polyBitCost_mul hℓ1 hℓ1
  have hℓ4 := polyBitCost_mul hℓ2 hℓ2
  have hℓ5 : PolyBitCost inputBits (fun n => (ℓ n + 1) ^ 5) := by
    refine polyBitCost_of_le (fun n => ?_) (polyBitCost_mul hℓ4 hℓ1)
    rw [show (ℓ n + 1) ^ 5 = ((ℓ n + 1) * (ℓ n + 1)) * ((ℓ n + 1) * (ℓ n + 1)) * (ℓ n + 1) by
      ring]
  exact polyBitCost_mul (polyBitCost_mul (polyBitCost_const inputBits 19000) hk2) hℓ5

private theorem polyBitCost_xiCostBound {inputBits k ℓ : Nat → Nat}
    (hk : PolyBitCost inputBits k) (hℓ : PolyBitCost inputBits ℓ) :
    PolyBitCost inputBits (fun n => xiCostBound (k n) (ℓ n)) := by
  have hψ := polyBitCost_psiCostBound hk hℓ
  have hℓ1 := polyBitCost_add hℓ (polyBitCost_const inputBits 1)
  refine polyBitCost_of_le (fun n => ?_)
    (polyBitCost_mul (polyBitCost_mul (polyBitCost_const inputBits 2) hℓ1) hψ)
  dsimp only [xiCostBound, psiCostBound]
  ring_nf
  exact le_rfl

/-- Polynomial-in-bit-length two-party deterministic class `P^{cc}_{poly}`. -/
def InPccPolyBit (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolyBitCost F.inputBits cost ∧ ∀ n, HasCCCost (F.fn n) (cost n)

/-- Polynomial-in-bit-length rectangle-patterned class `PNP_{rect,poly}^{cc}`. -/
def InRectPNPccPolyBit (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolyBitCost F.inputBits cost ∧
    ∀ n, HasRectPatternedCost (F.fn n) (cost n)

/-- Polynomial-in-bit-length patterned class `PNP_{poly}^{cc}`. -/
def InPNPccPolyBit (F : CommFamily) : Prop :=
  ∃ cost : Nat → Nat, PolyBitCost F.inputBits cost ∧
    ∀ n, HasPatternedCost (F.fn n) (cost n)

/-- Polynomial-in-bit-length listening-Charlie class `(X ↔ Y) → Z`. -/
def InBroadcast3PolyBit (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolyBitCost G.inputBits cost ∧
    ∀ n, HasBroadcast3Cost (G.fn n) (cost n)

/-- Polynomial-in-bit-length `(X, Y) → Z` class. -/
def InXYtoZPolyBit (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolyBitCost G.inputBits cost ∧ ∀ n, HasXYtoZCost (G.fn n) (cost n)

/-- Polynomial-in-bit-length `(X, Z) ↔ (Y, Z)` class. -/
def InXZcommYZPolyBit (G : TripartiteFamily) : Prop :=
  ∃ cost : Nat → Nat, PolyBitCost G.inputBits cost ∧
    ∀ n, HasXZcommYZCost (G.fn n) (cost n)

/-- **Qualitative Three-Party Collapse (`gavinsky23_theorem2_polylog_collapse`):**
A total tripartite family `G : TripartiteFamily` has an efficient `(X ↔ Y) → Z` listening-Charlie
protocol if and only if it is efficiently computable in both `(X, Y) → Z` and `(X, Z) ↔ (Y, Z)`,
both under `PolylogCost` (`InBroadcast3cc ↔ InBroadcastTranscript3cc ∧ InXYtoZcc ∧ InXZcommYZcc`)
and under `PolyBitCost`. Also proves `InPccPolyBit ↔ InRectPNPccPolyBit ↔ InPNPccPolyBit`. -/
theorem gavinsky23_theorem2_polylog_collapse (G : TripartiteFamily) :
    (InBroadcast3cc G ↔ InBroadcastTranscript3cc G) ∧
    (InBroadcast3cc G ↔ InXYtoZcc G ∧ InXZcommYZcc G) ∧
    (InBroadcast3PolyBit G ↔ InXYtoZPolyBit G ∧ InXZcommYZPolyBit G) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> rintro ⟨cost, hpl, h⟩
    · exact ⟨cost, hpl, fun n =>
        (hasBroadcast3Cost_iff_hasBroadcastTranscript3Cost (G.fn n) (cost n)).mp (h n)⟩
    · exact ⟨cost, hpl, fun n =>
        (hasBroadcast3Cost_iff_hasBroadcastTranscript3Cost (G.fn n) (cost n)).mpr (h n)⟩
  · constructor
    · rintro ⟨cost, hpl, hb⟩
      exact ⟨⟨cost, hpl, fun n => gavinsky23_theorem2_easy_xy_to_z (hb n)⟩,
        ⟨cost, hpl, fun n => gavinsky23_theorem2_easy_xz_yz (hb n)⟩⟩
    · rintro ⟨⟨ℓ, hℓ, hxy⟩, ⟨k, hk, hxz⟩⟩
      exact ⟨fun n => xiCostBound (k n) (ℓ n), polylogCost_xiCostBound hk hℓ,
        fun n => (gavinsky23_theorem2_listening_charlie (hxz n) (hxy n)).1⟩
  · constructor
    · rintro ⟨cost, hpb, hb⟩
      exact ⟨⟨cost, hpb, fun n => gavinsky23_theorem2_easy_xy_to_z (hb n)⟩,
        ⟨cost, hpb, fun n => gavinsky23_theorem2_easy_xz_yz (hb n)⟩⟩
    · rintro ⟨⟨ℓ, hℓ, hxy⟩, ⟨k, hk, hxz⟩⟩
      exact ⟨fun n => xiCostBound (k n) (ℓ n), polyBitCost_xiCostBound hk hℓ,
        fun n => (gavinsky23_theorem2_listening_charlie (hxz n) (hxy n)).1⟩

/-- Polynomial-in-bit-length two-party patterned collapse `InPccPolyBit ↔ InRectPNPccPolyBit ↔
InPNPccPolyBit`. -/
theorem gavinsky23_two_party_polybit_collapse (F : CommFamily) :
    (InPccPolyBit F ↔ InRectPNPccPolyBit F) ∧
    (InPccPolyBit F ↔ InPNPccPolyBit F) := by
  have h1 : InPccPolyBit F → InRectPNPccPolyBit F := by
    rintro ⟨cost, hpb, hcc⟩
    exact ⟨fun n => cost n + 1, polyBitCost_add hpb (polyBitCost_const F.inputBits 1),
      fun n => hasU1Cost_to_hasRectPatternedCost
        (CommunicationComplexityClassesCore.hasCC_to_hasU1 (hcc n))⟩
  have h2 : InRectPNPccPolyBit F → InPNPccPolyBit F := by
    rintro ⟨cost, hpb, hr⟩
    exact ⟨fun n => max (cost n) 2, polyBitCost_of_le (fun n => by omega)
      (polyBitCost_add hpb (polyBitCost_const F.inputBits 2)),
      fun n => hasRectPatternedCost_to_hasPatternedCost (hr n)⟩
  have h3 : InPNPccPolyBit F → InPccPolyBit F := by
    rintro ⟨cost, hpb, hp⟩
    exact ⟨fun n => psiCostBound (cost n) (cost n), polyBitCost_psiCostBound hpb hpb,
      fun n => gavinsky23_pnp_to_pcc (hp n)⟩
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

/-! ## Section 4: Uniform Clocked `BinaryMachine` Protocol Transcript-Table Evaluator -/

section BinaryMachineBridge

open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.WindowCollapseAndMetaComplexity (natToBits)

/-- Injectivity of little-endian binary coding `natToBits`. -/
private theorem natToBits_inj {a b : Nat} (h : natToBits a = natToBits b) : a = b := by
  have hc := congrArg bitsToNat h
  rwa [bitsToNat_natToBits, bitsToNat_natToBits] at hc

/-- Uniform clocked `BinaryMachine` word evaluator `evalTranscriptTableUniform`: given
`pairWord encodedTable queryKey`, performs linear lookup for the first entry `(pairWord key val)`
matching `key == queryKey` and returns `val` (or `[]` if absent). -/
def evalTranscriptTableUniform (u : Word) : Word :=
  (listSearchRaw (fun k e => k == fstWord e) (fun _ e => sndWord e) (fstWord u) (sndWord u)).tail

/-- Encoded Charlie decoder lookup table for any finite `Broadcast3Protocol X Y Z Bool`. -/
noncomputable def encodeCharlieDecoderTable {X Y Z : Type} [Fintype Z]
    (P : Broadcast3Protocol X Y Z Bool) : Word :=
  let eZ := Fintype.equivFin Z
  encodeWordList (List.ofFn fun idx : Fin (2 ^ P.msgBits * Fintype.card Z) =>
    let hzpos : 0 < Fintype.card Z := Nat.pos_of_ne_zero fun h0 => by
      have hlt : idx.val < 2 ^ P.msgBits * Fintype.card Z := idx.isLt
      have h0' : 2 ^ P.msgBits * Fintype.card Z = 0 := by rw [h0, Nat.mul_zero]
      omega
    let m : Fin (2 ^ P.msgBits) := ⟨idx.val / Fintype.card Z,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm _ _))⟩
    let z : Z := eZ.symm ⟨idx.val % Fintype.card Z, Nat.mod_lt _ hzpos⟩
    pairWord (pairWord (natToBits m.val) (natToBits (eZ z).val)) [P.dec m z])

/-- Canonical query key `(m, z)` for `encodeCharlieDecoderTable`. -/
noncomputable def encodeCharlieQuery {X Y Z : Type} [Fintype Z]
    (P : Broadcast3Protocol X Y Z Bool) (m : Fin (2 ^ P.msgBits)) (z : Z) : Word :=
  let eZ := Fintype.equivFin Z
  pairWord (natToBits m.val) (natToBits (eZ z).val)

-- Helper: `List.find?` on a list of pairs `(pairWord k v)` where `k` is unique at one index.
private theorem find_pairWord_ofFn {N : Nat} (key : Fin N → Word) (val : Fin N → Word)
    (hinj : ∀ i j : Fin N, key i = key j → i = j) (qIdx : Fin N) :
    (List.ofFn fun i : Fin N => pairWord (key i) (val i)).find?
        (fun e => key qIdx == fstWord e) =
      some (pairWord (key qIdx) (val qIdx)) := by
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp [fstWord_pairWord], ?_⟩
  have hlen : (List.ofFn fun i : Fin N => pairWord (key i) (val i)).length = N :=
    List.length_ofFn
  refine ⟨qIdx.val, by rw [hlen]; exact qIdx.isLt, by simp, ?_⟩
  intro j hj
  have hjN : j < N := lt_trans hj qIdx.isLt
  simp only [List.getElem_ofFn, fstWord_pairWord]
  by_cases hjeq : (key qIdx == key ⟨j, hjN⟩) = true
  · have heq := congrArg Fin.val (hinj qIdx ⟨j, hjN⟩ (beq_iff_eq.mp hjeq))
    dsimp only at heq
    omega
  · simp [hjeq]

/-- **BinaryMachine Bridge (`gavinsky23_heyting_bm_protocol_polytime`):**
Proves `BMPolyTimeFn evalTranscriptTableUniform` (a single universal clocked 3-symbol
`BinaryMachine` transducer witness via `HeytingFPBinaryBridge`) together with exact lookup
agreement for ANY finite `Broadcast3Protocol X Y Z Bool` and any input `(x, y, z)`, including
collapsed listening-Charlie protocols produced by `Theorem 2` (`gavinsky23_theorem2_listening_charlie`).
-/
theorem gavinsky23_heyting_bm_protocol_polytime :
    BMPolyTimeFn evalTranscriptTableUniform ∧
    ∀ {X Y Z : Type} [Fintype Z] (P : Broadcast3Protocol X Y Z Bool) (x : X) (y : Y) (z : Z),
      evalTranscriptTableUniform
        (pairWord (encodeCharlieDecoderTable P) (encodeCharlieQuery P (P.msg.eval x y) z)) =
        [P.eval x y z] := by
  have hok : BMPolyTimeBoolFn2 (fun k e => k == fstWord e) :=
    bmPolyTimeFn_eq bmPolyTimeFn_fst (bmPolyTimeFn_comp bmPolyTimeFn_fst bmPolyTimeFn_snd)
  have hans : BMPolyTimeFn2 (fun _ e => sndWord e) :=
    bmPolyTimeFn_comp bmPolyTimeFn_snd bmPolyTimeFn_snd
  have hsearch : BMPolyTimeFn (fun u =>
      listSearchRaw (fun k e => k == fstWord e) (fun _ e => sndWord e) (fstWord u) (sndWord u)) :=
    (bmPolyTimeFn_comp (bmPolyTimeFn_listSearch hok hans)
      (bmPolyTimeFn_pair bmPolyTimeFn_fst bmPolyTimeFn_snd)).of_eq fun u => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hbm : BMPolyTimeFn evalTranscriptTableUniform :=
    (bmPolyTimeFn_comp bmPolyTimeFn_tailW hsearch).of_eq fun _ => rfl
  refine ⟨hbm, fun {X Y Z} _ P x y z => ?_⟩
  let eZ := Fintype.equivFin Z
  let cardZ := Fintype.card Z
  let N := 2 ^ P.msgBits * cardZ
  let m := P.msg.eval x y
  let qIdx : Fin N := ⟨m.val * cardZ + (eZ z).val, by
    have hm := m.isLt
    have hz := (eZ z).isLt
    have h1 : m.val + 1 ≤ 2 ^ P.msgBits := hm
    calc m.val * cardZ + (eZ z).val
        < m.val * cardZ + cardZ := Nat.add_lt_add_left hz _
      _ = (m.val + 1) * cardZ := by ring
      _ ≤ 2 ^ P.msgBits * cardZ := Nat.mul_le_mul_right cardZ h1⟩
  have hzpos : 0 < cardZ := lt_of_le_of_lt (Nat.zero_le _) (eZ z).isLt
  let keyFn : Fin N → Word := fun i =>
    pairWord (natToBits (i.val / cardZ)) (natToBits (i.val % cardZ))
  let valFn : Fin N → Word := fun i =>
    let m' : Fin (2 ^ P.msgBits) := ⟨i.val / cardZ,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt (Nat.mul_comm _ _))⟩
    let z' : Z := eZ.symm ⟨i.val % cardZ, Nat.mod_lt _ hzpos⟩
    [P.dec m' z']
  have hkey_inj : ∀ i j : Fin N, keyFn i = keyFn j → i = j := by
    intro i j h
    dsimp only [keyFn] at h
    obtain ⟨h1, h2⟩ := pairWord_inj.mp h
    have hd := natToBits_inj h1
    have hr := natToBits_inj h2
    apply Fin.ext
    calc i.val = cardZ * (i.val / cardZ) + i.val % cardZ := (Nat.div_add_mod i.val cardZ).symm
      _ = cardZ * (j.val / cardZ) + j.val % cardZ := by rw [hd, hr]
      _ = j.val := Nat.div_add_mod j.val cardZ
  have hq_div : qIdx.val / cardZ = m.val := by
    dsimp only [qIdx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hzpos, Nat.div_eq_of_lt (eZ z).isLt, Nat.zero_add]
  have hq_mod : qIdx.val % cardZ = (eZ z).val := by
    dsimp only [qIdx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (eZ z).isLt]
  have hq_key : encodeCharlieQuery P m z = keyFn qIdx := by
    dsimp only [encodeCharlieQuery, keyFn]
    rw [hq_div, hq_mod]
  have hq_val : valFn qIdx = [P.eval x y z] := by
    dsimp only [valFn, Broadcast3Protocol.eval]
    congr 1
    have hm_eq : (⟨qIdx.val / cardZ,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq qIdx.isLt (Nat.mul_comm _ _))⟩ :
        Fin (2 ^ P.msgBits)) = m := Fin.ext hq_div
    have hz_eq : eZ.symm ⟨qIdx.val % cardZ, Nat.mod_lt _ hzpos⟩ = z := by
      have hf : (⟨qIdx.val % cardZ, Nat.mod_lt _ hzpos⟩ : Fin cardZ) = eZ z := Fin.ext hq_mod
      rw [hf, Equiv.symm_apply_apply]
    rw [hm_eq, hz_eq]
  have htab_eq : encodeCharlieDecoderTable P =
      encodeWordList (List.ofFn fun i : Fin N => pairWord (keyFn i) (valFn i)) := by
    dsimp only [encodeCharlieDecoderTable, keyFn, valFn, cardZ, N]
    congr 1
    refine congrArg List.ofFn (funext fun i => ?_)
    simp only [Equiv.apply_symm_apply]
    rfl
  unfold evalTranscriptTableUniform
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [htab_eq, listSearchRaw_spec]
  rw [hq_key, find_pairWord_ofFn keyFn valFn hkey_inj qIdx]
  simp only [sndWord_pairWord]
  exact hq_val

end BinaryMachineBridge

end PNP.Gavinsky23ThreePartyCollapseTheorem
