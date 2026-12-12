/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KPW21MostlyDisjDirectSumCore

/-!
# `1`-Planting & Partial Information Complexity Direct Sum (`CM15`, Core 1)

Mechanizes the communication model, `1`-planted switched distributions, and two-tier information
direct-sum reductions of Arkadev Chattopadhyay and Sagnik Mukhopadhyay, *"Tribes Is Hard in the
Message Passing Model"*, *STACS 2015* (LIPIcs Vol. 30, pp. 224–237,
`https://doi.org/10.4230/LIPIcs.STACS.2015.224`) and `arXiv:1602.06079v1`
(`https://doi.org/10.48550/arXiv.1602.06079`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace PNP.CM15PlantingAndPICDirectSumCore
open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore PNP.KLNRSLDPtoSQEquivalenceCore
open PNP.Dinur23HellingerAndMissingElementCore PNP.KPW21MostlyDisjDirectSumCore

/-! ## Section 1: Multiparty NIH `Disj_{ℓ,k}` & `Tribes_{m,ℓ,k}` -/
/-- Column-wise `k`-way conjunction `⋀_{i ∈ [k]} c_i`. -/
def colAnd {k : Nat} (c : Fin k → Bool) : Bool := (List.finRange k).all c
/-- Number-in-hand `k`-processor `CM15` `Disj_{ℓ,k}` function `⋁_{r ∈ [ℓ]} ⋀_{i ∈ [k]} X_{i,r}`. -/
def cm15Disj (k ℓ : Nat) (X : Fin k → Fin ℓ → Bool) : Bool :=
  (List.finRange ℓ).any fun r : Fin ℓ => colAnd (fun i => X i r)
/-- `cm15Disj k ℓ X = true` iff some column `r : Fin ℓ` is identically `true`. -/
theorem cm15Disj_eq_true_iff (k ℓ : Nat) (X : Fin k → Fin ℓ → Bool) :
    cm15Disj k ℓ X = true ↔ ∃ r : Fin ℓ, ∀ i : Fin k, X i r = true := by simp [cm15Disj, colAnd]
/-- Planting an all-ones column `w : Fin ℓ` forces `cm15Disj k ℓ X = true`. -/
theorem cm15Disj_eq_true_of_planted_col {k ℓ : Nat} (X : Fin k → Fin ℓ → Bool) (w : Fin ℓ)
    (hw : ∀ i : Fin k, X i w = true) : cm15Disj k ℓ X = true := (cm15Disj_eq_true_iff k ℓ X).mpr ⟨w, hw⟩
/-- Multiparty `k`-processor `Tribes_{m,ℓ,k}(X) = ⋀_{t ∈ [m]} Disj_{ℓ,k}(X_t)`. -/
def cm15Tribes (k m ℓ : Nat) (X : Fin k → Fin m → Fin ℓ → Bool) : Bool :=
  (List.finRange m).all fun t : Fin m => cm15Disj k ℓ (fun i => X i t)
/-- `cm15Tribes` collapses to block `J` whenever every off-`J` block evaluates to `true`. -/
theorem cm15Tribes_collapse_at {k m ℓ : Nat} (X : Fin k → Fin m → Fin ℓ → Bool) (J : Fin m)
    (hoff : ∀ t : Fin m, t ≠ J → cm15Disj k ℓ (fun i => X i t) = true) :
    cm15Tribes k m ℓ X = cm15Disj k ℓ (fun i => X i J) := by
  cases hJ : cm15Disj k ℓ (fun i => X i J)
  · rw [Bool.eq_false_iff]; intro htr
    have h := (List.all_eq_true.mp htr) J (List.mem_finRange J); rw [hJ] at h; exact Bool.false_ne_true h
  · unfold cm15Tribes; rw [List.all_eq_true]; intro t _; by_cases ht : t = J <;> [exact ht ▸ hJ; exact hoff t ht]

/-! ## Section 2: Clocked Coordinator Protocol & Header-Preamble Compiler -/
/-- Coordinator command at a single clocked step: silent halt, 1-bit send to `p`, or 1-bit query from `p`. -/
inductive CoordCmd (k : Nat) : Type | halt | sendTo (p : Fin k) (b : Bool) | askFrom (p : Fin k) deriving DecidableEq
/-- Realized single-round communication event recorded at the coordinator center. -/
inductive RoundEvent (k : Nat) : Type
  | silent | sentTo (p : Fin k) (b : Bool) | askedFrom (p : Fin k) (b : Bool) deriving DecidableEq
/-- Explicit finite enumeration of `RoundEvent k`. -/
instance instFintypeRoundEvent (k : Nat) : Fintype (RoundEvent k) :=
  Fintype.ofEquiv (Unit ⊕ (Fin k × Bool) ⊕ (Fin k × Bool))
    ⟨fun | Sum.inl () => .silent | Sum.inr (Sum.inl (p, b)) => .sentTo p b | Sum.inr (Sum.inr (p, b)) => .askedFrom p b,
     fun | .silent => Sum.inl () | .sentTo p b => Sum.inr (Sum.inl (p, b)) | .askedFrom p b => Sum.inr (Sum.inr (p, b)),
     fun | Sum.inl () | Sum.inr (Sum.inl (_, _)) | Sum.inr (Sum.inr (_, _)) => rfl,
     fun | .silent | .sentTo _ _ | .askedFrom _ _ => rfl⟩
/-- Finset of all direction-tagged bit lists `(dir, bit)` of length at most `R`. -/
def allViewListsUpTo : Nat → Finset (List (Bool × Bool))
  | 0 => {[]}
  | n + 1 => insert [] ((allViewListsUpTo n).biUnion fun l =>
      (Finset.univ : Finset (Bool × Bool)).image fun db => db :: l)
/-- Membership in `allViewListsUpTo R` characterizes `v.length ≤ R`. -/
theorem mem_allViewListsUpTo {R : Nat} {v : List (Bool × Bool)} : v ∈ allViewListsUpTo R ↔ v.length ≤ R := by
  induction R generalizing v <;> cases v <;> simp [allViewListsUpTo, *]
/-- Direction-tagged 1-bit message view of a processor in an `R`-round coordinator protocol. -/
abbrev LocalView (R : Nat) : Type := { v : List (Bool × Bool) // v.length ≤ R }
/-- Finite enumeration instance for `LocalView R`. -/
instance instFintypeLocalView (R : Nat) : Fintype (LocalView R) where
  elems := (allViewListsUpTo R).attach.map
    ⟨fun (x : { v : List (Bool × Bool) // v ∈ allViewListsUpTo R }) => ⟨x.1, mem_allViewListsUpTo.mp x.2⟩,
     fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h)⟩
  complete := fun ⟨v, hv⟩ => Finset.mem_map.mpr ⟨⟨v, mem_allViewListsUpTo.mpr hv⟩, Finset.mem_attach _ _, rfl⟩
/-- Nonemptiness witness `⟨[], 0 ≤ R⟩` for `LocalView R`. -/
instance instNonemptyLocalView (R : Nat) : Nonempty (LocalView R) := ⟨⟨[], Nat.zero_le R⟩⟩
/-- Single-event local-view increment for processor `i`. -/
def eventViewPiece {k : Nat} (i : Fin k) : RoundEvent k → List (Bool × Bool)
  | .silent => [] | .sentTo p b => if p = i then [(false, b)] else []
  | .askedFrom p b => if p = i then [(true, b)] else []
/-- Extract player `i`'s direction-tagged message list from a `t`-round event sequence. -/
def rawProjView {k : Nat} (i : Fin k) : {t : Nat} → (Fin t → RoundEvent k) → List (Bool × Bool)
  | 0, _ => [] | m + 1, τ => rawProjView i (fun j : Fin m => τ j.castSucc) ++ eventViewPiece i (τ (Fin.last m))
/-- `rawProjView` on `Fin.snoc prev ev` appends `eventViewPiece i ev`. -/
@[simp] theorem rawProjView_snoc {k m : Nat} (i : Fin k) (prev : Fin m → RoundEvent k) (ev : RoundEvent k) :
    rawProjView i (Fin.snoc (α := fun _ => RoundEvent k) prev ev) = rawProjView i prev ++ eventViewPiece i ev := by
  dsimp only [rawProjView]
  rw [show (fun j : Fin m => Fin.snoc (α := fun _ => RoundEvent k) prev ev j.castSucc) = prev from
    funext fun _ => Fin.snoc_castSucc (α := fun _ => RoundEvent k) _ _ _, Fin.snoc_last (α := fun _ => RoundEvent k)]
/-- `rawProjView` has length at most the number of elapsed rounds `t`. -/
theorem rawProjView_length_le {k : Nat} (i : Fin k) :
    ∀ {t : Nat} (τ : Fin t → RoundEvent k), (rawProjView i τ).length ≤ t
  | 0, _ => le_rfl
  | m + 1, τ => by
      have ih := rawProjView_length_le i (fun j : Fin m => τ j.castSucc); dsimp only [rawProjView]
      rw [List.length_append]
      cases τ (Fin.last m) <;> simp only [eventViewPiece] <;> (try split_ifs) <;> simp <;> omega
/-- Player `i`'s bounded 1-bit local transcript view `Π^i : LocalView R`. -/
def projView {k R : Nat} (i : Fin k) (τ : Fin R → RoundEvent k) : LocalView R :=
  ⟨rawProjView i τ, rawProjView_length_le i τ⟩
/-- **Clocked `k`-Party Private-Coin Coordinator Protocol (`CoordPrivProto`):**
The coordinator holds private coin `PrivCoord` and may transmit a round-0 input-independent header
`initHdr r₀ i : Hdr i` (trivial `Unit` for pure 1-bit protocols, `IsPure`), followed by `R` clocked
1-bit rounds where processor `i` answers purely from `(x_i, r_i, initHdr r₀ i, rawProjView i)`. -/
structure CoordPrivProto (k R : Nat) (α β : Type) : Type 1 where
  PrivCoord : Type
  PrivCoin : Fin k → Type
  Hdr : Fin k → Type
  [coordFintype : Fintype PrivCoord]
  [coordNonempty : Nonempty PrivCoord]
  [coinFintype : ∀ i, Fintype (PrivCoin i)]
  [coinNonempty : ∀ i, Nonempty (PrivCoin i)]
  [hdrFintype : ∀ i, Fintype (Hdr i)]
  [hdrNonempty : ∀ i, Nonempty (Hdr i)]
  coordCoinDist : ProbDist PrivCoord
  coinDist : ∀ i, ProbDist (PrivCoin i)
  initHdr : PrivCoord → ∀ i, Hdr i
  coordStep : (t : Fin R) → PrivCoord → (Fin t → RoundEvent k) → CoordCmd k
  playerStep : (i : Fin k) → α → PrivCoin i → Hdr i → List (Bool × Bool) → Bool
  output : PrivCoord → (Fin R → RoundEvent k) → β
attribute [instance] CoordPrivProto.coordFintype CoordPrivProto.coordNonempty CoordPrivProto.coinFintype
  CoordPrivProto.coinNonempty CoordPrivProto.hdrFintype CoordPrivProto.hdrNonempty
section CoordProto
variable {k R : Nat} {α β : Type}
/-- Purity predicate: `prot` uses no round-0 header bits (`Subsingleton (prot.Hdr i)` for every `i`). -/
def CoordPrivProto.IsPure (prot : CoordPrivProto k R α β) : Prop := ∀ i : Fin k, Subsingleton (prot.Hdr i)
/-- Single-step event at round `t : Fin R` from prefix `prev : Fin t → RoundEvent k`. -/
def CoordPrivProto.stepEvent (prot : CoordPrivProto k R α β) (x : Fin k → α) (r₀ : prot.PrivCoord)
    (r : ∀ i, prot.PrivCoin i) (t : Fin R) (prev : Fin t → RoundEvent k) : RoundEvent k :=
  match prot.coordStep t r₀ prev with
  | .halt => .silent | .sendTo p b => .sentTo p b
  | .askFrom p => .askedFrom p (prot.playerStep p (x p) (r p) (prot.initHdr r₀ p) (rawProjView p prev))
/-- Execute the first `m ≤ R` clocked rounds of `prot` on `(x, r₀, r)`. -/
def CoordPrivProto.evalPrefix (prot : CoordPrivProto k R α β) (x : Fin k → α) (r₀ : prot.PrivCoord)
    (r : ∀ i, prot.PrivCoin i) : (m : Nat) → m ≤ R → (Fin m → RoundEvent k)
  | 0, _ => Fin.elim0
  | m + 1, hm =>
      let prev := prot.evalPrefix x r₀ r m (Nat.le_of_succ_le hm); Fin.snoc prev (prot.stepEvent x r₀ r ⟨m, hm⟩ prev)
/-- Full `R`-round 1-bit event transcript generated on `(x, r₀, r)`. -/
def CoordPrivProto.evalTranscript (prot : CoordPrivProto k R α β) (x : Fin k → α) (r₀ : prot.PrivCoord)
    (r : ∀ i, prot.PrivCoin i) : Fin R → RoundEvent k := prot.evalPrefix x r₀ r R le_rfl
/-- Full global transcript `(initHdr r₀, evalTranscript)` including round-0 headers. -/
def CoordPrivProto.evalFullTranscript (prot : CoordPrivProto k R α β) (x : Fin k → α) (r₀ : prot.PrivCoord)
    (r : ∀ i, prot.PrivCoin i) : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k) :=
  (prot.initHdr r₀, prot.evalTranscript x r₀ r)
/-- Processor `i`'s full local view `(initHdr r₀ i, projView i τ)`. -/
def CoordPrivProto.localView (prot : CoordPrivProto k R α β) (i : Fin k) (x : Fin k → α) (r₀ : prot.PrivCoord)
    (r : ∀ i, prot.PrivCoin i) : prot.Hdr i × LocalView R :=
  (prot.initHdr r₀ i, projView i (prot.evalTranscript x r₀ r))
/-- Protocol output produced by the coordinator on `(x, r₀, r)`. -/
def CoordPrivProto.evalOut (prot : CoordPrivProto k R α β) (x : Fin k → α) (r₀ : prot.PrivCoord)
    (r : ∀ i, prot.PrivCoin i) : β := prot.output r₀ (prot.evalTranscript x r₀ r)
/-- Combined independent private-coin distribution `coordCoinDist ⊗ ∏_i coinDist i`. -/
noncomputable def CoordPrivProto.allCoinsDist (prot : CoordPrivProto k R α β) :
    ProbDist (prot.PrivCoord × (∀ i, prot.PrivCoin i)) :=
  prodProbDist prot.coordCoinDist (piProbDist prot.PrivCoin prot.coinDist)
/-- Full transcript distribution `Π(x)` on input `x : Fin k → α`. -/
noncomputable def CoordPrivProto.transcriptDist (prot : CoordPrivProto k R α β) (x : Fin k → α) :
    ProbDist ((∀ i, prot.Hdr i) × (Fin R → RoundEvent k)) := by
  let _ := Classical.decEq ((∀ i, prot.Hdr i) × (Fin R → RoundEvent k))
  exact mapProbDist (fun c => prot.evalFullTranscript x c.1 c.2) prot.allCoinsDist
/-- Output distribution of `prot` on input `x : Fin k → α`. -/
noncomputable def CoordPrivProto.outDist [Fintype β] [DecidableEq β] (prot : CoordPrivProto k R α β)
    (x : Fin k → α) : ProbDist β := mapProbDist (fun c => prot.evalOut x c.1 c.2) prot.allCoinsDist
/-- Worst-case `δ`-error correctness predicate `∀ x, Pr[prot(x) ≠ f(x)] ≤ δ`. -/
def CoordPrivProto.ComputesWithinErr [Fintype β] [DecidableEq β] (prot : CoordPrivProto k R α β)
    (f : (Fin k → α) → β) (δ : ℝ) : Prop := ∀ x : Fin k → α, probEvent (prot.outDist x) (fun y => y ≠ f x) ≤ δ
end CoordProto
section Prepend
variable {k R : Nat} {α_out α_in β PreC Hdr : Type} {PreP : Fin k → Type}
  [Fintype PreC] [Nonempty PreC] [Fintype Hdr] [Nonempty Hdr] [∀ i, Fintype (PreP i)] [∀ i, Nonempty (PreP i)]
/-- **Generic Header-Preamble `CoordPrivProto` Compiler (`prependHeaderCoordProto`):**
Attaches round-0 input-independent header `mkHdr preC i : Hdr` to `inner` without adding clocked rounds. -/
noncomputable def prependHeaderCoordProto (inner : CoordPrivProto k R α_in β)
    (preCoordDist : ProbDist PreC) (prePlayerDist : ∀ i, ProbDist (PreP i))
    (mkHdr : PreC → Fin k → Hdr) (mkInput : (i : Fin k) → α_out → PreP i → Hdr → α_in) :
    CoordPrivProto k R α_out β where
  PrivCoord := PreC × inner.PrivCoord
  PrivCoin := fun i => PreP i × inner.PrivCoin i
  Hdr := fun i => Hdr × inner.Hdr i
  coordCoinDist := prodProbDist preCoordDist inner.coordCoinDist
  coinDist := fun i => prodProbDist (prePlayerDist i) (inner.coinDist i)
  initHdr := fun rc i => (mkHdr rc.1 i, inner.initHdr rc.2 i)
  coordStep := fun t rc prev => inner.coordStep t rc.2 prev
  playerStep := fun i x_i rp h v => inner.playerStep i (mkInput i x_i rp.1 h.1) rp.2 h.2 v
  output := fun rc τ => inner.output rc.2 τ
/-- Exact execution and local-view identity of `prependHeaderCoordProto`. -/
theorem prependHeaderCoordProto_eval_eq (inner : CoordPrivProto k R α_in β)
    (preCoordDist : ProbDist PreC) (prePlayerDist : ∀ i, ProbDist (PreP i))
    (mkHdr : PreC → Fin k → Hdr) (mkInput : (i : Fin k) → α_out → PreP i → Hdr → α_in) (x : Fin k → α_out)
    (rc : (prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput).PrivCoord)
    (rp : ∀ i, (prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput).PrivCoin i) :
    let P := prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput
    let x_in : Fin k → α_in := fun i => mkInput i (x i) (rp i).1 (mkHdr rc.1 i)
    P.evalTranscript x rc rp = inner.evalTranscript x_in rc.2 (fun i => (rp i).2) ∧
    P.evalOut x rc rp = inner.evalOut x_in rc.2 (fun i => (rp i).2) := by
  let P := prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput
  let x_in : Fin k → α_in := fun i => mkInput i (x i) (rp i).1 (mkHdr rc.1 i)
  have hpref : ∀ (m : Nat) (hm : m ≤ R),
      P.evalPrefix x rc rp m hm = inner.evalPrefix x_in rc.2 (fun i => (rp i).2) m hm := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ihm => intro hm; unfold CoordPrivProto.evalPrefix; rw [ihm (Nat.le_of_succ_le hm)]; rfl
  exact ⟨hpref R le_rfl, congrArg (inner.output rc.2) (hpref R le_rfl)⟩
/-- Correctness preservation of `prependHeaderCoordProto` under deterministic target collapse. -/
theorem prependHeaderCoordProto_correct_of_collapse [Fintype β] [DecidableEq β]
    (inner : CoordPrivProto k R α_in β) (preCoordDist : ProbDist PreC) (prePlayerDist : ∀ i, ProbDist (PreP i))
    (mkHdr : PreC → Fin k → Hdr) (mkInput : (i : Fin k) → α_out → PreP i → Hdr → α_in)
    (f_in : (Fin k → α_in) → β) (f_out : (Fin k → α_out) → β) {δ : ℝ} (hinner : inner.ComputesWithinErr f_in δ)
    (hcol : ∀ (x : Fin k → α_out) (pc : PreC) (pp : ∀ i, PreP i),
      f_in (fun i => mkInput i (x i) (pp i) (mkHdr pc i)) = f_out x) :
    (prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput).ComputesWithinErr f_out δ := by
  let P := prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput
  let μPre := prodProbDist preCoordDist (piProbDist PreP prePlayerDist); intro x
  let e : (P.PrivCoord × ∀ i, P.PrivCoin i) ≃ (PreC × ∀ i, PreP i) × (inner.PrivCoord × ∀ i, inner.PrivCoin i) :=
    { toFun := fun c => ((c.1.1, fun i => (c.2 i).1), (c.1.2, fun i => (c.2 i).2))
      invFun := fun d => ((d.1.1, d.2.1), fun i => (d.1.2 i, d.2.2 i))
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have herr_eq : probEvent (P.outDist x) (fun y => y ≠ f_out x) =
      ∑ ab : PreC × (∀ i, PreP i), μPre.p ab *
        probEvent (inner.outDist (fun i => mkInput i (x i) (ab.2 i) (mkHdr ab.1 i))) (fun y => y ≠ f_out x) := by
    rw [CoordPrivProto.outDist, probEvent_mapProbDist]; simp only [probEvent]
    rw [Fintype.sum_equiv e _ (fun d => μPre.p d.1 * (if inner.evalOut
        (fun i => mkInput i (x i) (d.1.2 i) (mkHdr d.1.1 i)) d.2.1 d.2.2 ≠ f_out x then
        inner.allCoinsDist.p d.2 else 0)) (fun c => by
      have hev := (prependHeaderCoordProto_eval_eq inner preCoordDist prePlayerDist mkHdr mkInput x c.1 c.2).2
      have hw : P.allCoinsDist.p c = μPre.p (e c).1 * inner.allCoinsDist.p (e c).2 := by
        change (preCoordDist.p c.1.1 * inner.coordCoinDist.p c.1.2) *
            (∏ i : Fin k, (prePlayerDist i).p (c.2 i).1 * (inner.coinDist i).p (c.2 i).2) =
          (preCoordDist.p c.1.1 * ∏ i : Fin k, (prePlayerDist i).p (c.2 i).1) *
            (inner.coordCoinDist.p c.1.2 * ∏ i : Fin k, (inner.coinDist i).p (c.2 i).2)
        rw [Finset.prod_mul_distrib]; ring
      dsimp only [e] at hw ⊢; by_cases h1 : P.evalOut x c.1 c.2 ≠ f_out x
      · simp [h1, (hev ▸ h1 : inner.evalOut _ c.1.2 (fun i => (c.2 i).2) ≠ f_out x), hw]
      · simp [h1, (hev ▸ h1 : ¬ inner.evalOut _ c.1.2 (fun i => (c.2 i).2) ≠ f_out x)]), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ab _ => by
      dsimp only; rw [← Finset.mul_sum]; congr 1
      simpa [CoordPrivProto.outDist, probEvent] using (probEvent_mapProbDist (fun c =>
        inner.evalOut (fun i => mkInput i (x i) (ab.2 i) (mkHdr ab.1 i)) c.1 c.2)
          inner.allCoinsDist (fun y => y ≠ f_out x)).symm
  rw [herr_eq]
  have hle : (∑ ab : PreC × (∀ i, PreP i), μPre.p ab *
      probEvent (inner.outDist (fun i => mkInput i (x i) (ab.2 i) (mkHdr ab.1 i))) (fun y => y ≠ f_out x)) ≤
      ∑ ab : PreC × (∀ i, PreP i), μPre.p ab * δ := Finset.sum_le_sum fun ab _ =>
    mul_le_mul_of_nonneg_left (by rw [← hcol x ab.1 ab.2]; exact hinner _) (μPre.nonneg ab)
  exact hle.trans_eq (by rw [← Finset.sum_mul, μPre.sum_one, one_mul])
end Prepend

/-! ## Section 3: Ambient-Measure Entropy, Conditional Mutual Information, & `Fact 13` -/
section PushDist
variable {Ω Ω₁ Ω₂ α β : Type} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β]
/-- Classical pushforward `mapProbDist` requiring no external `[DecidableEq]` parameter. -/
noncomputable def pushDist (f : Ω → α) (μ : ProbDist Ω) : ProbDist α := by
  let _ := Classical.decEq α; exact mapProbDist f μ
/-- Pointwise evaluation of `(pushDist f μ).p a`. -/
theorem pushDist_p (f : Ω → α) (μ : ProbDist Ω) (a : α) :
    (pushDist f μ).p a = ∑ ω : Ω, @ite ℝ (f ω = a) (Classical.propDecidable _) (μ.p ω) 0 := rfl
/-- Composition law `pushDist g (pushDist f μ) = pushDist (g ∘ f) μ`. -/
theorem pushDist_comp (f : Ω → α) (g : α → β) (μ : ProbDist Ω) : pushDist g (pushDist f μ) = pushDist (g ∘ f) μ := by
  classical
  ext b; simp only [pushDist_p, Function.comp, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_congr (by ext ω; simp) fun _ _ => rfl
  · intro a₁ _ a₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro ω h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
/-- Bijection pushforward criterion: `pushDist e μ₁ = μ₂` whenever `μ₁.p ω = μ₂.p (e ω)`. -/
theorem pushDist_equiv_of_p_eq (e : Ω₁ ≃ Ω₂) (μ₁ : ProbDist Ω₁) (μ₂ : ProbDist Ω₂)
    (hp : ∀ ω₁, μ₁.p ω₁ = μ₂.p (e ω₁)) : pushDist e μ₁ = μ₂ := by
  classical
  ext ω₂; rw [pushDist_p, Finset.sum_eq_single (e.symm ω₂)]
  · simp [hp (e.symm ω₂)]
  · intro ω₁ _ hne; simp [show ¬ e ω₁ = ω₂ from fun eq => hne (e.symm_apply_eq.mpr eq.symm).symm]
  · intro h; exact absurd (Finset.mem_univ _) h
/-- First-coordinate pushforward of `prodProbDist μ₁ μ₂` recovers `μ₁`. -/
theorem pushDist_fst_prodProbDist (μ₁ : ProbDist Ω₁) (μ₂ : ProbDist Ω₂) :
    pushDist Prod.fst (prodProbDist μ₁ μ₂) = μ₁ := by
  classical
  ext a; rw [pushDist_p, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp [prodProbDist, ← Finset.mul_sum, μ₂.sum_one]
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ a) h
/-- Left-factor pushforward commutes with `prodProbDist`. -/
theorem pushDist_prod_left {Ω₁' : Type} [Fintype Ω₁'] (f : Ω₁ → Ω₁') (μ₁ : ProbDist Ω₁) (μ₂ : ProbDist Ω₂) :
    pushDist (fun p : Ω₁ × Ω₂ => (f p.1, p.2)) (prodProbDist μ₁ μ₂) = prodProbDist (pushDist f μ₁) μ₂ := by
  classical
  ext ⟨a, b⟩; unfold prodProbDist; dsimp only; rw [pushDist_p, pushDist_p, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_; rw [Finset.sum_eq_single b]
  · by_cases h : f ω₁ = a <;> simp [h]
  · intro b' _ hne; simp [show ¬ (f ω₁, b') = (a, b) from fun e => hne (Prod.mk.inj e).2]
  · intro h; exact absurd (Finset.mem_univ b) h
/-- Right-factor pushforward commutes with `prodProbDist`. -/
theorem pushDist_prod_right {Ω₂' : Type} [Fintype Ω₂'] (g : Ω₂ → Ω₂') (μ₁ : ProbDist Ω₁) (μ₂ : ProbDist Ω₂) :
    pushDist (fun p : Ω₁ × Ω₂ => (p.1, g p.2)) (prodProbDist μ₁ μ₂) = prodProbDist μ₁ (pushDist g μ₂) := by
  have hswap : ∀ {A B : Type} [Fintype A] [Fintype B] (P : ProbDist A) (Q : ProbDist B),
      pushDist (Equiv.prodComm A B) (prodProbDist P Q) = prodProbDist Q P := fun P Q =>
    pushDist_equiv_of_p_eq (Equiv.prodComm _ _) _ _ fun ⟨_, _⟩ => mul_comm _ _
  rw [← hswap (pushDist g μ₂) μ₁, ← pushDist_prod_left, pushDist_comp, ← hswap μ₁ μ₂, pushDist_comp]; rfl
/-- Coordinatewise pushforward commutes with `piProbDist`. -/
theorem pushDist_piProbDist_map {n : Nat} (f : α → β) (ν : Fin n → ProbDist α) :
    pushDist (fun x t => f (x t)) (piProbDist (fun _ : Fin n => α) ν) =
      piProbDist (fun _ : Fin n => β) (fun t => pushDist f (ν t)) := by
  classical
  ext y; rw [pushDist_p]; simp only [piProbDist, pushDist_p]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun g _ => ?_; by_cases h : (fun t => f (g t)) = y
  · simp only [h, ↓reduceIte]; exact Finset.prod_congr rfl fun t _ => by simp [congrFun h t]
  · simp only [h, ↓reduceIte]
    have ⟨t₀, ht₀⟩ : ∃ t : Fin n, f (g t) ≠ y t := by by_contra hall; push Not at hall; exact h (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])).symm
/-- Second marginal of a pair pushforward `pushDist (f, g) μ` is `pushDist g μ`. -/
@[simp] theorem sndMarginal_pushDist (f : Ω → α) (g : Ω → β) (μ : ProbDist Ω) :
    sndMarginal (pushDist (fun ω => (f ω, g ω)) μ) = pushDist g μ := by
  classical
  ext b; unfold sndMarginal; dsimp only; simp_rw [pushDist_p]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_; by_cases hb : g ω = b
  · simp only [hb, ↓reduceIte]; rw [Finset.sum_eq_single (f ω)]; · simp
    · intro a _ hne; simp [show ¬ (f ω, b) = (a, b) from fun e => hne (Prod.mk.inj e).1.symm]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [hb, ↓reduceIte]; exact Finset.sum_eq_zero fun a _ => by
      simp [show ¬ (f ω, g ω) = (a, b) from fun e => hb (Prod.mk.inj e).2]
/-- Base-2 Shannon entropy `H_2(f)` of a random variable `f : Ω → α` under `μ`. -/
noncomputable def rvEnt (μ : ProbDist Ω) (f : Ω → α) : ℝ := entropy2 (pushDist f μ)
/-- Fiberwise invariance: `rvEnt μ f = rvEnt μ f'` whenever `f` and `f'` induce the same partition. -/
theorem rvEnt_congr_fiber (μ : ProbDist Ω) (f : Ω → α) (f' : Ω → β)
    (hfib : ∀ ω₁ ω₂ : Ω, f ω₁ = f ω₂ ↔ f' ω₁ = f' ω₂) : rvEnt μ f = rvEnt μ f' := by
  classical
  have htrim : ∀ {A : Type} [Fintype A] (g : Ω → A),
      rvEnt μ g = ∑ a ∈ Finset.univ.image g, -((pushDist g μ).p a * Real.logb 2 ((pushDist g μ).p a)) := fun g => by
    unfold rvEnt entropy2; rw [← Finset.sum_subset (Finset.subset_univ _)]; intro a _ ha
    have h0 : (pushDist g μ).p a = 0 := by
      rw [pushDist_p]; exact Finset.sum_eq_zero fun ω _ => by
        simp [show ¬ g ω = a from fun h => ha (Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, h⟩)]
    rw [h0, zero_mul, neg_zero]
  have hinj : ∀ a ∈ Finset.univ.image f, ∃! b ∈ Finset.univ.image f', ∀ ω, f ω = a ↔ f' ω = b := fun a ha => by
    obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨f' ω₀, ⟨Finset.mem_image_of_mem f' (Finset.mem_univ ω₀), fun ω => hfib ω ω₀⟩,
      fun b ⟨_, hb⟩ => ((hb ω₀).mp rfl).symm⟩
  rw [htrim f, htrim f']; refine Finset.sum_bij (fun a ha => Classical.choose (hinj a ha))
    (fun a ha => (Classical.choose_spec (hinj a ha)).1.1) (fun a₁ ha₁ a₂ ha₂ heq => ?_) (fun b hb => ?_) fun a ha => ?_
  · obtain ⟨ω₁, _, rfl⟩ := Finset.mem_image.mp ha₁; obtain ⟨ω₂, _, rfl⟩ := Finset.mem_image.mp ha₂
    exact (hfib ω₁ ω₂).mpr (((Classical.choose_spec (hinj (f ω₁) ha₁)).1.2 ω₁).mp rfl |>.trans
      (heq.trans (((Classical.choose_spec (hinj (f ω₂) ha₂)).1.2 ω₂).mp rfl).symm))
  · obtain ⟨ω₀, _, rfl⟩ := Finset.mem_image.mp hb; have ha₀ := Finset.mem_image_of_mem f (Finset.mem_univ ω₀)
    exact ⟨f ω₀, ha₀, (((Classical.choose_spec (hinj (f ω₀) ha₀)).1.2 ω₀).mp rfl).symm⟩
  · have hp : (pushDist f μ).p a = (pushDist f' μ).p (Classical.choose (hinj a ha)) :=
      (pushDist_p f μ a).trans ((Finset.sum_congr rfl fun ω _ => by
        simp [(Classical.choose_spec (hinj a ha)).1.2 ω]).trans (pushDist_p f' μ _).symm)
    rw [hp]
/-- Additivity `H_2(P ⊗ Q) = H_2(P) + H_2(Q)` of base-2 Shannon entropy on independent products. -/
theorem entropy2_prodProbDist (P : ProbDist α) (Q : ProbDist β) :
    entropy2 (prodProbDist P Q) = entropy2 P + entropy2 Q := by
  unfold entropy2 prodProbDist; dsimp only; rw [Fintype.sum_prod_type]
  have hsplit : ∀ a : α, ∀ b : β, -(P.p a * Q.p b * Real.logb 2 (P.p a * Q.p b)) =
      -(P.p a * Real.logb 2 (P.p a)) * Q.p b + P.p a * -(Q.p b * Real.logb 2 (Q.p b)) := fun a b => by
    rcases (P.nonneg a).eq_or_lt with ha0 | hapos; · simp [← ha0]
    rcases (Q.nonneg b).eq_or_lt with hb0 | hbpos; · simp [← hb0]
    rw [Real.logb_mul hapos.ne' hbpos.ne']; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Q.sum_one, P.sum_one, mul_one, one_mul]
/-- Exact joint-minus-marginal identity `condEntropy2 K = entropy2 K - entropy2 (sndMarginal K)`. -/
theorem condEntropy2_eq_sub (K : ProbDist (α × β)) : condEntropy2 K = entropy2 K - entropy2 (sndMarginal K) := by
  have hsnd : entropy2 (sndMarginal K) = ∑ x : α, ∑ c : β, -(K.p (x, c) * Real.logb 2 ((sndMarginal K).p c)) := by
    unfold entropy2; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_neg_distrib, ← Finset.sum_mul]; rfl
  unfold condEntropy2; rw [show entropy2 K = ∑ x : α, ∑ c : β, -(K.p (x, c) * Real.logb 2 (K.p (x, c))) from
    Fintype.sum_prod_type _, hsnd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
    rcases (K.nonneg (x, c)).eq_or_lt with h0 | hpos; · simp [← h0]
    rw [Real.logb_div hpos.ne' (lt_of_lt_of_le hpos (le_sndMarginal K x c)).ne']; ring
end PushDist
section RvInfo
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- Base-2 conditional mutual information `I_μ(fA ; fB | fC)` on `(Ω, μ)`. -/
noncomputable def rvCondInfo [Nonempty (α × β)] (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) : ℝ :=
  condMutualInfo2 (pushDist (fun ω => ((fA ω, fB ω), fC ω)) μ)
/-- Pushforward invariance of `rvCondInfo` along any map `φ : Ω₀ → Ω`. -/
theorem rvCondInfo_pushDist {Ω₀ : Type} [Fintype Ω₀] [Nonempty (α × β)]
    (φ : Ω₀ → Ω) (μ₀ : ProbDist Ω₀) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) :
    rvCondInfo (pushDist φ μ₀) fA fB fC = rvCondInfo μ₀ (fA ∘ φ) (fB ∘ φ) (fC ∘ φ) := by
  unfold rvCondInfo; rw [pushDist_comp]; rfl
/-- Nonnegativity `0 ≤ I_μ(fA ; fB | fC)`. -/
theorem rvCondInfo_nonneg [Nonempty (α × β)] (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) :
    0 ≤ rvCondInfo μ fA fB fC := condMutualInfo2_nonneg _
/-- Four-entropy expansion `I_μ(fA ; fB | fC) = H(fA, fC) + H(fB, fC) - H((fA, fB), fC) - H(fC)`. -/
theorem rvCondInfo_eq_rvEnt [Nonempty α] [Nonempty β] (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) :
    rvCondInfo μ fA fB fC =
      rvEnt μ (fun ω => (fA ω, fC ω)) + rvEnt μ (fun ω => (fB ω, fC ω)) -
        rvEnt μ (fun ω => ((fA ω, fB ω), fC ω)) - rvEnt μ fC := by
  let J := pushDist (fun ω => ((fA ω, fB ω), fC ω)) μ; let J₁₃ := pushDist (fun ω => (fA ω, fC ω)) μ
  let J₂₃ := pushDist (fun ω => (fB ω, fC ω)) μ; have hsnd : sndMarginal J = pushDist fC μ := sndMarginal_pushDist _ _ μ
  have hs13 : sndMarginal J₁₃ = sndMarginal J := by rw [hsnd, sndMarginal_pushDist]
  have hs23 : sndMarginal J₂₃ = sndMarginal J := by rw [hsnd, sndMarginal_pushDist]
  have h13_p : ∀ a c, (∑ b : β, J.p ((a, b), c)) = J₁₃.p (a, c) := fun a c => by
    have h := congrArg (fun d => d.p (a, c)) (sndMarginal_pushDist fB (fun ω => (fA ω, fC ω)) μ)
    simpa only [sndMarginal, pushDist_p, J, J₁₃] using (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun ω _ => by congr 1; exact propext (by simp only [Prod.ext_iff]; tauto)).trans h
  have h23_p : ∀ b c, (∑ a : α, J.p ((a, b), c)) = J₂₃.p (b, c) := fun b c => by
    have h := congrArg (fun d => d.p (b, c)) (sndMarginal_pushDist fA (fun ω => (fB ω, fC ω)) μ)
    simpa only [sndMarginal, pushDist_p, J, J₂₃] using (Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun ω _ => by congr 1; exact propext (by simp only [Prod.ext_iff]; tauto)).trans h
  have hmi_pt : ∀ c : γ, (sndMarginal J).p c * mutualInfo2 (condFst J c) =
      (sndMarginal J₁₃).p c * entropy2 (condFst J₁₃ c) +
      (sndMarginal J₂₃).p c * entropy2 (condFst J₂₃ c) - (sndMarginal J).p c * entropy2 (condFst J c) := fun c => by
    by_cases hc : 0 < (sndMarginal J).p c
    · have h1 : fstMarginal (condFst J c) = condFst J₁₃ c := by
        ext a; unfold fstMarginal condFst
        simp only [hc, show 0 < (sndMarginal J₁₃).p c from hs13 ▸ hc, ↓reduceDIte, hs13, ← Finset.sum_div, h13_p]
      have h2 : sndMarginal (condFst J c) = condFst J₂₃ c := by
        ext b; unfold sndMarginal condFst
        simp only [hc, show 0 < (sndMarginal J₂₃).p c from hs23 ▸ hc, ↓reduceDIte, hs23, ← Finset.sum_div, h23_p]
      rw [mutualInfo2_eq_entropy2_sub_condEntropy2, condEntropy2_eq_sub, h1, h2, hs13, hs23]; ring
    · rw [hs13, hs23, le_antisymm (le_of_not_gt hc) ((sndMarginal J).nonneg c)]; ring
  unfold rvCondInfo condMutualInfo2
  rw [Finset.sum_congr rfl fun c _ => hmi_pt c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← condEntropy2_eq_expect J₁₃, ← condEntropy2_eq_expect J₂₃, ← condEntropy2_eq_expect J,
    condEntropy2_eq_sub, condEntropy2_eq_sub, condEntropy2_eq_sub, hs13, hs23, hsnd]; unfold rvEnt J J₁₃ J₂₃; ring

attribute [irreducible] rvCondInfo
/-- `rvCondInfo` invariance under injective post-compositions on `fA, fB` and fiber-equivalent `fC'`. -/
theorem rvCondInfo_congr_inj {α' β' γ' : Type} [Fintype α'] [Fintype β'] [Fintype γ']
    [Nonempty α] [Nonempty α'] [Nonempty β] [Nonempty β'] (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β)
    (fC : Ω → γ) (fC' : Ω → γ') {g₁ : α → α'} {g₂ : β → β'} (hg₁ : Function.Injective g₁)
    (hg₂ : Function.Injective g₂) (hC : ∀ ω₁ ω₂ : Ω, fC ω₁ = fC ω₂ ↔ fC' ω₁ = fC' ω₂) :
    rvCondInfo μ (fun ω => g₁ (fA ω)) (fun ω => g₂ (fB ω)) fC' = rvCondInfo μ fA fB fC := by
  rw [rvCondInfo_eq_rvEnt, rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => (g₁ (fA ω), fC' ω)) (fun ω => (fA ω, fC ω))
      (fun ω₁ ω₂ => by simp [Prod.ext_iff, hg₁.eq_iff, hC ω₁ ω₂]),
    rvEnt_congr_fiber μ (fun ω => (g₂ (fB ω), fC' ω)) (fun ω => (fB ω, fC ω))
      (fun ω₁ ω₂ => by simp [Prod.ext_iff, hg₂.eq_iff, hC ω₁ ω₂]),
    rvEnt_congr_fiber μ (fun ω => ((g₁ (fA ω), g₂ (fB ω)), fC' ω)) (fun ω => ((fA ω, fB ω), fC ω))
      (fun ω₁ ω₂ => by simp [Prod.ext_iff, hg₁.eq_iff, hg₂.eq_iff, hC ω₁ ω₂]),
    rvEnt_congr_fiber μ fC' fC (fun ω₁ ω₂ => (hC ω₁ ω₂).symm)]
/-- Specialization of `rvCondInfo_congr_inj` replacing only the conditioning variable `fC`. -/
theorem rvCondInfo_congr_cond {γ' : Type} [Fintype γ'] [Nonempty α] [Nonempty β] (μ : ProbDist Ω)
    (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) (fC' : Ω → γ')
    (hC : ∀ ω₁ ω₂ : Ω, fC ω₁ = fC ω₂ ↔ fC' ω₁ = fC' ω₂) : rvCondInfo μ fA fB fC' = rvCondInfo μ fA fB fC :=
  rvCondInfo_congr_inj μ fA fB fC fC' (g₁ := id) (g₂ := id) Function.injective_id Function.injective_id hC
/-- Replacing `fA` by `fA'` when `fA` and `fA'` induce the same partition on each `fC`-fiber. -/
theorem rvCondInfo_congr_left_given_cond {α' : Type} [Fintype α'] [Nonempty α] [Nonempty α'] [Nonempty β]
    (μ : ProbDist Ω) (fA : Ω → α) (fA' : Ω → α') (fB : Ω → β) (fC : Ω → γ)
    (hA : ∀ ω₁ ω₂ : Ω, fC ω₁ = fC ω₂ → (fA ω₁ = fA ω₂ ↔ fA' ω₁ = fA' ω₂)) :
    rvCondInfo μ fA fB fC = rvCondInfo μ fA' fB fC := by
  rw [rvCondInfo_eq_rvEnt, rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => (fA ω, fC ω)) (fun ω => (fA' ω, fC ω)) (fun ω₁ ω₂ => by
      simp only [Prod.ext_iff]
      exact ⟨fun ⟨ha, hc⟩ => ⟨(hA _ _ hc).mp ha, hc⟩, fun ⟨ha, hc⟩ => ⟨(hA _ _ hc).mpr ha, hc⟩⟩),
    rvEnt_congr_fiber μ (fun ω => ((fA ω, fB ω), fC ω)) (fun ω => ((fA' ω, fB ω), fC ω)) (fun ω₁ ω₂ => by
      simp only [Prod.ext_iff]
      exact ⟨fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨(hA _ _ hc).mp ha, hb⟩, hc⟩,
        fun ⟨⟨ha, hb⟩, hc⟩ => ⟨⟨(hA _ _ hc).mpr ha, hb⟩, hc⟩⟩)]
/-- Symmetry `I_μ(fA ; fB | fC) = I_μ(fB ; fA | fC)`. -/
theorem rvCondInfo_symm [Nonempty α] [Nonempty β] (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fC : Ω → γ) :
    rvCondInfo μ fA fB fC = rvCondInfo μ fB fA fC := by
  rw [rvCondInfo_eq_rvEnt, rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => ((fA ω, fB ω), fC ω)) (fun ω => ((fB ω, fA ω), fC ω))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto)]; ring
/-- Chain rule `I_μ((fA₁, fA₂) ; fB | fC) = I_μ(fA₁ ; fB | fC) + I_μ(fA₂ ; fB | (fA₁, fC))`. -/
theorem rvCondInfo_chainRule {α₁ α₂ : Type} [Fintype α₁] [Fintype α₂] [Nonempty α₁] [Nonempty α₂] [Nonempty β]
    (μ : ProbDist Ω) (fA₁ : Ω → α₁) (fA₂ : Ω → α₂) (fB : Ω → β) (fC : Ω → γ) :
    rvCondInfo μ (fun ω => (fA₁ ω, fA₂ ω)) fB fC =
      rvCondInfo μ fA₁ fB fC + rvCondInfo μ fA₂ fB (fun ω => (fA₁ ω, fC ω)) := by
  rw [rvCondInfo_eq_rvEnt, rvCondInfo_eq_rvEnt, rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => (fA₂ ω, (fA₁ ω, fC ω))) (fun ω => ((fA₁ ω, fA₂ ω), fC ω))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => (fB ω, (fA₁ ω, fC ω))) (fun ω => ((fA₁ ω, fB ω), fC ω))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => ((fA₂ ω, fB ω), (fA₁ ω, fC ω))) (fun ω => (((fA₁ ω, fA₂ ω), fB ω), fC ω))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto)]; ring
/-- Monotonicity `I_μ(fA' ; fB | fC) ≤ I_μ(fA ; fB | fC)` when `fA'` is determined by `(fA, fC)`. -/
theorem rvCondInfo_le_of_det_left {α' : Type} [Fintype α'] [Nonempty α] [Nonempty α'] [Nonempty β]
    (μ : ProbDist Ω) (fA : Ω → α) (fA' : Ω → α') (fB : Ω → β) (fC : Ω → γ)
    (hdet : ∀ ω₁ ω₂ : Ω, fA ω₁ = fA ω₂ → fC ω₁ = fC ω₂ → fA' ω₁ = fA' ω₂) :
    rvCondInfo μ fA' fB fC ≤ rvCondInfo μ fA fB fC := by
  have hpair : rvCondInfo μ (fun ω => (fA' ω, fA ω)) fB fC = rvCondInfo μ fA fB fC :=
    rvCondInfo_congr_left_given_cond μ _ fA fB fC fun ω₁ ω₂ hc =>
      ⟨fun h => (Prod.mk.inj h).2, fun h => Prod.ext (hdet ω₁ ω₂ h hc) h⟩
  exact (le_add_of_nonneg_right (rvCondInfo_nonneg μ fA fB _)).trans (by rw [← rvCondInfo_chainRule, hpair])
/-- **`Fact 13` (`CM15` Lemma `condn-excg`, Equations `(30)` & `(31)`):**
Whenever `I_μ(fA ; fD | fC) = 0`, `I_μ(fA ; (fD, fB) | fC) = I_μ(fA ; fB | (fD, fC))` and
`I_μ(fA ; fB | fC) ≤ I_μ(fA ; fB | (fD, fC))`. -/
theorem fact13_condInfo_exchange {δ : Type} [Fintype δ] [Nonempty α] [Nonempty β] [Nonempty δ]
    (μ : ProbDist Ω) (fA : Ω → α) (fB : Ω → β) (fD : Ω → δ) (fC : Ω → γ) (hind : rvCondInfo μ fA fD fC = 0) :
    rvCondInfo μ fA (fun ω => (fD ω, fB ω)) fC = rvCondInfo μ fA fB (fun ω => (fD ω, fC ω)) ∧
    rvCondInfo μ fA fB fC ≤ rvCondInfo μ fA fB (fun ω => (fD ω, fC ω)) := by
  have heq30 : rvCondInfo μ fA (fun ω => (fD ω, fB ω)) fC = rvCondInfo μ fA fB (fun ω => (fD ω, fC ω)) := by
    rw [rvCondInfo_symm μ fA _ fC, rvCondInfo_chainRule μ fD fB fA fC, rvCondInfo_symm μ fD fA fC,
      hind, zero_add, rvCondInfo_symm μ fB fA _]
  have hswap : rvCondInfo μ fA (fun ω => (fD ω, fB ω)) fC = rvCondInfo μ fA (fun ω => (fB ω, fD ω)) fC :=
    rvCondInfo_congr_inj μ fA (fun ω => (fB ω, fD ω)) fC fC (g₁ := fun x => x) (g₂ := Equiv.prodComm β δ)
      (fun _ _ h => h) (Equiv.prodComm β δ).injective (fun _ _ => Iff.rfl)
  refine ⟨heq30, (le_add_of_nonneg_right (rvCondInfo_nonneg μ fA fD (fun ω => (fB ω, fC ω)))).trans <| le_of_eq ?_⟩
  rw [← heq30, hswap, rvCondInfo_symm μ fA (fun ω => (fB ω, fD ω)) fC, rvCondInfo_chainRule μ fB fD fA fC,
    rvCondInfo_symm μ fB fA fC, rvCondInfo_symm μ fD fA _]
/-- Forward `n`-coordinate chain-rule telescoping `I(fA ; fB | fC) = ∑ r, I(fA_r ; fB | fA_{<r}, fC)`. -/
theorem rvCondInfo_telescope [Nonempty α] [Nonempty β] :
    ∀ {n : Nat} (μ : ProbDist Ω) (fA : Ω → Fin n → α) (fB : Ω → β) (fC : Ω → γ),
      rvCondInfo μ fA fB fC = ∑ r : Fin n, rvCondInfo μ (fun ω => fA ω r) fB
        (fun ω => ((fun s : { s : Fin n // s.1 < r.1 } => fA ω s.1), fC ω))
  | 0, μ, g, fB, fC => by
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have hc : ∀ ω₁ ω₂ : Ω, g ω₁ = g ω₂ := fun _ _ => funext fun i => Fin.elim0 i
      rw [rvCondInfo_eq_rvEnt, rvEnt_congr_fiber μ (fun ω => (g ω, fC ω)) fC (fun ω₁ ω₂ => by simp [hc ω₁ ω₂]),
        rvEnt_congr_fiber μ (fun ω => ((g ω, fB ω), fC ω)) (fun ω => (fB ω, fC ω))
          (fun ω₁ ω₂ => by simp [hc ω₁ ω₂])]; ring
  | m + 1, μ, g, fB, fC => by
      let gInit : Ω → Fin m → α := fun ω i => g ω i.castSucc; let gLast : Ω → α := fun ω => g ω (Fin.last m)
      have hrew : rvCondInfo μ g fB fC = rvCondInfo μ (fun ω => (gInit ω, gLast ω)) fB fC :=
        rvCondInfo_congr_left_given_cond μ g _ fB fC fun _ _ _ =>
          ⟨fun h => Prod.ext (funext fun i => congrFun h _) (congrFun h _),
           fun h => funext fun j => Fin.lastCases (Prod.mk.inj h).2 (fun i => congrFun (Prod.mk.inj h).1 i) j⟩
      rw [hrew, rvCondInfo_chainRule, rvCondInfo_telescope μ gInit fB fC, Fin.sum_univ_castSucc]; congr 1
      · refine Finset.sum_congr rfl fun (r : Fin m) _ => rvCondInfo_congr_cond μ _ fB _ _ fun _ _ => by
          simp only [Prod.ext_iff, funext_iff]; exact and_congr
            ⟨fun h s => h ⟨s.1.castSucc, s.2⟩, fun h s => h ⟨⟨s.1.1, lt_trans s.2 r.isLt⟩, s.2⟩⟩ Iff.rfl
      · exact rvCondInfo_congr_cond μ gLast fB _ _ fun _ _ => by
          simp only [Prod.ext_iff, funext_iff]; exact and_congr ⟨fun h s => h ⟨s.castSucc, s.isLt⟩,
            fun h s => by simpa [gInit, Fin.castSucc_mk] using h ⟨s.1.1, s.2⟩⟩ Iff.rfl
end RvInfo
/-- Conditional independence of `fA(ω₁)` and `fD(ω₂)` on `prodProbDist (prodProbDist μ₁ μ₂) μ₃`. -/
theorem prodProbDist_cond_indep {Ω₁ Ω₂ Ω₃ α δ γ₁ γ₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Fintype Ω₃]
    [Fintype α] [Fintype δ] [Fintype γ₁] [Fintype γ₂] [Nonempty α] [Nonempty δ]
    (μ₁ : ProbDist Ω₁) (μ₂ : ProbDist Ω₂) (μ₃ : ProbDist Ω₃)
    (fA : Ω₁ → α) (fD : Ω₂ → δ) (fC₁ : Ω₁ → γ₁) (fC₂ : Ω₂ → γ₂) :
    rvCondInfo (prodProbDist (prodProbDist μ₁ μ₂) μ₃)
      (fun ω => fA ω.1.1) (fun ω => fD ω.1.2) (fun ω => (fC₁ ω.1.1, fC₂ ω.1.2)) = 0 := by
  let μ := prodProbDist (prodProbDist μ₁ μ₂) μ₃
  have hprod : ∀ {A B : Type} [Fintype A] [Fintype B] (g₁ : Ω₁ → A) (g₂ : Ω₂ → B),
      rvEnt μ (fun ω => (g₁ ω.1.1, g₂ ω.1.2)) = rvEnt μ₁ g₁ + rvEnt μ₂ g₂ := fun g₁ g₂ => by
    unfold rvEnt; rw [show (fun ω : (Ω₁ × Ω₂) × Ω₃ => (g₁ ω.1.1, g₂ ω.1.2)) =
      ((fun p : _ × Ω₂ => (p.1, g₂ p.2)) ∘ (fun p : Ω₁ × Ω₂ => (g₁ p.1, p.2))) ∘ Prod.fst from rfl,
      ← pushDist_comp, pushDist_fst_prodProbDist, ← pushDist_comp, pushDist_prod_left, pushDist_prod_right,
      entropy2_prodProbDist]
  rw [rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => (fA ω.1.1, (fC₁ ω.1.1, fC₂ ω.1.2)))
      (fun ω => ((fA ω.1.1, fC₁ ω.1.1), fC₂ ω.1.2)) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => (fD ω.1.2, (fC₁ ω.1.1, fC₂ ω.1.2)))
      (fun ω => (fC₁ ω.1.1, (fD ω.1.2, fC₂ ω.1.2))) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => ((fA ω.1.1, fD ω.1.2), (fC₁ ω.1.1, fC₂ ω.1.2)))
      (fun ω => ((fA ω.1.1, fC₁ ω.1.1), (fD ω.1.2, fC₂ ω.1.2))) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    hprod (fun ω₁ => (fA ω₁, fC₁ ω₁)) fC₂, hprod fC₁ (fun ω₂ => (fD ω₂, fC₂ ω₂)),
    hprod (fun ω₁ => (fA ω₁, fC₁ ω₁)) (fun ω₂ => (fD ω₂, fC₂ ω₂)), hprod fC₁ fC₂]; ring
/-- Dropping an independent product factor `ω.2` from the conditioning of `rvCondInfo`. -/
theorem rvCondInfo_drop_indep_cond {Ω₁ Ω₂ α β γ : Type} [Fintype Ω₁] [Fintype Ω₂] [Fintype α]
    [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] (μ₁ : ProbDist Ω₁) (μ₂ : ProbDist Ω₂)
    (fA : Ω₁ → α) (fB : Ω₁ → β) (fC : Ω₁ → γ) :
    rvCondInfo (prodProbDist μ₁ μ₂) (fun ω => fA ω.1) (fun ω => fB ω.1) (fun ω => (ω.2, fC ω.1)) =
      rvCondInfo μ₁ fA fB fC := by
  let μ := prodProbDist μ₁ μ₂
  have hprod : ∀ {A : Type} [Fintype A] (g : Ω₁ → A), rvEnt μ (fun ω => (g ω.1, ω.2)) = rvEnt μ₁ g + entropy2 μ₂ :=
    fun g => by unfold rvEnt; rw [pushDist_prod_left, entropy2_prodProbDist]
  rw [rvCondInfo_eq_rvEnt, rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => (fA ω.1, (ω.2, fC ω.1)))
      (fun ω => ((fA ω.1, fC ω.1), ω.2)) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => (fB ω.1, (ω.2, fC ω.1)))
      (fun ω => ((fB ω.1, fC ω.1), ω.2)) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => ((fA ω.1, fB ω.1), (ω.2, fC ω.1)))
      (fun ω => (((fA ω.1, fB ω.1), fC ω.1), ω.2)) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => (ω.2, fC ω.1)) (fun ω => (fC ω.1, ω.2))
      (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    hprod (fun ω₁ => (fA ω₁, fC ω₁)), hprod (fun ω₁ => (fB ω₁, fC ω₁)),
    hprod (fun ω₁ => ((fA ω₁, fB ω₁), fC ω₁)), hprod fC]; ring
/-- Rewriting `rvCondInfo` of `prependHeaderCoordProto` into `(mkHdr, inner localView)` with `PreC` split out. -/
theorem prependHeaderCoordProto_rvCondInfo_eq {k R : Nat}
    {ΩX α_out α_in β PreC Hdr α γ : Type} {PreP : Fin k → Type}
    [Fintype ΩX] [Fintype PreC] [Nonempty PreC] [Fintype Hdr] [Nonempty Hdr]
    [∀ i, Fintype (PreP i)] [∀ i, Nonempty (PreP i)] [Fintype α] [Nonempty α] [Fintype γ]
    (inner : CoordPrivProto k R α_in β) (preCoordDist : ProbDist PreC) (prePlayerDist : ∀ i, ProbDist (PreP i))
    (mkHdr : PreC → Fin k → Hdr) (mkInput : (i : Fin k) → α_out → PreP i → Hdr → α_in)
    (μX : ProbDist ΩX) (mkX : ΩX → Fin k → α_out) (fA : ΩX → α) (fC : ΩX → γ) (i : Fin k) :
    let P := prependHeaderCoordProto inner preCoordDist prePlayerDist mkHdr mkInput
    let μPre := prodProbDist preCoordDist (piProbDist PreP prePlayerDist)
    rvCondInfo (prodProbDist μX P.allCoinsDist) (fun ω => fA ω.1)
      (fun ω => P.localView i (mkX ω.1) ω.2.1 ω.2.2) (fun ω => fC ω.1) =
    rvCondInfo (prodProbDist (prodProbDist μX μPre) inner.allCoinsDist) (fun ω => fA ω.1.1)
      (fun ω => (mkHdr ω.1.2.1 i, inner.localView i
        (fun p => mkInput p (mkX ω.1.1 p) (ω.1.2.2 p) (mkHdr ω.1.2.1 p)) ω.2.1 ω.2.2))
      (fun ω => fC ω.1.1) := by
  intro P μPre
  let e : (ΩX × (P.PrivCoord × ∀ p, P.PrivCoin p)) ≃
      ((ΩX × (PreC × ∀ p, PreP p)) × (inner.PrivCoord × ∀ p, inner.PrivCoin p)) :=
    { toFun := fun ω => ((ω.1, (ω.2.1.1, fun p => (ω.2.2 p).1)), (ω.2.1.2, fun p => (ω.2.2 p).2))
      invFun := fun ω => (ω.1.1, ((ω.1.2.1, ω.2.1), fun p => (ω.1.2.2 p, ω.2.2 p)))
      left_inv := fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl, right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, ⟨_, _⟩⟩ => rfl }
  have hpush : pushDist e (prodProbDist μX P.allCoinsDist) =
      prodProbDist (prodProbDist μX μPre) inner.allCoinsDist :=
    pushDist_equiv_of_p_eq e _ _ fun ⟨x, ⟨rc, rp⟩⟩ => by
      change μX.p x * ((preCoordDist.p rc.1 * inner.coordCoinDist.p rc.2) *
          (∏ p : Fin k, (prePlayerDist p).p (rp p).1 * (inner.coinDist p).p (rp p).2)) =
        (μX.p x * (preCoordDist.p rc.1 * ∏ p : Fin k, (prePlayerDist p).p (rp p).1)) *
          (inner.coordCoinDist.p rc.2 * ∏ p : Fin k, (inner.coinDist p).p (rp p).2)
      rw [Finset.prod_mul_distrib]; ring
  rw [← hpush, rvCondInfo_pushDist,
    show (fun ω : ΩX × (P.PrivCoord × ∀ p, P.PrivCoin p) => P.localView i (mkX ω.1) ω.2.1 ω.2.2) =
      fun ω => (Equiv.prodAssoc Hdr (inner.Hdr i) (LocalView R)).symm (mkHdr (e ω).1.2.1 i,
        inner.localView i (fun p => mkInput p (mkX (e ω).1.1 p) ((e ω).1.2.2 p) (mkHdr (e ω).1.2.1 p))
          (e ω).2.1 (e ω).2.2) from funext fun ⟨x, ⟨rc, rp⟩⟩ => Prod.ext rfl (congrArg (projView i)
      (prependHeaderCoordProto_eval_eq inner preCoordDist prePlayerDist mkHdr mkInput (mkX x) rc rp).1)]
  exact rvCondInfo_congr_inj _ _ _ _ _ (g₁ := fun x => x) (g₂ := (Equiv.prodAssoc _ _ _).symm)
    (fun _ _ h => h) (Equiv.prodAssoc _ _ _).symm.injective (fun _ _ => Iff.rfl)

/-! ## Section 4: Master Direct-Sum Engine, Column-First `zetaDist`, & `[CM15-E5]` -/
/-- Exact count: uniform distribution `unifDist α` sums to `1`. -/
noncomputable def unifDist (α : Type) [Fintype α] [Nonempty α] : ProbDist α where
  p _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := div_nonneg zero_le_one (Nat.cast_nonneg _)
  sum_one := by
    simp [div_eq_mul_inv, mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr (Fintype.card_ne_zero (α := α)))]
/-- Unrolling a uniform independent first coordinate `ω.1 : ι` out of `rvCondInfo`. -/
theorem card_mul_rvCondInfo_unif_fst {ι Ω α β γ : Type} [Fintype ι] [Nonempty ι] [Fintype Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ]
    (ν : ProbDist Ω) (fA : ι → Ω → α) (fB : ι → Ω → β) (fC : ι → Ω → γ) :
    (Fintype.card ι : ℝ) * rvCondInfo (prodProbDist (unifDist ι) ν)
      (fun ω => fA ω.1 ω.2) (fun ω => fB ω.1 ω.2) (fun ω => (ω.1, fC ω.1 ω.2)) =
    ∑ j : ι, rvCondInfo ν (fA j) (fB j) (fC j) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  let μ := prodProbDist (unifDist ι) ν
  have hcm : ∀ {ξ : Type} [Fintype ξ] [Nonempty ξ] (g : ι → Ω → ξ),
      (Fintype.card ι : ℝ) * (rvEnt μ (fun ω => (ω.1, g ω.1 ω.2)) - rvEnt μ Prod.fst) = ∑ j : ι, rvEnt ν (g j) :=
    fun g => by
      let K := pushDist (fun ω : ι × Ω => (g ω.1 ω.2, ω.1)) μ
      have hsnd : sndMarginal K = unifDist ι := (sndMarginal_pushDist _ _ μ).trans (pushDist_fst_prodProbDist _ _)
      have hcf : ∀ j : ι, condFst K j = pushDist (g j) ν := fun j => by
        have hpos : 0 < (unifDist ι).p j := div_pos zero_lt_one hcard
        ext x; unfold condFst; simp only [hsnd, hpos, ↓reduceDIte]
        have hKp : K.p (x, j) = (unifDist ι).p j * (pushDist (g j) ν).p x := by
          dsimp only [K]; rw [pushDist_p, pushDist_p, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_eq_single j]
          · exact Finset.sum_congr rfl fun ω _ => by
              unfold μ prodProbDist; dsimp only; by_cases h : g j ω = x <;> simp [h]
          · intro j' _ hne; exact Finset.sum_eq_zero fun _ _ => by
              simp [show ¬ (g j' _, j') = (x, j) from fun e => hne (Prod.mk.inj e).2]
          · intro h; exact absurd (Finset.mem_univ j) h
        change K.p (x, j) / (unifDist ι).p j = _; rw [hKp, mul_div_cancel_left₀ _ hpos.ne']
      rw [rvEnt_congr_fiber μ (fun ω => (ω.1, g ω.1 ω.2)) (fun ω => (g ω.1 ω.2, ω.1))
          (fun _ _ => by simp only [Prod.ext_iff]; tauto),
        show rvEnt μ Prod.fst = entropy2 (sndMarginal K) from by
          unfold rvEnt; rw [← sndMarginal_pushDist (fun ω : ι × Ω => g ω.1 ω.2) Prod.fst μ],
        show rvEnt μ (fun ω => (g ω.1 ω.2, ω.1)) = entropy2 K from rfl,
        ← condEntropy2_eq_sub, condEntropy2_eq_expect, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [hsnd, hcf j]; change (Fintype.card ι : ℝ) * ((1 / (Fintype.card ι : ℝ)) * rvEnt ν (g j)) = _
        rw [← mul_assoc, mul_one_div_cancel hcard.ne', one_mul]
  rw [rvCondInfo_eq_rvEnt,
    rvEnt_congr_fiber μ (fun ω => (fA ω.1 ω.2, (ω.1, fC ω.1 ω.2)))
      (fun ω => (ω.1, (fA ω.1 ω.2, fC ω.1 ω.2))) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => (fB ω.1 ω.2, (ω.1, fC ω.1 ω.2)))
      (fun ω => (ω.1, (fB ω.1 ω.2, fC ω.1 ω.2))) (fun _ _ => by simp only [Prod.ext_iff]; tauto),
    rvEnt_congr_fiber μ (fun ω => ((fA ω.1 ω.2, fB ω.1 ω.2), (ω.1, fC ω.1 ω.2)))
      (fun ω => (ω.1, ((fA ω.1 ω.2, fB ω.1 ω.2), fC ω.1 ω.2))) (fun _ _ => by simp only [Prod.ext_iff]; tauto)]
  have h1 := hcm (fun j ω => (fA j ω, fC j ω)); have h2 := hcm (fun j ω => (fB j ω, fC j ω))
  have h3 := hcm (fun j ω => ((fA j ω, fB j ω), fC j ω)); have h4 := hcm (fun j ω => fC j ω)
  simp_rw [rvCondInfo_eq_rvEnt, Finset.sum_sub_distrib, Finset.sum_add_distrib]; linarith
/-- Coordinate-split conditional independence on `prodProbDist (piProbDist _ ν) μ₃` at index `j`. -/
theorem piProbDist_cond_indep_at {n : Nat} {β Ω₃ α δ γ₁ γ₂ : Type}
    [Fintype β] [Fintype Ω₃] [Fintype α] [Fintype δ] [Fintype γ₁] [Fintype γ₂]
    [Nonempty α] [Nonempty δ] (ν : Fin n → ProbDist β) (μ₃ : ProbDist Ω₃) (j : Fin n)
    (fA : β → α) (fD : ({ t : Fin n // t ≠ j } → β) → δ)
    (fC₁ : β → γ₁) (fC₂ : ({ t : Fin n // t ≠ j } → β) × Ω₃ → γ₂) :
    rvCondInfo (prodProbDist (piProbDist (fun _ : Fin n => β) ν) μ₃)
      (fun ω => fA (ω.1 j)) (fun ω => fD (fun t => ω.1 t.val))
      (fun ω => (fC₁ (ω.1 j), fC₂ (fun t => ω.1 t.val, ω.2))) = 0 := by
  let μR := piProbDistGen (fun _ : { t : Fin n // t ≠ j } => β) (fun t => ν t.val)
  let split : (Fin n → β) × Ω₃ ≃ (β × (({ t : Fin n // t ≠ j } → β) × Ω₃)) × Unit :=
    { toFun := fun p => ((p.1 j, (fun t => p.1 t.val, p.2)), ())
      invFun := fun q => (fun t => if h : t = j then q.1.1 else q.1.2.1 ⟨t, h⟩, q.1.2.2)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun t => by by_cases h : t = j <;> simp [h]) rfl
      right_inv := fun ⟨⟨_, _, _⟩, ()⟩ =>
        Prod.ext (Prod.ext (by simp) (Prod.ext (funext fun ⟨_, ht⟩ => by simp [ht]) rfl)) rfl }
  have hpush : pushDist split (prodProbDist (piProbDist (fun _ : Fin n => β) ν) μ₃) =
      prodProbDist (prodProbDist (ν j) (prodProbDist μR μ₃)) (diracProbDist ()) :=
    pushDist_equiv_of_p_eq split _ _ fun ⟨x, r⟩ => by
      change (∏ t : Fin n, (ν t).p (x t)) * μ₃.p r =
        ((ν j).p (x j) * ((∏ t : { t : Fin n // t ≠ j }, (ν t.val).p (x t.val)) * μ₃.p r)) * 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_one, mul_assoc]; congr 2
      exact Finset.prod_bij (fun t ht => (⟨t, (Finset.mem_erase.mp ht).1⟩ : { t : Fin n // t ≠ j }))
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨t, ht⟩ _ => ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩, rfl⟩) (fun _ _ => rfl)
  have h0 := prodProbDist_cond_indep (ν j) (prodProbDist μR μ₃) (diracProbDist ()) fA (fun y => fD y.1) fC₁ fC₂
  rw [← hpush, rvCondInfo_pushDist] at h0; exact h0
section DirectSum
variable {n : Nat} {β Ωc α δ γ V : Type} [Fintype β] [Fintype Ωc] [Fintype α] [Fintype δ] [Fintype γ]
  [Fintype V] [Nonempty α] [Nonempty δ] [Nonempty γ] [Nonempty V]
private theorem switched_direct_sum_half {E : Type} [Fintype E] (ν : Fin n → ProbDist β) (μc : ProbDist Ωc)
    (fA : β → α) (fB : β → δ) (fG : β → γ) (fV : (Fin n → β) × Ωc → V) (fE : Ωc → E) :
    let μ := prodProbDist (piProbDist (fun _ : Fin n => β) ν) μc
    (∑ j : Fin n, rvCondInfo μ (fun ω => fB (ω.1 j))
      (fun ω => (((fun t : { t : Fin n // t ≠ j } => fG (ω.1 t.val)),
                  (fun t : { t : Fin n // t.1 < j.1 } => fB (ω.1 t.val)),
                  (fun t : { t : Fin n // j.1 < t.1 } => fA (ω.1 t.val))), fV ω))
      (fun ω => (fA (ω.1 j), fG (ω.1 j), fE ω.2))) ≤
    rvCondInfo μ (fun ω t => fB (ω.1 t)) fV (fun ω => (fun t => fA (ω.1 t), fun t => fG (ω.1 t), fE ω.2)) := by
  intro μ; rw [rvCondInfo_telescope μ (fun ω t => fB (ω.1 t)) fV _]; refine Finset.sum_le_sum fun j _ => ?_
  let ne_lt : ∀ {t : Fin n}, t.1 < j.1 → t ≠ j := fun h e => Nat.ne_of_lt h (congrArg Fin.val e)
  let ne_gt : ∀ {t : Fin n}, j.1 < t.1 → t ≠ j := fun h e => Nat.ne_of_gt h (congrArg Fin.val e)
  let D₁ : (Fin n → β) × Ωc → _ := fun ω => ((fun t : { t : Fin n // t ≠ j } => fG (ω.1 t.val)),
    (fun t : { t : Fin n // t.1 < j.1 } => fB (ω.1 t.val)), (fun t : { t : Fin n // j.1 < t.1 } => fA (ω.1 t.val)))
  have hD1 : rvCondInfo μ (fun ω => fB (ω.1 j)) D₁ (fun ω => (fA (ω.1 j), fG (ω.1 j), fE ω.2)) = 0 :=
    (rvCondInfo_congr_cond μ _ _ _ _ fun _ _ => by simp only [Prod.ext_iff]; tauto).trans <|
      piProbDist_cond_indep_at ν μc j fB (fun y => ((fun t => fG (y t)),
        (fun t : { t : Fin n // t.1 < j.1 } => fB (y ⟨t.1, ne_lt t.2⟩)),
        (fun t : { t : Fin n // j.1 < t.1 } => fA (y ⟨t.1, ne_gt t.2⟩)))) (fun b => (fA b, fG b)) (fun yc => fE yc.2)
  have hD2 : rvCondInfo μ (fun ω => fB (ω.1 j)) (fun ω (t : { t : Fin n // t.1 < j.1 }) => fA (ω.1 t.val))
      (fun ω => (D₁ ω, (fA (ω.1 j), fG (ω.1 j), fE ω.2))) = 0 :=
    (rvCondInfo_congr_cond μ _ _ _ _ fun _ _ => by simp only [Prod.ext_iff]; tauto).trans <|
      piProbDist_cond_indep_at ν μc j fB (fun y (t : { t : Fin n // t.1 < j.1 }) => fA (y ⟨t.1, ne_lt t.2⟩))
        (fun b => (fA b, fG b)) (fun yc => (((fun t => fG (yc.1 t)),
          (fun t : { t : Fin n // t.1 < j.1 } => fB (yc.1 ⟨t.1, ne_lt t.2⟩)),
          (fun t : { t : Fin n // j.1 < t.1 } => fA (yc.1 ⟨t.1, ne_gt t.2⟩))), fE yc.2))
  refine ((fact13_condInfo_exchange μ (fun ω => fB (ω.1 j)) fV D₁ _ hD1).1.le.trans
    (fact13_condInfo_exchange μ (fun ω => fB (ω.1 j)) fV _ _ hD2).2).trans_eq <|
    rvCondInfo_congr_cond μ (fun ω => fB (ω.1 j)) fV _ _ fun _ _ => ?_
  simp only [Prod.ext_iff, funext_iff]
  refine ⟨fun ⟨hlt, hA, hG, hE⟩ => ⟨fun t => hA t.1, ⟨fun t => hG t.1, hlt, fun t => hA t.1⟩, hA j, hG j, hE⟩,
    fun ⟨hAlt, ⟨hGoff, hBlt, hAgt⟩, hAj, hGj, hE⟩ => ⟨hBlt, fun t => ?_, fun t => ?_, hE⟩⟩
  · rcases Nat.lt_trichotomy t.1 j.1 with h | h | h <;> [exact hAlt ⟨t, h⟩; exact (Fin.ext h) ▸ hAj; exact hAgt ⟨t, h⟩]
  · by_cases ht : t = j <;> [exact ht ▸ hGj; exact hGoff ⟨t, ht⟩]
/-- **Master Direct-Sum Telescoping Inequality (`abstract_switched_direct_sum`):**
Unifies `CM15` `Theorem 6` / `Lemma 8` and `Theorem 9` / `Lemma 11`. -/
theorem abstract_switched_direct_sum {E₁ E₂ : Type} [Fintype E₁] [Fintype E₂] (ν : Fin n → ProbDist β)
    (μc : ProbDist Ωc) (fA : β → α) (fB : β → δ) (fG : β → γ) (fV : (Fin n → β) × Ωc → V)
    (fE₁ : Ωc → E₁) (fE₂ : Ωc → E₂) :
    let μ := prodProbDist (piProbDist (fun _ : Fin n => β) ν) μc
    (∑ j : Fin n,
      (rvCondInfo μ (fun ω => fA (ω.1 j))
          (fun ω => (((fun t : { t : Fin n // t ≠ j } => fG (ω.1 t.val)),
                      (fun t : { t : Fin n // t.1 < j.1 } => fB (ω.1 t.val)),
                      (fun t : { t : Fin n // j.1 < t.1 } => fA (ω.1 t.val))), fV ω))
          (fun ω => (fB (ω.1 j), fG (ω.1 j), fE₁ ω.2)) +
        rvCondInfo μ (fun ω => fB (ω.1 j))
          (fun ω => (((fun t : { t : Fin n // t ≠ j } => fG (ω.1 t.val)),
                      (fun t : { t : Fin n // t.1 < j.1 } => fB (ω.1 t.val)),
                      (fun t : { t : Fin n // j.1 < t.1 } => fA (ω.1 t.val))), fV ω))
          (fun ω => (fA (ω.1 j), fG (ω.1 j), fE₂ ω.2)))) ≤
    rvCondInfo μ (fun ω t => fA (ω.1 t)) fV (fun ω => (fun t => fB (ω.1 t), fun t => fG (ω.1 t), fE₁ ω.2)) +
    rvCondInfo μ (fun ω t => fB (ω.1 t)) fV (fun ω => (fun t => fA (ω.1 t), fun t => fG (ω.1 t), fE₂ ω.2)) := by
  intro μ; rw [Finset.sum_add_distrib]; refine add_le_add ?_ (switched_direct_sum_half ν μc fA fB fG fV fE₂)
  let revE : (Fin n → β) × Ωc ≃ (Fin n → β) × Ωc :=
    { toFun := fun p => (fun t => p.1 (Fin.rev t), p.2), invFun := fun p => (fun t => p.1 (Fin.rev t), p.2)
      left_inv := fun ⟨_, _⟩ => Prod.ext (funext fun t => by simp) rfl
      right_inv := fun ⟨_, _⟩ => Prod.ext (funext fun t => by simp) rfl }
  have hpush : pushDist revE μ = prodProbDist (piProbDist (fun _ : Fin n => β) (fun t => ν (Fin.rev t))) μc :=
    pushDist_equiv_of_p_eq revE μ _ fun ⟨x, c⟩ => by
      change (∏ t : Fin n, (ν t).p (x t)) * μc.p c = (∏ t : Fin n, (ν (Fin.rev t)).p (x (Fin.rev t))) * μc.p c
      congr 1; exact (Fintype.prod_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
        (fun t => (ν (Fin.rev t)).p (x (Fin.rev t))) (fun t => (ν t).p (x t)) (fun t => by simp)).symm
  have hrev := switched_direct_sum_half (fun t => ν (Fin.rev t)) μc fB fA fG (fV ∘ revE) fE₁
  dsimp only at hrev; rw [← hpush, rvCondInfo_pushDist] at hrev
  have hR : rvCondInfo μ ((fun ω t => fA (ω.1 t)) ∘ revE) ((fV ∘ revE) ∘ revE)
      ((fun ω => (fun t => fB (ω.1 t), fun t => fG (ω.1 t), fE₁ ω.2)) ∘ revE) =
      rvCondInfo μ (fun ω t => fA (ω.1 t)) fV (fun ω => (fun t => fB (ω.1 t), fun t => fG (ω.1 t), fE₁ ω.2)) := by
    rw [show (fV ∘ revE) ∘ revE = fV from funext fun ⟨_, _⟩ => by simp [revE]]
    have h1 := rvCondInfo_congr_inj μ (fun ω t => fA (ω.1 (Fin.rev t))) fV
      (fun ω => (fun t => fB (ω.1 (Fin.rev t)), fun t => fG (ω.1 (Fin.rev t)), fE₁ ω.2))
      (fun ω => (fun t => fB (ω.1 t), fun t => fG (ω.1 t), fE₁ ω.2))
      (g₁ := fun u : Fin n → α => fun t => u (Fin.rev t)) (g₂ := fun x => x)
      (fun _ _ h => funext fun t => by simpa using congrFun h (Fin.rev t)) (fun _ _ h => h) fun _ _ => by
        simp only [Prod.ext_iff, funext_iff]; exact
          ⟨fun ⟨h1, h2, h3⟩ => ⟨fun t => by simpa using h1 (Fin.rev t), fun t => by simpa using h2 (Fin.rev t), h3⟩,
           fun ⟨h1, h2, h3⟩ => ⟨fun t => h1 _, fun t => h2 _, h3⟩⟩
    simpa only [Function.comp_def, revE, Equiv.coe_fn_mk, Fin.rev_rev] using h1.symm
  rw [hR] at hrev; refine le_trans (le_of_eq ?_) hrev
  refine Finset.sum_bij (fun j _ => Fin.rev j) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.rev_injective h) (fun j _ => ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩) fun j _ => ?_
  rw [rvCondInfo_pushDist]
  let gTuple : ((({ t : Fin n // t ≠ j } → γ) × ({ t : Fin n // t.1 < j.1 } → δ) ×
      ({ t : Fin n // j.1 < t.1 } → α)) × V) →
      ((({ t : Fin n // t ≠ Fin.rev j } → γ) × ({ t : Fin n // t.1 < (Fin.rev j).1 } → α) ×
      ({ t : Fin n // (Fin.rev j).1 < t.1 } → δ)) × V) := fun p =>
    (((fun t => p.1.1 ⟨Fin.rev t.1, fun e => t.2 (Fin.rev_injective (by simpa [Fin.rev_rev] using e))⟩),
      (fun t => p.1.2.2 ⟨Fin.rev t.1, by have := t.2; simp [Fin.val_rev] at this ⊢; omega⟩),
      (fun t => p.1.2.1 ⟨Fin.rev t.1, by have := t.2; simp [Fin.val_rev] at this ⊢; omega⟩)), p.2)
  have hg_inj : Function.Injective gTuple := fun ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by
    simp only [gTuple, Prod.mk.injEq, funext_iff] at h; rcases h with ⟨⟨ha, hc, hb⟩, hv⟩
    exact Prod.ext (Prod.ext (funext fun ⟨t, ht⟩ => by
        simpa [Fin.rev_rev] using ha ⟨Fin.rev t, fun e => ht (Fin.rev_injective (by simpa using e))⟩)
      (Prod.ext (funext fun ⟨t, ht⟩ => by simpa [Fin.rev_rev] using hb ⟨Fin.rev t, by simp [Fin.val_rev]; omega⟩)
        (funext fun ⟨t, ht⟩ => by simpa [Fin.rev_rev] using hc ⟨Fin.rev t, by simp [Fin.val_rev]; omega⟩))) hv
  simpa only [Function.comp_def, revE, Equiv.coe_fn_mk, gTuple, Fin.rev_rev] using (rvCondInfo_congr_inj μ
    (fun ω => fA (ω.1 j)) (fun ω => (((fun t : { t : Fin n // t ≠ j } => fG (ω.1 t.val)),
      (fun t : { t : Fin n // t.1 < j.1 } => fB (ω.1 t.val)),
      (fun t : { t : Fin n // j.1 < t.1 } => fA (ω.1 t.val))), fV ω))
    (fun ω => (fB (ω.1 j), fG (ω.1 j), fE₁ ω.2)) (fun ω => (fB (ω.1 j), fG (ω.1 j), fE₁ ω.2))
    (g₁ := fun x => x) (g₂ := gTuple) (fun _ _ h => h) hg_inj (fun _ _ => Iff.rfl)).symm
end DirectSum
/-- Generic slot-swap coupling used by both `Theorem 6` (`Tribes → Disj_ℓ`) and `Theorem 9` (`Disj_ℓ → Disj_2`). -/
def swapSlot {k n : Nat} {Pub Bit : Type} (J : Fin n) (l : Pub × (Fin k → Bit))
    (off : Fin n → Pub × (Fin k → Bit)) (pp : Fin k → Fin n → Bit) : Fin n → Pub × (Fin k → Bit) :=
  fun t => if t = J then l else if t.1 < J.1 then ((off t).1, fun p => pp p t) else off t
/-- `swapSlot` pushes the independent input + preamble distribution onto `unifDist (Fin n) ⊗ slotDist^n`. -/
theorem swap_slot_pushDist {k n : Nat} [NeZero n] {Pub Bit : Type} [Fintype Pub] [Fintype Bit]
    (μPub : ProbDist Pub) (νBit : ProbDist Bit) :
    let slotDist := prodProbDist μPub (piProbDist (fun _ : Fin k => Bit) fun _ => νBit)
    let ppDist := piProbDist (fun _ : Fin k => Fin n → Bit) fun _ => piProbDist (fun _ : Fin n => Bit) fun _ => νBit
    pushDist (fun ω : (Pub × (Fin k → Bit)) × ((Fin n × (Fin n → Pub × (Fin k → Bit))) × (Fin k → Fin n → Bit)) =>
        (ω.2.1.1, swapSlot ω.2.1.1 ω.1 ω.2.1.2 ω.2.2))
      (prodProbDist slotDist (prodProbDist (prodProbDist (unifDist (Fin n)) (piProbDist _ fun _ => slotDist)) ppDist)) =
    prodProbDist (unifDist (Fin n)) (piProbDist (fun _ : Fin n => Pub × (Fin k → Bit)) fun _ => slotDist) := by
  intro slotDist ppDist; let Slot := Pub × (Fin k → Bit)
  let e : (Slot × ((Fin n × (Fin n → Slot)) × (Fin k → Fin n → Bit))) ≃
      ((Fin n × (Fin n → Slot)) × (Slot × (Fin k → Fin n → Bit))) :=
    { toFun := fun ⟨l, ⟨⟨J, off⟩, pp⟩⟩ =>
        ((J, swapSlot J l off pp), (off J, fun p t => if t.1 < J.1 then (off t).2 p else pp p t))
      invFun := fun ⟨⟨J, S⟩, ⟨l', pp'⟩⟩ =>
        (S J, ((J, fun t => if t = J then l' else if t.1 < J.1 then ((S t).1, fun p => pp' p t) else S t),
               fun p t => if t.1 < J.1 then (S t).2 p else pp' p t))
      left_inv := fun ⟨_, ⟨⟨J, _⟩, _⟩⟩ => Prod.ext (by simp [swapSlot]) (Prod.ext (Prod.ext rfl (funext fun t => by
        by_cases h1 : t = J; · subst h1; simp
        · by_cases h2 : t.1 < J.1 <;> simp [swapSlot, h1, h2])) (funext fun _ => funext fun t => by
        by_cases h2 : t.1 < J.1
        · simp [swapSlot, show t ≠ J from fun e => Nat.ne_of_lt h2 (congrArg Fin.val e), h2]
        · simp [h2]))
      right_inv := fun ⟨⟨J, _⟩, ⟨_, _⟩⟩ => Prod.ext (Prod.ext rfl (funext fun t => by
        by_cases h1 : t = J; · subst h1; simp [swapSlot]
        · by_cases h2 : t.1 < J.1 <;> simp [swapSlot, h1, h2])) (Prod.ext (by simp) (funext fun _ => funext fun t => by
        by_cases h2 : t.1 < J.1
        · simp [show t ≠ J from fun e => Nat.ne_of_lt h2 (congrArg Fin.val e), h2]
        · simp [h2])) }
  have heq : pushDist e (prodProbDist slotDist
      (prodProbDist (prodProbDist (unifDist (Fin n)) (piProbDist _ fun _ => slotDist)) ppDist)) =
      prodProbDist (prodProbDist (unifDist (Fin n)) (piProbDist _ fun _ => slotDist)) (prodProbDist slotDist ppDist) :=
    pushDist_equiv_of_p_eq e _ _ fun ⟨l, ⟨⟨J, off⟩, pp⟩⟩ => by
      have hcomm : ∀ (f : Fin k → Fin n → Bit), ppDist.p f = ∏ t : Fin n, ∏ p : Fin k, νBit.p (f p t) := fun f => by
        change (∏ p : Fin k, ∏ t : Fin n, νBit.p (f p t)) = _; exact Finset.prod_comm
      change slotDist.p l * (((unifDist (Fin n)).p J * (∏ t : Fin n, slotDist.p (off t))) * ppDist.p pp) =
        ((unifDist (Fin n)).p J * (∏ t : Fin n, slotDist.p (swapSlot J l off pp t))) *
          (slotDist.p (off J) * ppDist.p (fun p t => if t.1 < J.1 then (off t).2 p else pp p t))
      rw [hcomm, hcomm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ J),
          ← Finset.mul_prod_erase Finset.univ (fun t => slotDist.p (swapSlot J l off pp t)) (Finset.mem_univ J),
          ← Finset.mul_prod_erase Finset.univ (fun t => ∏ p : Fin k, νBit.p (pp p t)) (Finset.mem_univ J),
          ← Finset.mul_prod_erase Finset.univ (fun t => ∏ p : Fin k, νBit.p (if t.1 < J.1 then (off t).2 p else pp p t))
            (Finset.mem_univ J)]
      have hoff_eq : (∏ t ∈ Finset.univ.erase J, slotDist.p (off t)) *
          (∏ t ∈ Finset.univ.erase J, ∏ p : Fin k, νBit.p (pp p t)) =
          (∏ t ∈ Finset.univ.erase J, slotDist.p (swapSlot J l off pp t)) *
          (∏ t ∈ Finset.univ.erase J, ∏ p : Fin k, νBit.p (if t.1 < J.1 then (off t).2 p else pp p t)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun t ht => ?_
        dsimp only [swapSlot, slotDist, prodProbDist, piProbDist]; simp only [(Finset.mem_erase.mp ht).1, ↓reduceIte]
        by_cases hlt : t.1 < J.1 <;> [ (simp only [hlt, ↓reduceIte]; ring); simp only [hlt, ↓reduceIte] ]
      rw [show swapSlot J l off pp J = l by simp [swapSlot]]; simp only [lt_self_iff_false, ↓reduceIte]
      linear_combination (slotDist.p l * (unifDist (Fin n)).p J * slotDist.p (off J) *
        (∏ p : Fin k, νBit.p (pp p J))) * hoff_eq
  rw [show (fun ω => (ω.2.1.1, swapSlot ω.2.1.1 ω.1 ω.2.1.2 ω.2.2)) = Prod.fst ∘ e from rfl,
    ← pushDist_comp, heq, pushDist_fst_prodProbDist]
/-- Flat header embedding used by both `Theorem 6` and `Theorem 9` when invoking `abstract_switched_direct_sum`. -/
def hdrFlatMap {n : Nat} {α δ γ V : Type} (j : Fin n) (d₀ : δ) (g₀ : γ)
    (p : ((({ t : Fin n // t ≠ j } → γ) × ({ t : Fin n // t.1 < j.1 } → δ) ×
      ({ t : Fin n // j.1 < t.1 } → α)) × V)) : ((Fin n → δ ⊕ α) × (Fin n → γ)) × V :=
  (((fun t : Fin n => if h1 : t.1 < j.1 then Sum.inl (p.1.2.1 ⟨t, h1⟩)
      else if h2 : j.1 < t.1 then Sum.inr (p.1.2.2 ⟨t, h2⟩) else Sum.inl d₀),
    (fun t : Fin n => if h : t = j then g₀ else p.1.1 ⟨t, h⟩)), p.2)
/-- Injectivity of `hdrFlatMap`. -/
theorem hdrFlatMap_injective {n : Nat} {α δ γ V : Type} (j : Fin n) (d₀ : δ) (g₀ : γ) :
    Function.Injective (hdrFlatMap (α := α) (V := V) j d₀ g₀) := by
  intro ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h; simp only [hdrFlatMap, Prod.mk.injEq, funext_iff] at h
  rcases h with ⟨⟨hbc, ha⟩, hv⟩
  refine Prod.ext (Prod.ext (funext fun ⟨t, ht⟩ => by simpa [ht] using ha t)
    (Prod.ext (funext fun ⟨t, ht⟩ => by simpa [ht] using hbc t)
      (funext fun ⟨t, ht⟩ => by simpa [Nat.not_lt.mpr ht.le, ht] using hbc t))) hv
/-- Bernoulli `(1/3)` switch distribution (`true` with probability `1/3`, `false` with `2/3`). -/
noncomputable def bernOneThird : ProbDist Bool where
  p b := if b then 1 / 3 else 2 / 3
  nonneg b := by cases b <;> norm_num
  sum_one := by simp [Fintype.sum_bool]; norm_num
/-- Unplanted `IpSample(m, z)` bit rule for processor `i`: `0` at `z`, `1` if `m = true`, else `b`. -/
def ipBit {k : Nat} (m : Bool) (z i : Fin k) (b : Bool) : Bool := if i = z then false else if m then true else b
/-- `1`-planted bit rule: `true` on planted column `r = W`, else `ipBit (M r) (Z r) i b`. -/
def plantBit {k ℓ : Nat} (M : Fin ℓ → Bool) (Z : Fin ℓ → Fin k) (W : Fin ℓ) (i : Fin k) (r : Fin ℓ) (b : Bool) : Bool :=
  if r = W then true else ipBit (M r) (Z r) i b
/-- Single-column latent sample `((m, z), b)` generating one column of `ζ_ℓ`. -/
abbrev ColLatent (k : Nat) : Type := (Bool × Fin k) × (Fin k → Bool)
/-- Independent latent distribution on one column `ColLatent k`. -/
noncomputable def colLatentDist (k : Nat) [NeZero k] : ProbDist (ColLatent k) :=
  prodProbDist (prodProbDist bernOneThird (unifDist (Fin k))) (piProbDist _ fun _ : Fin k => unifDist Bool)
/-- Unplanted `IpSample` block distribution on `(M, Z, X)` (without `1`-planting column `W`). -/
noncomputable def ipSampleBlockDist (k ℓ : Nat) [NeZero k] :
    ProbDist ((Fin ℓ → Bool) × (Fin ℓ → Fin k) × (Fin k → Fin ℓ → Bool)) :=
  pushDist (fun C : Fin ℓ → ColLatent k =>
      (fun r => (C r).1.1, fun r => (C r).1.2, fun i r => ipBit (C r).1.1 (C r).1.2 i ((C r).2 i)))
    (piProbDist _ fun _ : Fin ℓ => colLatentDist k)
/-- **`[CM15-E5]` Unplanted `IpSample` Witness:** without `1`-planting column `W`, every column `r`
receives `false` at processor `Z r`, so `cm15Disj k ℓ` evaluates to `false` with probability `1`. -/
theorem e5_unplanted_ipSample_always_zero (k ℓ : Nat) [NeZero k] :
    (∀ (M : Fin ℓ → Bool) (Z : Fin ℓ → Fin k) (B : Fin k → Fin ℓ → Bool),
      cm15Disj k ℓ (fun i r => ipBit (M r) (Z r) i (B i r)) = false) ∧
    probEvent (ipSampleBlockDist k ℓ) (fun t => cm15Disj k ℓ t.2.2 = true) = 0 := by
  have hdet : ∀ (M : Fin ℓ → Bool) (Z : Fin ℓ → Fin k) (B : Fin k → Fin ℓ → Bool),
      cm15Disj k ℓ (fun i r => ipBit (M r) (Z r) i (B i r)) = false := fun M Z B => by
    rw [Bool.eq_false_iff]; intro h; obtain ⟨r, hr⟩ := (cm15Disj_eq_true_iff k ℓ _).mp h
    have := hr (Z r); simp [ipBit] at this
  refine ⟨hdet, ?_⟩
  classical
  unfold probEvent ipSampleBlockDist; refine Finset.sum_eq_zero fun t _ => ?_; by_cases ht : cm15Disj k ℓ t.2.2 = true
  · simp only [ht, ↓reduceIte]; rw [pushDist_p]; exact Finset.sum_eq_zero fun C _ => by
      simp [show ¬ (fun r => (C r).1.1, fun r => (C r).1.2, fun i r => ipBit (C r).1.1 (C r).1.2 i ((C r).2 i)) = t from
        fun e => Bool.false_ne_true (by rw [← (Prod.mk.inj (Prod.mk.inj e).2).2, hdet] at ht; exact ht)]
  · simp [ht]
/-- Tuple `(M, Z, W, X)` carrying switches `M`, zero-indices `Z`, planted column `W`, and matrix `X`. -/
abbrev ZetaSample (k ℓ : Nat) : Type := (Fin ℓ → Bool) × (Fin ℓ → Fin k) × Fin ℓ × (Fin k → Fin ℓ → Bool)
/-- Map column-latent pair `(w, C)` to a `1`-planted `ZetaSample k ℓ`. -/
def colsToZeta {k ℓ : Nat} (w : Fin ℓ) (C : Fin ℓ → ColLatent k) : ZetaSample k ℓ :=
  (fun r => (C r).1.1, fun r => (C r).1.2, w,
   fun i r => if r = w then true else ipBit (C r).1.1 (C r).1.2 i ((C r).2 i))
/-- Column-first latent distribution `unifDist (Fin ℓ) ⊗ (colLatentDist k)^ℓ` generating `zetaDist k ℓ`. -/
noncomputable def zetaColsLatentDist (k ℓ : Nat) [NeZero k] [NeZero ℓ] : ProbDist (Fin ℓ × (Fin ℓ → ColLatent k)) :=
  prodProbDist (unifDist (Fin ℓ)) (piProbDist (fun _ : Fin ℓ => ColLatent k) fun _ => colLatentDist k)
/-- `1`-planted switched distribution `ζ_ℓ` on `(M, Z, W, X)` (`CM15` §2.2). -/
noncomputable def zetaDist (k ℓ : Nat) [NeZero k] [NeZero ℓ] : ProbDist (ZetaSample k ℓ) :=
  pushDist (fun wc => colsToZeta wc.1 wc.2) (zetaColsLatentDist k ℓ)
/-- **`Observation 7` (`obs7_zetaDist_supported_on_ones`):** every sample in the support of `zetaDist k ℓ`
has planted all-ones column `W`, so `cm15Disj k ℓ X = true` identically on the support of `ζ_ℓ`. -/
theorem obs7_zetaDist_supported_on_ones (k ℓ : Nat) [NeZero k] [NeZero ℓ] (s : ZetaSample k ℓ)
    (hs : 0 < (zetaDist k ℓ).p s) : cm15Disj k ℓ s.2.2.2 = true := by
  classical
  obtain ⟨wc, rfl⟩ : ∃ wc : Fin ℓ × (Fin ℓ → ColLatent k), colsToZeta wc.1 wc.2 = s := by
    by_contra hall; push Not at hall
    rw [show (zetaDist k ℓ).p s = 0 from by
      unfold zetaDist; rw [pushDist_p]; exact Finset.sum_eq_zero fun wc _ => by simp [hall wc]] at hs
    exact lt_irrefl 0 hs
  exact cm15Disj_eq_true_of_planted_col _ wc.1 fun i => by simp [colsToZeta]
/-- `m`-block i.i.d. product `ζ_ℓ^m` over `Tribes_{m,ℓ,k}` samples. -/
noncomputable def zetaTribesDist (k m ℓ : Nat) [NeZero k] [NeZero ℓ] : ProbDist (Fin m → ZetaSample k ℓ) :=
  piProbDist (fun _ : Fin m => ZetaSample k ℓ) (fun _ => zetaDist k ℓ)
/-- Input marginal of `zetaDist k ℓ` on `Fin k → Fin ℓ → Bool`. -/
noncomputable def zetaInputDist (k ℓ : Nat) [NeZero k] [NeZero ℓ] : ProbDist (Fin k → Fin ℓ → Bool) :=
  pushDist (fun s : ZetaSample k ℓ => s.2.2.2) (zetaDist k ℓ)
/-- Input marginal of `zetaTribesDist k m ℓ` on `Fin k → Fin m → Fin ℓ → Bool`. -/
noncomputable def zetaTribesInputDist (k m ℓ : Nat) [NeZero k] [NeZero ℓ] : ProbDist (Fin k → Fin m → Fin ℓ → Bool) :=
  pushDist (fun S : Fin m → ZetaSample k ℓ => fun i t r => (S t).2.2.2 i r) (zetaTribesDist k m ℓ)
/-- Mask coordinate `w : Fin ℓ` to `false` to represent `v_{-w}` at a fixed type `Fin ℓ → Bool`. -/
def maskAt {ℓ : Nat} (w : Fin ℓ) (v : Fin ℓ → Bool) : Fin ℓ → Bool := fun r => if r = w then false else v r
/-- Switched information complexity `IC_ζ(Π)` for a `Tribes_{m,ℓ,k}` protocol (`CM15` Def. 4). -/
noncomputable def switchedIC {k m ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) : ℝ :=
  let μ := prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist
  ∑ i : Fin k, (rvCondInfo μ (fun ω t r => (ω.1 t).2.2.2 i r)
      (fun ω => prot.localView i (fun p t r => (ω.1 t).2.2.2 p r) ω.2.1 ω.2.2)
      (fun ω => (fun t => (ω.1 t).1, fun t => (ω.1 t).2.1, fun t => (ω.1 t).2.2.1)) +
    rvCondInfo μ (fun ω t => (ω.1 t).1) (fun ω => prot.localView i (fun p t r => (ω.1 t).2.2.2 p r) ω.2.1 ω.2.2)
      (fun ω => (fun t r => (ω.1 t).2.2.2 i r, fun t => (ω.1 t).2.1, fun t => (ω.1 t).2.2.1)))
/-- Switched information complexity `IC_{ζ_ℓ}(Π)` for a single-block `Disj_{ℓ,k}` protocol. -/
noncomputable def switchedICDisj {k ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) : ℝ :=
  let μ := prodProbDist (zetaDist k ℓ) prot.allCoinsDist
  ∑ i : Fin k, (rvCondInfo μ (fun ω => ω.1.2.2.2 i) (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2)
      (fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2.1)) + rvCondInfo μ (fun ω => ω.1.1)
      (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2) (fun ω => (ω.1.2.2.2 i, ω.1.2.1, ω.1.2.2.1)))
/-- Partial information complexity `PIC_{ζ_ℓ}(Π)` (`CM15` Def. 5, masking planted column `W`). -/
noncomputable def partialIC {k ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) : ℝ :=
  let μ := prodProbDist (zetaDist k ℓ) prot.allCoinsDist
  ∑ i : Fin k, (rvCondInfo μ (fun ω => maskAt ω.1.2.2.1 (ω.1.2.2.2 i))
      (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2) (fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2.1)) +
    rvCondInfo μ (fun ω => maskAt ω.1.2.2.1 ω.1.1)
      (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2) (fun ω => (ω.1.2.2.2 i, ω.1.2.1, ω.1.2.2.1)))
/-- Monotonicity `PIC_{ζ_ℓ}(Π) ≤ IC_{ζ_ℓ}(Π)` (`CM15` §2.2). -/
theorem partialIC_le_switchedICDisj {k ℓ R : Nat} [NeZero k] [NeZero ℓ]
    (prot : CoordPrivProto k R (Fin ℓ → Bool) Bool) : partialIC prot ≤ switchedICDisj prot := by
  unfold partialIC switchedICDisj; refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
  · exact rvCondInfo_le_of_det_left _ _ _ _ _ fun _ _ hA hC => by rw [hA, (Prod.mk.inj (Prod.mk.inj hC).2).2]
  · exact rvCondInfo_le_of_det_left _ _ _ _ _ fun _ _ hA hC => by rw [hA, (Prod.mk.inj (Prod.mk.inj hC).2).2]

/-! ## Section 5: `Theorem 6` & `Lemma 8` (`Tribes_{m,ℓ,k} → Disj_{ℓ,k}`) -/
section TribesDirectSum
variable {k m ℓ R : Nat} [NeZero k] [NeZero m] [NeZero ℓ]
/-- Public-latent block `(W, (M, Z))` paired with `Fin k → Fin ℓ → Bool` for `Theorem 6` slot swapping. -/
abbrev ZetaPub (k ℓ : Nat) : Type := Fin ℓ × (Fin ℓ → Bool × Fin k)
/-- Single-block latent slot `(ZetaPub k ℓ, B)` used by `Theorem 6`. -/
abbrev TribesSlot (k ℓ : Nat) : Type := ZetaPub k ℓ × (Fin k → Fin ℓ → Bool)
/-- Independent distribution on `ZetaPub k ℓ`. -/
noncomputable def zetaPubDist (k ℓ : Nat) [NeZero k] [NeZero ℓ] : ProbDist (ZetaPub k ℓ) :=
  prodProbDist (unifDist (Fin ℓ))
    (piProbDist (fun _ : Fin ℓ => Bool × Fin k) fun _ => prodProbDist bernOneThird (unifDist (Fin k)))
/-- Planted `ZetaSample k ℓ` constructed from `(ZetaPub k ℓ, B)`. -/
def pubBitsToZeta {k ℓ : Nat} (s : TribesSlot k ℓ) : ZetaSample k ℓ :=
  colsToZeta s.1.1 (fun r => (s.1.2 r, fun i => s.2 i r))
/-- Header sent to each processor in `CM15` `Theorem 6` (`Tribes → Disj_ℓ`). -/
abbrev TribesHdr (k m ℓ : Nat) : Type :=
  Fin m × (Fin m → (Fin ℓ → Bool) ⊕ (Fin ℓ → Bool)) × (Fin m → (Fin ℓ → Fin k) × Fin ℓ)
/-- Coordinator preamble distribution for `Theorem 6` (`J` and `m` latent `1`-planted blocks). -/
noncomputable def tribesPreCoordDist (k m ℓ : Nat) [NeZero k] [NeZero m] [NeZero ℓ] :
    ProbDist (Fin m × (Fin m → TribesSlot k ℓ)) :=
  prodProbDist (unifDist (Fin m)) (piProbDist (fun _ : Fin m => TribesSlot k ℓ) fun _ => prodProbDist (zetaPubDist k ℓ)
    (piProbDist (fun _ : Fin k => Fin ℓ → Bool) fun _ => piProbDist (fun _ : Fin ℓ => Bool) fun _ => unifDist Bool))
/-- Per-processor preamble coin distribution for `Theorem 6`. -/
noncomputable def tribesPrePlayerDist (k m ℓ : Nat) (_ : Fin k) : ProbDist (Fin m → Fin ℓ → Bool) :=
  piProbDist (fun _ : Fin m => Fin ℓ → Bool) fun _ => piProbDist (fun _ : Fin ℓ => Bool) fun _ => unifDist Bool
/-- Coordinator header map for `Theorem 6`. -/
def tribesMkHdr {k m ℓ : Nat} [NeZero k] [NeZero ℓ]
    (pc : Fin m × (Fin m → TribesSlot k ℓ)) (i : Fin k) : TribesHdr k m ℓ :=
  (pc.1, fun t => if t.1 < pc.1.1 then Sum.inl (fun r => ((pc.2 t).1.2 r).1)
     else if pc.1.1 < t.1 then Sum.inr ((pubBitsToZeta (pc.2 t)).2.2.2 i) else Sum.inl (fun _ => false),
   fun t => if t = pc.1 then (fun _ => ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩, ⟨0, Nat.pos_of_ne_zero (NeZero.ne ℓ)⟩)
     else (fun r => ((pc.2 t).1.2 r).2, (pc.2 t).1.1))
/-- Input embedding for processor `i` in `Theorem 6`, `1`-planting column `W_t` on all `t ≠ J` (`[CM15-E5]`). -/
def tribesMkInput {k m ℓ : Nat} (i : Fin k) (x_i : Fin ℓ → Bool) (pp : Fin m → Fin ℓ → Bool)
    (h : TribesHdr k m ℓ) : Fin m → Fin ℓ → Bool :=
  fun t r => if t = h.1 then x_i r else match h.2.1 t with
    | Sum.inl M_t => plantBit M_t (h.2.2 t).1 (h.2.2 t).2 i r (pp t r) | Sum.inr X_t => X_t r
/-- **`CM15` `Theorem 6` Reduction Protocol (`tribesToDisjProto`):** reduces `Disj_{ℓ,k}` to `Tribes_{m,ℓ,k}`
with explicit off-`J` `1`-planting (`[CM15-E5]`). -/
noncomputable abbrev tribesToDisjProto (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) :
    CoordPrivProto k R (Fin ℓ → Bool) Bool :=
  prependHeaderCoordProto prot (tribesPreCoordDist k m ℓ) (tribesPrePlayerDist k m ℓ) tribesMkHdr tribesMkInput
/-- **`Theorem 6` Correctness (`[CM15-E5]`):** off-`J` `1`-planting forces every off-`J` block to evaluate `true`. -/
theorem theorem6_tribes_to_disj_correct (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) {δ : ℝ}
    (hprot : prot.ComputesWithinErr (cm15Tribes k m ℓ) δ) :
    (tribesToDisjProto prot).ComputesWithinErr (cm15Disj k ℓ) δ :=
  prependHeaderCoordProto_correct_of_collapse prot (tribesPreCoordDist k m ℓ) (tribesPrePlayerDist k m ℓ)
    tribesMkHdr tribesMkInput (cm15Tribes k m ℓ) (cm15Disj k ℓ) hprot fun x pc pp => by
      have hoff : ∀ t : Fin m, t ≠ pc.1 →
          cm15Disj k ℓ (fun i => tribesMkInput i (x i) (pp i) (tribesMkHdr pc i) t) = true := fun t ht =>
        cm15Disj_eq_true_of_planted_col _ (pc.2 t).1.1 fun i => by
          dsimp only [tribesMkInput, tribesMkHdr, pubBitsToZeta, colsToZeta]
          rcases Nat.lt_or_gt_of_ne (fun e => ht (Fin.ext e)) with hlt | hgt <;>
            [simp [ht, hlt, plantBit]; simp [ht, Nat.not_lt.mpr hgt.le, hgt]]
      rw [cm15Tribes_collapse_at _ pc.1 hoff]; congr 1; funext i r; simp [tribesMkInput, tribesMkHdr]
/-- **`Theorem 6` Information Direct Sum:** `m * IC_{ζ_ℓ}(tribesToDisjProto prot) ≤ IC_{ζ_ℓ^m}(prot)`. -/
theorem theorem6_tribes_to_disj_ic (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) :
    (m : ℝ) * switchedICDisj (tribesToDisjProto prot) ≤ switchedIC prot := by
  unfold switchedICDisj switchedIC; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  let νBit : ProbDist (Fin ℓ → Bool) := piProbDist _ fun _ : Fin ℓ => unifDist Bool
  let slotDist := prodProbDist (zetaPubDist k ℓ) (piProbDist (fun _ : Fin k => Fin ℓ → Bool) fun _ => νBit)
  let PreT := (Fin m × (Fin m → TribesSlot k ℓ)) × (Fin k → Fin m → Fin ℓ → Bool)
  let Coins := prot.PrivCoord × ∀ p, prot.PrivCoin p
  let μPre : ProbDist PreT := prodProbDist (tribesPreCoordDist k m ℓ)
    (piProbDist (fun _ : Fin k => Fin m → Fin ℓ → Bool) (tribesPrePlayerDist k m ℓ))
  let μ0 := prodProbDist (prodProbDist (zetaDist k ℓ) μPre) prot.allCoinsDist
  have h1 := prependHeaderCoordProto_rvCondInfo_eq prot (tribesPreCoordDist k m ℓ) (tribesPrePlayerDist k m ℓ)
    tribesMkHdr tribesMkInput (zetaDist k ℓ) (fun s => s.2.2.2) (fun s => s.2.2.2 i) (fun s => (s.1, s.2.1, s.2.2.1)) i
  have h2 := prependHeaderCoordProto_rvCondInfo_eq prot (tribesPreCoordDist k m ℓ) (tribesPrePlayerDist k m ℓ)
    tribesMkHdr tribesMkInput (zetaDist k ℓ) (fun s => s.2.2.2) (fun s => s.1) (fun s => (s.2.2.2 i, s.2.1, s.2.2.1)) i
  dsimp only [tribesToDisjProto] at h1 h2 ⊢; rw [h1, h2]
  let fV0 := fun ω : (ZetaSample k ℓ × PreT) × Coins =>
    prot.localView i (fun p => tribesMkInput p (ω.1.1.2.2.2 p) (ω.1.2.2 p) (tribesMkHdr ω.1.2.1 p)) ω.2.1 ω.2.2
  have hslot_zeta : pushDist pubBitsToZeta slotDist = zetaDist k ℓ := by
    let eS : TribesSlot k ℓ ≃ (Fin ℓ × (Fin ℓ → ColLatent k)) :=
      ⟨fun ⟨⟨w, mz⟩, B⟩ => (w, fun r => (mz r, fun p => B p r)),
       fun ⟨w, C⟩ => ((w, fun r => (C r).1), fun p r => (C r).2 p), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
    have hs : pushDist eS slotDist = zetaColsLatentDist k ℓ :=
      pushDist_equiv_of_p_eq eS slotDist (zetaColsLatentDist k ℓ) fun ⟨⟨w, mz⟩, B⟩ => by
        change ((unifDist (Fin ℓ)).p w * ∏ r : Fin ℓ, (bernOneThird.p (mz r).1 * (unifDist (Fin k)).p (mz r).2)) *
            (∏ p : Fin k, ∏ r : Fin ℓ, (unifDist Bool).p (B p r)) =
          (unifDist (Fin ℓ)).p w * ∏ r : Fin ℓ, ((bernOneThird.p (mz r).1 * (unifDist (Fin k)).p (mz r).2) *
            ∏ p : Fin k, (unifDist Bool).p (B p r))
        rw [mul_assoc]; congr 1; rw [Finset.prod_comm, ← Finset.prod_mul_distrib]
    unfold zetaDist; rw [← hs, pushDist_comp]; rfl
  let μLat := prodProbDist (prodProbDist slotDist μPre) prot.allCoinsDist
  have hlat : pushDist (fun ω : (TribesSlot k ℓ × PreT) × Coins => ((pubBitsToZeta ω.1.1, ω.1.2), ω.2)) μLat = μ0 := by
    have h1 := pushDist_prod_left (f := fun q : TribesSlot k ℓ × PreT => (pubBitsToZeta q.1, q.2))
      (prodProbDist slotDist μPre) prot.allCoinsDist
    rw [pushDist_prod_left (f := pubBitsToZeta (k := k) (ℓ := ℓ)) slotDist μPre, hslot_zeta] at h1; exact h1
  let Φ := fun ω : (TribesSlot k ℓ × PreT) × Coins =>
    (ω.1.2.1.1, (fun t => pubBitsToZeta (swapSlot ω.1.2.1.1 ω.1.1 ω.1.2.1.2 ω.1.2.2 t), ω.2))
  let μFinal := prodProbDist (unifDist (Fin m)) (prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist)
  have hΦ : pushDist Φ μLat = μFinal := by
    let eA : (Fin m × (Fin m → ZetaSample k ℓ)) × Coins ≃ Fin m × ((Fin m → ZetaSample k ℓ) × Coins) :=
      ⟨fun ⟨⟨j, S⟩, c⟩ => (j, (S, c)), fun ⟨j, ⟨S, c⟩⟩ => ((j, S), c),
       fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
    let f1 := fun q : TribesSlot k ℓ × PreT => (q.2.1.1, fun t => pubBitsToZeta (swapSlot q.2.1.1 q.1 q.2.1.2 q.2.2 t))
    have hf1 : pushDist f1 (prodProbDist slotDist μPre) = prodProbDist (unifDist (Fin m)) (zetaTribesDist k m ℓ) := by
      have hsw' : pushDist (fun q : TribesSlot k ℓ × PreT => (q.2.1.1, swapSlot q.2.1.1 q.1 q.2.1.2 q.2.2))
          (prodProbDist slotDist μPre) = prodProbDist (unifDist (Fin m)) (piProbDist _ fun _ => slotDist) :=
        swap_slot_pushDist (k := k) (n := m) (zetaPubDist k ℓ) νBit
      rw [show f1 = (fun q : Fin m × (Fin m → TribesSlot k ℓ) => (q.1, fun t => pubBitsToZeta (q.2 t))) ∘
          (fun q => (q.2.1.1, swapSlot q.2.1.1 q.1 q.2.1.2 q.2.2)) from rfl, ← pushDist_comp, hsw',
        pushDist_prod_right (g := fun S : Fin m → TribesSlot k ℓ => fun t => pubBitsToZeta (S t)),
        pushDist_piProbDist_map, hslot_zeta]; rfl
    have h1 := pushDist_prod_left (f := f1) (prodProbDist slotDist μPre) prot.allCoinsDist
    rw [hf1] at h1; rw [show Φ = eA ∘ (fun ω => (f1 ω.1, ω.2)) from rfl, ← pushDist_comp, h1]
    exact pushDist_equiv_of_p_eq eA _ _ fun ⟨⟨_, _⟩, _⟩ => by unfold μFinal prodProbDist; dsimp [eA]; ring
  let z0k : Fin k := ⟨0, Nat.pos_of_ne_zero (NeZero.ne k)⟩; let z0ℓ : Fin ℓ := ⟨0, Nat.pos_of_ne_zero (NeZero.ne ℓ)⟩
  let hdrOf := fun (J : Fin m) (S : Fin m → ZetaSample k ℓ) =>
    (fun t => if t.1 < J.1 then Sum.inl (S t).1
              else if J.1 < t.1 then Sum.inr ((S t).2.2.2 i) else Sum.inl (fun _ => false),
     fun t => if t = J then (fun _ => z0k, z0ℓ) else ((S t).2.1, (S t).2.2.1))
  let fVf := fun ω : Fin m × ((Fin m → ZetaSample k ℓ) × Coins) =>
    prot.localView i (fun p t r => (ω.2.1 t).2.2.2 p r) ω.2.2.1 ω.2.2.2
  have hfac : ∀ ω, fV0 ((pubBitsToZeta ω.1.1, ω.1.2), ω.2) = fVf (Φ ω) ∧
      (tribesMkHdr ω.1.2.1 i).2 = hdrOf (Φ ω).1 (Φ ω).2.1 := fun ⟨⟨l, ⟨⟨J, off⟩, pp⟩⟩, c⟩ => by
    refine ⟨?_, Prod.ext (funext fun t => ?_) (funext fun t => ?_)⟩
    · dsimp only [fV0, fVf, Φ, CoordPrivProto.localView]; congr 3; funext p t r
      dsimp only [tribesMkInput, tribesMkHdr, swapSlot, pubBitsToZeta, colsToZeta, plantBit]
      by_cases h1 : t = J; · subst h1; simp
      · by_cases h2 : t.1 < J.1 <;>
          [simp [h1, h2]; simp [h1, h2, Nat.lt_of_le_of_ne (Nat.not_lt.mp h2) (fun e => h1 (Fin.ext e.symm))]]
    · dsimp only [tribesMkHdr, hdrOf, Φ, swapSlot, pubBitsToZeta, colsToZeta]
      by_cases h2 : t.1 < J.1; · simp [show t ≠ J from fun e => Nat.ne_of_lt h2 (congrArg Fin.val e), h2]
      · by_cases h3 : J.1 < t.1 <;>
          [simp [show t ≠ J from fun e => Nat.ne_of_gt h3 (congrArg Fin.val e), h2, h3]; simp [h2, h3]]
    · dsimp only [tribesMkHdr, hdrOf, Φ, swapSlot, pubBitsToZeta, colsToZeta]
      by_cases h1 : t = J; · simp [h1, z0k, z0ℓ]
      · by_cases h2 : t.1 < J.1 <;> simp [h1, h2]
  have hstep : ∀ {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
      (fA : ZetaSample k ℓ → A) (fC : ZetaSample k ℓ → C),
      (m : ℝ) * rvCondInfo μ0 (fun ω => fA ω.1.1) (fun ω => (tribesMkHdr ω.1.2.1 i, fV0 ω)) (fun ω => fC ω.1.1) =
      ∑ j : Fin m, rvCondInfo (prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist)
        (fun ω => fA (ω.1 j)) (fun ω => (hdrOf j ω.1, fVf (j, ω))) (fun ω => fC (ω.1 j)) := fun fA fC => by
    have hpull : rvCondInfo μ0 (fun ω => fA ω.1.1) (fun ω => (tribesMkHdr ω.1.2.1 i, fV0 ω)) (fun ω => fC ω.1.1) =
        rvCondInfo μ0 (fun ω => fA ω.1.1) (fun ω => ((tribesMkHdr ω.1.2.1 i).2, fV0 ω))
          (fun ω => (ω.1.2.1.1, fC ω.1.1)) :=
      (rvCondInfo_congr_inj μ0 _ (fun ω => (ω.1.2.1.1, ((tribesMkHdr ω.1.2.1 i).2, fV0 ω))) _ _
        (g₁ := fun x => x) (g₂ := fun p => ((p.1, p.2.1), p.2.2)) (fun _ _ h => h)
        (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl)
        (fun _ _ => Iff.rfl)).trans (fact13_condInfo_exchange μ0 _ _ _ _ <|
          (rvCondInfo_congr_cond μ0 _ _ _ _ fun _ _ => by simp).trans
            (prodProbDist_cond_indep (zetaDist k ℓ) μPre prot.allCoinsDist fA (fun pre => pre.1.1) fC (fun _ => ()))).1
    rw [hpull, ← hlat, rvCondInfo_pushDist]
    have hT : rvCondInfo μLat ((fun ω => fA ω.1.1) ∘ fun ω => ((pubBitsToZeta ω.1.1, ω.1.2), ω.2))
        ((fun ω => ((tribesMkHdr ω.1.2.1 i).2, fV0 ω)) ∘ fun ω => ((pubBitsToZeta ω.1.1, ω.1.2), ω.2))
        ((fun ω => (ω.1.2.1.1, fC ω.1.1)) ∘ fun ω => ((pubBitsToZeta ω.1.1, ω.1.2), ω.2)) =
      rvCondInfo μFinal (fun ω => fA (ω.2.1 ω.1)) (fun ω => (hdrOf ω.1 ω.2.1, fVf ω))
        (fun ω => (ω.1, fC (ω.2.1 ω.1))) := by
      rw [← hΦ, rvCondInfo_pushDist]
      exact (congrArg₂ (fun g₁ g₂ => rvCondInfo μLat g₁ g₂ _)
        (funext fun ω => by simp [Φ, swapSlot]) (funext fun ω => Prod.ext (hfac ω).2 (hfac ω).1)).trans
        (congrArg (rvCondInfo μLat _ _) (funext fun ω => by simp [Φ, swapSlot]))
    rw [hT]; simpa only [Fintype.card_fin] using card_mul_rvCondInfo_unif_fst
      (prodProbDist (zetaTribesDist k m ℓ) prot.allCoinsDist)
      (fun (j : Fin m) ω => fA (ω.1 j)) (fun j ω => (hdrOf j ω.1, fVf (j, ω))) (fun j ω => fC (ω.1 j))
  rw [mul_add, hstep (fun s => s.2.2.2 i) (fun s => (s.1, s.2.1, s.2.2.1)),
      hstep (fun s => s.1) (fun s => (s.2.2.2 i, s.2.1, s.2.2.1)), ← Finset.sum_add_distrib]
  have hds := abstract_switched_direct_sum (fun _ : Fin m => zetaDist k ℓ) prot.allCoinsDist
    (fun s => s.2.2.2 i) (fun s => s.1) (fun s => (s.2.1, s.2.2.1))
    (fun ω => prot.localView i (fun p t r => (ω.1 t).2.2.2 p r) ω.2.1 ω.2.2) (fun _ => ()) (fun _ => ())
  dsimp only at hds
  have hcond : ∀ {A : Type} [Fintype A] (g : (Fin m → ZetaSample k ℓ) → A),
      ∀ ω₁ ω₂ : (Fin m → ZetaSample k ℓ) × Coins,
        (g ω₁.1, fun t => (ω₁.1 t).2.1, fun t => (ω₁.1 t).2.2.1) =
          (g ω₂.1, fun t => (ω₂.1 t).2.1, fun t => (ω₂.1 t).2.2.1) ↔
        (g ω₁.1, fun t => ((ω₁.1 t).2.1, (ω₁.1 t).2.2.1), ()) =
          (g ω₂.1, fun t => ((ω₂.1 t).2.1, (ω₂.1 t).2.2.1), ()) := fun g _ _ => by
    simp only [Prod.ext_iff, funext_iff]; exact ⟨fun ⟨a, b, c⟩ => ⟨a, fun t => ⟨b t, c t⟩, trivial⟩,
      fun ⟨a, b, _⟩ => ⟨a, fun t => (b t).1, fun t => (b t).2⟩⟩
  refine (le_of_eq (Finset.sum_congr rfl fun j _ => congrArg₂ (· + ·)
    (rvCondInfo_congr_inj _ _ _ _ _ (g₁ := fun x => x) (g₂ := hdrFlatMap j (fun _ : Fin ℓ => false) (fun _ => z0k, z0ℓ))
      (fun _ _ h => h) (hdrFlatMap_injective j _ _) (fun _ _ => by simp only [Prod.ext_iff]; tauto))
    (rvCondInfo_congr_inj _ _ _ _ _ (g₁ := fun x => x) (g₂ := hdrFlatMap j (fun _ : Fin ℓ => false) (fun _ => z0k, z0ℓ))
      (fun _ _ h => h) (hdrFlatMap_injective j _ _) (fun _ _ => by simp only [Prod.ext_iff]; tauto)))).trans
    (hds.trans_eq (congrArg₂ (· + ·) (rvCondInfo_congr_cond _ _ _ _ _ (hcond fun S => fun t => (S t).1))
      (rvCondInfo_congr_cond _ _ _ _ _ (hcond fun S => fun t r => (S t).2.2.2 i r))))
/-- **`Lemma 8` (`lemma8_tribes_to_disj_direct_sum`):** `m * PIC_{ζ_ℓ}(tribesToDisjProto prot) ≤ IC_{ζ_ℓ^m}(prot)`. -/
theorem lemma8_tribes_to_disj_direct_sum (prot : CoordPrivProto k R (Fin m → Fin ℓ → Bool) Bool) :
    (m : ℝ) * partialIC (tribesToDisjProto prot) ≤ switchedIC prot :=
  (mul_le_mul_of_nonneg_left (partialIC_le_switchedICDisj _) (Nat.cast_nonneg m)).trans
    (theorem6_tribes_to_disj_ic prot)
end TribesDirectSum
end PNP.CM15PlantingAndPICDirectSumCore
