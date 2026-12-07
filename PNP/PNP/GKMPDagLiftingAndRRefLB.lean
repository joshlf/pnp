import PNP.SimplexDAGLiftingCore
import PNP.CuttingPlanesVerifierCore
import PNP.RRefWidthLowerBound
import PNP.RRefExponentialLowerBound
import PNP.ABSRWGeneratorLowerBounds
import PNP.RRefWidth2Proof

/-!
# GKMP Block-Width Lifting, `RREF` Index-Width Lower Bounds, and Explicit `CP` Separations

This module completes the core lifting and hardness engine for Göös–Koroth–Mertz–Pitassi
(*STOC 2020*, `arXiv:2004.08037`):

1. **Reverse-Topological Block-Width Lifting (`simplexDAG_blockWidth_lifting`,
   `cp_blockWidth_lifting`):** Converts any small `(1 + N * ℓ)`-player `MultiSimplexDAG` of
   degree `≤ 1` (and hence any small Cutting Planes refutation `CPProof` of
   `blockLiftCNF hℓ C k`) into a general DAG Resolution refutation `DAGResProof C` whose
   every clause touches at most `1200 * d + 300` blocks (`clauseBlockWidth hℓ st.clause ≤ 3 * q_max`).
2. **Low-Width `DAGResProof` Block Lifting (`dagRes_blockLift_of_width_le`):** Compiles any
   `DAGResProof C` of block-width at most `w₀` into a `DAGResProof (blockLiftCNF hℓ C k)` of size
   at most polynomial when `2 ^ k` is polynomial and `w₀` is constant.
3. **`gkmpLiftedRRefCNF` Bounds & Separations:** Proves `rref_unsat_index_width_lower_bound`
   (by projecting `P[*] := true`), `rref_sat_width2_bound` (width `≤ 2`, poly-size `DAGResProof`
   of `RREF(F, s)`), `gkmpLiftedRRef_sat_cp_poly_bound` (YES-case poly `CPProof` & `cpVerifier`
   proof word), `gkmpLiftedRRef_unsat_cp_exp_lb` (NO-case `> 2 ^ (d * k)` `CPProof` size lower
   bound), and an unconditional explicit Cutting Planes separation.
-/

namespace PNP.GKMPDagLiftingAndRRefLB

open PNP
open PNP.SATCertificate
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.ProofAutomatabilityCore
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.CuttingPlanesVerifierCore
open PNP.BoundedDepthFregeAndInterpolation (CPProof)
open PNP.RRefReflectionCore
open PNP.RRefWidthLowerBound
open PNP.RRefExponentialLowerBound
open PNP.SimplexDAGLiftingCore
open PNP.RRefWidth2Proof
open PNP.PudlakRealMonotoneCore (cp_p_simulates_dagRes)
open PNP.TreeCPDensityCore (XDom MDense findMaxViolation findMaxViolation_spec card_xFixed_le
  allXDom allXDom_nodup allXDom_length mem_allXDom list_nodup_len_le_of_sub xAgree)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)

/-! ## Section 1: Reverse-Topological Block-Width Lifting from `MultiSimplexDAG` and `CPProof` -/

section ReverseTopoLifting

/-- Block-width bound invariant over every `DAGResStep` in a list. -/
def StepsBlockWidthLe {N ℓ : Nat} (hℓ : 0 < ℓ) (wMax : Nat)
    (d : List (DAGResStep (N * ℓ))) : Prop :=
  ∀ st ∈ d, clauseBlockWidth hℓ st.clause ≤ wMax

private theorem clauseBlockWidth_le_of_sub {N ℓ : Nat} (hℓ : 0 < ℓ) {c : Clause (N * ℓ)}
    {allowed : List (Fin N)} (hsub : ∀ lt ∈ c, blockOf hℓ lt.var ∈ allowed) :
    clauseBlockWidth hℓ c ≤ allowed.length := by
  dsimp only [clauseBlockWidth, clauseBlocks]
  refine list_nodup_len_le_of_sub _ allowed (List.nodup_dedup _) fun i hi => ?_
  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hi)
  exact hsub lt hlt

private theorem pushAxBw_spec {N ℓ : Nat} {hℓ : 0 < ℓ} {cnf : CNF (N * ℓ)} {wMax : Nat}
    (d : List (DAGResStep (N * ℓ))) (c : Clause (N * ℓ))
    (hd : dagStepsValid cnf [] d = true) (hbw : StepsBlockWidthLe hℓ wMax d)
    (hc : c ∈ cnf) (hwc : clauseBlockWidth hℓ c ≤ wMax) :
    dagStepsValid cnf [] (pushAxBw d c).1 = true ∧
      StepsBlockWidthLe hℓ wMax (pushAxBw d c).1 ∧
      HasStepClause (pushAxBw d c).1 (pushAxBw d c).2 c ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (pushAxBw d c).1 k ck := by
  have h := pushAxBw_gen (P := fun cl => clauseBlockWidth hℓ cl ≤ wMax) d c hd hbw hc hwc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem pushWeakBw_spec {N ℓ : Nat} {hℓ : 0 < ℓ} {cnf : CNF (N * ℓ)} {wMax : Nat}
    (d : List (DAGResStep (N * ℓ))) (i : Nat) (ci c : Clause (N * ℓ))
    (hd : dagStepsValid cnf [] d = true) (hbw : StepsBlockWidthLe hℓ wMax d)
    (hi : HasStepClause d i ci) (hsub : ∀ lt ∈ ci, lt ∈ c)
    (hwc : clauseBlockWidth hℓ c ≤ wMax) :
    dagStepsValid cnf [] (pushWeakBw d i c).1 = true ∧
      StepsBlockWidthLe hℓ wMax (pushWeakBw d i c).1 ∧
      HasStepClause (pushWeakBw d i c).1 (pushWeakBw d i c).2 c ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (pushWeakBw d i c).1 k ck := by
  have h := pushWeakBw_gen (P := fun cl => clauseBlockWidth hℓ cl ≤ wMax) d i ci c hd hbw hi hsub hwc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem pushResBw_spec {N ℓ : Nat} {hℓ : 0 < ℓ} {cnf : CNF (N * ℓ)} {wMax : Nat}
    (d : List (DAGResStep (N * ℓ))) (v : Fin (N * ℓ)) (iL iR : Nat)
    (cL cR c : Clause (N * ℓ))
    (hd : dagStepsValid cnf [] d = true) (hbw : StepsBlockWidthLe hℓ wMax d)
    (hL : HasStepClause d iL cL) (hR : HasStepClause d iR cR)
    (hpL : ⟨v, true⟩ ∈ cL) (hpR : ⟨v, false⟩ ∈ cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c)
    (hwc : clauseBlockWidth hℓ c ≤ wMax) :
    dagStepsValid cnf [] (pushResBw d v iL iR c).1 = true ∧
      StepsBlockWidthLe hℓ wMax (pushResBw d v iL iR c).1 ∧
      HasStepClause (pushResBw d v iL iR c).1 (pushResBw d v iL iR c).2 c ∧
      ∀ k ck, HasStepClause d k ck → HasStepClause (pushResBw d v iL iR c).1 k ck := by
  have h := pushResBw_gen (P := fun cl => clauseBlockWidth hℓ cl ≤ wMax)
    d v iL iR cL cR c hd hbw hL hR hpL hpR hsL hsR hwc
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

/-- Expand a list of block indices `is : List (Fin N)` into all `(block, offset)` pairs. -/
def blockPairs {N : Nat} (ℓ : Nat) (is : List (Fin N)) : List (Fin N × Fin ℓ) :=
  is.flatMap fun i => (List.finRange ℓ).map fun j => (i, j)

private theorem blockPairs_fst_mem {N ℓ : Nat} {is : List (Fin N)} {p : Fin N × Fin ℓ}
    (hp : p ∈ blockPairs ℓ is) : p.1 ∈ is := by
  dsimp only [blockPairs] at hp
  obtain ⟨i, hi, hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp'
  exact hi

private theorem mem_blockPairs_iff {N ℓ : Nat} {is : List (Fin N)} {p : Fin N × Fin ℓ} :
    p ∈ blockPairs ℓ is ↔ p.1 ∈ is := by
  refine ⟨blockPairs_fst_mem, fun h => ?_⟩
  dsimp only [blockPairs]
  exact List.mem_flatMap.mpr ⟨p.1, h, List.mem_map.mpr ⟨p.2, List.mem_finRange p.2, rfl⟩⟩

/-- Clause falsified exactly when `z i j` matches all coordinates `(i, j) ∈ ps`. -/
def pairClause {N ℓ : Nat} (ps : List (Fin N × Fin ℓ))
    (z : Fin N → Fin ℓ → Bool) : Clause (N * ℓ) :=
  ps.map fun p => ⟨blockVar p.1 p.2, !(z p.1 p.2)⟩

private theorem pairClause_width_le {N ℓ : Nat} (hℓ : 0 < ℓ) {ps : List (Fin N × Fin ℓ)}
    {allowed : List (Fin N)} (hsub : ∀ p ∈ ps, p.1 ∈ allowed) (z : Fin N → Fin ℓ → Bool) :
    clauseBlockWidth hℓ (pairClause ps z) ≤ allowed.length := by
  refine clauseBlockWidth_le_of_sub hℓ fun lt hlt => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlt
  rw [blockOf_blockVar]
  exact hsub p hp

private theorem pairClause_cons_congr {N ℓ : Nat} (p : Fin N × Fin ℓ)
    (done : List (Fin N × Fin ℓ)) (hnot : p ∉ done)
    (z : Fin N → Fin ℓ → Bool) (b : Bool) :
    pairClause (N := N) (ℓ := ℓ) (p :: done) (fun i j => if i = p.1 ∧ j = p.2 then b else z i j) =
      ⟨blockVar p.1 p.2, !b⟩ :: pairClause done z := by
  dsimp only [pairClause]
  rw [List.map_cons]
  congr 1
  · simp
  · refine List.map_congr_left fun q hq => ?_
    have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hnot (Prod.ext h1 h2 ▸ hq)
    simp [hne]

private theorem pairClause_subset_of_agree {N ℓ : Nat}
    {ps₁ ps₂ : List (Fin N × Fin ℓ)} {z₁ z₂ : Fin N → Fin ℓ → Bool}
    (hps : ∀ p ∈ ps₁, p ∈ ps₂) (hz : ∀ p ∈ ps₁, z₁ p.1 p.2 = z₂ p.1 p.2) :
    ∀ lt ∈ pairClause ps₁ z₁, lt ∈ pairClause ps₂ z₂ := by
  intro lt hlt
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hlt
  exact List.mem_map.mpr ⟨p, hps p hp, by rw [hz p hp]⟩

private noncomputable def blockTreeBuild {N ℓ : Nat}
    (oracle : (Fin N → Fin ℓ → Bool) → Nat) :
    List (Fin N × Fin ℓ) → List (Fin N × Fin ℓ) → (Fin N → Fin ℓ → Bool) →
      List (DAGResStep (N * ℓ)) → List (DAGResStep (N * ℓ)) × Nat
  | [], done, z, d => pushWeakBw d (oracle z) (pairClause done z)
  | p :: ps, done, z, d =>
      let zF : Fin N → Fin ℓ → Bool := fun i j => if i = p.1 ∧ j = p.2 then false else z i j
      let rF := blockTreeBuild oracle ps (p :: done) zF d
      let zT : Fin N → Fin ℓ → Bool := fun i j => if i = p.1 ∧ j = p.2 then true else z i j
      let rT := blockTreeBuild oracle ps (p :: done) zT rF.1
      pushResBw rT.1 (blockVar p.1 p.2) rF.2 rT.2 (pairClause done z)

private theorem blockTreeBuild_spec {N ℓ : Nat} {cnf : CNF (N * ℓ)} (hℓ : 0 < ℓ) (wMax : Nat)
    (allowed : List (Fin N)) (hAll : allowed.length ≤ wMax)
    (oracle : (Fin N → Fin ℓ → Bool) → Nat)
    (oracleC : (Fin N → Fin ℓ → Bool) → Clause (N * ℓ)) :
    ∀ (rem done : List (Fin N × Fin ℓ)) (z : Fin N → Fin ℓ → Bool)
      (d : List (DAGResStep (N * ℓ))),
      (∀ p ∈ rem, p.1 ∈ allowed) →
      (∀ p ∈ done, p.1 ∈ allowed) →
      rem.Nodup →
      (∀ p ∈ rem, p ∉ done) →
      dagStepsValid cnf [] d = true →
      StepsBlockWidthLe hℓ wMax d →
      (∀ z' : Fin N → Fin ℓ → Bool,
        (∀ p ∈ done, z' p.1 p.2 = z p.1 p.2) →
        HasStepClause d (oracle z') (oracleC z') ∧
          ∀ lt ∈ oracleC z', lt ∈ pairClause (done ++ rem) z') →
      let out := blockTreeBuild oracle rem done z d
      dagStepsValid cnf [] out.1 = true ∧
        StepsBlockWidthLe hℓ wMax out.1 ∧
        HasStepClause out.1 out.2 (pairClause done z) ∧
        ∀ k ck, HasStepClause d k ck → HasStepClause out.1 k ck
  | [], done, z, d, _, hdone, _, _, hd, hbw, hor => by
      dsimp only [blockTreeBuild]
      have horz := hor z (fun _ _ => rfl)
      have hwc : clauseBlockWidth hℓ (pairClause done z) ≤ wMax :=
        le_trans (pairClause_width_le hℓ hdone z) hAll
      exact pushWeakBw_spec d (oracle z) (oracleC z) (pairClause done z) hd hbw horz.1
        (fun lt hlt => by simpa [List.append_nil] using horz.2 lt hlt) hwc
  | p :: ps, done, z, d, hrem, hdone, hnd, hdisj, hd, hbw, hor => by
      dsimp only [blockTreeBuild]
      have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hnd).1
      have hps_nd : ps.Nodup := (List.nodup_cons.mp hnd).2
      have hp_not_done : p ∉ done := hdisj p List.mem_cons_self
      have hrem_ps : ∀ q ∈ ps, q.1 ∈ allowed := fun q hq => hrem q (List.mem_cons_of_mem _ hq)
      have hdone1 : ∀ q ∈ p :: done, q.1 ∈ allowed := fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hqd
        · exact hrem q List.mem_cons_self
        · exact hdone q hqd
      have hdisj1 : ∀ q ∈ ps, q ∉ p :: done := fun q hq hc => by
        rcases List.mem_cons.mp hc with rfl | hqd
        · exact hp_not_ps hq
        · exact hdisj q (List.mem_cons_of_mem _ hq) hqd
      have hor_shift : ∀ (d' : List (DAGResStep (N * ℓ))) (b : Bool),
          (∀ k ck, HasStepClause d k ck → HasStepClause d' k ck) →
          ∀ z' : Fin N → Fin ℓ → Bool,
            (∀ q ∈ p :: done, z' q.1 q.2 = (if q.1 = p.1 ∧ q.2 = p.2 then b else z q.1 q.2)) →
            HasStepClause d' (oracle z') (oracleC z') ∧
              ∀ lt ∈ oracleC z', lt ∈ pairClause ((p :: done) ++ ps) z' := by
        intro d' b hmono z' hz'
        have hz_done : ∀ q ∈ done, z' q.1 q.2 = z q.1 q.2 := fun q hq => by
          rw [hz' q (List.mem_cons_of_mem _ hq)]
          have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hp_not_done (Prod.ext h1 h2 ▸ hq)
          simp [hne]
        obtain ⟨hst, hsub⟩ := hor z' hz_done
        refine ⟨hmono _ _ hst, fun lt hlt => ?_⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hsub lt hlt)
        refine List.mem_map.mpr ⟨q, ?_, rfl⟩
        rcases List.mem_append.mp hq with hqd | hqr
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ hqd)
        · rcases List.mem_cons.mp hqr with rfl | hqps
          · exact List.mem_append_left _ List.mem_cons_self
          · exact List.mem_append_right _ hqps
      let zF : Fin N → Fin ℓ → Bool := fun i j => if i = p.1 ∧ j = p.2 then false else z i j
      have hrF := blockTreeBuild_spec hℓ wMax allowed hAll oracle oracleC ps (p :: done) zF d
        hrem_ps hdone1 hps_nd hdisj1 hd hbw (hor_shift d false fun _ _ h => h)
      let rF := blockTreeBuild oracle ps (p :: done) zF d
      let zT : Fin N → Fin ℓ → Bool := fun i j => if i = p.1 ∧ j = p.2 then true else z i j
      have hrT := blockTreeBuild_spec hℓ wMax allowed hAll oracle oracleC ps (p :: done) zT rF.1
        hrem_ps hdone1 hps_nd hdisj1 hrF.1 hrF.2.1 (hor_shift rF.1 true hrF.2.2.2)
      let rT := blockTreeBuild oracle ps (p :: done) zT rF.1
      have hF_in_T : HasStepClause rT.1 rF.2 (pairClause (p :: done) zF) :=
        hrT.2.2.2 _ _ hrF.2.2.1
      have hF_eq : pairClause (N := N) (ℓ := ℓ) (p :: done) zF =
          ⟨blockVar p.1 p.2, true⟩ :: pairClause done z :=
        pairClause_cons_congr p done hp_not_done z false
      have hT_eq : pairClause (N := N) (ℓ := ℓ) (p :: done) zT =
          ⟨blockVar p.1 p.2, false⟩ :: pairClause done z :=
        pairClause_cons_congr p done hp_not_done z true
      have hpL : ⟨blockVar p.1 p.2, true⟩ ∈ pairClause (p :: done) zF := by
        rw [hF_eq]; exact List.mem_cons_self
      have hpR : ⟨blockVar p.1 p.2, false⟩ ∈ pairClause (p :: done) zT := by
        rw [hT_eq]; exact List.mem_cons_self
      have hsL : ∀ lt ∈ pairClause (p :: done) zF,
          lt = ⟨blockVar p.1 p.2, true⟩ ∨ lt ∈ pairClause done z := fun lt hlt => by
        rw [hF_eq] at hlt; exact List.mem_cons.mp hlt
      have hsR : ∀ lt ∈ pairClause (p :: done) zT,
          lt = ⟨blockVar p.1 p.2, false⟩ ∨ lt ∈ pairClause done z := fun lt hlt => by
        rw [hT_eq] at hlt; exact List.mem_cons.mp hlt
      have hwc : clauseBlockWidth hℓ (pairClause done z) ≤ wMax :=
        le_trans (pairClause_width_le hℓ hdone z) hAll
      have hres := pushResBw_spec rT.1 (blockVar p.1 p.2) rF.2 rT.2
        (pairClause (p :: done) zF) (pairClause (p :: done) zT) (pairClause done z)
        hrT.1 hrT.2.1 hF_in_T hrT.2.2.1 hpL hpR hsL hsR hwc
      exact ⟨hres.1, hres.2.1, hres.2.2.1, fun k ck hk =>
        hres.2.2.2 k ck (hrT.2.2.2 k ck (hrF.2.2.2 k ck hk))⟩

private def trueConstraint (N ℓ m : Nat) : MultiConstraint N ℓ m where
  fA := fun _ => 0
  fB := fun _ _ => 0
  rhs := 1

private theorem trueConstraint_holds {N ℓ m : Nat}
    (x : XDom N m) (y : (Fin N × Fin ℓ) → Fin m → Bool) :
    (trueConstraint N ℓ m).holds x y = true := by
  have h0 : ∀ l : List (Fin N × Fin ℓ), intSum l (fun _ => (0 : Int)) = 0 := by
    intro l
    induction l with
    | nil => exact intSum_nil _
    | cons _ _ ih => rw [intSum_cons, ih]; omega
  simp [trueConstraint, MultiConstraint.holds, h0]

private def nodeConstraint {N ℓ m : Nat} {γ : Type}
    {R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ m γ R) (u : Nat) : MultiConstraint N ℓ m :=
  if hu : u < D.nodes.length then
    match (D.nodes[u]'hu).simplex.constraints with
    | c :: _ => c
    | [] => trueConstraint N ℓ m
  else trueConstraint N ℓ m

private theorem nodeConstraint_holds_of_mem {N ℓ m : Nat} {γ : Type}
    {R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ m γ R) (_hdeg : ∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1)
    {u : Nat} (hu : u < D.nodes.length) {x : XDom N m}
    {y : (Fin N × Fin ℓ) → Fin m → Bool}
    (hmem : (D.nodes[u]'hu).simplex.mem x y = true) :
    (nodeConstraint D u).holds x y = true := by
  dsimp only [nodeConstraint]
  simp only [hu, ↓reduceDIte]
  cases hc : (D.nodes[u]'hu).simplex.constraints with
  | nil => exact trueConstraint_holds x y
  | cons c cs =>
      rw [MultiSimplex.mem_iff] at hmem
      exact hmem c (by rw [hc]; exact List.mem_cons_self)

private theorem nodeMem_of_constraint_holds {N ℓ m : Nat} {γ : Type}
    {R : XDom N m → ((Fin N × Fin ℓ) → Fin m → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ m γ R) (hdeg : ∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1)
    {u : Nat} (hu : u < D.nodes.length) {x : XDom N m}
    {y : (Fin N × Fin ℓ) → Fin m → Bool}
    (hholds : (nodeConstraint D u).holds x y = true) :
    (D.nodes[u]'hu).simplex.mem x y = true := by
  dsimp only [nodeConstraint] at hholds
  simp only [hu, ↓reduceDIte] at hholds
  have hle : (D.nodes[u]'hu).simplex.constraints.length ≤ 1 :=
    hdeg _ (List.getElem_mem hu)
  rw [MultiSimplex.mem_iff]
  cases hc : (D.nodes[u]'hu).simplex.constraints with
  | nil => intro c hcm; simp at hcm
  | cons c cs =>
      rw [hc] at hholds hle
      have hcs : cs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
      subst hcs
      intro c' hc'
      simp only [List.mem_singleton] at hc'
      subst hc'; exact hholds

private structure SimplexNodeData (N ℓ k : Nat) where
  X_in : List (XDom N (2 ^ k))
  Y_in : BobBox N ℓ (2 ^ k)
  out : RectOut N ℓ (2 ^ k)
  Y_err : BobBox N ℓ (2 ^ k)

private noncomputable def emptySimplexNodeData (N ℓ k : Nat) : SimplexNodeData N ℓ k where
  X_in := []
  Y_in := fun _ => ∅
  out := ⟨[], [], fun _ => []⟩
  Y_err := fun _ => ∅

private noncomputable def simplexStepAt {N ℓ k d : Nat} {γ : Type}
    {R : XDom N (2 ^ k) → ((Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ (2 ^ k) γ R)
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N) (hℓ : 1 ≤ ℓ)
    (hk_err : 2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (u : Nat) (X_cur : List (XDom N (2 ^ k))) (Y_cur : BobBox N ℓ (2 ^ k)) :
    (List (XDom N (2 ^ k)) × BobBox N ℓ (2 ^ k)) × SimplexNodeData N ℓ k := by
  classical
  exact if h : X_cur.Nodup ∧ (2 ^ k) ^ N ≤ 2 * X_cur.length then
    let res := simplex_lemma hk hN hℓ hk_err (nodeConstraint D u) X_cur h.1 h.2 Y_cur
    let out_u := Classical.choose res
    let Yerr_u := Classical.choose (Classical.choose_spec res)
    let X_next := X_cur.filter (fun x => decide (x ∉ out_u.xerr))
    let Y_next : BobBox N ℓ (2 ^ k) := fun p => Y_cur p \ Yerr_u p
    ((X_next, Y_next), ⟨X_cur, Y_cur, out_u, Yerr_u⟩)
  else
    ((X_cur, Y_cur), emptySimplexNodeData N ℓ k)

private noncomputable def buildNodeChain {N ℓ k d : Nat} {γ : Type}
    {R : XDom N (2 ^ k) → ((Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ (2 ^ k) γ R)
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N) (hℓ : 1 ≤ ℓ)
    (hk_err : 2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2)) :
    Nat → (List (XDom N (2 ^ k)) × BobBox N ℓ (2 ^ k)) × (Nat → SimplexNodeData N ℓ k)
  | 0 => ((allXDom N (2 ^ k), fun _ => Finset.univ), fun _ => emptySimplexNodeData N ℓ k)
  | t + 1 =>
      let prev := buildNodeChain D hk hN hℓ hk_err t
      let u := (D.nodes.length - 1) - t
      let step := simplexStepAt D hk hN hℓ hk_err u prev.1.1 prev.1.2
      (step.1, fun v => if v = u then step.2 else prev.2 v)

private theorem simplex_error_chain_le (A d k t : Nat) (hD : t ≤ 2 ^ (d * k)) :
    2 * (t * (A / 2 ^ (2 * d * k + 1))) ≤ A := by
  have hp1 : 1 ≤ 2 ^ (d * k) := Nat.pow_pos (by omega)
  have h2_eq : 2 ^ (2 * d * k + 1) = 2 * 2 ^ (d * k) * 2 ^ (d * k) := by
    have hdk2 : 2 * d * k = d * k + d * k := by ring
    rw [Nat.pow_succ', hdk2, Nat.pow_add]; ring
  have h2t : 2 * t ≤ 2 ^ (2 * d * k + 1) := by
    calc 2 * t ≤ 2 * 2 ^ (d * k) := Nat.mul_le_mul_left 2 hD
      _ = 2 * 2 ^ (d * k) * 1 := by ring
      _ ≤ 2 * 2 ^ (d * k) * 2 ^ (d * k) := Nat.mul_le_mul_left _ hp1
      _ = 2 ^ (2 * d * k + 1) := h2_eq.symm
  calc 2 * (t * (A / 2 ^ (2 * d * k + 1))) = (2 * t) * (A / 2 ^ (2 * d * k + 1)) := by ring
    _ ≤ 2 ^ (2 * d * k + 1) * (A / 2 ^ (2 * d * k + 1)) := Nat.mul_le_mul_right _ h2t
    _ ≤ A := Nat.mul_div_le A _

private theorem nodup_filter_drop_le {α : Type} [DecidableEq α] (X rem : List α)
    (hXnd : X.Nodup) : X.length - (X.filter fun x => decide (x ∉ rem)).length ≤ rem.length := by
  have hsplit : ∀ l : List α,
      (l.filter fun x => decide (x ∉ rem)).length +
      (l.filter fun x => decide (x ∈ rem)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
        by_cases ha : a ∈ rem
        · have ha1 : decide (a ∉ rem) = false := decide_eq_false (fun h => h ha)
          have ha2 : decide (a ∈ rem) = true := decide_eq_true ha
          simp only [List.filter_cons, ha1, ha2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have ha1 : decide (a ∉ rem) = true := decide_eq_true ha
          have ha2 : decide (a ∈ rem) = false := decide_eq_false ha
          simp only [List.filter_cons, ha1, ha2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
  have hnot : (X.filter fun x => decide (x ∈ rem)).length ≤ rem.length :=
    list_nodup_len_le_of_sub _ rem (hXnd.filter _) fun x hx =>
      of_decide_eq_true (List.mem_filter.mp hx).2
  have hs := hsplit X
  omega

private structure NodeChainInv {N ℓ k d : Nat} {γ : Type}
    {R : XDom N (2 ^ k) → ((Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ (2 ^ k) γ R) (fn : Nat → SimplexNodeData N ℓ k)
    (X_t : List (XDom N (2 ^ k))) (Y_t : BobBox N ℓ (2 ^ k)) (v : Nat) : Prop where
  x_good : ∀ x ∈ X_t, x ∈ (fn v).X_in ∧ x ∉ (fn v).out.xerr
  y_good : ∀ p, Y_t p ⊆ (fn v).Y_in p \ (fn v).Y_err p
  yerr_sub : ∀ p, (fn v).Y_err p ⊆ (fn v).Y_in p ∧
    ((fn v).Y_err p).card ≤ 2 ^ (2 ^ k) / 2 ^ (2 * d * k + 1)
  xerr_nd : (fn v).out.xerr.Nodup
  xerr_sub : ∀ x ∈ (fn v).out.xerr, x ∈ (fn v).X_in
  xerr_len : (fn v).out.xerr.length ≤ (2 ^ k) ^ N / 2 ^ (2 * d * k + 1)
  align_spec : ∀ x ∈ (fn v).X_in,
    ((fn v).out.align x).Nodup ∧ ((fn v).out.align x).length ≤ 400 * d + 100
  boxes_spec : ∀ B ∈ (fn v).out.boxes, B.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) (400 * d + 100) ∧
    (∀ x ∈ B.X_outer, x ∈ (fn v).X_in) ∧
    (∀ x ∈ B.X_inner, ∀ y, BobBox.mem B.Y_inner y → (nodeConstraint D v).holds x y = true) ∧
    (∀ p, B.Y_outer p ⊆ (fn v).Y_in p \ (fn v).Y_err p) ∧
    (∀ x ∈ B.X_outer, ∀ i ∈ B.I, i ∈ (fn v).out.align x)
  cov_spec : ∀ x ∈ (fn v).X_in, ∀ y, BobBox.mem (fun p => (fn v).Y_in p \ (fn v).Y_err p) y →
    (nodeConstraint D v).holds x y = true →
    x ∈ (fn v).out.xerr ∨ ∃ B ∈ (fn v).out.boxes, x ∈ B.X_outer ∧ BobBox.mem B.Y_outer y
  mono_desc : ∀ w, v < w → w ≤ D.nodes.length - 1 →
    (∀ x ∈ (fn v).X_in, x ∈ (fn w).X_in ∧ x ∉ (fn w).out.xerr) ∧
    (∀ p, (fn v).Y_in p ⊆ (fn w).Y_in p \ (fn w).Y_err p)

private theorem buildNodeChain_spec {N ℓ k d : Nat} {γ : Type}
    {R : XDom N (2 ^ k) → ((Fin N × Fin ℓ) → Fin (2 ^ k) → Bool) → γ → Prop}
    (D : MultiSimplexDAG N ℓ (2 ^ k) γ R)
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N) (hℓ : 1 ≤ ℓ)
    (hk_err : 2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (hD_sz : D.nodes.length - 1 ≤ 2 ^ (d * k)) :
    ∀ t : Nat, t ≤ D.nodes.length - 1 →
      let res := buildNodeChain D hk hN hℓ hk_err t
      let X_t := res.1.1
      let Y_t := res.1.2
      let fn := res.2
      X_t.Nodup ∧
      (allXDom N (2 ^ k)).length - X_t.length ≤ t * ((2 ^ k) ^ N / 2 ^ (2 * d * k + 1)) ∧
      (2 ^ k) ^ N ≤ 2 * X_t.length ∧
      (∀ p, ((Finset.univ : Finset (BobCoord (2 ^ k))) \ Y_t p).card ≤
        t * (2 ^ (2 ^ k) / 2 ^ (2 * d * k + 1))) ∧
      (∀ v, (D.nodes.length - 1) - t < v → v ≤ D.nodes.length - 1 →
        NodeChainInv (d := d) D fn X_t Y_t v)
  | 0, _ => by
      dsimp only [buildNodeChain]
      refine ⟨allXDom_nodup N (2 ^ k), by simp, ?_, fun p => by simp, fun v h1 h2 => by omega⟩
      rw [allXDom_length]; omega
  | t + 1, ht => by
      have ht_le : t ≤ D.nodes.length - 1 := by omega
      have hprev := buildNodeChain_spec D hk hN hℓ hk_err hD_sz t ht_le
      dsimp only [buildNodeChain]
      set prev := buildNodeChain D hk hN hℓ hk_err t
      set u := (D.nodes.length - 1) - t
      obtain ⟨hXnd, hXloss, hXbig, hYloss, hnodes⟩ := hprev
      have hcond : prev.1.1.Nodup ∧ (2 ^ k) ^ N ≤ 2 * prev.1.1.length := ⟨hXnd, hXbig⟩
      dsimp only [simplexStepAt]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      let sres := simplex_lemma hk hN hℓ hk_err (nodeConstraint D u) prev.1.1 hXnd hXbig prev.1.2
      let out_u := Classical.choose sres
      let Yerr_u := Classical.choose (Classical.choose_spec sres)
      obtain ⟨hYe, hxnd, hxsub, hxlen, halign, hboxes, hcov⟩ := Classical.choose_spec (Classical.choose_spec sres)
      let X_next := prev.1.1.filter (fun x => decide (x ∉ out_u.xerr))
      let Y_next : BobBox N ℓ (2 ^ k) := fun p => prev.1.2 p \ Yerr_u p
      have hXnext_nd : X_next.Nodup := hXnd.filter _
      have hXnext_loss_step : prev.1.1.length - X_next.length ≤ out_u.xerr.length :=
        nodup_filter_drop_le prev.1.1 out_u.xerr hXnd
      have hXnext_loss : (allXDom N (2 ^ k)).length - X_next.length ≤
          (t + 1) * ((2 ^ k) ^ N / 2 ^ (2 * d * k + 1)) := by
        have h1 : X_next.length ≤ prev.1.1.length := List.length_filter_le _ _
        have h2 : prev.1.1.length ≤ (allXDom N (2 ^ k)).length :=
          list_nodup_len_le_of_sub _ _ hXnd fun x _ => mem_allXDom x
        have hsum : (allXDom N (2 ^ k)).length - X_next.length =
            ((allXDom N (2 ^ k)).length - prev.1.1.length) + (prev.1.1.length - X_next.length) := by
          clear * - h1 h2; omega
        rw [hsum, Nat.add_one_mul]
        exact Nat.add_le_add hXloss (le_trans hXnext_loss_step hxlen)
      have hXnext_big : (2 ^ k) ^ N ≤ 2 * X_next.length := by
        have hle_all := simplex_error_chain_le ((2 ^ k) ^ N) d k (t + 1) (le_trans ht hD_sz)
        have hall_eq : (allXDom N (2 ^ k)).length = (2 ^ k) ^ N := allXDom_length N (2 ^ k)
        rw [hall_eq] at hXnext_loss
        have h2loss : 2 * ((2 ^ k) ^ N - X_next.length) ≤ (2 ^ k) ^ N :=
          le_trans (Nat.mul_le_mul_left 2 hXnext_loss) hle_all
        clear * - h2loss; omega
      have hYnext_loss : ∀ p, (Finset.univ \ Y_next p).card ≤
          (t + 1) * (2 ^ (2 ^ k) / 2 ^ (2 * d * k + 1)) := by
        intro p
        have hsub : Finset.univ \ Y_next p ⊆ (Finset.univ \ prev.1.2 p) ∪ Yerr_u p := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          rw [Finset.mem_union, Finset.mem_sdiff]
          by_cases hpy : y ∈ prev.1.2 p
          · right; by_contra hy_not; exact hy.2 (Finset.mem_sdiff.mpr ⟨hpy, hy_not⟩)
          · left; exact ⟨hy.1, hpy⟩
        have hc := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [Nat.add_one_mul]
        exact le_trans hc (Nat.add_le_add (hYloss p) (hYe p).2)
      refine ⟨hXnext_nd, hXnext_loss, hXnext_big, hYnext_loss, fun v hv1 hv2 => ?_⟩
      let nd_u : SimplexNodeData N ℓ k := ⟨prev.1.1, prev.1.2, out_u, Yerr_u⟩
      let fn' : Nat → SimplexNodeData N ℓ k := fun w => if w = u then nd_u else prev.2 w
      change NodeChainInv D fn' _ _ v
      by_cases hvu : v = u
      · have hfn_u : fn' v = nd_u := by dsimp only [fn']; simp [hvu]
        have hfn_w : ∀ w, w ≠ u → fn' w = prev.2 w := fun w hw => by dsimp only [fn']; simp [hw]
        refine
          { x_good := fun x hx => by
              rw [hfn_u]; exact ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
            y_good := fun p y hy => by rw [hfn_u]; exact hy
            yerr_sub := by rw [hfn_u]; exact hYe
            xerr_nd := by rw [hfn_u]; exact hxnd
            xerr_sub := by rw [hfn_u]; exact hxsub
            xerr_len := by rw [hfn_u]; exact hxlen
            align_spec := by rw [hfn_u]; exact halign
            boxes_spec := by rw [hfn_u, hvu]; exact hboxes
            cov_spec := by rw [hfn_u, hvu]; exact hcov
            mono_desc := fun w hwu hwM => by
              have hw_prev : (D.nodes.length - 1) - t < w := by
                have : w > u := hvu ▸ hwu
                dsimp only [u] at this; omega
              have hw_ne : w ≠ u := by rw [← hvu]; omega
              rw [hfn_u, hfn_w w hw_ne]
              exact ⟨(hnodes w hw_prev hwM).x_good, (hnodes w hw_prev hwM).y_good⟩ }
      · have hv_prev : (D.nodes.length - 1) - t < v := by dsimp only [u] at hvu; omega
        have hvn := hnodes v hv_prev hv2
        have hfn_v : fn' v = prev.2 v := by dsimp only [fn']; simp [hvu]
        have hfn_w : ∀ w, w ≠ u → fn' w = prev.2 w := fun w hw => by dsimp only [fn']; simp [hw]
        refine
          { x_good := fun x hx => by rw [hfn_v]; exact hvn.x_good x (List.mem_filter.mp hx).1
            y_good := fun p y hy => by rw [hfn_v]; exact hvn.y_good p (Finset.mem_sdiff.mp hy).1
            yerr_sub := by rw [hfn_v]; exact hvn.yerr_sub
            xerr_nd := by rw [hfn_v]; exact hvn.xerr_nd
            xerr_sub := by rw [hfn_v]; exact hvn.xerr_sub
            xerr_len := by rw [hfn_v]; exact hvn.xerr_len
            align_spec := by rw [hfn_v]; exact hvn.align_spec
            boxes_spec := by rw [hfn_v]; exact hvn.boxes_spec
            cov_spec := by rw [hfn_v]; exact hvn.cov_spec
            mono_desc := fun w hvw hwM => by
              have hw_ne : w ≠ u := by omega
              rw [hfn_v, hfn_w w hw_ne]
              exact hvn.mono_desc w hvw hwM }

private theorem findMaxViolation_none_of_half {N k : Nat} (hk : 150 ≤ k)
    (X : List (XDom N (2 ^ k))) (hXnd : X.Nodup) (hXbig : (2 ^ k) ^ N ≤ 2 * X.length) :
    MDense X (List.finRange N) (2 ^ (k / 5)) := by
  have hspec := findMaxViolation_spec X (List.finRange N) (2 ^ (k / 5)) (List.nodup_finRange N)
  cases hfv : findMaxViolation X (List.finRange N) (2 ^ (k / 5)) with
  | none => rw [hfv] at hspec; exact hspec
  | some p =>
      rw [hfv] at hspec
      obtain ⟨Kne, Knd, _, hbig_f, _⟩ := hspec
      let P := X.filter (xAgree p.1 p.2)
      have hPnd : P.Nodup := hXnd.filter _
      have hPpos : 0 < P.length := by
        by_contra h0
        have heq0 : P.length = 0 := by omega
        change P.length * _ > _ at hbig_f
        rw [heq0, Nat.zero_mul] at hbig_f
        omega
      have hPcard : P.length * (2 ^ k) ^ p.1.length ≤ (2 ^ k) ^ N := by
        have h1 := card_xFixed_le P p.1 p.2 hPnd Knd
          (fun x hx v hv => eq_of_beq (List.all_eq_true.mp (List.mem_filter.mp hx).2 v hv))
        have hK_le : p.1.length ≤ N := by
          have h := list_nodup_len_le_of_sub p.1 (List.finRange N) Knd (fun v _ => List.mem_finRange v)
          rwa [List.length_finRange] at h
        have hmul := Nat.mul_le_mul_right ((2 ^ k) ^ p.1.length) h1
        rw [← Nat.pow_add, Nat.sub_add_cancel hK_le] at hmul
        exact hmul
      have hlt : P.length * (2 ^ k) ^ p.1.length < 2 * (P.length * (2 ^ (k / 5)) ^ (4 * p.1.length)) := by
        calc P.length * (2 ^ k) ^ p.1.length ≤ (2 ^ k) ^ N := hPcard
          _ ≤ 2 * X.length := hXbig
          _ < 2 * (P.length * (2 ^ (k / 5)) ^ (4 * p.1.length)) := Nat.mul_lt_mul_of_pos_left hbig_f (by omega)
      have hpow_lt : 2 ^ (k * p.1.length) < 2 ^ (k / 5 * (4 * p.1.length) + 1) := by
        have hlt2 : (2 ^ k) ^ p.1.length < 2 * (2 ^ (k / 5)) ^ (4 * p.1.length) := by
          rw [Nat.mul_left_comm] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_succ'] at hlt2
        exact hlt2
      have hexp := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      have hKpos : 1 ≤ p.1.length := List.length_pos_of_ne_nil Kne
      have hgap : 30 ≤ k - 4 * (k / 5) := by omega
      have h30 : 30 * p.1.length ≤ (k - 4 * (k / 5)) * p.1.length := Nat.mul_le_mul_right _ hgap
      have hsub : k * p.1.length - 4 * (k / 5) * p.1.length = (k - 4 * (k / 5)) * p.1.length := by
        rw [Nat.sub_mul]
      have hassoc : k / 5 * (4 * p.1.length) = 4 * (k / 5) * p.1.length := by ring
      omega

private theorem half_pow_card_ge {k d t : Nat} (hk : 150 ≤ k) (hD : t ≤ 2 ^ (d * k))
    {S : Finset (BobCoord (2 ^ k))}
    (hloss : (Finset.univ \ S).card ≤ t * (2 ^ (2 ^ k) / 2 ^ (2 * d * k + 1))) :
    2 ^ (2 ^ k - 2 ^ (k / 2)) ≤ S.card := by
  have h1 : 2 * (Finset.univ \ S).card ≤ 2 ^ (2 ^ k) :=
    le_trans (Nat.mul_le_mul_left 2 hloss) (simplex_error_chain_le (2 ^ (2 ^ k)) d k t hD)
  have htot : (Finset.univ : Finset (BobCoord (2 ^ k))).card = 2 ^ (2 ^ k) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hsdiff : S.card + (Finset.univ \ S).card = 2 ^ (2 ^ k) := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (BobCoord (2 ^ k))) S
    rw [Finset.univ_inter, Nat.add_comm, htot] at h
    exact h
  have hpow2 : 2 * 2 ^ (2 ^ k - 2 ^ (k / 2)) ≤ 2 ^ (2 ^ k) := by
    rw [← Nat.pow_succ']
    apply Nat.pow_le_pow_right (by omega)
    have hge : 1 ≤ 2 ^ (k / 2) := Nat.pow_pos (by omega)
    have hle : 2 ^ (k / 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

private theorem rhoStructured_on_structBox {N ℓ k d : Nat} {R : StructBox N ℓ (2 ^ k)}
    (hk : 150 ≤ k) (_hN : 1 ≤ N) (_hℓ : 1 ≤ ℓ)
    (hcap : N * ℓ * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4)
    (hR : R.Valid (2 ^ (k / 5)) (2 ^ (k / 2)) (400 * d + 100)) :
    ∃ x ∈ R.X_inner, ∀ z : Fin N → Fin ℓ → Bool,
      (∀ i ∈ R.I, ∀ j : Fin ℓ, z i j = R.γ i j) →
      ∃ y, BobBox.mem R.Y_inner y ∧ ∀ (i : Fin N) (j : Fin ℓ), y (i, j) (x i) = z i j := by
  obtain ⟨_, _, hXne, hXnd, _, hXsub, hMd, _, hXfix, hYfix, hYbig⟩ := hR
  exact rhoStructured_exists_good_x R.X_inner hXne hXnd R.I R.α R.γ R.Y_inner
    (fun x hx i hi => hXfix x (hXsub x hx) i hi) hMd
    (fun i hi j f hf => hYfix i hi j f ((hYbig (i, j)).1 hf))
    (fun p => (hYbig p).2) (Nat.pow_pos (by omega))
    (Nat.pow_le_pow_right (by omega) (by omega)) hcap

private theorem deriveByTreeFromChildren {N ℓ k d : Nat} (hℓ : 0 < ℓ) (wMax : Nat)
    {C : CNF (N * ℓ)}
    (D : MultiSimplexDAG N ℓ (2 ^ k) (Clause (N * ℓ))
      (fun x y c => c ∈ C ∧ c.eval (indBlockAssign hℓ x y) = false))
    (hdeg : ∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1)
    (fn : Nat → SimplexNodeData N ℓ k) (X_fin : List (XDom N (2 ^ k))) (Y_fin : BobBox N ℓ (2 ^ k))
    (idxFn : Nat → StructBox N ℓ (2 ^ k) → Nat)
    (d_cur : List (DAGResStep (N * ℓ)))
    (hd_cur : dagStepsValid C [] d_cur = true) (hbw_cur : StepsBlockWidthLe hℓ wMax d_cur)
    {l r : Nat} (hl_lt : l < D.nodes.length) (hr_lt : r < D.nodes.length)
    (I₀ : List (Fin N)) (hI₀_len : I₀.length ≤ 400 * d + 100) (hwMax : 3 * (400 * d + 100) ≤ wMax)
    (γ₀ : Fin N → Fin ℓ → Bool) (x0 : XDom N (2 ^ k))
    (hx0_l : x0 ∈ (fn l).X_in ∧ x0 ∉ (fn l).out.xerr)
    (hx0_r : x0 ∈ (fn r).X_in ∧ x0 ∉ (fn r).out.xerr)
    (hl_node : NodeChainInv (d := d) D fn X_fin Y_fin l)
    (hr_node : NodeChainInv (d := d) D fn X_fin Y_fin r)
    (hboxes_l : ∀ B ∈ (fn l).out.boxes,
      HasStepClause d_cur (idxFn l B) (pairClause (blockPairs ℓ B.I) B.γ))
    (hboxes_r : ∀ B ∈ (fn r).out.boxes,
      HasStepClause d_cur (idxFn r B) (pairClause (blockPairs ℓ B.I) B.γ))
    (hx0_good : ∀ z : Fin N → Fin ℓ → Bool, (∀ i ∈ I₀, ∀ j : Fin ℓ, z i j = γ₀ i j) →
      ∃ y, BobBox.mem (fun p => (fn l).Y_in p \ (fn l).Y_err p) y ∧
        BobBox.mem (fun p => (fn r).Y_in p \ (fn r).Y_err p) y ∧
        (∀ i j, y (i, j) (x0 i) = z i j) ∧
        ((D.nodes[l]'hl_lt).simplex.mem x0 y = true ∨
         (D.nodes[r]'hr_lt).simplex.mem x0 y = true)) :
    ∃ (d_out : List (DAGResStep (N * ℓ))) (idx_out : Nat),
      dagStepsValid C [] d_out = true ∧
      StepsBlockWidthLe hℓ wMax d_out ∧
      HasStepClause d_out idx_out (pairClause (blockPairs ℓ I₀) γ₀) ∧
      ∀ k ck, HasStepClause d_cur k ck → HasStepClause d_out k ck := by
  classical
  let allowed := I₀ ++ (fn l).out.align x0 ++ (fn r).out.align x0
  have hal_len : allowed.length ≤ wMax := by
    have ha := (hl_node.align_spec x0 hx0_l.1).2
    have hb := (hr_node.align_spec x0 hx0_r.1).2
    dsimp only [allowed]
    rw [List.length_append, List.length_append]
    omega
  let remBlocks := (allowed.filter fun i => decide (i ∉ I₀)).dedup
  let remPairs := blockPairs ℓ remBlocks
  let donePairs := blockPairs ℓ I₀
  have hrem_mem : ∀ p ∈ remPairs, p.1 ∈ allowed := fun p hp =>
    (List.mem_filter.mp (List.mem_dedup.mp (blockPairs_fst_mem hp))).1
  have hdone_mem : ∀ p ∈ donePairs, p.1 ∈ allowed := fun p hp =>
    List.mem_append_left _ (List.mem_append_left _ (blockPairs_fst_mem hp))
  have hrem_nd : remPairs.Nodup := by
    dsimp only [remPairs, blockPairs]
    refine List.nodup_flatMap.mpr ⟨fun i _ => (List.nodup_finRange ℓ).map
      (fun j₁ j₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_dedup _).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp1 hp2 => ?_
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hp2
    exact hne (Prod.mk.inj h2).1.symm
  have hdisj : ∀ p ∈ remPairs, p ∉ donePairs := fun p hp hd => by
    have hp_not := of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp (blockPairs_fst_mem hp))).2
    exact hp_not (blockPairs_fst_mem hd)
  let pickB : (Fin N → Fin ℓ → Bool) → Nat × Clause (N * ℓ) := fun z =>
    if hz : ∀ i ∈ I₀, ∀ j : Fin ℓ, z i j = γ₀ i j then
      let hex := hx0_good z hz
      let ywit := Classical.choose hex
      let hy_spec := Classical.choose_spec hex
      if hmem_l : (D.nodes[l]'hl_lt).simplex.mem x0 ywit = true then
        let hc_l := nodeConstraint_holds_of_mem D hdeg hl_lt hmem_l
        let hcov_l := hl_node.cov_spec x0 hx0_l.1 ywit hy_spec.1 hc_l
        let hex_l : ∃ B ∈ (fn l).out.boxes, x0 ∈ B.X_outer ∧ BobBox.mem B.Y_outer ywit := by
          rcases hcov_l with herr | hbox
          · exact absurd herr hx0_l.2
          · exact hbox
        let B := Classical.choose hex_l
        (idxFn l B, pairClause (blockPairs ℓ B.I) B.γ)
      else
        let hmem_r : (D.nodes[r]'hr_lt).simplex.mem x0 ywit = true := by
          rcases hy_spec.2.2.2 with hl | hr
          · exact absurd hl hmem_l
          · exact hr
        let hc_r := nodeConstraint_holds_of_mem D hdeg hr_lt hmem_r
        let hcov_r := hr_node.cov_spec x0 hx0_r.1 ywit hy_spec.2.1 hc_r
        let hex_r : ∃ B ∈ (fn r).out.boxes, x0 ∈ B.X_outer ∧ BobBox.mem B.Y_outer ywit := by
          rcases hcov_r with herr | hbox
          · exact absurd herr hx0_r.2
          · exact hbox
        let B := Classical.choose hex_r
        (idxFn r B, pairClause (blockPairs ℓ B.I) B.γ)
    else (0, [])
  have hor : ∀ z' : Fin N → Fin ℓ → Bool,
      (∀ p ∈ donePairs, z' p.1 p.2 = γ₀ p.1 p.2) →
      HasStepClause d_cur (pickB z').1 (pickB z').2 ∧
        ∀ lt ∈ (pickB z').2, lt ∈ pairClause (donePairs ++ remPairs) z' := by
    intro z' hz'
    have hzI : ∀ i ∈ I₀, ∀ j : Fin ℓ, z' i j = γ₀ i j := fun i hi j =>
      hz' (i, j) (mem_blockPairs_iff.mpr hi)
    dsimp only [pickB]
    rw [dite_eq_left_of_eq_true (eq_true hzI)]
    set hex := hx0_good z' hzI
    set ywit := Classical.choose hex
    have hy_spec := Classical.choose_spec hex
    split_ifs with hmem_l
    · set hc_l := nodeConstraint_holds_of_mem D hdeg hl_lt hmem_l
      have hcov_l := hl_node.cov_spec x0 hx0_l.1 ywit hy_spec.1 hc_l
      set hex_l : ∃ B ∈ (fn l).out.boxes, x0 ∈ B.X_outer ∧ BobBox.mem B.Y_outer ywit := by
        rcases hcov_l with herr | hbox
        · exact absurd herr hx0_l.2
        · exact hbox
      set B := Classical.choose hex_l
      obtain ⟨hB_mem, hx0B, hyB⟩ := Classical.choose_spec hex_l
      obtain ⟨hBv, _, _, _, hBI⟩ := hl_node.boxes_spec B hB_mem
      obtain ⟨_, _, _, _, _, _, _, _, hBXo_fix, hBYo_fix, _⟩ := hBv
      refine ⟨hboxes_l B hB_mem, pairClause_subset_of_agree (fun p hp => ?_) (fun p hp => ?_)⟩
      · have hpI : p.1 ∈ (fn l).out.align x0 := hBI x0 hx0B p.1 (blockPairs_fst_mem hp)
        have hp_al : p.1 ∈ allowed := List.mem_append_left _ (List.mem_append_right _ hpI)
        by_cases hp0 : p.1 ∈ I₀
        · exact List.mem_append_left _ (mem_blockPairs_iff.mpr hp0)
        · exact List.mem_append_right _ (mem_blockPairs_iff.mpr
            (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hp_al, decide_eq_true hp0⟩)))
      · have hpI := blockPairs_fst_mem hp
        have hx_eq : x0 p.1 = B.α p.1 := hBXo_fix x0 hx0B p.1 hpI
        have hy_eq : ywit (p.1, p.2) (B.α p.1) = B.γ p.1 p.2 :=
          hBYo_fix p.1 hpI p.2 (ywit (p.1, p.2)) (hyB (p.1, p.2))
        calc B.γ p.1 p.2 = ywit (p.1, p.2) (B.α p.1) := hy_eq.symm
          _ = ywit (p.1, p.2) (x0 p.1) := by rw [hx_eq]
          _ = z' p.1 p.2 := hy_spec.2.2.1 p.1 p.2
    · set hmem_r : (D.nodes[r]'hr_lt).simplex.mem x0 ywit = true := by
        rcases hy_spec.2.2.2 with hl | hr
        · exact absurd hl hmem_l
        · exact hr
      set hc_r := nodeConstraint_holds_of_mem D hdeg hr_lt hmem_r
      have hcov_r := hr_node.cov_spec x0 hx0_r.1 ywit hy_spec.2.1 hc_r
      set hex_r : ∃ B ∈ (fn r).out.boxes, x0 ∈ B.X_outer ∧ BobBox.mem B.Y_outer ywit := by
        rcases hcov_r with herr | hbox
        · exact absurd herr hx0_r.2
        · exact hbox
      set B := Classical.choose hex_r
      obtain ⟨hB_mem, hx0B, hyB⟩ := Classical.choose_spec hex_r
      obtain ⟨hBv, _, _, _, hBI⟩ := hr_node.boxes_spec B hB_mem
      obtain ⟨_, _, _, _, _, _, _, _, hBXo_fix, hBYo_fix, _⟩ := hBv
      refine ⟨hboxes_r B hB_mem, pairClause_subset_of_agree (fun p hp => ?_) (fun p hp => ?_)⟩
      · have hpI : p.1 ∈ (fn r).out.align x0 := hBI x0 hx0B p.1 (blockPairs_fst_mem hp)
        have hp_al : p.1 ∈ allowed := List.mem_append_right _ hpI
        by_cases hp0 : p.1 ∈ I₀
        · exact List.mem_append_left _ (mem_blockPairs_iff.mpr hp0)
        · exact List.mem_append_right _ (mem_blockPairs_iff.mpr
            (List.mem_dedup.mpr (List.mem_filter.mpr ⟨hp_al, decide_eq_true hp0⟩)))
      · have hpI := blockPairs_fst_mem hp
        have hx_eq : x0 p.1 = B.α p.1 := hBXo_fix x0 hx0B p.1 hpI
        have hy_eq : ywit (p.1, p.2) (B.α p.1) = B.γ p.1 p.2 :=
          hBYo_fix p.1 hpI p.2 (ywit (p.1, p.2)) (hyB (p.1, p.2))
        calc B.γ p.1 p.2 = ywit (p.1, p.2) (B.α p.1) := hy_eq.symm
          _ = ywit (p.1, p.2) (x0 p.1) := by rw [hx_eq]
          _ = z' p.1 p.2 := hy_spec.2.2.1 p.1 p.2
  have hbt := blockTreeBuild_spec hℓ wMax allowed hal_len (fun z => (pickB z).1) (fun z => (pickB z).2)
    remPairs donePairs γ₀ d_cur hrem_mem hdone_mem hrem_nd hdisj hd_cur hbw_cur hor
  exact ⟨_, _, hbt.1, hbt.2.1, hbt.2.2.1, hbt.2.2.2⟩

/-- **GKMP Reverse-Topological Block-Width Lifting (`simplexDAG_blockWidth_lifting`):**
Every `(1 + N * ℓ)`-player `MultiSimplexDAG` of degree `≤ 1` and size `≤ 2 ^ (d * k) + 1` solving the
falsified-clause search problem of `C : CNF (N * ℓ)` over blocks of size `2 ^ k` extracts a general
`DAGResProof C` whose every step touches at most `3 * (400 * d + 100) = 1200 * d + 300` blocks. -/
theorem simplexDAG_blockWidth_lifting {N ℓ k d : Nat}
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N) (hℓ : 1 ≤ ℓ)
    (hk_err : 2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (hcap : N * ℓ * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4)
    {C : CNF (N * ℓ)}
    (D : MultiSimplexDAG N ℓ (2 ^ k) (Clause (N * ℓ))
      (fun x y c => c ∈ C ∧ c.eval (indBlockAssign hℓ x y) = false))
    (hdeg : ∀ nd ∈ D.nodes, nd.simplex.constraints.length ≤ 1)
    (hD_sz : D.nodes.length - 1 ≤ 2 ^ (d * k)) :
    ∃ π : DAGResProof C, ∀ st ∈ π.steps, clauseBlockWidth hℓ st.clause ≤ 3 * (400 * d + 100) := by
  classical
  let wMax := 3 * (400 * d + 100)
  let M := D.nodes.length - 1
  have hD_pos : 0 < D.nodes.length := List.length_pos_of_ne_nil D.nonempty
  have hM_succ : M + 1 = D.nodes.length := by dsimp only [M]; omega
  let X_fin := (buildNodeChain D hk hN hℓ hk_err M).1.1
  let Y_fin := (buildNodeChain D hk hN hℓ hk_err M).1.2
  let fn := (buildNodeChain D hk hN hℓ hk_err M).2
  have hchain := buildNodeChain_spec D hk hN hℓ hk_err hD_sz
  have hchM := hchain M (le_refl M)
  suffices hbuild : ∀ t : Nat, t ≤ M →
      ∃ (d_cur : List (DAGResStep (N * ℓ))) (idxFn : Nat → StructBox N ℓ (2 ^ k) → Nat),
        dagStepsValid C [] d_cur = true ∧
        StepsBlockWidthLe hℓ wMax d_cur ∧
        ∀ u, M - t < u → u ≤ M → ∀ B ∈ (fn u).out.boxes,
          HasStepClause d_cur (idxFn u B) (pairClause (blockPairs ℓ B.I) B.γ) by
    obtain ⟨dM, idxFn, hdM, hbwM, hboxesM⟩ := hbuild M (le_refl M)
    have h0_lt : 0 < D.nodes.length := hD_pos
    cases hnd0 : D.nodes[0]'h0_lt with
    | leaf s0 g =>
        have hroot_c := D.root_empty
        have hleaf := D.dag_valid 0 h0_lt
        rw [hnd0] at hleaf
        have hg_spec := hleaf (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) (fun _ _ => false) (by
          rw [MultiSimplex.mem_iff]; intro c hc
          have : c ∈ (D.nodes[0]'h0_lt).simplex.constraints := by rw [hnd0]; exact hc
          rw [hroot_c] at this; cases this)
        have hg_nil : g = [] := by
          by_contra hne
          obtain ⟨lt, hlt⟩ := List.exists_mem_of_ne_nil g hne
          let p0 : Fin N × Fin ℓ := (blockOf hℓ lt.var, offsetOf hℓ lt.var)
          let z0 : Fin N → Fin ℓ → Bool := fun i j => if (i, j) = p0 then lt.sign else false
          let y : (Fin N × Fin ℓ) → BobCoord (2 ^ k) := fun p _ => z0 p.1 p.2
          have hy_eq : indBlockAssign hℓ (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) y =
              (fun v => z0 (blockOf hℓ v) (offsetOf hℓ v)) :=
            funext fun v => by simp [indBlockAssign, y]
          have hg2 := hleaf (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) y (by
            rw [MultiSimplex.mem_iff]; intro c hc
            have : c ∈ (D.nodes[0]'h0_lt).simplex.constraints := by rw [hnd0]; exact hc
            rw [hroot_c] at this; cases this)
          have htrue : g.eval (indBlockAssign hℓ (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) y) = true := by
            rw [PigeonholeTreeResolution.Clause.eval, List.any_eq_true]
            refine ⟨lt, hlt, ?_⟩
            dsimp only [PigeonholeTreeResolution.Lit.eval]
            rw [hy_eq]; dsimp only [z0, p0]; simp
          rw [hg2.2] at htrue; cases htrue
        subst hg_nil
        let res := pushAxBw dM []
        have hres := pushAxBw_spec dM [] hdM hbwM hg_spec.1 (by simp [clauseBlockWidth, clauseBlocks])
        refine ⟨⟨res.1, hres.1, by simp [res, pushAxBw], by simp [res, pushAxBw, DAGResStep.clause]⟩,
          fun st hst => hres.2.1 st hst⟩
    | internal s0 l0 r0 =>
        have hdv0 := D.dag_valid 0 h0_lt
        rw [hnd0] at hdv0
        obtain ⟨hl0, hr0, hstep0⟩ := hdv0
        have hl0_range : D.nodes.length - 1 - M < l0 ∧ l0 ≤ M := by
          dsimp only [M]; exact ⟨by omega, by omega⟩
        have hr0_range : D.nodes.length - 1 - M < r0 ∧ r0 ≤ M := by
          dsimp only [M]; exact ⟨by omega, by omega⟩
        have hMd0 : MDense X_fin (List.finRange N) (2 ^ (k / 5)) :=
          findMaxViolation_none_of_half hk X_fin hchM.1 hchM.2.2.1
        have hXne0 : X_fin ≠ [] := by
          intro hnil; have h0 := hchM.2.2.1; simp [X_fin, hnil] at h0
        have hYbig0 : ∀ p, 2 ^ (2 ^ k - 2 ^ (k / 2)) ≤ (Y_fin p).card := fun p =>
          half_pow_card_ge hk hD_sz (hchM.2.2.2.1 p)
        have hMd0' : MDense X_fin ((List.finRange N).filter (· ∉ ([] : List (Fin N)))) (2 ^ (k / 5)) := by
          simpa using hMd0
        obtain ⟨x0, hx0_mem, hx0_good⟩ := rhoStructured_exists_good_x X_fin hXne0 hchM.1
          [] (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) (fun _ _ => false) Y_fin
          (fun _ _ _ hi => by cases hi) hMd0' (fun _ hi => by cases hi)
          hYbig0 (Nat.pow_pos (by omega)) (Nat.pow_le_pow_right (by omega) (by omega)) hcap
        have hl0_node := hchM.2.2.2.2 l0 hl0_range.1 hl0_range.2
        have hr0_node := hchM.2.2.2.2 r0 hr0_range.1 hr0_range.2
        have hroot_c := D.root_empty
        obtain ⟨d_out, idx_out, hd_out, hbw_out, hstep_out, _⟩ :=
          deriveByTreeFromChildren hℓ wMax D hdeg fn X_fin Y_fin idxFn dM hdM hbwM hl0.2 hr0.2
            [] (by simp) (le_refl _) (fun _ _ => false) x0 (hl0_node.x_good x0 hx0_mem)
            (hr0_node.x_good x0 hx0_mem) hl0_node hr0_node
            (hboxesM l0 hl0_range.1 hl0_range.2) (hboxesM r0 hr0_range.1 hr0_range.2)
            (fun z _ => by
              obtain ⟨ywit, hy_mem, hy_eq⟩ := hx0_good z (fun _ hi => by cases hi)
              refine ⟨ywit, fun p => hl0_node.y_good p (hy_mem p),
                fun p => hr0_node.y_good p (hy_mem p), hy_eq, hstep0 x0 ywit ?_⟩
              rw [MultiSimplex.mem_iff]; intro c hc
              have : c ∈ (D.nodes[0]'h0_lt).simplex.constraints := by rw [hnd0]; exact hc
              rw [hroot_c] at this; cases this)
        have hnil_step : HasStepClause d_out idx_out [] := by
          simpa [pairClause, blockPairs] using hstep_out
        let d_fin := pushWeakBw d_out idx_out []
        have hfin := pushWeakBw_spec d_out idx_out [] [] hd_out hbw_out hnil_step (fun _ h => h)
          (by simp [clauseBlockWidth, clauseBlocks])
        refine ⟨⟨d_fin.1, hfin.1, by simp [d_fin, pushWeakBw], by simp [d_fin, pushWeakBw, DAGResStep.clause]⟩,
          fun st hst => hfin.2.1 st hst⟩
  intro t ht
  induction t with
  | zero =>
      exact ⟨[], fun _ _ => 0, rfl, fun _ hc => False.elim (List.not_mem_nil hc), fun u h1 h2 => by omega⟩
  | succ t ih =>
      obtain ⟨d_prev, idxFn_prev, hd_prev, hbw_prev, hboxes_prev⟩ := ih (by omega)
      let u := M - t
      have hu_lt : u < D.nodes.length := by dsimp only [u]; omega
      have hu_pos : D.nodes.length - 1 - M < u := by dsimp only [u, M]; omega
      have hu_le : u ≤ M := by dsimp only [u]; omega
      have hu_node := hchM.2.2.2.2 u hu_pos hu_le
      suffices hlist : ∀ bs : List (StructBox N ℓ (2 ^ k)),
          (∀ B ∈ bs, B ∈ (fn u).out.boxes) →
          ∃ (d_new : List (DAGResStep (N * ℓ))) (idxU : StructBox N ℓ (2 ^ k) → Nat),
            dagStepsValid C [] d_new = true ∧
            StepsBlockWidthLe hℓ wMax d_new ∧
            (∀ k ck, HasStepClause d_prev k ck → HasStepClause d_new k ck) ∧
            ∀ B ∈ bs, HasStepClause d_new (idxU B) (pairClause (blockPairs ℓ B.I) B.γ) by
        obtain ⟨d_new, idxU, hd_new, hbw_new, hmono, hBnew⟩ := hlist (fn u).out.boxes (fun _ h => h)
        refine ⟨d_new, fun v B => if v = u then idxU B else idxFn_prev v B, hd_new, hbw_new,
          fun v hv1 hv2 B hB => ?_⟩
        dsimp only
        split_ifs with hvu
        · subst hvu; exact hBnew B hB
        · have hv_prev : M - t < v := by dsimp only [u] at hvu; omega
          exact hmono _ _ (hboxes_prev v hv_prev hv2 B hB)
      intro bs hbs
      induction bs with
      | nil => exact ⟨d_prev, fun _ => 0, hd_prev, hbw_prev, fun _ _ h => h, fun _ h => by cases h⟩
      | cons B bs' ihbs =>
          obtain ⟨d_cur, idxU', hd_cur, hbw_cur, hmono', hB'⟩ :=
            ihbs (fun B0 hB0 => hbs B0 (List.mem_cons_of_mem _ hB0))
          have hB_mem : B ∈ (fn u).out.boxes := hbs B List.mem_cons_self
          obtain ⟨hBv, hBXo, hBXi, hBYo, _⟩ := hu_node.boxes_spec B hB_mem
          have ⟨hBI_nd, hBI_len, _, _, _, hBXi_sub, _, _, _, _, hBYi⟩ := hBv
          obtain ⟨x0, hx0_mem, hx0_good⟩ := rhoStructured_on_structBox hk (by omega) hℓ hcap hBv
          have hx0_in_u : x0 ∈ (fn u).X_in := hBXo x0 (hBXi_sub x0 hx0_mem)
          suffices hstepB : ∃ (d_next : List (DAGResStep (N * ℓ))) (idxB : Nat),
              dagStepsValid C [] d_next = true ∧
              StepsBlockWidthLe hℓ wMax d_next ∧
              (∀ k ck, HasStepClause d_cur k ck → HasStepClause d_next k ck) ∧
              HasStepClause d_next idxB (pairClause (blockPairs ℓ B.I) B.γ) by
            obtain ⟨d_next, idxB, hd_next, hbw_next, hmonoB, hstB⟩ := hstepB
            refine ⟨d_next, fun B0 => if B0 = B then idxB else idxU' B0, hd_next, hbw_next,
              fun k ck hk => hmonoB k ck (hmono' k ck hk), fun B0 hB0 => ?_⟩
            dsimp only
            split_ifs with hBB
            · subst hBB; exact hstB
            · exact hmonoB _ _ (hB' B0 (List.mem_of_ne_of_mem hBB hB0))
          cases hndu : D.nodes[u]'hu_lt with
          | leaf su g =>
              have hleaf := D.dag_valid u hu_lt
              rw [hndu] at hleaf
              obtain ⟨y0, hy0_mem, _⟩ := hx0_good (fun i j => if i ∈ B.I then B.γ i j else false)
                (fun i hi j => by simp [hi])
              have hholds0 : (nodeConstraint D u).holds x0 y0 = true := hBXi x0 hx0_mem y0 hy0_mem
              have hmem0 : su.mem x0 y0 = true := by
                have hm := nodeMem_of_constraint_holds D hdeg hu_lt hholds0
                rwa [hndu] at hm
              have hg_memC : g ∈ C := (hleaf x0 y0 hmem0).1
              have hg_sub : ∀ lt ∈ g, lt ∈ pairClause (blockPairs ℓ B.I) B.γ := by
                intro lt hlt
                by_contra hnot
                let p0 : Fin N × Fin ℓ := (blockOf hℓ lt.var, offsetOf hℓ lt.var)
                by_cases hpI : p0.1 ∈ B.I
                · let z1 : Fin N → Fin ℓ → Bool := fun i j => if i ∈ B.I then B.γ i j else false
                  obtain ⟨y1, hy1_mem, hy1_eq⟩ := hx0_good z1 (fun i hi j => by dsimp only [z1]; simp [hi])
                  have hm1 : su.mem x0 y1 = true := by
                    have hm := nodeMem_of_constraint_holds D hdeg hu_lt (hBXi x0 hx0_mem y1 hy1_mem)
                    rwa [hndu] at hm
                  have hg1 := (hleaf x0 y1 hm1).2
                  have hlt_eq : lt = ⟨blockVar p0.1 p0.2, !(B.γ p0.1 p0.2)⟩ ∨
                      lt = ⟨blockVar p0.1 p0.2, B.γ p0.1 p0.2⟩ := by
                    rcases lt with ⟨lv, lsg⟩
                    have hv : lv = blockVar p0.1 p0.2 := (blockVar_blockOf_offsetOf hℓ lv).symm
                    cases lsg <;> cases hg : B.γ p0.1 p0.2 <;> simp [hv]
                  rcases hlt_eq with heq | heq
                  · apply hnot; rw [heq]
                    exact List.mem_map.mpr ⟨p0, mem_blockPairs_iff.mpr hpI, rfl⟩
                  · have htrue : g.eval (indBlockAssign hℓ x0 y1) = true := by
                      rw [PigeonholeTreeResolution.Clause.eval, List.any_eq_true]
                      refine ⟨lt, hlt, ?_⟩
                      rw [heq]; dsimp only [PigeonholeTreeResolution.Lit.eval, indBlockAssign]
                      rw [blockOf_blockVar, offsetOf_blockVar, hy1_eq]
                      dsimp only [z1]
                      simp [hpI]
                    rw [hg1] at htrue; cases htrue
                · let z1 : Fin N → Fin ℓ → Bool := fun i j =>
                    if (i, j) = p0 then lt.sign else if i ∈ B.I then B.γ i j else false
                  have hz1 : ∀ i ∈ B.I, ∀ j : Fin ℓ, z1 i j = B.γ i j := fun i hi j => by
                    have hne : (i, j) ≠ p0 := fun h => hpI (congrArg Prod.fst h ▸ hi)
                    simp [z1, hne, hi]
                  obtain ⟨y1, hy1_mem, hy1_eq⟩ := hx0_good z1 hz1
                  have hm1 : su.mem x0 y1 = true := by
                    have hm := nodeMem_of_constraint_holds D hdeg hu_lt (hBXi x0 hx0_mem y1 hy1_mem)
                    rwa [hndu] at hm
                  have hg1 := (hleaf x0 y1 hm1).2
                  have htrue : g.eval (indBlockAssign hℓ x0 y1) = true := by
                    rw [PigeonholeTreeResolution.Clause.eval, List.any_eq_true]
                    refine ⟨lt, hlt, ?_⟩
                    dsimp only [PigeonholeTreeResolution.Lit.eval, indBlockAssign]
                    rw [hy1_eq]; dsimp only [z1, p0]; simp
                  rw [hg1] at htrue; cases htrue
              have hg_bw : clauseBlockWidth hℓ g ≤ wMax := by
                have h1 := clauseBlockWidth_le_of_sub hℓ fun lt hlt => by
                  obtain ⟨p, hp, heq⟩ := List.mem_map.mp (hg_sub lt hlt)
                  rw [← heq, blockOf_blockVar]
                  exact blockPairs_fst_mem hp
                dsimp only [wMax]; omega
              have hp_bw : clauseBlockWidth hℓ (pairClause (blockPairs ℓ B.I) B.γ) ≤ wMax := by
                have h1 := pairClause_width_le hℓ (ps := blockPairs ℓ B.I) (allowed := B.I)
                  (fun p hp => blockPairs_fst_mem hp) B.γ
                dsimp only [wMax]; omega
              let resAx := pushAxBw d_cur g
              have hax := pushAxBw_spec d_cur g hd_cur hbw_cur hg_memC hg_bw
              let resWk := pushWeakBw resAx.1 resAx.2 (pairClause (blockPairs ℓ B.I) B.γ)
              have hwk := pushWeakBw_spec resAx.1 resAx.2 g (pairClause (blockPairs ℓ B.I) B.γ)
                hax.1 hax.2.1 hax.2.2.1 hg_sub hp_bw
              exact ⟨resWk.1, resWk.2, hwk.1, hwk.2.1,
                fun k ck hk => hwk.2.2.2 k ck (hax.2.2.2 k ck hk), hwk.2.2.1⟩
          | internal su l r =>
              have hdv := D.dag_valid u hu_lt
              rw [hndu] at hdv
              obtain ⟨hl, hr, hstep⟩ := hdv
              have hl_pos : M - t < l := by dsimp only [u] at hl; omega
              have hl_le : l ≤ M := by omega
              have hr_pos : M - t < r := by dsimp only [u] at hr; omega
              have hr_le : r ≤ M := by omega
              have hl_node := hchM.2.2.2.2 l (by dsimp only [M]; omega) hl_le
              have hr_node := hchM.2.2.2.2 r (by dsimp only [M]; omega) hr_le
              have hmono_l := hu_node.mono_desc l hl.1 hl_le
              have hmono_r := hu_node.mono_desc r hr.1 hr_le
              obtain ⟨d_next, idxB, hd_next, hbw_next, hstB, hmonoB⟩ :=
                deriveByTreeFromChildren hℓ wMax D hdeg fn X_fin Y_fin idxFn_prev
                  d_cur hd_cur hbw_cur hl.2 hr.2 B.I hBI_len (le_refl _) B.γ x0
                  (hmono_l.1 x0 hx0_in_u) (hmono_r.1 x0 hx0_in_u) hl_node hr_node
                  (fun B0 hB0 => hmono' _ _ (hboxes_prev l hl_pos hl_le B0 hB0))
                  (fun B0 hB0 => hmono' _ _ (hboxes_prev r hr_pos hr_le B0 hB0))
                  (fun z hz => by
                    obtain ⟨ywit, hy_mem, hy_eq⟩ := hx0_good z hz
                    have hholds : (nodeConstraint D u).holds x0 ywit = true := hBXi x0 hx0_mem ywit hy_mem
                    have hmem_u : su.mem x0 ywit = true := by
                      have hm := nodeMem_of_constraint_holds D hdeg hu_lt hholds
                      rwa [hndu] at hm
                    have hy_in_u : ∀ p, ywit p ∈ (fn u).Y_in p := fun p =>
                      (Finset.mem_sdiff.mp (hBYo p ((hBYi p).1 (hy_mem p)))).1
                    exact ⟨ywit, fun p => hmono_l.2 p (hy_in_u p), fun p => hmono_r.2 p (hy_in_u p),
                      hy_eq, hstep x0 ywit hmem_u⟩)
              exact ⟨d_next, idxB, hd_next, hbw_next, hmonoB, hstB⟩

/-- **GKMP Cutting Planes Block-Width Lifting (`cp_blockWidth_lifting`):**
Every Cutting Planes refutation `ρ : CPProof (blockLiftCNF hℓ C k)` of size `ρ.size ≤ 2 ^ (d * k)`
(with `k ≥ 150`, `400 * d + 100 < N`, `1 ≤ ℓ`, `2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2)`,
and `N * ℓ * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4`) yields a general DAG Resolution refutation
`π : DAGResProof C` whose every step has block-width `clauseBlockWidth hℓ st.clause ≤ 3 * (400 * d + 100)`. -/
theorem cp_blockWidth_lifting {N ℓ k d : Nat}
    (hk : 150 ≤ k) (hN : 400 * d + 100 < N) (hℓ : 1 ≤ ℓ)
    (hk_err : 2 * (k + 1) * N * ℓ + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (hcap : N * ℓ * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4)
    {C : CNF (N * ℓ)} (ρ : CPProof (blockLiftCNF hℓ C k)) (hsz : ρ.size ≤ 2 ^ (d * k)) :
    ∃ π : DAGResProof C, ∀ st ∈ π.steps, clauseBlockWidth hℓ st.clause ≤ 3 * (400 * d + 100) := by
  obtain ⟨D, hD_sz, hdeg⟩ := cp_extracts_multiSimplexDAG hℓ ρ
  exact simplexDAG_blockWidth_lifting hk hN hℓ hk_err hcap D hdeg (by dsimp only [MultiSimplexDAG.size] at hD_sz; omega)

end ReverseTopoLifting

/-! ## Section 2: Compiling Low-Width `DAGResProof C` into `DAGResProof (blockLiftCNF hℓ C k)` -/

section WidthLiftCompilation

private def boolsNat (k : Nat) (f : Fin k → Bool) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 => (if f ⟨0, Nat.zero_lt_succ k'⟩ then 1 else 0) + 2 * boolsNat k' (fun b => f b.succ)

private theorem boolsNat_lt : ∀ (k : Nat) (f : Fin k → Bool), boolsNat k f < 2 ^ k
  | 0, _ => by simp [boolsNat]
  | k + 1, f => by
      dsimp only [boolsNat]
      have ih := boolsNat_lt k (fun b => f b.succ)
      rw [Nat.pow_succ']
      cases f ⟨0, Nat.zero_lt_succ k⟩ <;> simp <;> omega

private theorem boolsNat_testBit :
    ∀ (k : Nat) (f : Fin k → Bool) (b : Fin k), (boolsNat k f).testBit b.val = f b
  | 0, _, b => Fin.elim0 b
  | k + 1, f, ⟨0, _⟩ => by
      dsimp only [boolsNat]
      cases h0 : f ⟨0, Nat.zero_lt_succ k⟩
      · simp [Nat.testBit_zero]
      · simp only [↓reduceIte]
        rw [Nat.testBit_zero, Nat.add_mul_mod_self_left]; decide
  | k + 1, f, ⟨b + 1, hb⟩ => by
      dsimp only [boolsNat]
      have ih := boolsNat_testBit k (fun j => f j.succ) ⟨b, Nat.lt_of_succ_lt_succ hb⟩
      cases h0 : f ⟨0, Nat.zero_lt_succ k⟩
      · simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add, Nat.testBit_succ]
        simpa [Fin.succ] using ih
      · simp only [↓reduceIte]
        have hdiv : (1 + 2 * boolsNat k fun j => f j.succ) / 2 = boolsNat k fun j => f j.succ := by
          omega
        rw [Nat.testBit_succ, hdiv]
        simpa [Fin.succ] using ih

private def bitsToFin (k : Nat) (f : Fin k → Bool) : Fin (2 ^ k) :=
  ⟨boolsNat k f, boolsNat_lt k f⟩

private def bitsClause {N ℓ k : Nat} (b₀ : Fin N) (done : List (Fin k)) (f : Fin k → Bool) :
    List (Lit (liftVarCount N ℓ k)) :=
  done.map fun b => ⟨aliceBitVar b₀ b, !(f b)⟩

private theorem bitsClause_cons_congr {N ℓ k : Nat} (b₀ : Fin N) (b : Fin k)
    (done : List (Fin k)) (hnot : b ∉ done) (f : Fin k → Bool) (val : Bool) :
    bitsClause (ℓ := ℓ) b₀ (b :: done) (fun j => if j = b then val else f j) =
      ⟨aliceBitVar b₀ b, !val⟩ :: bitsClause b₀ done f := by
  dsimp only [bitsClause]
  rw [List.map_cons]
  congr 1
  · simp
  · refine List.map_congr_left fun j hj => ?_
    have hne : j ≠ b := fun h => hnot (h ▸ hj)
    simp [hne]

private def resolvePtrCube {N ℓ k : Nat} (b₀ : Fin N) (base : Clause (liftVarCount N ℓ k))
    (oracle : Fin (2 ^ k) → Nat) :
    List (Fin k) → List (Fin k) → (Fin k → Bool) →
      List (DAGResStep (liftVarCount N ℓ k)) →
      List (DAGResStep (liftVarCount N ℓ k)) × Nat
  | [], done, f, d =>
      pushWeakBw d (oracle (bitsToFin k f)) (bitsClause b₀ done f ++ base)
  | b :: bs, done, f, d =>
      let fF : Fin k → Bool := fun j => if j = b then false else f j
      let rF := resolvePtrCube b₀ base oracle bs (b :: done) fF d
      let fT : Fin k → Bool := fun j => if j = b then true else f j
      let rT := resolvePtrCube b₀ base oracle bs (b :: done) fT rF.1
      pushResBw rT.1 (aliceBitVar b₀ b) rF.2 rT.2 (bitsClause b₀ done f ++ base)

private theorem resolvePtrCube_spec {N ℓ k : Nat} {cnf : CNF (liftVarCount N ℓ k)}
    (b₀ : Fin N) (base : Clause (liftVarCount N ℓ k)) (oracle : Fin (2 ^ k) → Nat) :
    ∀ (rem done : List (Fin k)) (f : Fin k → Bool)
      (d : List (DAGResStep (liftVarCount N ℓ k))),
      rem.Nodup →
      (∀ b ∈ rem, b ∉ done) →
      (∀ b : Fin k, b ∈ rem ∨ b ∈ done) →
      dagStepsValid cnf [] d = true →
      (∀ q : Fin (2 ^ k),
        HasStepClause d (oracle q) (ptrMismatchLits b₀ q ++ base)) →
      let out := resolvePtrCube b₀ base oracle rem done f d
      dagStepsValid cnf [] out.1 = true ∧
        HasStepClause out.1 out.2 (bitsClause b₀ done f ++ base) ∧
        out.1.length ≤ d.length + (2 ^ (rem.length + 1) - 1) ∧
        ∀ i ci, HasStepClause d i ci → HasStepClause out.1 i ci
  | [], done, f, d, _, _, hall, hd, hor => by
      dsimp only [resolvePtrCube]
      have hq := hor (bitsToFin k f)
      have hwk := pushWeakBw_gen (P := fun _ => True) d (oracle (bitsToFin k f))
        (ptrMismatchLits b₀ (bitsToFin k f) ++ base) (bitsClause b₀ done f ++ base) hd
        (fun _ _ => trivial) hq (fun lt hlt => by
          rcases List.mem_append.mp hlt with hl | hr
          · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hl
            have htb : (bitsToFin k f).val.testBit b.val = f b := boolsNat_testBit k f b
            rw [htb]
            have hbd : b ∈ done := by
              rcases hall b with h | h
              · cases h
              · exact h
            exact List.mem_append_left _ (List.mem_map.mpr ⟨b, hbd, rfl⟩)
          · exact List.mem_append_right _ hr) trivial
      exact ⟨hwk.1, hwk.2.2.1, by simp [hwk.2.2.2.1], hwk.2.2.2.2⟩
  | b :: bs, done, f, d, hnd, hdisj, hall, hd, hor => by
      dsimp only [resolvePtrCube]
      have hb_ps : b ∉ bs := (List.nodup_cons.mp hnd).1
      have hbs_nd : bs.Nodup := (List.nodup_cons.mp hnd).2
      have hb_done : b ∉ done := hdisj b List.mem_cons_self
      have hdisj1 : ∀ j ∈ bs, j ∉ b :: done := fun j hj hc => by
        rcases List.mem_cons.mp hc with rfl | hjd
        · exact hb_ps hj
        · exact hdisj j (List.mem_cons_of_mem _ hj) hjd
      have hall1 : ∀ j : Fin k, j ∈ bs ∨ j ∈ b :: done := fun j => by
        rcases hall j with hj | hj
        · rcases List.mem_cons.mp hj with rfl | hjbs
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hjbs
        · exact Or.inr (List.mem_cons_of_mem _ hj)
      let fF : Fin k → Bool := fun j => if j = b then false else f j
      have hrF := resolvePtrCube_spec b₀ base oracle bs (b :: done) fF d
        hbs_nd hdisj1 hall1 hd hor
      let rF := resolvePtrCube b₀ base oracle bs (b :: done) fF d
      let fT : Fin k → Bool := fun j => if j = b then true else f j
      have hrT := resolvePtrCube_spec b₀ base oracle bs (b :: done) fT rF.1
        hbs_nd hdisj1 hall1 hrF.1 (fun q => hrF.2.2.2 _ _ (hor q))
      let rT := resolvePtrCube b₀ base oracle bs (b :: done) fT rF.1
      have hF_in_T : HasStepClause rT.1 rF.2 (bitsClause b₀ (b :: done) fF ++ base) :=
        hrT.2.2.2 _ _ hrF.2.1
      have hF_eq : bitsClause (ℓ := ℓ) b₀ (b :: done) fF ++ base =
          ⟨aliceBitVar b₀ b, true⟩ :: (bitsClause b₀ done f ++ base) := by
        rw [bitsClause_cons_congr b₀ b done hb_done f false]; rfl
      have hT_eq : bitsClause (ℓ := ℓ) b₀ (b :: done) fT ++ base =
          ⟨aliceBitVar b₀ b, false⟩ :: (bitsClause b₀ done f ++ base) := by
        rw [bitsClause_cons_congr b₀ b done hb_done f true]; rfl
      have hres := pushResBw_gen (P := fun _ => True) rT.1 (aliceBitVar b₀ b) rF.2 rT.2
        (bitsClause b₀ (b :: done) fF ++ base)
        (bitsClause b₀ (b :: done) fT ++ base)
        (bitsClause b₀ done f ++ base)
        hrT.1 (fun _ _ => trivial) hF_in_T hrT.2.1
        (by rw [hF_eq]; exact List.mem_cons_self)
        (by rw [hT_eq]; exact List.mem_cons_self)
        (fun lt hlt => by rw [hF_eq] at hlt; exact List.mem_cons.mp hlt)
        (fun lt hlt => by rw [hT_eq] at hlt; exact List.mem_cons.mp hlt) trivial
      refine ⟨hres.1, hres.2.2.1, ?_, fun i ci hi =>
        hres.2.2.2.2 i ci (hrT.2.2.2 i ci (hrF.2.2.2 i ci hi))⟩
      have h1 : rF.1.length ≤ d.length + (2 ^ (bs.length + 1) - 1) := hrF.2.2.1
      have h2 : rT.1.length ≤ rF.1.length + (2 ^ (bs.length + 1) - 1) := hrT.2.2.1
      have h3 : (pushResBw rT.1 (aliceBitVar b₀ b) rF.2 rT.2 (bitsClause b₀ done f ++ base)).1.length =
          rT.1.length + 1 := hres.2.2.2.1
      have hpos : 1 ≤ 2 ^ (bs.length + 1) := Nat.pow_pos (by omega)
      have hp : 2 ^ ((b :: bs).length + 1) = 2 ^ (bs.length + 1) + 2 ^ (bs.length + 1) := by
        rw [List.length_cons, Nat.pow_succ]; ring
      have h_sub_pow : 2 ^ ((b :: bs).length + 1) - 1 =
          (2 ^ (bs.length + 1) - 1) + (2 ^ (bs.length + 1) - 1) + 1 := by
        clear * - hp hpos; omega
      change (pushResBw rT.1 (aliceBitVar b₀ b) rF.2 rT.2 (bitsClause b₀ done f ++ base)).1.length ≤
        d.length + (2 ^ ((b :: bs).length + 1) - 1)
      clear * - h1 h2 h3 h_sub_pow; omega

private theorem liftClauseWith_subset_of_subset {N ℓ k : Nat} (hℓ : 0 < ℓ)
    {c₁ c₂ : Clause (N * ℓ)} {α₁ α₂ : Fin N → Fin (2 ^ k)}
    (hsub : ∀ lt ∈ c₁, lt ∈ c₂)
    (hagree : ∀ i ∈ clauseBlocks hℓ c₁, α₁ i = α₂ i) :
    ∀ lt ∈ liftClauseWith hℓ k c₁ α₁, lt ∈ liftClauseWith hℓ k c₂ α₂ := by
  intro lt hlt
  dsimp only [liftClauseWith] at hlt ⊢
  rcases List.mem_append.mp hlt with hl | hr
  · obtain ⟨i, hi, hlt'⟩ := List.mem_flatMap.mp hl
    have hi2 : i ∈ clauseBlocks hℓ c₂ := by
      obtain ⟨lt0, hlt0, rfl⟩ := (mem_clauseBlocks_iff hℓ).mp hi
      exact (mem_clauseBlocks_iff hℓ).mpr ⟨lt0, hsub lt0 hlt0, rfl⟩
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi2, ?_⟩)
    rwa [← hagree i hi]
  · obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp hr
    have hi1 : blockOf hℓ lt0.var ∈ clauseBlocks hℓ c₁ :=
      (mem_clauseBlocks_iff hℓ).mpr ⟨lt0, hlt0, rfl⟩
    refine List.mem_append_right _ (List.mem_map.mpr ⟨lt0, hsub lt0 hlt0, ?_⟩)
    rw [hagree _ hi1]

private theorem dagStepsValid_getElem_isValid {N : Nat} (C : CNF N) :
    ∀ (steps : List (DAGResStep N)) (prev : List (Clause N)) (t : Nat) (ht : t < steps.length),
      dagStepsValid C prev steps = true →
      (steps[t]'ht).isValid C (prev ++ (steps.take t).map DAGResStep.clause) = true
  | [], _, _, ht, _ => by cases ht
  | st :: _, prev, 0, _, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      simpa using hv.1
  | st :: ss, prev, t + 1, ht, hv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have ih := dagStepsValid_getElem_isValid C ss (prev ++ [st.clause]) t
        (Nat.lt_of_succ_lt_succ ht) hv.2
      simpa only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons,
        List.append_assoc, List.cons_append, List.nil_append] using ih

private noncomputable def buildQRes {N ℓ k : Nat} (hℓ : 0 < ℓ)
    (b₀ : Fin N) (v : Fin (N * ℓ)) (cL cR : Clause (N * ℓ)) (base : Clause (liftVarCount N ℓ k))
    (iL iR : Nat) (prevIdx : Nat → (Fin N → Fin (2 ^ k)) → Nat) (α : Fin N → Fin (2 ^ k)) :
    List (Fin (2 ^ k)) → List (DAGResStep (liftVarCount N ℓ k)) →
      List (DAGResStep (liftVarCount N ℓ k)) × (Fin (2 ^ k) → Nat)
  | [], d0 => (d0, fun _ => 0)
  | q :: qs, d0 =>
      let rRec := buildQRes hℓ b₀ v cL cR base iL iR prevIdx α qs d0
      let αq : Fin N → Fin (2 ^ k) := fun i => if i = b₀ then q else α i
      let αLq := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ cL) αq)
      let αRq := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ cR) αq)
      let stQ := pushResBw rRec.1 (bobTableVar b₀ (offsetOf hℓ v) q)
        (prevIdx iL αLq) (prevIdx iR αRq) (ptrMismatchLits b₀ q ++ base)
      (stQ.1, fun q' => if q' = q then stQ.2 else rRec.2 q')

private theorem liftClauseWith_mem_bob {N ℓ k : Nat} (hℓ : 0 < ℓ) {c : Clause (N * ℓ)}
    {lt : Lit (N * ℓ)} (hlt : lt ∈ c) (α : Fin N → Fin (2 ^ k)) :
    ⟨bobTableVar (blockOf hℓ lt.var) (offsetOf hℓ lt.var) (α (blockOf hℓ lt.var)), lt.sign⟩ ∈
      liftClauseWith hℓ k c α :=
  List.mem_append_right _ (List.mem_map.mpr ⟨lt, hlt, rfl⟩)

private theorem liftClauseWith_res_sub {N ℓ k : Nat} (hℓ : 0 < ℓ)
    {v : Fin (N * ℓ)} {c0 c : Clause (N * ℓ)} {sign0 : Bool}
    (hsub : ∀ lt ∈ c0, lt = ⟨v, sign0⟩ ∨ lt ∈ c)
    {α₀ α : Fin N → Fin (2 ^ k)} {b₀ : Fin N} {q : Fin (2 ^ k)}
    (hb₀ : blockOf hℓ v = b₀)
    (hα_sub : ∀ i ∈ clauseBlocks hℓ c0, α₀ i = if i = b₀ then q else α i)
    (hEdge : b₀ ∈ clauseBlocks hℓ c → q = α b₀) :
    ∀ lt ∈ liftClauseWith hℓ k c0 α₀,
      lt = ⟨bobTableVar b₀ (offsetOf hℓ v) q, sign0⟩ ∨
        lt ∈ (if b₀ ∈ clauseBlocks hℓ c then [] else ptrMismatchLits b₀ q) ++
          liftClauseWith hℓ k c α := by
  intro lt hlt
  rcases List.mem_append.mp hlt with hl | hr
  · right
    obtain ⟨i, hi, hlt'⟩ := List.mem_flatMap.mp hl
    have hi_eq := hα_sub i hi
    rw [hi_eq] at hlt'
    by_cases hib : i = b₀
    · subst hib
      simp only [↓reduceIte] at hlt'
      by_cases hbc : i ∈ clauseBlocks hℓ c
      · rw [hEdge hbc] at hlt'
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hbc, hlt'⟩))
      · simp only [hbc, ↓reduceIte]
        exact List.mem_append_left _ hlt'
    · simp only [hib, ↓reduceIte] at hlt'
      obtain ⟨lt0, hlt0, rfl⟩ := (mem_clauseBlocks_iff hℓ).mp hi
      have hlt0_in : lt0 ∈ c := by
        rcases hsub lt0 hlt0 with heq | hc
        · exfalso; apply hib; rw [← hb₀, heq]
        · exact hc
      have hi_in_c : blockOf hℓ lt0.var ∈ clauseBlocks hℓ c :=
        (mem_clauseBlocks_iff hℓ).mpr ⟨lt0, hlt0_in, rfl⟩
      exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨blockOf hℓ lt0.var, hi_in_c, hlt'⟩))
  · obtain ⟨lt0, hlt0, rfl⟩ := List.mem_map.mp hr
    rcases hsub lt0 hlt0 with heq | hc
    · left
      subst heq
      have hbi : blockOf hℓ v ∈ clauseBlocks hℓ c0 := (mem_clauseBlocks_iff hℓ).mpr ⟨⟨v, sign0⟩, hlt0, rfl⟩
      have ha_eq := hα_sub _ hbi
      rw [hb₀] at ha_eq ⊢
      simp only [↓reduceIte] at ha_eq
      rw [ha_eq]
    · right
      have hbi : blockOf hℓ lt0.var ∈ clauseBlocks hℓ c0 :=
        (mem_clauseBlocks_iff hℓ).mpr ⟨lt0, hlt0, rfl⟩
      have ha_eq := hα_sub _ hbi
      have hmem_c : blockOf hℓ lt0.var ∈ clauseBlocks hℓ c :=
        (mem_clauseBlocks_iff hℓ).mpr ⟨lt0, hc, rfl⟩
      by_cases hib : blockOf hℓ lt0.var = b₀
      · have hbc : b₀ ∈ clauseBlocks hℓ c := hib ▸ hmem_c
        have hEq : (if b₀ = b₀ then q else α b₀) = q := by simp
        rw [hib, hEq, hEdge hbc, ← hib] at ha_eq
        rw [ha_eq]
        exact List.mem_append_right _ (liftClauseWith_mem_bob hℓ hc α)
      · simp only [hib, ↓reduceIte] at ha_eq
        rw [ha_eq]
        exact List.mem_append_right _ (liftClauseWith_mem_bob hℓ hc α)

private theorem buildQRes_spec {N ℓ k : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (b₀ : Fin N) (v : Fin (N * ℓ)) (cL cR c : Clause (N * ℓ))
    (base : Clause (liftVarCount N ℓ k))
    (iL iR : Nat) (prevIdx : Nat → (Fin N → Fin (2 ^ k)) → Nat) (α : Fin N → Fin (2 ^ k))
    (hb₀ : blockOf hℓ v = b₀) (hc : b₀ ∉ clauseBlocks hℓ c)
    (hbase : base = liftClauseWith hℓ k c α)
    (hpL : ⟨v, true⟩ ∈ cL) (hpR : ⟨v, false⟩ ∈ cR)
    (hsL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c)
    {d0 : List (DAGResStep (liftVarCount N ℓ k))}
    (prevOK : ∀ αL ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega)) (clauseBlocks hℓ cL),
      HasStepClause d0 (prevIdx iL αL) (liftClauseWith hℓ k cL αL))
    (prevROK : ∀ αR ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega)) (clauseBlocks hℓ cR),
      HasStepClause d0 (prevIdx iR αR) (liftClauseWith hℓ k cR αR))
    (hd0 : dagStepsValid (blockLiftCNF hℓ C k) [] d0 = true) :
    ∀ qs : List (Fin (2 ^ k)),
      let res := buildQRes hℓ b₀ v cL cR base iL iR prevIdx α qs d0
      dagStepsValid (blockLiftCNF hℓ C k) [] res.1 = true ∧
        (∀ q ∈ qs, HasStepClause res.1 (res.2 q) (ptrMismatchLits b₀ q ++ base)) ∧
        res.1.length ≤ d0.length + qs.length ∧
        ∀ idx cl, HasStepClause d0 idx cl → HasStepClause res.1 idx cl
  | [] => by
      dsimp only [buildQRes]
      exact ⟨hd0, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | q :: qs => by
      dsimp only [buildQRes]
      have hrec := buildQRes_spec hℓ b₀ v cL cR c base iL iR prevIdx α hb₀ hc hbase
        hpL hpR hsL hsR prevOK prevROK hd0 qs
      let rRec := buildQRes hℓ b₀ v cL cR base iL iR prevIdx α qs d0
      let αq : Fin N → Fin (2 ^ k) := fun i => if i = b₀ then q else α i
      let αLq := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ cL) αq)
      have hLq := Classical.choose_spec (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ cL) αq)
      let αRq := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ cR) αq)
      have hRq := Classical.choose_spec (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ cR) αq)
      have hL_step := hrec.2.2.2 _ _ (prevOK αLq hLq.1)
      have hR_step := hrec.2.2.2 _ _ (prevROK αRq hRq.1)
      have hpL_lift : ⟨bobTableVar b₀ (offsetOf hℓ v) q, true⟩ ∈ liftClauseWith hℓ k cL αLq := by
        have hmem := liftClauseWith_mem_bob hℓ hpL αLq
        have hbi : blockOf hℓ v ∈ clauseBlocks hℓ cL := (mem_clauseBlocks_iff hℓ).mpr ⟨⟨v, true⟩, hpL, rfl⟩
        have h1 : αLq b₀ = q := by have heq := hLq.2 _ hbi; rw [hb₀] at heq; simpa [αq] using heq
        simpa [hb₀, h1] using hmem
      have hpR_lift : ⟨bobTableVar b₀ (offsetOf hℓ v) q, false⟩ ∈ liftClauseWith hℓ k cR αRq := by
        have hmem := liftClauseWith_mem_bob hℓ hpR αRq
        have hbi : blockOf hℓ v ∈ clauseBlocks hℓ cR := (mem_clauseBlocks_iff hℓ).mpr ⟨⟨v, false⟩, hpR, rfl⟩
        have h1 : αRq b₀ = q := by have heq := hRq.2 _ hbi; rw [hb₀] at heq; simpa [αq] using heq
        simpa [hb₀, h1] using hmem
      have hsL_lift : ∀ lt ∈ liftClauseWith hℓ k cL αLq,
          lt = ⟨bobTableVar b₀ (offsetOf hℓ v) q, true⟩ ∨ lt ∈ ptrMismatchLits b₀ q ++ base := by
        have hs := liftClauseWith_res_sub hℓ hsL hb₀ hLq.2 (fun hbc => absurd hbc hc)
        simpa [hc, hbase] using hs
      have hsR_lift : ∀ lt ∈ liftClauseWith hℓ k cR αRq,
          lt = ⟨bobTableVar b₀ (offsetOf hℓ v) q, false⟩ ∨ lt ∈ ptrMismatchLits b₀ q ++ base := by
        have hs := liftClauseWith_res_sub hℓ hsR hb₀ hRq.2 (fun hbc => absurd hbc hc)
        simpa [hc, hbase] using hs
      have hres := pushResBw_gen (P := fun _ => True) rRec.1 (bobTableVar b₀ (offsetOf hℓ v) q)
        (prevIdx iL αLq) (prevIdx iR αRq)
        (liftClauseWith hℓ k cL αLq) (liftClauseWith hℓ k cR αRq) (ptrMismatchLits b₀ q ++ base)
        hrec.1 (fun _ _ => trivial) hL_step hR_step hpL_lift hpR_lift hsL_lift hsR_lift trivial
      refine ⟨hres.1, fun q' hq' => ?_, ?_, fun idx cl hidx => hres.2.2.2.2 idx cl (hrec.2.2.2 idx cl hidx)⟩
      · by_cases hqq : q' = q
        · subst hqq; simp only [↓reduceIte]; exact hres.2.2.1
        · simp only [hqq, ↓reduceIte]
          exact hres.2.2.2.2 _ _ (hrec.2.1 q' (List.mem_of_ne_of_mem hqq (by simpa using hq')))
      · have h1 : rRec.1.length ≤ d0.length + qs.length := hrec.2.2.1
        have h2 : (pushResBw rRec.1 (bobTableVar b₀ (offsetOf hℓ v) q) (prevIdx iL αLq) (prevIdx iR αRq)
            (ptrMismatchLits b₀ q ++ base)).1.length = rRec.1.length + 1 := hres.2.2.2.1
        rw [h2]; simp only [List.length_cons]; omega

private noncomputable def compileStepOne {N ℓ k : Nat} (hℓ : 0 < ℓ)
    (src : List (DAGResStep (N * ℓ))) (prevIdx : Nat → (Fin N → Fin (2 ^ k)) → Nat)
    (st : DAGResStep (N * ℓ)) (α : Fin N → Fin (2 ^ k))
    (d : List (DAGResStep (liftVarCount N ℓ k))) :
    List (DAGResStep (liftVarCount N ℓ k)) × Nat := by
  classical
  exact match st with
  | .axiomClause c => pushAxBw d (liftClauseWith hℓ k c α)
  | .weaken i c =>
      let c₀ := (src.getD i (.axiomClause [])).clause
      let α₀ := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ c₀) α)
      pushWeakBw d (prevIdx i α₀) (liftClauseWith hℓ k c α)
  | .resolve v iL iR c =>
      let b₀ := blockOf hℓ v
      let cL := (src.getD iL (.axiomClause [])).clause
      let cR := (src.getD iR (.axiomClause [])).clause
      if b₀ ∈ clauseBlocks hℓ c then
        let αL := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ cL) α)
        let αR := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ cR) α)
        pushResBw d (bobTableVar b₀ (offsetOf hℓ v) (α b₀)) (prevIdx iL αL) (prevIdx iR αR)
          (liftClauseWith hℓ k c α)
      else
        let base := liftClauseWith hℓ k c α
        let qRes := buildQRes hℓ b₀ v cL cR base iL iR prevIdx α (List.finRange (2 ^ k)) d
        resolvePtrCube b₀ base qRes.2 (List.finRange k) [] (fun _ => false) qRes.1

private theorem compileStepOne_spec {N ℓ k : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (src : List (DAGResStep (N * ℓ))) (t : Nat) (ht : t < src.length)
    (hsrc_val : dagStepsValid C [] src = true)
    (prevIdx : Nat → (Fin N → Fin (2 ^ k)) → Nat)
    (d : List (DAGResStep (liftVarCount N ℓ k)))
    (hd : dagStepsValid (blockLiftCNF hℓ C k) [] d = true)
    (hprev : ∀ j (hj : j < t), ∀ α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ (src[j]'(lt_trans hj ht)).clause),
      HasStepClause d (prevIdx j α)
        (liftClauseWith hℓ k (src[j]'(lt_trans hj ht)).clause α))
    (α : Fin N → Fin (2 ^ k))
    (hα : α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
      (clauseBlocks hℓ (src[t]'ht).clause)) :
    let st := src[t]'ht
    let res := compileStepOne hℓ src prevIdx st α d
    dagStepsValid (blockLiftCNF hℓ C k) [] res.1 = true ∧
      HasStepClause res.1 res.2 (liftClauseWith hℓ k st.clause α) ∧
      res.1.length ≤ d.length + 2 ^ (k + 2) ∧
      ∀ idx cl, HasStepClause d idx cl → HasStepClause res.1 idx cl := by
  classical
  have hst_val := dagStepsValid_getElem_isValid C src [] t ht hsrc_val
  simp only [List.nil_append] at hst_val
  have hpow_le : ∀ b : Nat, b ≤ k + 2 → 2 ^ b ≤ 2 ^ (k + 2) := fun b hb =>
    Nat.pow_le_pow_right (by omega) hb
  cases hst : src[t]'ht with
  | axiomClause c =>
      rw [hst] at hst_val hα
      dsimp only [DAGResStep.isValid, decide_eq_true_eq] at hst_val
      have hc_mem : liftClauseWith hℓ k c α ∈ blockLiftCNF hℓ C k :=
        List.mem_flatMap.mpr ⟨c, of_decide_eq_true hst_val, List.mem_map.mpr ⟨α, hα, rfl⟩⟩
      have hax := pushAxBw_gen (P := fun _ => True) d (liftClauseWith hℓ k c α)
        hd (fun _ _ => trivial) hc_mem trivial
      dsimp only [compileStepOne]
      exact ⟨hax.1, hax.2.2.1, by rw [hax.2.2.2.1]; have := hpow_le 0 (by omega); simp at this; omega,
        hax.2.2.2.2⟩
  | weaken i c =>
      rw [hst] at hst_val hα
      dsimp only [DAGResStep.isValid, List.getElem?_map] at hst_val
      have hi_lt : i < t := by
        by_contra hge
        have hlen : ((src.take t).map DAGResStep.clause).length ≤ i := by
          simp [List.length_take]; omega
        rw [List.getElem?_eq_none hlen] at hst_val
        simp at hst_val
      have hi_src : i < src.length := lt_trans hi_lt ht
      have hgetD_eq : (src.getD i (.axiomClause [])).clause = (src[i]'hi_src).clause := by
        simp [List.getD, List.getElem?_eq_getElem hi_src]
      have hsub_c : ∀ lt ∈ (src[i]'hi_src).clause, lt ∈ c := by
        rw [List.getElem?_eq_getElem (by simp [List.length_take]; omega)] at hst_val
        simp only [List.getElem_map, List.getElem_take, List.all_eq_true, decide_eq_true_eq] at hst_val
        exact hst_val
      let α₀ := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ (src[i]'hi_src).clause) α)
      have hα₀ := Classical.choose_spec (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ (src[i]'hi_src).clause) α)
      have hprev_i := hprev i hi_lt α₀ hα₀.1
      have hsub_lift := liftClauseWith_subset_of_subset hℓ hsub_c hα₀.2
      dsimp only [compileStepOne]
      simp only [hgetD_eq]
      have hwk := pushWeakBw_gen (P := fun _ => True) d (prevIdx i α₀)
        (liftClauseWith hℓ k (src[i]'hi_src).clause α₀) (liftClauseWith hℓ k c α) hd
        (fun _ _ => trivial) hprev_i hsub_lift trivial
      exact ⟨hwk.1, hwk.2.2.1, by rw [hwk.2.2.2.1]; have := hpow_le 0 (by omega); simp at this; omega,
        hwk.2.2.2.2⟩
  | resolve v iL iR c =>
      rw [hst] at hst_val hα
      dsimp only [DAGResStep.isValid, List.getElem?_map] at hst_val
      have hiL_lt : iL < t := by
        by_contra hge
        have hlen : ((src.take t).map DAGResStep.clause).length ≤ iL := by
          simp [List.length_take]; omega
        rw [List.getElem?_eq_none hlen] at hst_val
        simp at hst_val
      have hiR_lt : iR < t := by
        by_contra hge
        have hlen : ((src.take t).map DAGResStep.clause).length ≤ iR := by
          simp [List.length_take]; omega
        rw [List.getElem?_eq_none hlen] at hst_val
        simp at hst_val
      have hiL_src : iL < src.length := lt_trans hiL_lt ht
      have hiR_src : iR < src.length := lt_trans hiR_lt ht
      rw [List.getElem?_eq_getElem (by simp [List.length_take]; omega),
        List.getElem?_eq_getElem (by simp [List.length_take]; omega)] at hst_val
      simp only [List.getElem_map, List.getElem_take, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hst_val
      rcases hst_val with ⟨⟨⟨hpL, hpR⟩, hsL⟩, hsR⟩
      have hgetDL : (src.getD iL (.axiomClause [])).clause = (src[iL]'hiL_src).clause := by
        simp [List.getD, List.getElem?_eq_getElem hiL_src]
      have hgetDR : (src.getD iR (.axiomClause [])).clause = (src[iR]'hiR_src).clause := by
        simp [List.getD, List.getElem?_eq_getElem hiR_src]
      dsimp only [compileStepOne]
      simp only [hgetDL, hgetDR]
      by_cases hbc : blockOf hℓ v ∈ clauseBlocks hℓ c
      · simp only [hbc, ↓reduceIte]
        let αL := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[iL]'hiL_src).clause) α)
        have hαL := Classical.choose_spec (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[iL]'hiL_src).clause) α)
        let αR := Classical.choose (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[iR]'hiR_src).clause) α)
        have hαR := Classical.choose_spec (allBlockAssigns_covers (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[iR]'hiR_src).clause) α)
        have hpL_lift : ⟨bobTableVar (blockOf hℓ v) (offsetOf hℓ v) (α (blockOf hℓ v)), true⟩ ∈
            liftClauseWith hℓ k (src[iL]'hiL_src).clause αL := by
          have hm := liftClauseWith_mem_bob hℓ hpL αL
          have hbi : blockOf hℓ v ∈ clauseBlocks hℓ (src[iL]'hiL_src).clause :=
            (mem_clauseBlocks_iff hℓ).mpr ⟨⟨v, true⟩, hpL, rfl⟩
          have hEq : αL (blockOf hℓ v) = α (blockOf hℓ v) := hαL.2 (blockOf hℓ v) hbi
          rw [hEq] at hm; exact hm
        have hpR_lift : ⟨bobTableVar (blockOf hℓ v) (offsetOf hℓ v) (α (blockOf hℓ v)), false⟩ ∈
            liftClauseWith hℓ k (src[iR]'hiR_src).clause αR := by
          have hm := liftClauseWith_mem_bob hℓ hpR αR
          have hbi : blockOf hℓ v ∈ clauseBlocks hℓ (src[iR]'hiR_src).clause :=
            (mem_clauseBlocks_iff hℓ).mpr ⟨⟨v, false⟩, hpR, rfl⟩
          have hEq : αR (blockOf hℓ v) = α (blockOf hℓ v) := hαR.2 (blockOf hℓ v) hbi
          rw [hEq] at hm; exact hm
        have hsL_lift : ∀ lt ∈ liftClauseWith hℓ k (src[iL]'hiL_src).clause αL,
            lt = ⟨bobTableVar (blockOf hℓ v) (offsetOf hℓ v) (α (blockOf hℓ v)), true⟩ ∨
              lt ∈ liftClauseWith hℓ k c α := by
          have hs := liftClauseWith_res_sub hℓ (α₀ := αL) (q := α (blockOf hℓ v)) hsL rfl
            (fun i hi => by
              have hEq : αL i = α i := hαL.2 i hi
              rw [hEq]; split_ifs with hib
              · exact hib ▸ rfl
              · rfl) (fun _ => rfl)
          simpa [hbc] using hs
        have hsR_lift : ∀ lt ∈ liftClauseWith hℓ k (src[iR]'hiR_src).clause αR,
            lt = ⟨bobTableVar (blockOf hℓ v) (offsetOf hℓ v) (α (blockOf hℓ v)), false⟩ ∨
              lt ∈ liftClauseWith hℓ k c α := by
          have hs := liftClauseWith_res_sub hℓ (α₀ := αR) (q := α (blockOf hℓ v)) hsR rfl
            (fun i hi => by
              have hEq : αR i = α i := hαR.2 i hi
              rw [hEq]; split_ifs with hib
              · exact hib ▸ rfl
              · rfl) (fun _ => rfl)
          simpa [hbc] using hs
        have hres := pushResBw_gen (P := fun _ => True) d
          (bobTableVar (blockOf hℓ v) (offsetOf hℓ v) (α (blockOf hℓ v)))
          (prevIdx iL αL) (prevIdx iR αR)
          (liftClauseWith hℓ k (src[iL]'hiL_src).clause αL)
          (liftClauseWith hℓ k (src[iR]'hiR_src).clause αR)
          (liftClauseWith hℓ k c α)
          hd (fun _ _ => trivial) (hprev iL hiL_lt αL hαL.1) (hprev iR hiR_lt αR hαR.1)
          hpL_lift hpR_lift hsL_lift hsR_lift trivial
        exact ⟨hres.1, hres.2.2.1,
          by rw [hres.2.2.2.1]; have := hpow_le 0 (by omega); simp at this; omega, hres.2.2.2.2⟩
      · simp only [hbc, ↓reduceIte]
        have hQ := buildQRes_spec hℓ (blockOf hℓ v) v (src[iL]'hiL_src).clause (src[iR]'hiR_src).clause c
          (liftClauseWith hℓ k c α) iL iR prevIdx α rfl hbc rfl hpL hpR hsL hsR
          (hprev iL hiL_lt) (hprev iR hiR_lt) hd (List.finRange (2 ^ k))
        let qRes := buildQRes hℓ (blockOf hℓ v) v (src[iL]'hiL_src).clause (src[iR]'hiR_src).clause
          (liftClauseWith hℓ k c α) iL iR prevIdx α (List.finRange (2 ^ k)) d
        have hcube := resolvePtrCube_spec (cnf := blockLiftCNF hℓ C k) (blockOf hℓ v) (liftClauseWith hℓ k c α)
          qRes.2 (List.finRange k) [] (fun _ => false) qRes.1
          (List.nodup_finRange k) (fun _ _ h => False.elim (List.not_mem_nil h))
          (fun b => Or.inl (List.mem_finRange b))
          hQ.1 (fun q => hQ.2.1 q (List.mem_finRange q))
        refine ⟨hcube.1, ?_, ?_, fun idx cl hidx => hcube.2.2.2 idx cl (hQ.2.2.2 idx cl hidx)⟩
        · have hres := hcube.2.1
          dsimp only [bitsClause, List.map_nil, List.nil_append] at hres
          exact hres
        · have h1 : qRes.1.length ≤ d.length + 2 ^ k := by
            simpa only [List.length_finRange] using hQ.2.2.1
          have h2 : (resolvePtrCube (blockOf hℓ v) (liftClauseWith hℓ k c α) qRes.2
              (List.finRange k) [] (fun _ => false) qRes.1).1.length ≤
              qRes.1.length + (2 ^ (k + 1) - 1) := by
            simpa only [List.length_finRange] using hcube.2.2.1
          have hp2 : 2 ^ k + 2 ^ (k + 1) ≤ 2 ^ (k + 2) := by
            rw [Nat.pow_succ _ (k + 1), Nat.pow_succ _ k]; omega
          have hppos : 1 ≤ 2 ^ (k + 1) := Nat.pow_pos (by omega)
          dsimp only [qRes] at h1 h2 ⊢
          omega

private noncomputable def compilePatterns {N ℓ k : Nat} (hℓ : 0 < ℓ)
    (src : List (DAGResStep (N * ℓ))) (prevIdx : Nat → (Fin N → Fin (2 ^ k)) → Nat)
    (st : DAGResStep (N * ℓ)) :
    List (Fin N → Fin (2 ^ k)) → List (DAGResStep (liftVarCount N ℓ k)) →
      List (DAGResStep (liftVarCount N ℓ k)) × ((Fin N → Fin (2 ^ k)) → Nat)
  | [], d => (d, fun _ => 0)
  | α :: αs, d =>
      let r1 := compileStepOne hℓ src prevIdx st α d
      let rRec := compilePatterns hℓ src prevIdx st αs r1.1
      (rRec.1, fun α' => if ∀ i ∈ clauseBlocks hℓ st.clause, α' i = α i then r1.2 else rRec.2 α')

private theorem liftClauseWith_congr_assign {N ℓ k : Nat} (hℓ : 0 < ℓ) {c : Clause (N * ℓ)}
    {α₁ α₂ : Fin N → Fin (2 ^ k)} (hagree : ∀ i ∈ clauseBlocks hℓ c, α₁ i = α₂ i) :
    liftClauseWith hℓ k c α₁ = liftClauseWith hℓ k c α₂ := by
  dsimp only [liftClauseWith]
  congr 1
  · have hflat : ∀ bs : List (Fin N), (∀ i ∈ bs, α₁ i = α₂ i) →
        bs.flatMap (fun i => ptrMismatchLits (ℓ := ℓ) i (α₁ i)) =
          bs.flatMap (fun i => ptrMismatchLits (ℓ := ℓ) i (α₂ i)) := by
      intro bs hbs
      induction bs with
      | nil => rfl
      | cons i is ih =>
          simp only [List.flatMap_cons]
          rw [hbs i List.mem_cons_self, ih (fun j hj => hbs j (List.mem_cons_of_mem _ hj))]
    exact hflat _ hagree
  · refine List.map_congr_left fun lt hlt => ?_
    have hi : blockOf hℓ lt.var ∈ clauseBlocks hℓ c := (mem_clauseBlocks_iff hℓ).mpr ⟨lt, hlt, rfl⟩
    rw [hagree _ hi]

private theorem compilePatterns_spec {N ℓ k : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (src : List (DAGResStep (N * ℓ))) (t : Nat) (ht : t < src.length)
    (hsrc_val : dagStepsValid C [] src = true)
    (prevIdx : Nat → (Fin N → Fin (2 ^ k)) → Nat) :
    ∀ (pats : List (Fin N → Fin (2 ^ k))) (d : List (DAGResStep (liftVarCount N ℓ k))),
      (∀ α ∈ pats, α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ (src[t]'ht).clause)) →
      dagStepsValid (blockLiftCNF hℓ C k) [] d = true →
      (∀ j (hj : j < t), ∀ α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[j]'(lt_trans hj ht)).clause),
        HasStepClause d (prevIdx j α)
          (liftClauseWith hℓ k (src[j]'(lt_trans hj ht)).clause α)) →
      let res := compilePatterns hℓ src prevIdx (src[t]'ht) pats d
      dagStepsValid (blockLiftCNF hℓ C k) [] res.1 = true ∧
        (∀ α ∈ pats, HasStepClause res.1 (res.2 α) (liftClauseWith hℓ k (src[t]'ht).clause α)) ∧
        res.1.length ≤ d.length + pats.length * 2 ^ (k + 2) ∧
        ∀ idx cl, HasStepClause d idx cl → HasStepClause res.1 idx cl
  | [], d, _, hd, _ => by
      dsimp only [compilePatterns]
      exact ⟨hd, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [List.length_nil, Nat.zero_mul, Nat.add_zero, le_refl], fun _ _ h => h⟩
  | α :: αs, d, hpats, hd, hprev => by
      dsimp only [compilePatterns]
      have h1 := compileStepOne_spec hℓ src t ht hsrc_val prevIdx d hd hprev α
        (hpats α List.mem_cons_self)
      let r1 := compileStepOne hℓ src prevIdx (src[t]'ht) α d
      have hprev1 : ∀ j (hj : j < t), ∀ α' ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[j]'(lt_trans hj ht)).clause),
          HasStepClause r1.1 (prevIdx j α')
            (liftClauseWith hℓ k (src[j]'(lt_trans hj ht)).clause α') := fun j hj α' hα' =>
        h1.2.2.2 _ _ (hprev j hj α' hα')
      have hrec := compilePatterns_spec hℓ src t ht hsrc_val prevIdx αs r1.1
        (fun a ha => hpats a (List.mem_cons_of_mem _ ha)) h1.1 hprev1
      refine ⟨hrec.1, fun α' hα' => ?_, ?_, fun idx cl hidx =>
        hrec.2.2.2 idx cl (h1.2.2.2 idx cl hidx)⟩
      · split_ifs with hagree
        · rw [liftClauseWith_congr_assign hℓ hagree]
          exact hrec.2.2.2 _ _ h1.2.1
        · have hne : α' ≠ α := fun heq => hagree (fun i _ => congrFun heq i)
          exact hrec.2.1 α' (List.mem_of_ne_of_mem hne (by simpa using hα'))
      · have hs1 : r1.1.length ≤ d.length + 2 ^ (k + 2) := h1.2.2.1
        have hs2 : (compilePatterns hℓ src prevIdx (src[t]'ht) αs r1.1).1.length ≤
            r1.1.length + αs.length * 2 ^ (k + 2) := hrec.2.2.1
        change (compilePatterns hℓ src prevIdx (src[t]'ht) αs r1.1).1.length ≤
          d.length + (α :: αs).length * 2 ^ (k + 2)
        simp only [List.length_cons, Nat.add_one_mul]
        omega

private noncomputable def compileStepsPrefix {N ℓ k : Nat} (hℓ : 0 < ℓ)
    (src : List (DAGResStep (N * ℓ))) :
    Nat → List (DAGResStep (liftVarCount N ℓ k)) × (Nat → (Fin N → Fin (2 ^ k)) → Nat)
  | 0 => ([], fun _ _ => 0)
  | t + 1 =>
      let prev := compileStepsPrefix hℓ src t
      if ht : t < src.length then
        let pats := allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
          (clauseBlocks hℓ (src[t]'ht).clause)
        let res := compilePatterns hℓ src prev.2 (src[t]'ht) pats prev.1
        (res.1, fun j α => if j = t then res.2 α else prev.2 j α)
      else prev

private theorem compileStepsPrefix_spec {N ℓ k w₀ : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (src : List (DAGResStep (N * ℓ))) (hsrc_val : dagStepsValid C [] src = true)
    (hw : ∀ st ∈ src, clauseBlockWidth hℓ st.clause ≤ w₀) :
    ∀ (t : Nat) (ht_le : t ≤ src.length),
      let out := compileStepsPrefix hℓ src t
      dagStepsValid (blockLiftCNF hℓ C k) [] out.1 = true ∧
        out.1.length ≤ t * ((2 ^ k) ^ w₀ * 2 ^ (k + 2)) ∧
        ∀ j (hj : j < t), ∀ α ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
            (clauseBlocks hℓ (src[j]'(lt_of_lt_of_le hj ht_le)).clause),
          HasStepClause out.1 (out.2 j α)
            (liftClauseWith hℓ k (src[j]'(lt_of_lt_of_le hj ht_le)).clause α)
  | 0, _ => by
      dsimp only [compileStepsPrefix]
      exact ⟨rfl, by simp, fun _ hj => by cases hj⟩
  | t + 1, ht_le => by
      have ht : t < src.length := by omega
      have hprev := compileStepsPrefix_spec (k := k) hℓ src hsrc_val hw t (by omega)
      dsimp only [compileStepsPrefix]
      rw [dite_eq_left_of_eq_true (eq_true ht)]
      set prev := compileStepsPrefix hℓ src t
      set pats := allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
        (clauseBlocks hℓ (src[t]'ht).clause)
      have hpat_len : pats.length ≤ (2 ^ k) ^ w₀ := by
        dsimp only [pats]
        rw [allBlockAssigns_length]
        exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (hw _ (List.getElem_mem ht))
      have hcp := compilePatterns_spec hℓ src t ht hsrc_val prev.2
        pats prev.1 (fun _ h => h) hprev.1 hprev.2.2
      refine ⟨hcp.1, ?_, fun j hj α hα => ?_⟩
      · have h1 : prev.1.length ≤ t * ((2 ^ k) ^ w₀ * 2 ^ (k + 2)) := hprev.2.1
        have h2 := hcp.2.2.1
        have h3 : pats.length * 2 ^ (k + 2) ≤ (2 ^ k) ^ w₀ * 2 ^ (k + 2) :=
          Nat.mul_le_mul_right _ hpat_len
        rw [Nat.add_one_mul]
        dsimp only
        omega
      · by_cases hjt : j = t
        · subst hjt; dsimp only; simp only [↓reduceIte]; exact hcp.2.1 α hα
        · dsimp only; simp only [hjt, ↓reduceIte]
          exact hcp.2.2.2 _ _ (hprev.2.2 j (by omega) α hα)

/-- **Block-Lifting of Low-Width `DAGResProof` (`dagRes_blockLift_of_width_le`):**
Any `DAGResProof C` whose every step touches at most `w₀` blocks (`clauseBlockWidth hℓ st.clause ≤ w₀`)
compiles to a `DAGResProof (blockLiftCNF hℓ C k)` of size at most
`π.size * ((2 ^ k) ^ w₀ * 2 ^ (k + 2)) + 1`. -/
theorem dagRes_blockLift_of_width_le {N ℓ k w₀ : Nat} (hℓ : 0 < ℓ) {C : CNF (N * ℓ)}
    (π : DAGResProof C) (hw : ∀ st ∈ π.steps, clauseBlockWidth hℓ st.clause ≤ w₀) :
    ∃ π' : DAGResProof (blockLiftCNF hℓ C k),
      π'.size ≤ π.size * ((2 ^ k) ^ w₀ * 2 ^ (k + 2)) + 1 := by
  have hpref := compileStepsPrefix_spec (k := k) hℓ π.steps π.valid hw π.steps.length (le_refl _)
  let res := compileStepsPrefix (k := k) hℓ π.steps π.steps.length
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_idx : π.steps.length - 1 < π.steps.length := by omega
  have hlast_cl : (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
    have hl := π.last_nil
    rw [List.getLast_eq_getElem π.nonempty] at hl
    exact hl
  have hblocks0 : clauseBlocks hℓ (π.steps[π.steps.length - 1]'hlast_idx).clause = [] := by
    rw [hlast_cl]; simp [clauseBlocks]
  let α₀ : Fin N → Fin (2 ^ k) := fun _ => ⟨0, Nat.pow_pos (by omega)⟩
  have hα₀_mem : α₀ ∈ allBlockAssigns (2 ^ k) (Nat.pow_pos (by omega))
      (clauseBlocks hℓ (π.steps[π.steps.length - 1]'hlast_idx).clause) := by
    rw [hblocks0]; simp [allBlockAssigns, α₀]
  have hstep := hpref.2.2 (π.steps.length - 1) hlast_idx α₀ hα₀_mem
  have hcl_nil : liftClauseWith hℓ k (π.steps[π.steps.length - 1]'hlast_idx).clause α₀ = [] := by
    rw [hlast_cl]; simp [liftClauseWith, clauseBlocks]
  rw [hcl_nil] at hstep
  let fin := pushWeakBw res.1 (res.2 (π.steps.length - 1) α₀) []
  have hfin := pushWeakBw_gen (P := fun _ => True) res.1 (res.2 (π.steps.length - 1) α₀) [] []
    hpref.1 (fun _ _ => trivial) hstep (fun _ h => h) trivial
  refine ⟨⟨fin.1, hfin.1, by simp [fin, pushWeakBw], by simp [fin, pushWeakBw, DAGResStep.clause]⟩, ?_⟩
  dsimp only [DAGResProof.size]
  rw [hfin.2.2.2.1]
  exact Nat.add_le_add_right hpref.2.1 1

end WidthLiftCompilation

/-! ## Section 3: `RREF` Index-Width Bounds, Block Grouping, and GKMP `CP` Lower/Upper Bounds -/

section RRefLiftingAndSeparation

/-! ### 3A. Unsatisfiable `RREF(F, s)` Index-Width Lower Bound via `P[*] := true` Projection -/

private def rrefProjRho {n m s : Nat} (x : Fin (rrefVarCount n m s)) : Option Bool :=
  match decodeRRefSym x with
  | .p _ => some true
  | _ => none

private def rrefProjRen {n m s : Nat} (x : Fin (rrefVarCount n m s)) : Option (Fin (refVarCount n m s)) :=
  match decodeRRefSym x with
  | .d u i b => some (refVarD u i b)
  | .v u i => some (refVarV u i)
  | .ax u j => some (refVarI u j)
  | .l u v => some (refVarL u v)
  | .r u v => some (refVarR u v)
  | .p _ => none

private theorem rrefProjRho_tot {n m s : Nat} (x : Fin (rrefVarCount n m s))
    (hx : rrefProjRho x = none) : (rrefProjRen x).isSome = true := by
  dsimp only [rrefProjRho, rrefProjRen] at hx ⊢
  cases h : decodeRRefSym x with
  | p _ => rw [h] at hx; cases hx
  | d _ _ _ | v _ _ | ax _ _ | l _ _ | r _ _ => rfl

private theorem rrefProj_liftRef {n m s : Nat} (v : Fin (refVarCount n m s)) :
    rrefProjRho (liftRefVar v) = none ∧ rrefProjRen (liftRefVar v) = some v := by
  have hlt : (liftRefVar v).val < refVarCount n m s := v.isLt
  cases hsym : decodeRRefSym (liftRefVar v) with
  | p u =>
      have heq := congrArg Fin.val (encodeRRefSym_decodeRRefSym (liftRefVar v))
      rw [hsym] at heq; dsimp only [encodeRRefSym, rrefVarP] at heq; omega
  | d _ _ _ | v _ _ | ax _ _ | l _ _ | r _ _ =>
      have heq := congrArg Fin.val (encodeRRefSym_decodeRRefSym (liftRefVar v))
      rw [hsym] at heq
      exact ⟨by simp [rrefProjRho, hsym],
        by simp only [rrefProjRen, hsym]; congr 1; exact Fin.ext heq⟩

private theorem rrefProj_relLit_p {n m s : Nat} (u : Fin s) (sg : Bool) :
    restrictLit (rrefProjRho (n := n) (m := m) (s := s)) (rrefProjRen (n := n) (m := m) (s := s))
      ⟨rrefVarP u, sg⟩ = none := by
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarP u) = .p u :=
    decodeRRefSym_encodeRRefSym (.p u)
  dsimp only [restrictLit, rrefProjRho]
  rw [hsym]

private theorem rrefProj_relLit_ref {n m s : Nat} (lt : Lit (refVarCount n m s)) :
    restrictLit rrefProjRho rrefProjRen ⟨liftRefVar lt.var, lt.sign⟩ = some lt := by
  have h := rrefProj_liftRef lt.var
  dsimp only [restrictLit]
  rw [h.1, h.2]

private theorem rrefProj_relativizeClause {n m s : Nat} (c : Clause (refVarCount n m s)) :
    restrictClause rrefProjRho rrefProjRen (relativizeClause c) = c := by
  dsimp only [restrictClause, relativizeClause]
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  have hp : ∀ l : List (Fin s),
      l.filterMap (restrictLit (rrefProjRho (n := n) (m := m) (s := s))
        (rrefProjRen (n := n) (m := m) (s := s)) ∘ (fun u => ⟨rrefVarP u, false⟩)) = [] := by
    intro l
    induction l with
    | nil => rfl
    | cons u us ih =>
        dsimp only [List.filterMap, Function.comp_def]
        rw [rrefProj_relLit_p]
        exact ih
  have hc : ∀ l : Clause (refVarCount n m s),
      l.filterMap (restrictLit (rrefProjRho (n := n) (m := m) (s := s))
        (rrefProjRen (n := n) (m := m) (s := s)) ∘
        (fun lt => ⟨liftRefVar lt.var, lt.sign⟩)) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons lt ls ih =>
        dsimp only [List.filterMap, Function.comp_def]
        rw [rrefProj_relLit_ref]
        exact congrArg (lt :: ·) ih
  rw [hp, hc, List.nil_append]

private theorem rrefProj_mention_eq {n m s : Nat} {x : Fin (rrefVarCount n m s)}
    {y : Fin (refVarCount n m s)} (h : rrefProjRen x = some y) :
    refMentionIndex y = rrefMentionIndex x := by
  dsimp only [rrefProjRen] at h
  cases hsym : decodeRRefSym x with
  | d u i b =>
      rw [hsym] at h; cases h
      rw [refMentionIndex_refVarD]; simp [rrefMentionIndex, hsym, RRefSym.idx]
  | v u i =>
      rw [hsym] at h; cases h
      rw [refMentionIndex_refVarV]; simp [rrefMentionIndex, hsym, RRefSym.idx]
  | ax u j =>
      rw [hsym] at h; cases h
      rw [refMentionIndex_refVarI]; simp [rrefMentionIndex, hsym, RRefSym.idx]
  | l u v =>
      rw [hsym] at h; cases h
      rw [refMentionIndex_refVarL]; simp [rrefMentionIndex, hsym, RRefSym.idx]
  | r u v =>
      rw [hsym] at h; cases h
      rw [refMentionIndex_refVarR]; simp [rrefMentionIndex, hsym, RRefSym.idx]
  | p u => rw [hsym] at h; cases h

private theorem refClauseIndexWidth_proj_le {n m s : Nat} (c : Clause (rrefVarCount n m s)) :
    refClauseIndexWidth (restrictClause rrefProjRho rrefProjRen c) ≤ rrefClauseIndexWidth c := by
  dsimp only [refClauseIndexWidth, refClauseIndices, rrefClauseIndexWidth]
  refine list_nodup_len_le_of_sub _ _ (List.nodup_dedup _) fun u hu => ?_
  rw [List.mem_dedup] at hu ⊢
  obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hu
  obtain ⟨lt, hlt, hl⟩ := List.mem_filterMap.mp hlt'
  dsimp only [restrictLit] at hl
  cases hρ : rrefProjRho lt.var with
  | some _ => simp [hρ] at hl
  | none =>
      cases hr : rrefProjRen lt.var with
      | none => simp [hρ, hr] at hl
      | some y =>
          simp only [hρ, hr, Option.some.injEq] at hl
          rw [← hl]
          dsimp only
          rw [rrefProj_mention_eq hr]
          exact List.mem_map.mpr ⟨lt, hlt, rfl⟩

/-- **Unsatisfiable `RREF(F, s)` Index-Width Lower Bound (`rref_unsat_index_width_lower_bound`):**
Whenever `1 ≤ n`, `1 ≤ w`, `6 * n * w ≤ s ≤ 2 ^ n`, and `F : CNF n` is unsatisfiable, any
general DAG Resolution refutation `π : DAGResProof (rrefCNF F s)` contains a step clause
mentioning at least `w` distinct indices (`w ≤ rrefClauseIndexWidth st.clause`). -/
theorem rref_unsat_index_width_lower_bound {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (hs1 : 6 * n * w ≤ s) (hs2 : s ≤ 2 ^ n)
    (F : CNF n) (hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable F)
    (π : DAGResProof (rrefCNF F s)) :
    ∃ st ∈ π.steps, w ≤ rrefClauseIndexWidth st.clause := by
  have hs_pos : 0 < s := by
    have : 6 * 1 * 1 ≤ 6 * n * w := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn) hw
    omega
  have hax : ∀ c ∈ rrefCNF F s,
      clauseSat rrefProjRho c = true ∨ restrictClause rrefProjRho rrefProjRen c ∈ refCNF F s := by
    intro c hc
    dsimp only [rrefCNF] at hc
    rw [dite_eq_left_of_eq_true (eq_true hs_pos)] at hc
    rcases List.mem_append.mp hc with hc0 | ha24
    · rcases List.mem_append.mp hc0 with hc1 | ha23
      · rcases List.mem_append.mp hc1 with hbase | ha22
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hbase
          right; rw [rrefProj_relativizeClause]; exact hc₀
        · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp ha22
          left
          rw [clauseSat, List.any_eq_true]
          refine ⟨⟨rrefVarP uv.2, true⟩, by simp, ?_⟩
          have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarP uv.2) = .p uv.2 :=
            decodeRRefSym_encodeRRefSym (.p uv.2)
          simp [rrefProjRho, hsym]
      · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp ha23
        left
        rw [clauseSat, List.any_eq_true]
        refine ⟨⟨rrefVarP uv.2, true⟩, by simp, ?_⟩
        have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarP uv.2) = .p uv.2 :=
          decodeRRefSym_encodeRRefSym (.p uv.2)
        simp [rrefProjRho, hsym]
    · simp only [List.mem_singleton] at ha24
      subst ha24
      left
      rw [clauseSat, List.any_eq_true]
      refine ⟨⟨rrefVarP ⟨s - 1, Nat.sub_lt hs_pos Nat.zero_lt_one⟩, true⟩, by simp, ?_⟩
      have hsym : decodeRRefSym (n := n) (m := F.length) (s := s)
          (rrefVarP ⟨s - 1, Nat.sub_lt hs_pos Nat.zero_lt_one⟩) =
          .p ⟨s - 1, Nat.sub_lt hs_pos Nat.zero_lt_one⟩ :=
        decodeRRefSym_encodeRRefSym (.p (n := n) (m := F.length)
          ⟨s - 1, Nat.sub_lt hs_pos Nat.zero_lt_one⟩)
      simp [rrefProjRho, hsym]
  obtain ⟨π', _, hsteps⟩ := restrictRenameProof rrefProjRho rrefProjRen rrefProjRho_tot hax π
  obtain ⟨st', hst', hw'⟩ := ref_unsat_index_width_lower_bound hn hw hs1 hs2 F hunsat π'
  obtain ⟨st, hst, _, hcl⟩ := hsteps st' hst'
  have hle : w ≤ rrefClauseIndexWidth st.clause := by
    have h1 : w ≤ refClauseIndexWidth st'.clause := hw'
    rw [hcl] at h1
    exact le_trans h1 (refClauseIndexWidth_proj_le st.clause)
  exact ⟨st, hst, hle⟩

/-! ### 3B. `RREF` Index-to-Block Bijection and `gkmpLiftedRRefCNF` Bridge -/

/-- Exact uniform per-index block length `3 * n + m + 2 * s + 5` of `RREF(F, s)`. -/
def rrefBlockLen (n m s : Nat) : Nat :=
  3 * n + m + 2 * s + 5

/-- Positivity of `rrefBlockLen n m s`. -/
theorem rrefBlockLen_pos (n m s : Nat) : 0 < rrefBlockLen n m s := by
  dsimp only [rrefBlockLen]; omega

private def symToOffset {n m s : Nat} : RRefSym n m s → Fin (rrefBlockLen n m s)
  | .d _ i false => ⟨i.val, by dsimp only [rrefBlockLen]; omega⟩
  | .d _ i true => ⟨n + i.val, by dsimp only [rrefBlockLen]; omega⟩
  | .v _ i => ⟨2 * n + i.val, by dsimp only [rrefBlockLen]; omega⟩
  | .ax _ j => ⟨3 * n + 1 + j.val, by dsimp only [rrefBlockLen]; omega⟩
  | .l _ v => ⟨3 * n + m + 2 + v.val, by dsimp only [rrefBlockLen]; omega⟩
  | .r _ v => ⟨3 * n + m + s + 3 + v.val, by dsimp only [rrefBlockLen]; omega⟩
  | .p _ => ⟨3 * n + m + 2 * s + 4, by dsimp only [rrefBlockLen]; omega⟩

private def offsetToSym {n m s : Nat} (u : Fin s) (off : Fin (rrefBlockLen n m s)) : RRefSym n m s :=
  if h0 : off.val < n then
    .d u ⟨off.val, h0⟩ false
  else if h1 : off.val < 2 * n then
    .d u ⟨off.val - n, by omega⟩ true
  else if h2 : off.val < 3 * n + 1 then
    .v u ⟨off.val - 2 * n, by omega⟩
  else if h3 : off.val < 3 * n + m + 2 then
    .ax u ⟨off.val - (3 * n + 1), by omega⟩
  else if h4 : off.val < 3 * n + m + s + 3 then
    .l u ⟨off.val - (3 * n + m + 2), by omega⟩
  else if h5 : off.val < 3 * n + m + 2 * s + 4 then
    .r u ⟨off.val - (3 * n + m + s + 3), by omega⟩
  else
    .p u

private theorem offsetToSym_symToOffset {n m s : Nat} (sym : RRefSym n m s) :
    offsetToSym sym.idx (symToOffset sym) = sym := by
  cases sym with
  | d u i b =>
      cases b <;> dsimp only [symToOffset, offsetToSym, RRefSym.idx]
      · rw [dite_eq_left_of_eq_true (eq_true i.isLt)]
      · split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp)
  | v u i =>
      dsimp only [symToOffset, offsetToSym, RRefSym.idx]
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp)
  | ax u j =>
      dsimp only [symToOffset, offsetToSym, RRefSym.idx]
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp)
  | l u v =>
      dsimp only [symToOffset, offsetToSym, RRefSym.idx]
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp)
  | r u v =>
      dsimp only [symToOffset, offsetToSym, RRefSym.idx]
      split_ifs <;> first | omega | (congr 1; apply Fin.ext; simp)
  | p u =>
      dsimp only [symToOffset, offsetToSym, RRefSym.idx]
      split_ifs <;> first | omega | rfl

private theorem offsetToSym_props {n m s : Nat} (u : Fin s) (off : Fin (rrefBlockLen n m s)) :
    (offsetToSym u off).idx = u ∧ symToOffset (offsetToSym u off) = off := by
  dsimp only [offsetToSym]
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact ⟨rfl, Fin.ext rfl⟩
  · exact ⟨rfl, Fin.ext (by dsimp only [symToOffset]; omega)⟩
  · exact ⟨rfl, Fin.ext (by dsimp only [symToOffset]; omega)⟩
  · exact ⟨rfl, Fin.ext (by dsimp only [symToOffset]; omega)⟩
  · exact ⟨rfl, Fin.ext (by dsimp only [symToOffset]; omega)⟩
  · exact ⟨rfl, Fin.ext (by dsimp only [symToOffset]; omega)⟩
  · have hlt := off.isLt; dsimp only [rrefBlockLen] at hlt
    exact ⟨rfl, Fin.ext (by dsimp only [symToOffset]; omega)⟩

/-- Embed an `RREF(F, s)` variable into block-grouped variables `Fin (s * rrefBlockLen n m s)`. -/
def rrefToBlockVar {n m s : Nat} (x : Fin (rrefVarCount n m s)) : Fin (s * rrefBlockLen n m s) :=
  blockVar (rrefMentionIndex x) (symToOffset (decodeRRefSym x))

/-- Inverse map from block-grouped variables `Fin (s * rrefBlockLen n m s)` back to `RREF(F, s)`. -/
def blockToRRefVar {n m s : Nat} (y : Fin (s * rrefBlockLen n m s)) : Fin (rrefVarCount n m s) :=
  let hℓ := rrefBlockLen_pos n m s
  encodeRRefSym (offsetToSym (blockOf hℓ y) (offsetOf hℓ y))

/-- Block index of `rrefToBlockVar x` equals `rrefMentionIndex x`. -/
theorem blockOf_rrefToBlockVar {n m s : Nat} (x : Fin (rrefVarCount n m s)) :
    blockOf (rrefBlockLen_pos n m s) (rrefToBlockVar x) = rrefMentionIndex x := by
  dsimp only [rrefToBlockVar]
  exact blockOf_blockVar (rrefBlockLen_pos n m s) _ _

/-- Exact offset coordinate of `rrefToBlockVar (encodeRRefSym sym)` in `[0, rrefBlockLen n m s)`. -/
theorem offsetOf_rrefToBlockVar_encodeRRefSym {n m s : Nat} (sym : RRefSym n m s) :
    (offsetOf (rrefBlockLen_pos n m s) (rrefToBlockVar (encodeRRefSym sym))).val =
      match sym with
      | .d _ i false => i.val
      | .d _ i true => n + i.val
      | .v _ i => 2 * n + i.val
      | .ax _ j => 3 * n + 1 + j.val
      | .l _ v => 3 * n + m + 2 + v.val
      | .r _ v => 3 * n + m + s + 3 + v.val
      | .p _ => 3 * n + m + 2 * s + 4 := by
  dsimp only [rrefToBlockVar]
  rw [offsetOf_blockVar, decodeRRefSym_encodeRRefSym]
  cases sym with
  | d _ _ b => cases b <;> rfl
  | v _ _ | ax _ _ | l _ _ | r _ _ | p _ => rfl

/-- Left inverse `blockToRRefVar (rrefToBlockVar x) = x`. -/
theorem blockToRRefVar_rrefToBlockVar {n m s : Nat} (x : Fin (rrefVarCount n m s)) :
    blockToRRefVar (rrefToBlockVar x) = x := by
  have hℓ := rrefBlockLen_pos n m s
  dsimp only [blockToRRefVar, rrefToBlockVar]
  rw [blockOf_blockVar hℓ, offsetOf_blockVar hℓ]
  change encodeRRefSym (offsetToSym (decodeRRefSym x).idx (symToOffset (decodeRRefSym x))) = x
  rw [offsetToSym_symToOffset, encodeRRefSym_decodeRRefSym]

/-- Right inverse `rrefToBlockVar (blockToRRefVar y) = y`. -/
theorem rrefToBlockVar_blockToRRefVar {n m s : Nat} (y : Fin (s * rrefBlockLen n m s)) :
    rrefToBlockVar (blockToRRefVar y) = y := by
  have hℓ := rrefBlockLen_pos n m s
  dsimp only [rrefToBlockVar, blockToRRefVar, rrefMentionIndex]
  rw [decodeRRefSym_encodeRRefSym, (offsetToSym_props (blockOf hℓ y) (offsetOf hℓ y)).1,
    (offsetToSym_props (blockOf hℓ y) (offsetOf hℓ y)).2, blockVar_blockOf_offsetOf hℓ y]

/-- `RREF(F, s)` variables re-indexed into `s` contiguous blocks of size `rrefBlockLen n m s`. -/
def rrefGroupedCNF {n : Nat} (F : CNF n) (s : Nat) : CNF (s * rrefBlockLen n F.length s) :=
  (rrefCNF F s).map (fun c => c.map (fun lt => ⟨rrefToBlockVar lt.var, lt.sign⟩))

/-- **GKMP Hard Instance (`gkmpLiftedRRefCNF`):** `rrefCNF F s ∘ IND_m` with `s` blocks of
pointer size `2 ^ k` (`blockLiftCNF (rrefBlockLen_pos n F.length s) (rrefGroupedCNF F s) k`). -/
def gkmpLiftedRRefCNF {n : Nat} (F : CNF n) (s k : Nat) :
    CNF (liftVarCount s (rrefBlockLen n F.length s) k) :=
  blockLiftCNF (rrefBlockLen_pos n F.length s) (rrefGroupedCNF F s) k

private def mapClause {A B : Nat} (f : Fin A → Fin B) (c : Clause A) : Clause B :=
  c.map fun lt => ⟨f lt.var, lt.sign⟩

private def mapDAGStep {A B : Nat} (f : Fin A → Fin B) : DAGResStep A → DAGResStep B
  | .axiomClause c => .axiomClause (mapClause f c)
  | .weaken i c => .weaken i (mapClause f c)
  | .resolve v iL iR c => .resolve (f v) iL iR (mapClause f c)

private theorem mapDAGStep_clause {A B : Nat} (f : Fin A → Fin B) (st : DAGResStep A) :
    (mapDAGStep f st).clause = mapClause f st.clause := by
  cases st <;> rfl

private theorem mapDAGSteps_valid {A B : Nat} {cnfA : CNF A} {cnfB : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnfA, mapClause f c ∈ cnfB) :
    ∀ (prev : List (Clause A)) (ss : List (DAGResStep A)),
      dagStepsValid cnfA prev ss = true →
      dagStepsValid cnfB (prev.map (mapClause f)) (ss.map (mapDAGStep f)) = true
  | _, [], _ => rfl
  | prev, st :: ss, hv => by
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true] at hv ⊢
      refine ⟨?_, ?_⟩
      · cases hst : st with
        | axiomClause c =>
            rw [hst] at hv
            exact decide_eq_true (hax c (of_decide_eq_true hv.1))
        | weaken idx c =>
            rw [hst] at hv
            have h1 := hv.1
            dsimp only [DAGResStep.isValid] at h1
            rcases hget : prev[idx]? with _ | c₀
            · rw [hget] at h1; cases h1
            · rw [hget] at h1
              dsimp only [mapDAGStep, DAGResStep.isValid]
              rw [List.getElem?_map, hget, Option.map_some]
              exact List.all_eq_true.mpr fun lt' hlt' => by
                obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
                exact decide_eq_true (List.mem_map.mpr ⟨lt,
                  of_decide_eq_true (List.all_eq_true.mp h1 lt hlt), rfl⟩)
        | resolve v iL iR c =>
            rw [hst] at hv
            have h1 := hv.1
            dsimp only [DAGResStep.isValid] at h1
            rcases hgL : prev[iL]? with _ | cL
            · rw [hgL] at h1; cases h1
            · rcases hgR : prev[iR]? with _ | cR
              · rw [hgL, hgR] at h1; cases h1
              · rw [hgL, hgR] at h1
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at h1
                dsimp only [mapDAGStep, DAGResStep.isValid]
                rw [List.getElem?_map, List.getElem?_map, hgL, hgR]
                simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
                  List.all_eq_true, Bool.or_eq_true]
                refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, h1.1.1.1, rfl⟩,
                    List.mem_map.mpr ⟨⟨v, false⟩, h1.1.1.2, rfl⟩⟩, ?_⟩, ?_⟩
                · intro lt' hlt'
                  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
                  rcases h1.1.2 lt hlt with rfl | hc
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map.mpr ⟨lt, hc, rfl⟩)
                · intro lt' hlt'
                  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
                  rcases h1.2 lt hlt with rfl | hc
                  · exact Or.inl rfl
                  · exact Or.inr (List.mem_map.mpr ⟨lt, hc, rfl⟩)
      · have ih := mapDAGSteps_valid f hax (prev ++ [st.clause]) ss hv.2
        simpa [List.map_append, mapDAGStep_clause] using ih

private def mapDAGResProof {A B : Nat} {cnfA : CNF A} {cnfB : CNF B}
    (f : Fin A → Fin B) (hax : ∀ c ∈ cnfA, mapClause f c ∈ cnfB)
    (π : DAGResProof cnfA) :
    { π' : DAGResProof cnfB // π'.size = π.size ∧
      ∀ st' ∈ π'.steps, ∃ st ∈ π.steps, st'.clause = mapClause f st.clause } :=
  let steps' := π.steps.map (mapDAGStep f)
  have hvalid : dagStepsValid cnfB [] steps' = true :=
    mapDAGSteps_valid f hax [] π.steps π.valid
  have hne : steps' ≠ [] := fun h => π.nonempty ((List.map_eq_nil_iff.mp h))
  have hlast : (steps'.getLast hne).clause = [] := by
    have hl := List.getLast_map (l := π.steps) (f := mapDAGStep f) hne
    rw [show steps'.getLast hne = mapDAGStep f (π.steps.getLast π.nonempty) from hl,
      mapDAGStep_clause, π.last_nil]; rfl
  ⟨⟨steps', hvalid, hne, hlast⟩, List.length_map _, fun st' hst' => by
    obtain ⟨st, hst, rfl⟩ := List.mem_map.mp hst'
    exact ⟨st, hst, mapDAGStep_clause f st⟩⟩

private theorem mapProof_rrefToBlock {n : Nat} {F : CNF n} {s : Nat}
    (π : DAGResProof (rrefCNF F s)) :
    ∃ π' : DAGResProof (rrefGroupedCNF F s), π'.size = π.size ∧
      ∀ st' ∈ π'.steps, ∃ st ∈ π.steps,
        clauseBlockWidth (rrefBlockLen_pos n F.length s) st'.clause ≤
          rrefClauseIndexWidth st.clause := by
  obtain ⟨π', hsz, hst⟩ := mapDAGResProof (cnfB := rrefGroupedCNF F s) rrefToBlockVar
    (fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩) π
  refine ⟨π', hsz, fun st' hst' => ?_⟩
  obtain ⟨st, hmem, hcl⟩ := hst st' hst'
  refine ⟨st, hmem, ?_⟩
  rw [hcl]
  dsimp only [clauseBlockWidth, clauseBlocks, rrefClauseIndexWidth, mapClause]
  refine list_nodup_len_le_of_sub _ _ (List.nodup_dedup _) fun u hu => ?_
  rw [List.mem_dedup] at hu ⊢
  obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hu
  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
  rw [blockOf_rrefToBlockVar]
  exact List.mem_map.mpr ⟨lt, hlt, rfl⟩

private theorem mapProof_blockToRRef {n : Nat} {F : CNF n} {s : Nat}
    (π : DAGResProof (rrefGroupedCNF F s)) :
    ∃ π' : DAGResProof (rrefCNF F s), π'.size = π.size ∧
      ∀ st' ∈ π'.steps, ∃ st ∈ π.steps,
        rrefClauseIndexWidth st'.clause ≤
          clauseBlockWidth (rrefBlockLen_pos n F.length s) st.clause := by
  have hax : ∀ c ∈ rrefGroupedCNF F s, mapClause blockToRRefVar c ∈ rrefCNF F s := by
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have heq : ∀ l : Clause (rrefVarCount n F.length s),
        mapClause blockToRRefVar (l.map fun lt => ⟨rrefToBlockVar lt.var, lt.sign⟩) = l := by
      intro l
      induction l with
      | nil => rfl
      | cons lt ls ih =>
          rcases lt with ⟨v, sg⟩
          dsimp only [mapClause]
          simp only [List.map_cons, blockToRRefVar_rrefToBlockVar]
          exact congrArg ({ var := v, sign := sg } :: ·) ih
    rw [heq c₀]; exact hc₀
  obtain ⟨π', hsz, hst⟩ := mapDAGResProof (cnfB := rrefCNF F s) blockToRRefVar hax π
  refine ⟨π', hsz, fun st' hst' => ?_⟩
  obtain ⟨st, hmem, hcl⟩ := hst st' hst'
  refine ⟨st, hmem, ?_⟩
  rw [hcl]
  dsimp only [rrefClauseIndexWidth, clauseBlockWidth, clauseBlocks, mapClause]
  refine list_nodup_len_le_of_sub _ _ (List.nodup_dedup _) fun u hu => ?_
  rw [List.mem_dedup] at hu ⊢
  obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hu
  obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hlt'
  have hrm : rrefMentionIndex (blockToRRefVar lt.var) =
      blockOf (rrefBlockLen_pos n F.length s) lt.var := by
    dsimp only [rrefMentionIndex, blockToRRefVar]
    rw [decodeRRefSym_encodeRRefSym]
    exact (offsetToSym_props _ _).1
  rw [hrm]
  exact List.mem_map.mpr ⟨lt, hlt, rfl⟩

/-! ### 3C. Satisfiable `RREF(F, s)` Width-`≤ 2` Bounded-Size `DAGResProof` Builder -/

private abbrev RRefW2 (n m s : Nat) : Clause (rrefVarCount n m s) → Prop :=
  fun cl => rrefClauseIndexWidth cl ≤ 2

private theorem rrefW2_of_pair {n m s : Nat} {c : Clause (rrefVarCount n m s)} (u v : Fin s)
    (h : ∀ lt ∈ c, rrefMentionIndex lt.var = u ∨ rrefMentionIndex lt.var = v) :
    RRefW2 n m s c := by
  dsimp only [RRefW2, rrefClauseIndexWidth]
  exact le_trans (list_nodup_len_le_of_sub _ [u, v] (List.nodup_dedup _) fun x hx => by
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hx)
    rcases h lt hlt with rfl | rfl <;> simp) (by simp)

private theorem rrefW2_of_one {n m s : Nat} {c : Clause (rrefVarCount n m s)} (u : Fin s)
    (h : ∀ lt ∈ c, rrefMentionIndex lt.var = u) :
    RRefW2 n m s c :=
  rrefW2_of_pair u u fun lt hlt => Or.inl (h lt hlt)

private theorem rrefMentionIndex_rrefVarD {n m s : Nat} (u : Fin s) (i : Fin n) (b : Bool) :
    rrefMentionIndex (rrefVarD (m := m) u i b) = u :=
  refMentionIndex_refVarD u i b

private theorem rrefMentionIndex_rrefVarV {n m s : Nat} (u : Fin s) (i : Fin (n + 1)) :
    rrefMentionIndex (rrefVarV (m := m) u i) = u :=
  refMentionIndex_refVarV u i

private theorem rrefMentionIndex_rrefVarI {n m s : Nat} (u : Fin s) (j : Fin (m + 1)) :
    rrefMentionIndex (rrefVarI (n := n) u j) = u :=
  refMentionIndex_refVarI u j

private theorem rrefMentionIndex_rrefVarL {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    rrefMentionIndex (rrefVarL (n := n) (m := m) u v) = u :=
  refMentionIndex_refVarL u v

private theorem rrefMentionIndex_rrefVarR {n m s : Nat} (u : Fin s) (v : Fin (s + 1)) :
    rrefMentionIndex (rrefVarR (n := n) (m := m) u v) = u :=
  refMentionIndex_refVarR u v

private theorem rrefMentionIndex_rrefVarP {n m s : Nat} (u : Fin s) :
    rrefMentionIndex (n := n) (m := m) (rrefVarP u) = u := by
  dsimp only [rrefMentionIndex]
  change (decodeRRefSym (encodeRRefSym (RRefSym.p (n := n) (m := m) u))).idx = u
  rw [decodeRRefSym_encodeRRefSym]; rfl


/-! ### 3C. `gkmpLiftedRRefCNF` SAT/UNSAT Bounds and Explicit Cutting Planes Separation -/

/-- **YES-Case `DAGRes` Polynomial Bound (`gkmpLiftedRRef_sat_dagRes_bound`):**
Whenever `F : CNF n` is satisfied by `α : Fin n → Bool`, `gkmpLiftedRRefCNF F s k` admits an
explicit general DAG Resolution refutation of size at most
`((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)) *
((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1)`. -/
theorem gkmpLiftedRRef_sat_dagRes_bound {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s k : Nat) :
    ∃ π : DAGResProof (gkmpLiftedRRefCNF F s k),
      π.size ≤
        (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)) *
          ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1 := by
  obtain ⟨pi0, hsz0, hw0⟩ := rref_sat_width2_bound F α hsat s
  obtain ⟨pi1, hsz1, hw1⟩ := mapProof_rrefToBlock pi0
  have hw_blk :
      ∀ st ∈ pi1.steps, clauseBlockWidth (rrefBlockLen_pos n F.length s) st.clause ≤ 2 := by
    intro st hst
    obtain ⟨st0, hmem0, hle⟩ := hw1 st hst
    exact le_trans hle (hw0 st0 hmem0)
  obtain ⟨pi2, hsz2⟩ := dagRes_blockLift_of_width_le (rrefBlockLen_pos n F.length s) pi1 hw_blk
  refine ⟨pi2, le_trans hsz2 (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1)⟩
  rw [hsz1]
  exact hsz0

/-- **YES-Case `CPProof` Polynomial Bound (`gkmpLiftedRRef_sat_cp_poly_bound`):**
Whenever `F : CNF n` is satisfied by `α : Fin n → Bool`, `gkmpLiftedRRefCNF F s k` admits an
explicit Cutting Planes refutation `ρ` of polynomial size in `n, F.length, s, 2 ^ k`. -/
theorem gkmpLiftedRRef_sat_cp_poly_bound {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s k : Nat) :
    let V := liftVarCount s (rrefBlockLen n F.length s) k
    let S_dag :=
      (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)) *
        ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1
    ∃ ρ : CPProof (gkmpLiftedRRefCNF F s k),
      ρ.size ≤ (6 * V + 2) * S_dag + 3 := by
  obtain ⟨π, hsz⟩ := gkmpLiftedRRef_sat_dagRes_bound F α hsat s k
  obtain ⟨ρ, hρ⟩ := cp_p_simulates_dagRes π
  exact ⟨ρ, le_trans hρ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hsz) 3)⟩

/-- **YES-Case `cpVerifier` Proof-Word Bound (`gkmpLiftedRRef_sat_cpVerifier_bound`):**
Whenever `F : CNF n` is satisfied by `α : Fin n → Bool`, `cpVerifier` accepts
`encodeFormula (gkmpLiftedRRefCNF F s k).toFormula` with an explicit certificate `pf : BWord`
bounded polynomially in `n, F.length, s, 2 ^ k`, and `(encodeCNFW (gkmpLiftedRRefCNF F s k)).length`. -/
theorem gkmpLiftedRRef_sat_cpVerifier_bound {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s k : Nat) :
    let V := liftVarCount s (rrefBlockLen n F.length s) k
    let W := (encodeCNFW (gkmpLiftedRRefCNF F s k)).length
    let S_dag :=
      (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)) *
        ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1
    ∃ pf : BWord,
      pf.length ≤
        1000 * ((6 * V + 2) * S_dag + 4) *
          ((W + 2) * (V + 5) + ((6 * V + 2) * S_dag + 4) + V * (W + 5) + 10) ∧
      cpVerifier.accepts (encodeFormula (gkmpLiftedRRefCNF F s k).toFormula) pf = true := by
  obtain ⟨π, hsz⟩ := gkmpLiftedRRef_sat_dagRes_bound F α hsat s k
  obtain ⟨pf, hpf, hacc⟩ := cpVerifier_of_dagResProof π
  refine ⟨pf, le_trans hpf ?_, hacc⟩
  have h1 : (6 * liftVarCount s (rrefBlockLen n F.length s) k + 2) * π.size + 4 ≤
      (6 * liftVarCount s (rrefBlockLen n F.length s) k + 2) *
        ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F.length + 1) + 20 * (s + 1)) *
          ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) + 4 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hsz) 4
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 1000 h1)
    (Nat.add_le_add_right
      (Nat.add_le_add_right
        (Nat.add_le_add_left h1 _)
        _)
      10)

/-- **NO-Case Exponential `CPProof` Lower Bound (`gkmpLiftedRRef_unsat_cp_exp_lb`):**
Whenever `F : CNF n` is unsatisfiable and `(n, s, k, d)` satisfy the GKMP lifting conditions
with `w = 1200 * d + 301`, every Cutting Planes refutation of `gkmpLiftedRRefCNF F s k` has
strictly more than `2 ^ (d * k)` steps. -/
theorem gkmpLiftedRRef_unsat_cp_exp_lb {n s k d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs1 : 6 * n * (1200 * d + 301) ≤ s) (hs2 : s ≤ 2 ^ n)
    (hk : 150 ≤ k) (hS : 400 * d + 100 < s)
    {F : CNF n}
    (hk_err : 2 * (k + 1) * s * rrefBlockLen n F.length s + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (hcap : s * rrefBlockLen n F.length s * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4)
    (hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable F)
    (ρ : CPProof (gkmpLiftedRRefCNF F s k)) :
    2 ^ (d * k) < ρ.size := by
  by_contra hle
  rw [Nat.not_lt] at hle
  obtain ⟨πg, hbw⟩ := cp_blockWidth_lifting hk hS (rrefBlockLen_pos n F.length s) hk_err hcap ρ hle
  obtain ⟨π, _, hmap⟩ := mapProof_blockToRRef πg
  obtain ⟨st, hst, hge⟩ :=
    rref_unsat_index_width_lower_bound hn (by omega : 1 ≤ 1200 * d + 301) hs1 hs2 F hunsat π
  obtain ⟨stg, hstg, hle_blk⟩ := hmap st hst
  have hle_w := le_trans hge (le_trans hle_blk (hbw stg hstg))
  omega

/-- **NO-Case Exponential `cpVerifier` Bit-Length Lower Bound (`gkmpLiftedRRef_unsat_cpVerifier_exp_lb`):**
Under the hypotheses of `gkmpLiftedRRef_unsat_cp_exp_lb`, any certificate word accepted by
`cpVerifier` for `gkmpLiftedRRefCNF F s k` has bit-length strictly exceeding `2 ^ (d * k)`. -/
theorem gkmpLiftedRRef_unsat_cpVerifier_exp_lb {n s k d : Nat}
    (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hs1 : 6 * n * (1200 * d + 301) ≤ s) (hs2 : s ≤ 2 ^ n)
    (hk : 150 ≤ k) (hS : 400 * d + 100 < s)
    {F : CNF n}
    (hk_err : 2 * (k + 1) * s * rrefBlockLen n F.length s + 2 * d * k + 10 ≤ 2 ^ (k / 2))
    (hcap : s * rrefBlockLen n F.length s * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4)
    (hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable F)
    {pf : BWord}
    (hacc : cpVerifier.accepts (encodeFormula (gkmpLiftedRRefCNF F s k).toFormula) pf = true) :
    2 ^ (d * k) < pf.length := by
  obtain ⟨ρ, hsz⟩ := cpVerifier_accepts_cnf_sound hacc
  exact lt_of_lt_of_le
    (gkmpLiftedRRef_unsat_cp_exp_lb hn hd hs1 hs2 hk hS hk_err hcap hunsat ρ) hsz

/-- Helper inequality: `3 * n ^ 2 ≤ 2 ^ n` for all `n ≥ 10`. -/
theorem three_mul_sq_le_two_pow (n : Nat) (hn : 10 ≤ n) : 3 * n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
      by_cases hm : 10 ≤ m
      · have ih' := ih hm
        have hstep : 3 * (m + 1) ^ 2 ≤ 2 * (3 * m ^ 2) := by
          simp only [Nat.pow_two]
          nlinarith
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have hm9 : m = 9 := by omega
        subst hm9
        decide

/-- Helper inequality: `20 * L + 2 ≤ 2 ^ L` for all `L ≥ 10`. -/
theorem twenty_mul_add_two_le_two_pow (L : Nat) (hL : 10 ≤ L) : 20 * L + 2 ≤ 2 ^ L := by
  induction L with
  | zero => omega
  | succ m ih =>
      by_cases hm : 10 ≤ m
      · have ih' := ih hm
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have hm9 : m = 9 := by omega
        subst hm9
        decide

private theorem gkmp_k_lifting_aux (M d L : Nat) (hdM : d ≤ M) (hL20 : 20 ≤ L)
    (hM_lt : M < 2 ^ L) :
    150 ≤ 10 * L ∧
    2 * (10 * L + 1) * M + 2 * d * (10 * L) + 10 ≤ 2 ^ (5 * L) ∧
    M * 2 ^ (5 * L) < 2 ^ (8 * L) := by
  have hk150 : 150 ≤ 10 * L := by omega
  have hcap : M * 2 ^ (5 * L) < 2 ^ (8 * L) := by
    have h1 : M * 2 ^ (5 * L) < 2 ^ L * 2 ^ (5 * L) :=
      Nat.mul_lt_mul_of_pos_right hM_lt (Nat.pow_pos (by decide : 0 < 2))
    have h2 : 2 ^ L * 2 ^ (5 * L) = 2 ^ (6 * L) := by
      rw [← Nat.pow_add, show L + 5 * L = 6 * L by omega]
    have h3 : 2 ^ (6 * L) < 2 ^ (8 * L) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact lt_trans h1 (h2 ▸ h3)
  have hk2_lb : 2 * 2 ^ (2 * L) + 10 ≤ 2 ^ (5 * L) := by
    have h8 : 8 ≤ 2 ^ (3 * L) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hpow : 2 ^ (5 * L) = 2 ^ (3 * L) * 2 ^ (2 * L) := by
      rw [← Nat.pow_add, show 3 * L + 2 * L = 5 * L by omega]
    have h2l : 16 ≤ 2 ^ (2 * L) :=
      le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    have hmul : 8 * 2 ^ (2 * L) ≤ 2 ^ (5 * L) := by
      rw [hpow]; exact Nat.mul_le_mul_right _ h8
    have h10 : 10 ≤ 6 * 2 ^ (2 * L) :=
      le_trans (by decide : 10 ≤ 6 * 16) (Nat.mul_le_mul_left 6 h2l)
    have h28 : 2 * 2 ^ (2 * L) + 6 * 2 ^ (2 * L) = 8 * 2 ^ (2 * L) := by ring
    exact le_trans (le_trans (Nat.add_le_add_left h10 _) (le_of_eq h28)) hmul
  have h2k : 2 * (10 * L + 1) ≤ 2 ^ L := by
    rw [show 2 * (10 * L + 1) = 20 * L + 2 by ring]
    exact twenty_mul_add_two_le_two_pow L (by omega)
  have hdk : 2 * d * (10 * L) ≤ 2 * (10 * L + 1) * M := by
    have h1 : 2 * d * (10 * L) ≤ 2 * M * (10 * L) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hdM)
    have h2 : 2 * M * (10 * L) ≤ 2 * M * (10 * L + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h3 : 2 * M * (10 * L + 1) = 2 * (10 * L + 1) * M := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hmul : 2 * (10 * L + 1) * M ≤ 2 ^ (2 * L) := by
    calc 2 * (10 * L + 1) * M ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul h2k (le_of_lt hM_lt)
      _ = 2 ^ (2 * L) := by rw [← Nat.pow_add, show L + L = 2 * L by omega]
  have hk_err : 2 * (10 * L + 1) * M + 2 * d * (10 * L) + 10 ≤ 2 ^ (5 * L) := by
    calc 2 * (10 * L + 1) * M + 2 * d * (10 * L) + 10
        ≤ 2 ^ (2 * L) + 2 ^ (2 * L) + 10 :=
          Nat.add_le_add (Nat.add_le_add hmul (le_trans hdk hmul)) (le_refl 10)
      _ = 2 * 2 ^ (2 * L) + 10 := by ring
      _ ≤ 2 ^ (5 * L) := hk2_lb
  exact ⟨hk150, hk_err, hcap⟩

/-- Parameter calibration lemma: choosing `k := 10 * (Nat.log2 (M + 16) + 20)` satisfies
all side conditions of `cp_blockWidth_lifting` whenever `d ≤ M`. -/
theorem gkmp_k_lifting_conditions (M d : Nat) (hdM : d ≤ M) :
    let k := 10 * (Nat.log2 (M + 16) + 20)
    150 ≤ k ∧
    2 * (k + 1) * M + 2 * d * k + 10 ≤ 2 ^ (k / 2) ∧
    M * 2 ^ (k / 2) < (2 ^ (k / 5)) ^ 4 := by
  intro k
  let L := Nat.log2 (M + 16) + 20
  have hlog : M + 16 < 2 ^ (Nat.log2 (M + 16) + 1) :=
    (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
  have hL_split : L = (Nat.log2 (M + 16) + 1) + 19 := rfl
  have hpow19 : 0 < 2 ^ 19 := Nat.pow_pos (by decide : 0 < 2)
  have h2pow_L : 2 ^ 19 * (M + 16) < 2 ^ L := by
    rw [hL_split, Nat.pow_add, Nat.mul_comm _ (2 ^ 19)]
    exact Nat.mul_lt_mul_of_pos_left hlog hpow19
  have hM_lt : M < 2 ^ L := by
    have hM1 : M ≤ 2 ^ 19 * (M + 16) :=
      le_trans (Nat.le_add_right M 16) (Nat.le_mul_of_pos_left (M + 16) hpow19)
    exact lt_of_le_of_lt hM1 h2pow_L
  have haux := gkmp_k_lifting_aux M d L hdM (by dsimp only [L]; omega) hM_lt
  have hk_eq : k = 10 * L := rfl
  have hk2 : k / 2 = 5 * L := by rw [hk_eq]; omega
  have hk5 : (2 ^ (k / 5)) ^ 4 = 2 ^ (8 * L) := by
    have hq : k / 5 = 2 * L := by rw [hk_eq]; omega
    rw [hq, ← Nat.pow_mul, show 2 * L * 4 = 8 * L by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk_eq]; exact haux.1
  · rw [hk_eq, hk2]; exact haux.2.1
  · rw [hk2, hk5]; exact haux.2.2

private theorem two_pow_log2_le (x : Nat) (hx : 1 ≤ x) : 2 ^ Nat.log2 x ≤ x :=
  (Nat.le_log2 (by omega)).mp (le_refl x.log2)

/-- Upper bound `2 ^ (10 * (Nat.log2 (M + 16) + 20)) ≤ (2 ^ 20 * (M + 16)) ^ 10`. -/
theorem gkmp_two_pow_k_poly_bound (M : Nat) :
    2 ^ (10 * (Nat.log2 (M + 16) + 20)) ≤ (2 ^ 20 * (M + 16)) ^ 10 := by
  have hlog : 2 ^ Nat.log2 (M + 16) ≤ M + 16 := two_pow_log2_le (M + 16) (by omega)
  have hL : 2 ^ (Nat.log2 (M + 16) + 20) ≤ 2 ^ 20 * (M + 16) := by
    rw [Nat.pow_add, Nat.mul_comm _ (2 ^ 20)]
    exact Nat.mul_le_mul_left (2 ^ 20) hlog
  calc 2 ^ (10 * (Nat.log2 (M + 16) + 20))
      = (2 ^ (Nat.log2 (M + 16) + 20)) ^ 10 := by rw [Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2 ^ 20 * (M + 16)) ^ 10 := Nat.pow_le_pow_left hL 10

private theorem pow2_mul_pow2_eq (a b x y : Nat) :
    (2 ^ a * x) * (2 ^ b * y) = 2 ^ (a + b) * (x * y) := by
  calc (2 ^ a * x) * (2 ^ b * y) = (2 ^ a * 2 ^ b) * (x * y) := by ring
    _ = 2 ^ (a + b) * (x * y) := by rw [← Nat.pow_add]

private theorem pow2_add_const_le (a c x : Nat) (hc : 1 ≤ x) (hc' : c ≤ 2 ^ a) :
    2 ^ a * x + c ≤ 2 ^ (a + 1) * x := by
  have h1 : c ≤ 2 ^ a * x := le_trans hc' (Nat.le_mul_of_pos_right _ hc)
  have h2 : 2 ^ a * x + 2 ^ a * x = 2 ^ (a + 1) * x := by
    rw [Nat.pow_succ]; ring
  exact le_trans (Nat.add_le_add_left h1 _) (le_of_eq h2)

private theorem gkmp_sep_poly_core {d n s k : Nat} (hd1 : 1 ≤ d)
    (hn_ub : n ≤ 2 ^ 12 * d) (hs_ub : s ≤ 2 ^ 26 * d ^ 2)
    (hℓ_ub : rrefBlockLen n 2 s ≤ 2 ^ 28 * d ^ 2) (hk_lin : k ≤ 2 ^ 59 * d ^ 4)
    (hk_pow : 2 ^ k ≤ (2 ^ 75) ^ 10 * d ^ 40) :
    liftVarCount s (rrefBlockLen n 2 s) k ≤ (2 ^ 82) ^ 10 * d ^ 50 ∧
    (6 * liftVarCount s (rrefBlockLen n 2 s) k + 2) *
        ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
          ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) + 3 ≤
      (2 ^ 83) ^ 40 * d ^ 200 := by
  have hd2 : 1 ≤ d ^ 2 := Nat.pow_pos hd1
  have hsk : s * k ≤ (2 ^ 81) ^ 10 * d ^ 44 := by
    have hmul := Nat.mul_le_mul hs_ub hk_lin
    rw [pow2_mul_pow2_eq, ← Nat.pow_add] at hmul
    have h85 : 2 ^ 85 ≤ (2 ^ 81) ^ 10 := by
      have h9 : 2 ^ 85 ≤ 2 ^ 90 := Nat.pow_le_pow_right (by decide) (by decide)
      have h90 : 2 ^ 90 = (2 ^ 9) ^ 10 := by rw [← Nat.pow_mul]
      have h981 : (2 ^ 9) ^ 10 ≤ (2 ^ 81) ^ 10 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by decide)) 10
      exact le_trans h9 (le_trans (le_of_eq h90) h981)
    exact le_trans hmul (Nat.mul_le_mul h85 (Nat.pow_le_pow_right hd1 (by decide)))
  have hsℓk : s * rrefBlockLen n 2 s * 2 ^ k ≤ (2 ^ 81) ^ 10 * d ^ 44 := by
    have hsℓ : s * rrefBlockLen n 2 s ≤ (2 ^ 6) ^ 10 * d ^ 4 := by
      have hmul := Nat.mul_le_mul hs_ub hℓ_ub
      rw [pow2_mul_pow2_eq, ← Nat.pow_add] at hmul
      have h54 : 2 ^ 54 ≤ (2 ^ 6) ^ 10 := by
        rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
      exact le_trans hmul (Nat.mul_le_mul_right _ h54)
    have hmul := Nat.mul_le_mul hsℓ hk_pow
    have heq : ((2 ^ 6) ^ 10 * d ^ 4) * ((2 ^ 75) ^ 10 * d ^ 40) =
        ((2 ^ 6 * 2 ^ 75) ^ 10) * (d ^ 4 * d ^ 40) := by
      rw [Nat.mul_pow]; ring
    rw [heq, ← Nat.pow_add, ← Nat.pow_add] at hmul
    exact hmul
  have hV_ub : liftVarCount s (rrefBlockLen n 2 s) k ≤ (2 ^ 82) ^ 10 * d ^ 44 := by
    dsimp only [liftVarCount]
    have hsum := Nat.add_le_add hsk hsℓk
    have h2 : (2 ^ 81) ^ 10 * d ^ 44 + (2 ^ 81) ^ 10 * d ^ 44 =
        2 * (2 ^ 81) ^ 10 * d ^ 44 := by ring
    have h210 : 2 ≤ 2 ^ 10 := by decide
    have hmul : 2 * (2 ^ 81) ^ 10 ≤ (2 ^ 82) ^ 10 := by
      have heq : 2 ^ 10 * (2 ^ 81) ^ 10 = (2 ^ 82) ^ 10 := by
        rw [← Nat.mul_pow, ← Nat.pow_succ']
      exact le_trans (Nat.mul_le_mul_right _ h210) (le_of_eq heq)
    exact le_trans (le_trans hsum (le_of_eq h2)) (Nat.mul_le_mul_right _ hmul)
  have hV_fin : liftVarCount s (rrefBlockLen n 2 s) k ≤ (2 ^ 82) ^ 10 * d ^ 50 :=
    le_trans hV_ub (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hd1 (by decide)))
  have hs1_ub : s + 1 ≤ 2 ^ 27 * d ^ 2 :=
    le_trans (Nat.add_le_add_right hs_ub 1)
      (pow2_add_const_le 26 1 (d ^ 2) hd2 (Nat.pow_pos (by decide)))
  have hn1_ub : n + 1 ≤ 2 ^ 13 * d :=
    le_trans (Nat.add_le_add_right hn_ub 1)
      (pow2_add_const_le 12 1 d hd1 (Nat.pow_pos (by decide)))
  have hA1 : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 ≤ 2 ^ 84 * d ^ 6 := by
    have hsq1 : (s + 1) ^ 2 ≤ 2 ^ 54 * d ^ 4 := by
      have h := Nat.pow_le_pow_left hs1_ub 2
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h
      exact h
    have hsq2 : (n + 1) ^ 2 ≤ 2 ^ 26 * d ^ 2 := by
      have h := Nat.pow_le_pow_left hn1_ub 2
      rw [Nat.mul_pow, ← Nat.pow_mul] at h
      exact h
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (by decide : 14 ≤ 2 ^ 4) hsq1) hsq2
    have hm1 : 2 ^ 4 * (2 ^ 54 * d ^ 4) = 2 ^ 58 * d ^ 4 := by
      rw [← Nat.mul_assoc, ← Nat.pow_add]
    rw [hm1, pow2_mul_pow2_eq, ← Nat.pow_add] at hmul
    exact hmul
  have hA2 : 3 * (s + 1) * (2 + 1) + 20 * (s + 1) ≤ 2 ^ 84 * d ^ 6 := by
    have hd26 : d ^ 2 ≤ d ^ 6 := Nat.pow_le_pow_right hd1 (by decide)
    have h1 : 3 * (s + 1) * (2 + 1) + 20 * (s + 1) = 29 * (s + 1) := by ring
    have h2 : 29 * (s + 1) ≤ 2 ^ 5 * (2 ^ 27 * d ^ 2) := Nat.mul_le_mul (by decide) hs1_ub
    rw [← Nat.mul_assoc, ← Nat.pow_add] at h2
    have h32 : 2 ^ 32 ≤ 2 ^ 84 := Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans (le_of_eq h1) (le_trans h2 (Nat.mul_le_mul h32 hd26))
  have hA : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + (3 * (s + 1) * (2 + 1) + 20 * (s + 1)) ≤
      (2 ^ 3) ^ 40 * d ^ 6 := by
    have hsum := Nat.add_le_add hA1 hA2
    have h2 : 2 ^ 84 * d ^ 6 + 2 ^ 84 * d ^ 6 = 2 ^ 85 * d ^ 6 := by
      rw [← Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_succ']
    have h85 : 2 ^ 85 ≤ (2 ^ 3) ^ 40 := by
      rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans (le_trans hsum (le_of_eq h2)) (Nat.mul_le_mul_right _ h85)
  have hB : (2 ^ k) ^ 2 * 2 ^ (k + 2) ≤ (2 ^ 57) ^ 40 * d ^ 120 := by
    have hk3 : (2 ^ k) ^ 3 ≤ (2 ^ 75) ^ 30 * d ^ 120 := by
      have h := Nat.pow_le_pow_left hk_pow 3
      rw [Nat.mul_pow, ← Nat.pow_mul (2 ^ 75), ← Nat.pow_mul d] at h
      exact h
    have h4 : 4 * (2 ^ 75) ^ 30 ≤ (2 ^ 76) ^ 30 := by
      have h230 : 4 ≤ 2 ^ 30 :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by decide))
      have heq : 2 ^ 30 * (2 ^ 75) ^ 30 = (2 ^ 76) ^ 30 := by
        rw [← Nat.mul_pow, ← Nat.pow_succ']
      exact le_trans (Nat.mul_le_mul_right _ h230) (le_of_eq heq)
    have h7657 : (2 ^ 76) ^ 30 = (2 ^ 57) ^ 40 := by
      have h1 : 2 ^ 76 = (2 ^ 19) ^ 4 := by rw [← Nat.pow_mul]
      have h2 : 2 ^ 57 = (2 ^ 19) ^ 3 := by rw [← Nat.pow_mul]
      rw [h1, h2, ← Nat.pow_mul (2 ^ 19), ← Nat.pow_mul (2 ^ 19)]
    have heq : (2 ^ k) ^ 2 * 2 ^ (k + 2) = 4 * (2 ^ k) ^ 3 := by rw [Nat.pow_add]; ring
    calc (2 ^ k) ^ 2 * 2 ^ (k + 2) = 4 * (2 ^ k) ^ 3 := heq
      _ ≤ 4 * ((2 ^ 75) ^ 30 * d ^ 120) := Nat.mul_le_mul_left 4 hk3
      _ = (4 * (2 ^ 75) ^ 30) * d ^ 120 := by ring
      _ ≤ (2 ^ 57) ^ 40 * d ^ 120 := Nat.mul_le_mul_right _ (h7657 ▸ h4)
  have hSdag :
      (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
          ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1 ≤
        (2 ^ 61) ^ 40 * d ^ 126 := by
    have hd126 : 1 ≤ d ^ 126 := Nat.pow_pos hd1
    have hA' : 14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1) ≤
        (2 ^ 3) ^ 40 * d ^ 6 := by
      simpa only [Nat.add_assoc] using hA
    have hmul : (14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
        ((2 ^ k) ^ 2 * 2 ^ (k + 2)) ≤ (2 ^ 60) ^ 40 * d ^ 126 := by
      have hm := Nat.mul_le_mul hA' hB
      have heq : ((2 ^ 3) ^ 40 * d ^ 6) * ((2 ^ 57) ^ 40 * d ^ 120) =
          (2 ^ 3 * 2 ^ 57) ^ 40 * (d ^ 6 * d ^ 120) := by
        rw [Nat.mul_pow]; ring
      rw [heq, ← Nat.pow_add, ← Nat.pow_add] at hm
      exact hm
    have h1 : 1 ≤ (2 ^ 60) ^ 40 * d ^ 126 :=
      Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by decide))) hd126
    have hadd := Nat.add_le_add hmul h1
    have h2 : (2 ^ 60) ^ 40 * d ^ 126 + (2 ^ 60) ^ 40 * d ^ 126 =
        2 * (2 ^ 60) ^ 40 * d ^ 126 := by ring
    have h240 : 2 * (2 ^ 60) ^ 40 ≤ (2 ^ 61) ^ 40 := by
      have h40 : 2 ≤ 2 ^ 40 :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
      have heq : 2 ^ 40 * (2 ^ 60) ^ 40 = (2 ^ 61) ^ 40 := by
        rw [← Nat.mul_pow, ← Nat.pow_succ']
      exact le_trans (Nat.mul_le_mul_right _ h40) (le_of_eq heq)
    exact le_trans (le_trans hadd (le_of_eq h2)) (Nat.mul_le_mul_right _ h240)
  have hV6 : 6 * liftVarCount s (rrefBlockLen n 2 s) k + 2 ≤ (2 ^ 21) ^ 40 * d ^ 44 := by
    have hd44 : 1 ≤ d ^ 44 := Nat.pow_pos hd1
    have h6 : 6 * liftVarCount s (rrefBlockLen n 2 s) k ≤ (2 ^ 83) ^ 10 * d ^ 44 := by
      have h62 : 6 ≤ 2 ^ 10 := by decide
      have heq : 2 ^ 10 * (2 ^ 82) ^ 10 = (2 ^ 83) ^ 10 := by
        rw [← Nat.mul_pow, ← Nat.pow_succ']
      have hm := Nat.mul_le_mul h62 hV_ub
      calc 6 * liftVarCount s (rrefBlockLen n 2 s) k
          ≤ 2 ^ 10 * ((2 ^ 82) ^ 10 * d ^ 44) := hm
        _ = (2 ^ 10 * (2 ^ 82) ^ 10) * d ^ 44 := by ring
        _ = (2 ^ 83) ^ 10 * d ^ 44 := by rw [heq]
    have h2 : 2 ≤ (2 ^ 83) ^ 10 * d ^ 44 :=
      Nat.mul_le_mul (le_trans (by decide : 2 ≤ 2 ^ 83) (Nat.le_self_pow (by decide) (2 ^ 83)))
        hd44
    have hadd := Nat.add_le_add h6 h2
    have heq2 : (2 ^ 83) ^ 10 * d ^ 44 + (2 ^ 83) ^ 10 * d ^ 44 = 2 * (2 ^ 83) ^ 10 * d ^ 44 := by
      ring
    have h84 : 2 * (2 ^ 83) ^ 10 ≤ (2 ^ 84) ^ 10 := by
      have h210 : 2 ≤ 2 ^ 10 := by decide
      have heq : 2 ^ 10 * (2 ^ 83) ^ 10 = (2 ^ 84) ^ 10 := by
        rw [← Nat.mul_pow, ← Nat.pow_succ']
      exact le_trans (Nat.mul_le_mul_right _ h210) (le_of_eq heq)
    have h8421 : (2 ^ 84) ^ 10 = (2 ^ 21) ^ 40 := by
      have he : 2 ^ 84 = (2 ^ 21) ^ 4 := by rw [← Nat.pow_mul]
      rw [he, ← Nat.pow_mul]
    exact le_trans (le_trans hadd (le_of_eq heq2)) (Nat.mul_le_mul_right _ (h8421 ▸ h84))
  have htot :
      (6 * liftVarCount s (rrefBlockLen n 2 s) k + 2) *
          ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
            ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) + 3 ≤
        (2 ^ 83) ^ 40 * d ^ 200 := by
    have hd170 : 1 ≤ d ^ 170 := Nat.pow_pos hd1
    have hmul :
        (6 * liftVarCount s (rrefBlockLen n 2 s) k + 2) *
            ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
              ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) ≤
          (2 ^ 82) ^ 40 * d ^ 170 := by
      have hm := Nat.mul_le_mul hV6 hSdag
      have heq : ((2 ^ 21) ^ 40 * d ^ 44) * ((2 ^ 61) ^ 40 * d ^ 126) =
          (2 ^ 21 * 2 ^ 61) ^ 40 * (d ^ 44 * d ^ 126) := by
        rw [Nat.mul_pow]; ring
      rw [heq, ← Nat.pow_add, ← Nat.pow_add] at hm
      exact hm
    have h3 : 3 ≤ (2 ^ 82) ^ 40 * d ^ 170 :=
      Nat.mul_le_mul (le_trans (by decide : 3 ≤ 2 ^ 82) (Nat.le_self_pow (by decide) (2 ^ 82)))
        hd170
    have hadd := Nat.add_le_add hmul h3
    have heq2 : (2 ^ 82) ^ 40 * d ^ 170 + (2 ^ 82) ^ 40 * d ^ 170 =
        2 * (2 ^ 82) ^ 40 * d ^ 170 := by ring
    have h83 : 2 * (2 ^ 82) ^ 40 ≤ (2 ^ 83) ^ 40 := by
      have h40 : 2 ≤ 2 ^ 40 :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide))
      have heq : 2 ^ 40 * (2 ^ 82) ^ 40 = (2 ^ 83) ^ 40 := by
        rw [← Nat.mul_pow, ← Nat.pow_succ']
      exact le_trans (Nat.mul_le_mul_right _ h40) (le_of_eq heq)
    exact le_trans (le_trans hadd (le_of_eq heq2))
      (Nat.mul_le_mul h83 (Nat.pow_le_pow_right hd1 (by decide)))
  exact ⟨hV_fin, htot⟩

private theorem gkmp_sep_poly_bounds (m : Nat) :
    let d := m + 1
    let w := 1200 * d + 301
    let n := 2 * w + 30
    let s := 6 * n * w
    let k := 10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20)
    liftVarCount s (rrefBlockLen n 2 s) k ≤ (2 ^ 83) ^ 40 * d ^ 50 ∧
    (6 * liftVarCount s (rrefBlockLen n 2 s) k + 2) *
        ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
          ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) + 3 ≤
      (2 ^ 83) ^ 40 * d ^ 200 := by
  intro d w n s k
  have hd1 : 1 ≤ d := Nat.succ_pos m
  have hw1600 : w ≤ 1600 * d := by
    dsimp only [w]
    have h1 : 1200 * d + 301 ≤ 1200 * d + 301 * d :=
      Nat.add_le_add_left (Nat.le_mul_of_pos_right 301 hd1) _
    have h2 : 1200 * d + 301 * d = 1501 * d := by ring
    exact le_trans h1 (le_trans (le_of_eq h2) (Nat.mul_le_mul_right d (by decide)))
  have hw_ub : w ≤ 2 ^ 11 * d := le_trans hw1600 (Nat.mul_le_mul_right d (by decide))
  have hn_ub : n ≤ 2 ^ 12 * d := by
    dsimp only [n]
    have h1 : 2 * w + 30 ≤ 2 * (1600 * d) + 30 * d :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 hw1600) (Nat.le_mul_of_pos_right 30 hd1)
    have h2 : 2 * (1600 * d) + 30 * d = 3230 * d := by ring
    exact le_trans h1 (le_trans (le_of_eq h2) (Nat.mul_le_mul_right d (by decide)))
  have hs_ub : s ≤ 2 ^ 26 * d ^ 2 := by
    have h1 : s ≤ 6 * (2 ^ 12 * d) * (2 ^ 11 * d) := by
      dsimp only [s]; exact Nat.mul_le_mul (Nat.mul_le_mul_left 6 hn_ub) hw_ub
    have h2 : 6 * (2 ^ 12 * d) * (2 ^ 11 * d) = 6 * 2 ^ 23 * d ^ 2 := by ring
    have h3 : 6 * 2 ^ 23 * d ^ 2 ≤ 2 ^ 26 * d ^ 2 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  have hℓ_ub : rrefBlockLen n 2 s ≤ 2 ^ 28 * d ^ 2 := by
    dsimp only [rrefBlockLen]
    have hd12 : d ≤ d ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left d hd1
    have hn_ub2 : 3 * n + 7 ≤ 16384 * d ^ 2 := by
      have h1 : 3 * n + 7 ≤ 3 * (2 ^ 12 * d) + 7 * d :=
        Nat.add_le_add (Nat.mul_le_mul_left 3 hn_ub) (Nat.le_mul_of_pos_right 7 hd1)
      have h2 : 3 * (2 ^ 12 * d) + 7 * d = (3 * 2 ^ 12 + 7) * d := by ring
      have h3 : (3 * 2 ^ 12 + 7) * d ≤ 16384 * d ^ 2 := Nat.mul_le_mul (by decide) hd12
      exact le_trans h1 (le_trans (le_of_eq h2) h3)
    have hadd := Nat.add_le_add hn_ub2 (Nat.mul_le_mul_left 2 hs_ub)
    have h1 : 3 * n + 2 + 2 * s + 5 = 3 * n + 7 + 2 * s := by ring
    have h2 : 16384 * d ^ 2 + 2 * (2 ^ 26 * d ^ 2) ≤ 2 ^ 28 * d ^ 2 := by
      calc 16384 * d ^ 2 + 2 * (2 ^ 26 * d ^ 2)
          = (16384 + 2 * 2 ^ 26) * d ^ 2 := by ring
        _ ≤ 2 ^ 28 * d ^ 2 := Nat.mul_le_mul_right _ (by decide)
    exact le_trans (le_of_eq h1) (le_trans hadd h2)
  have hM_ub : s * rrefBlockLen n 2 s + 16 ≤ 2 ^ 55 * d ^ 4 := by
    have hd4 : 1 ≤ d ^ 4 := Nat.pow_pos hd1
    have hmul := Nat.mul_le_mul hs_ub hℓ_ub
    rw [pow2_mul_pow2_eq, ← Nat.pow_add] at hmul
    exact le_trans (Nat.add_le_add_right hmul 16)
      (pow2_add_const_le 54 16 (d ^ 4) hd4 (by decide))
  have hk_lin : k ≤ 2 ^ 59 * d ^ 4 := by
    have hlog_le : Nat.log2 (s * rrefBlockLen n 2 s + 16) ≤ s * rrefBlockLen n 2 s + 16 :=
      le_trans (le_of_lt Nat.lt_two_pow_self) (two_pow_log2_le _ (Nat.succ_pos _))
    have hd4 : 1 ≤ d ^ 4 := Nat.pow_pos hd1
    have h1 : k ≤ 10 * (2 ^ 55 * d ^ 4 + 20 * d ^ 4) :=
      Nat.mul_le_mul_left 10 (Nat.add_le_add (le_trans hlog_le hM_ub) (Nat.mul_le_mul_left 20 hd4))
    have h2 : 10 * (2 ^ 55 * d ^ 4 + 20 * d ^ 4) = (10 * 2 ^ 55 + 200) * d ^ 4 := by ring
    have h3 : (10 * 2 ^ 55 + 200) * d ^ 4 ≤ 2 ^ 59 * d ^ 4 := by
      have hc : 10 * 2 ^ 55 + 200 ≤ 16 * 2 ^ 55 := by
        have h200 : 200 ≤ 6 * 2 ^ 55 :=
          le_trans (by decide : 200 ≤ 6 * 64)
            (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 6 ≤ 55)))
        have h106 : 10 * 2 ^ 55 + 6 * 2 ^ 55 = 16 * 2 ^ 55 := by ring
        exact le_trans (Nat.add_le_add_left h200 _) (le_of_eq h106)
      have heq : 16 * 2 ^ 55 = 2 ^ 59 := by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_add]
      exact Nat.mul_le_mul_right _ (heq ▸ hc)
    exact le_trans h1 (le_trans (le_of_eq h2) h3)
  have hk_pow : 2 ^ k ≤ (2 ^ 75) ^ 10 * d ^ 40 := by
    have h1 := gkmp_two_pow_k_poly_bound (s * rrefBlockLen n 2 s)
    have h2 : (2 ^ 20 * (s * rrefBlockLen n 2 s + 16)) ^ 10 ≤ (2 ^ 75 * d ^ 4) ^ 10 := by
      refine Nat.pow_le_pow_left ?_ 10
      have hm := Nat.mul_le_mul_left (2 ^ 20) hM_ub
      rw [← Nat.mul_assoc, ← Nat.pow_add] at hm
      exact hm
    have h3 : (2 ^ 75 * d ^ 4) ^ 10 = (2 ^ 75) ^ 10 * d ^ 40 := by
      rw [Nat.mul_pow, ← Nat.pow_mul d 4 10]
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hcore := gkmp_sep_poly_core hd1 hn_ub hs_ub hℓ_ub hk_lin hk_pow
  have hV_lift : (2 ^ 82) ^ 10 ≤ (2 ^ 83) ^ 40 :=
    le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (by decide)) 10)
      (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (by decide))
  exact ⟨le_trans hcore.1 (Nat.mul_le_mul_right _ hV_lift), hcore.2⟩

private theorem gkmp_sep_side_conds (m : Nat) :
    let d := m + 1
    let w := 1200 * d + 301
    let n := 2 * w + 30
    let s := 6 * n * w
    1 ≤ d ∧ 1 ≤ n ∧ 6 * n * (1200 * d + 301) ≤ s ∧
      400 * d + 100 < s ∧ s ≤ 2 ^ n ∧ d ≤ s * rrefBlockLen n 2 s := by
  intro d w n s
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hn1 : 1 ≤ n := by dsimp only [n]; omega
  have hs1 : 6 * n * (1200 * d + 301) ≤ s := le_refl s
  have hS : 400 * d + 100 < s := by
    have h1 : 400 * d + 100 < w := by dsimp only [w]; omega
    have h2 : w ≤ 6 * n * w := Nat.le_mul_of_pos_left w (by omega)
    exact lt_of_lt_of_le h1 h2
  have hs2 : s ≤ 2 ^ n := by
    have h2w : 2 * w ≤ n := Nat.le_add_right (2 * w) 30
    have hn10 : 10 ≤ n := le_trans (by decide : 10 ≤ 30) (Nat.le_add_left 30 (2 * w))
    have h3n2 : s ≤ 3 * n ^ 2 := by
      calc s = 3 * n * (2 * w) := by dsimp only [s]; ring
        _ ≤ 3 * n * n := Nat.mul_le_mul_left _ h2w
        _ = 3 * n ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
    exact le_trans h3n2 (three_mul_sq_le_two_pow n hn10)
  have hdM : d ≤ s * rrefBlockLen n 2 s := by
    have h1 : d ≤ s := by omega
    have h2 : 1 ≤ rrefBlockLen n 2 s := rrefBlockLen_pos n 2 s
    exact le_trans h1 (Nat.le_mul_of_pos_right s h2)
  exact ⟨hd1, hn1, hs1, hS, hs2, hdM⟩

private theorem gkmp_sep_sat_step (n s k m : Nat) (F_sat : CNF n) (hlen : F_sat.length = 2)
    (hsat : PigeonholeTreeResolution.CNF.eval F_sat (fun _ => true) = true)
    (hpb :
      (6 * liftVarCount s (rrefBlockLen n 2 s) k + 2) *
          ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (2 + 1) + 20 * (s + 1)) *
            ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) + 3 ≤
        (2 ^ 83) ^ 40 * (m + 1) ^ 200) :
    ∃ ρ : CPProof (gkmpLiftedRRefCNF F_sat s k), ρ.size ≤ (2 ^ 83) ^ 40 * (m + 1) ^ 200 := by
  obtain ⟨ρ, hρ⟩ := gkmpLiftedRRef_sat_cp_poly_bound F_sat (fun _ => true) hsat s k
  have hP' :
      (6 * liftVarCount s (rrefBlockLen n F_sat.length s) k + 2) *
          ((14 * (s + 1) ^ 2 * (n + 1) ^ 2 + 3 * (s + 1) * (F_sat.length + 1) + 20 * (s + 1)) *
            ((2 ^ k) ^ 2 * 2 ^ (k + 2)) + 1) + 3 ≤
        (2 ^ 83) ^ 40 * (m + 1) ^ 200 := by
    rw [hlen]
    exact hpb
  exact ⟨ρ, le_trans hρ hP'⟩

private theorem gkmp_sep_unsat_step (n s d m : Nat) (hd1 : 1 ≤ d) (hn1 : 1 ≤ n)
    (hs1 : 6 * n * (1200 * d + 301) ≤ s) (hs2 : s ≤ 2 ^ n)
    (hS : 400 * d + 100 < s) (hdM : d ≤ s * rrefBlockLen n 2 s) (hdm : m + 1 = d)
    (F_unsat : CNF n) (hlen : F_unsat.length = 2)
    (hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable F_unsat)
    (ρ : CPProof (gkmpLiftedRRefCNF F_unsat s (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20)))) :
    2 ^ (m + 1) < ρ.size := by
  have hcond := gkmp_k_lifting_conditions (s * rrefBlockLen n 2 s) d hdM
  have hc1' :
      2 * (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20) + 1) * s *
          rrefBlockLen n F_unsat.length s +
        2 * d * (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20)) + 10 ≤
      2 ^ (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20) / 2) := by
    rw [hlen, Nat.mul_assoc]
    exact hcond.2.1
  have hc2' :
      s * rrefBlockLen n F_unsat.length s *
          2 ^ (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20) / 2) <
        (2 ^ (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20) / 5)) ^ 4 := by
    rw [hlen]; exact hcond.2.2
  have hlb := gkmpLiftedRRef_unsat_cp_exp_lb hn1 hd1 hs1 hs2
    hcond.1 hS hc1' hc2' hunsat ρ
  have hpow_le : 2 ^ (m + 1) ≤ 2 ^ (d * (10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20))) := by
    refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
    have hk1 : 1 ≤ 10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20) :=
      le_trans (by decide : 1 ≤ 150) hcond.1
    exact le_trans (le_of_eq hdm) (Nat.le_mul_of_pos_right d hk1)
  exact lt_of_le_of_lt hpow_le hlb

/-- **Unconditional Explicit Exponential-vs-Polynomial Cutting Planes Separation
(`cp_explicit_exp_poly_separation`):**
For every `m : Nat`, the pair of explicit `gkmpLiftedRRefCNF` formulas has polynomial size
(bounded number of variables `≤ C * (m + 1) ^ 50`), the SAT branch admits a polynomial-size
`CPProof` (`≤ C * (m + 1) ^ 200`), while every `CPProof` of the UNSAT branch requires size
strictly exceeding `2 ^ (m + 1)` (`> 2 ^ Ω(V^{1/50})`). -/
theorem cp_explicit_exp_poly_separation :
    ∃ C : Nat, ∀ m : Nat,
      let d := m + 1
      let w := 1200 * d + 301
      let n := 2 * w + 30
      let s := 6 * n * w
      let k := 10 * (Nat.log2 (s * rrefBlockLen n 2 s + 16) + 20)
      let F_sat : CNF n := [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, true⟩]]
      let F_unsat : CNF n := [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, false⟩]]
      liftVarCount s (rrefBlockLen n 2 s) k ≤ C * (m + 1) ^ 50 ∧
      (∃ ρ : CPProof (gkmpLiftedRRefCNF F_sat s k), ρ.size ≤ C * (m + 1) ^ 200) ∧
      (∀ ρ : CPProof (gkmpLiftedRRefCNF F_unsat s k), 2 ^ (m + 1) < ρ.size) := by
  refine ⟨(2 ^ 83) ^ 40, fun m => ?_⟩
  intro d w n s k F_sat F_unsat
  obtain ⟨hd1, hn1, hs1, hS, hs2, hdM⟩ := gkmp_sep_side_conds m
  have hunsat : PigeonholeTreeResolution.CNF.Unsatisfiable F_unsat := by
    intro β
    simp [F_unsat, PigeonholeTreeResolution.CNF.eval, PigeonholeTreeResolution.Clause.eval,
      PigeonholeTreeResolution.Lit.eval]
  have hsat : PigeonholeTreeResolution.CNF.eval F_sat (fun _ => true) = true := by
    simp [F_sat, PigeonholeTreeResolution.CNF.eval, PigeonholeTreeResolution.Clause.eval,
      PigeonholeTreeResolution.Lit.eval]
  have hpb := gkmp_sep_poly_bounds m
  exact ⟨hpb.1,
    gkmp_sep_sat_step n s k m F_sat rfl hsat hpb.2,
    fun ρ => gkmp_sep_unsat_step n s d m hd1 hn1 hs1 hs2 hS hdM rfl F_unsat rfl hunsat ρ⟩

end RRefLiftingAndSeparation
