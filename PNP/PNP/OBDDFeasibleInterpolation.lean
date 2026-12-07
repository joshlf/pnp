import PNP.OBDDProofSystemCore
import PNP.MonotoneKWAndRazborovBarrier

/-!
# OBDD Feasible Interpolation, Bryant's Cross-Section Bound, & Clique–Coloring Lower Bounds

Formalizes adjacent-swap proof transport, restriction pullbacks, Bryant's (1986) cross-section
OBDD size lower bound, Krajíček's (2008) feasible and monotone feasible interpolation theorems for
`OBDD(∧, ∃)` under general `XBeforeY` variable orders, and unconditional exponential and
superpolynomial `Clique–Coloring` refutation lower bounds:

1. **Pullback, Adjacent-Swap Transport, & Prefix-Suffix Decomposition (`topTarget`):**
   - Constructive adjacent-swap proof transport `reorderFamily_along_adjSwapChain` and
     exact size-preserving restriction pullback `pullbackOBDDProjProof`.
   - Prefix-to-cut node projection `topTarget π K D a`, decomposing `evalOBDD D` across any
     rank threshold `K` and proving **Bryant's (1986) Cross-Section Theorem**
     (`obdd_size_ge_distinct_subfunctions`).

2. **Theorem 2 — Krajíček (2008) Feasible & Monotone Feasible Interpolation for `OBDD(∧, ∃)`
   + Unconditional `2 ^ Ω(n ^ (1/8))` `Clique–Coloring` Lower Bound:**
   - Under any split order `XBeforeY nA nB nZ π` (where all private `A`-variables precede all
     private `B`-variables, with shared `Z`-variables interleaved arbitrarily), every
     `P : OBDDProjProof π S.toCNF` extracts a well-formed `InterpCircuit nZ` of polynomial size
     `≤ 10 * (P.totalSize + 1) ^ 4` (`obddProj_feasible_interpolation`, witnessing
     `AdmitsFeasibleInterpolation obddProjCNFSystem 10 4`).
   - When `S.zPosOnlyInA` and `(zNegOnlyInB S ∨ XBeforeYZ nA nB nZ π)` hold, extracts a
     negation-free `MonotoneCircuit nZ` of size `≤ 10 * (P.totalSize + 1) ^ 4`
     (`obddProj_monotone_feasible_interpolation`), yielding unconditional `2 ^ Ω(n ^ (1/8))`
     and superpolynomial `OBDD(∧, ∃)` lower bounds on `cliqueColoringSplitCNF`
     (`obddProj_clique_coloring_exp_lower_bound`, `obddProj_clique_coloring_superpoly_lower_bound`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDFeasibleInterpolation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OptimalProofSystems
open PNP.OBDDProofSystemCore

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Section 1: Adjacent-Swap Transport, Restriction Pullback, `topTarget`, & Bryant's Bound -/

/-- Build a chain of `OBDDReorderStep.reorderAdj` steps transporting an equivalent OBDD family
`F : Equiv.Perm (Fin n) → OBDD n` along adjacent swap positions `swaps` starting at line `idx`. -/
def buildReorderSwapSteps {n : Nat} (F : Equiv.Perm (Fin n) → OBDD n) :
    Equiv.Perm (Fin n) → Nat → List Nat → List (OBDDReorderStep n)
  | _, _, [] => []
  | curOrd, idx, pos :: rest =>
      if hpos : pos + 1 < n then
        let nextOrd := swapAdjOrder curOrd pos hpos
        .reorderAdj idx pos nextOrd (F nextOrd) ::
          buildReorderSwapSteps F nextOrd (idx + 1) rest
      else
        []

/-- **Constructive Reordering Chain Lemma:**
Given any order-parametrized OBDD family `F` where `WellOrderedOBDD ord (F ord) = true`,
`(F ord).size ≤ B`, and `evalOBDD (F ord₁) x = evalOBDD (F ord₂) x` for all `ord₁, ord₂, x`,
`adjSwapChain ord₁ ord₂` produces `≤ 2 * n ^ 2 + 1` valid `OBDDReorderStep`s from any line
`prev[idx]? = some ⟨ord₁, D₁⟩` (with `evalOBDD D₁ = evalOBDD (F ord₁)`) ending at `⟨ord₂, F ord₂⟩`
with total added OBDD size `≤ (2 * n ^ 2 + 1) * B`. -/
theorem reorderFamily_along_adjSwapChain {n : Nat} (cnf : CNF n)
    (F : Equiv.Perm (Fin n) → OBDD n) (B : Nat)
    (hF_ord : ∀ ord, WellOrderedOBDD ord (F ord) = true)
    (hF_size : ∀ ord, (F ord).size ≤ B)
    (hF_eq : ∀ ord₁ ord₂ x, evalOBDD (F ord₁) x = evalOBDD (F ord₂) x)
    (ord₁ ord₂ : Equiv.Perm (Fin n)) (prev : List (OrderedOBDD n)) (idx : Nat) (D₁ : OBDD n)
    (hget : prev[idx]? = some ⟨ord₁, D₁⟩)
    (hD₁_ord : WellOrderedOBDD ord₁ D₁ = true)
    (hD₁_eq : ∀ x, evalOBDD D₁ x = evalOBDD (F ord₁) x) :
    ∃ (ext : List (OBDDReorderStep n)),
      ext ≠ [] ∧
      obddReorderStepsValid cnf prev ext = true ∧
      (prev ++ ext.map OBDDReorderStep.line).getLast? = some ⟨ord₂, F ord₂⟩ ∧
      ext.length ≤ 2 * n ^ 2 + 1 ∧
      ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤ (2 * n ^ 2 + 1) * B := by
  let step0 : OBDDReorderStep n := .conjImplies ord₁ idx idx (F ord₁)
  have hstep0_ok : step0.isValid cnf prev = true := by
    dsimp only [step0, OBDDReorderStep.isValid]
    rw [hget]
    simp only [(permEqBool_iff ord₁ ord₁).mpr rfl, hF_ord ord₁, Bool.true_and]
    rw [(obddImpliesPair_iff hD₁_ord hD₁_ord (hF_ord ord₁)).2]
    intro x hx _; rw [← hD₁_eq x]; exact hx
  have hwalk : ∀ (swaps : List Nat) (curOrd : Equiv.Perm (Fin n))
      (curPrev : List (OrderedOBDD n)),
      ValidAdjSwapPath curOrd swaps ord₂ →
      curPrev.getLast? = some ⟨curOrd, F curOrd⟩ →
      let tail := buildReorderSwapSteps F curOrd (curPrev.length - 1) swaps
      obddReorderStepsValid cnf curPrev tail = true ∧
      (curPrev ++ tail.map OBDDReorderStep.line).getLast? = some ⟨ord₂, F ord₂⟩ ∧
      tail.length = swaps.length ∧
      tail.foldl (fun acc s => acc + s.obdd.size) 0 ≤ swaps.length * B := by
    intro swaps
    induction swaps with
    | nil =>
        intro curOrd curPrev hpath hlast
        subst hpath
        simp [buildReorderSwapSteps, obddReorderStepsValid, hlast]
    | cons pos rest ih =>
        intro curOrd curPrev ⟨hpos, hrest⟩ hlast
        have hne : curPrev ≠ [] := by intro h; rw [h] at hlast; cases hlast
        have hlen_pos : 0 < curPrev.length := List.length_pos_of_ne_nil hne
        have hidx : curPrev[curPrev.length - 1]? = some ⟨curOrd, F curOrd⟩ := by
          rw [List.getElem?_eq_getElem (by omega), ← List.getLast_eq_getElem hne]
          simpa [List.getLast?_eq_getLast_of_ne_nil hne] using hlast
        let nextOrd := swapAdjOrder curOrd pos hpos
        let s : OBDDReorderStep n := .reorderAdj (curPrev.length - 1) pos nextOrd (F nextOrd)
        have hs_ok : s.isValid cnf curPrev = true := by
          dsimp only [s, nextOrd, OBDDReorderStep.isValid]
          simp only [hpos, ↓reduceDIte, hidx,
            (permEqBool_iff (swapAdjOrder curOrd pos hpos) (swapAdjOrder curOrd pos hpos)).mpr rfl,
            hF_ord (swapAdjOrder curOrd pos hpos), Bool.true_and]
          exact (checkAdjSwapEquiv_iff pos hpos (hF_ord curOrd)
            (hF_ord (swapAdjOrder curOrd pos hpos))).mpr
            (hF_eq curOrd (swapAdjOrder curOrd pos hpos))
        have hnext_len : (curPrev ++ [s.line]).length - 1 = curPrev.length - 1 + 1 := by
          rw [List.length_append, List.length_singleton]; omega
        have hnext_last : (curPrev ++ [s.line]).getLast? = some ⟨nextOrd, F nextOrd⟩ := by
          simp [s, OBDDReorderStep.line]
        obtain ⟨hv_r, hl_r, hlen_r, hsz_r⟩ := ih nextOrd (curPrev ++ [s.line]) hrest hnext_last
        dsimp only [buildReorderSwapSteps]
        simp only [hpos, ↓reduceDIte]
        change obddReorderStepsValid cnf curPrev
            (s :: buildReorderSwapSteps F nextOrd (curPrev.length - 1 + 1) rest) = true ∧
          (curPrev ++ (s :: buildReorderSwapSteps F nextOrd (curPrev.length - 1 + 1) rest).map
            OBDDReorderStep.line).getLast? = some ⟨ord₂, F ord₂⟩ ∧
          (s :: buildReorderSwapSteps F nextOrd (curPrev.length - 1 + 1) rest).length =
            (pos :: rest).length ∧
          (s :: buildReorderSwapSteps F nextOrd (curPrev.length - 1 + 1) rest).foldl
            (fun acc st => acc + st.obdd.size) 0 ≤ (pos :: rest).length * B
        rw [← hnext_len]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [obddReorderStepsValid, Bool.and_eq_true]
          exact ⟨hs_ok, hv_r⟩
        · simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hl_r
        · simp only [List.length_cons, hlen_r]
        · simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_size_add_init (fun st : OBDDReorderStep n => st.obdd.size) _ s.obdd.size,
            List.length_cons, Nat.succ_mul, Nat.add_comm _ B]
          exact Nat.add_le_add (hF_size nextOrd) hsz_r
  obtain ⟨hpath, hchain_len⟩ := adjSwapChain_spec ord₁ ord₂
  let curPrev0 := prev ++ [step0.line]
  have hlast0 : curPrev0.getLast? = some ⟨ord₁, F ord₁⟩ := by
    simp [curPrev0, step0, OBDDReorderStep.line]
  obtain ⟨hv_w, hl_w, hlen_w, hsz_w⟩ := hwalk (adjSwapChain ord₁ ord₂) ord₁ curPrev0 hpath hlast0
  let tail := buildReorderSwapSteps F ord₁ (curPrev0.length - 1) (adjSwapChain ord₁ ord₂)
  let ext := step0 :: tail
  refine ⟨ext, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
  · simp only [ext, obddReorderStepsValid, Bool.and_eq_true]; exact ⟨hstep0_ok, hv_w⟩
  · simpa only [ext, curPrev0, List.map_cons, List.append_assoc, List.singleton_append] using hl_w
  · dsimp only [ext, tail, List.length_cons]; rw [hlen_w]; exact Nat.succ_le_succ hchain_len
  · simp only [ext, List.foldl_cons, Nat.zero_add]
    rw [foldl_size_add_init (fun st : OBDDReorderStep n => st.obdd.size) tail step0.obdd.size,
      Nat.succ_mul, Nat.add_comm _ B]
    exact Nat.add_le_add (hF_size ord₁)
      (Nat.le_trans hsz_w (Nat.mul_le_mul_right B hchain_len))

/-- Element lookup in `xs.flatMap f` when every mapped list `f x` has constant length `k`. -/
theorem getElem_flatMap_const_len {α β : Type} (f : α → List β) (k : Nat)
    (hk : ∀ x, (f x).length = k) :
    ∀ (xs : List α) (q r : Nat) (hq : q < xs.length) (hr : r < k),
      (let ys := xs.flatMap f; ys[q * k + r]?) =
        some (let fx := f xs[q]; fx[r]'(by rw [hk]; exact hr)) := by
  intro xs
  induction xs with
  | nil => intro _ _ hq; cases hq
  | cons x xs ih =>
      intro q r hq hr
      simp only [List.flatMap_cons]
      cases q with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by rw [hk]; exact hr),
            List.getElem?_eq_getElem (by rw [hk]; exact hr)]
      | succ q' =>
          have hq' : q' < xs.length := Nat.lt_of_succ_lt_succ hq
          have hlen : (f x).length ≤ (q' + 1) * k + r := by
            rw [hk, Nat.succ_mul]; omega
          rw [List.getElem?_append_right hlen, hk,
            show (q' + 1) * k + r - k = q' * k + r by rw [Nat.succ_mul]; omega]
          exact ih q' r hq' hr

/-- Length of a list is bounded by the `foldl` sum of any `≥ 1` weight function `f`. -/
theorem length_le_foldl_size {α : Type} (f : α → Nat) (xs : List α)
    (h1 : ∀ x ∈ xs, 1 ≤ f x) : xs.length ≤ xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.length_cons, List.foldl_cons, Nat.zero_add, foldl_size_add_init]
      have hx := h1 x List.mem_cons_self
      have hr := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      omega

/-- Append decomposition for `obddReorderStepsValid`. -/
theorem obddReorderStepsValid_append {N : Nat} (cnf : CNF N)
    (s₁ s₂ : List (OBDDReorderStep N)) (prev : List (OrderedOBDD N)) :
    obddReorderStepsValid cnf prev (s₁ ++ s₂) =
      (obddReorderStepsValid cnf prev s₁ &&
        obddReorderStepsValid cnf (prev ++ s₁.map OBDDReorderStep.line) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [obddReorderStepsValid]
  | cons s s₁ ih =>
      simp only [List.cons_append, List.map_cons, obddReorderStepsValid, ih, Bool.and_assoc]
      congr 2; simp [List.append_assoc]

/-- Embed a fixed-order `OBDDConjStep` under variable order `π` as an `OBDDReorderStep`
shifted by prefix line offset `off`. -/
def shiftConjToReorderStep {N : Nat} (π : Equiv.Perm (Fin N)) (off : Nat) :
    OBDDConjStep N → OBDDReorderStep N
  | .axiomClause c D => .axiomClause π c D
  | .conjImplies i j D => .conjImplies π (off + i) (off + j) D

/-- Line extracted from `shiftConjToReorderStep π off s` pairs `π` with `s.obdd`. -/
@[simp] theorem shiftConjToReorderStep_line {N : Nat} (π : Equiv.Perm (Fin N)) (off : Nat)
    (s : OBDDConjStep N) : (shiftConjToReorderStep π off s).line = ⟨π, s.obdd⟩ := by
  cases s <;> rfl

/-- Shifted `OBDDConjProof` steps embedded into `OBDDReorderStep` preserve step validity
after any prefix `prev₁` of ordered OBDD lines. -/
theorem obddReorderStepsValid_shiftConj {N : Nat} (π : Equiv.Perm (Fin N)) (cnf : CNF N)
    (ss : List (OBDDConjStep N)) (prev₁ : List (OrderedOBDD N)) (prev₂ : List (OBDD N))
    (hv : obddConjStepsValid π cnf prev₂ ss = true) :
    obddReorderStepsValid cnf (prev₁ ++ prev₂.map fun D => ⟨π, D⟩)
      (ss.map (shiftConjToReorderStep π prev₁.length)) = true := by
  induction ss generalizing prev₂ with
  | nil => rfl
  | cons s ss ih =>
      simp only [obddConjStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddReorderStepsValid, Bool.and_eq_true,
        shiftConjToReorderStep_line]
      refine ⟨?_, ?_⟩
      · cases s with
        | axiomClause c D => exact hv.1
        | conjImplies i j D =>
            dsimp only [shiftConjToReorderStep, OBDDConjStep.isValid,
              OBDDReorderStep.isValid] at hv ⊢
            rcases hi : prev₂[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev₂[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                have hi' : let xs := prev₁ ++ prev₂.map fun D => (⟨π, D⟩ : OrderedOBDD N)
                    xs[prev₁.length + i]? = some ⟨π, D₁⟩ := by
                  dsimp only; rw [List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left, List.getElem?_map, hi]; rfl
                have hj' : let xs := prev₁ ++ prev₂.map fun D => (⟨π, D⟩ : OrderedOBDD N)
                    xs[prev₁.length + j]? = some ⟨π, D₂⟩ := by
                  dsimp only; rw [List.getElem?_append_right (Nat.le_add_right _ _),
                    Nat.add_sub_cancel_left, List.getElem?_map, hj]; rfl
                rw [hi', hj']; simp [(permEqBool_iff π π).mpr rfl, hv.1]
      · have happ : (prev₁ ++ prev₂.map fun D => (⟨π, D⟩ : OrderedOBDD N)) ++ [⟨π, s.obdd⟩] =
            prev₁ ++ (prev₂ ++ [s.obdd]).map fun D => ⟨π, D⟩ := by simp [List.append_assoc]
        rw [happ]; exact ih (prev₂ ++ [s.obdd]) hv.2

private def pullbackNodesStep {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (acc : List (OBDDNode m)) (nd : OBDDNode N) : List (OBDDNode m) :=
  let nd' : OBDDNode m := match nd with
    | .falseSink => .falseSink
    | .trueSink => .trueSink
    | .branch w lo hi =>
        match invEmb? emb w with
        | some u => .branch u lo hi
        | none => acc.getD (if base w then hi else lo) .falseSink
  acc ++ [nd']

/-- Pull back an `OBDD N` along `(emb, base)` to an `OBDD m` of identical node count `D.size`. -/
def pullbackOBDD {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N) (D : OBDD N) : OBDD m :=
  { nodes := D.nodes.foldl (pullbackNodesStep emb base) [], root := D.root }

private theorem foldl_pullback_length {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (ns : List (OBDDNode N)) (acc : List (OBDDNode m)) :
    (ns.foldl (pullbackNodesStep emb base) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [List.foldl_cons, pullbackNodesStep] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem foldl_pullback_prefix {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (ns : List (OBDDNode N)) (acc : List (OBDDNode m)) {i : Nat} (hi : i < acc.length) :
    (ns.foldl (pullbackNodesStep emb base) acc).getD i .falseSink = acc.getD i .falseSink := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (pullbackNodesStep emb base acc nd).length := by
        dsimp only [pullbackNodesStep]; rw [List.length_append, List.length_singleton]; omega
      simp only [List.foldl_cons] at ih ⊢
      rw [ih _ hi']
      dsimp only [pullbackNodesStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- `pullbackOBDD` preserves exact syntactic size `D.size`. -/
@[simp] theorem pullbackOBDD_size {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (D : OBDD N) : (pullbackOBDD emb base D).size = D.size := by
  dsimp only [pullbackOBDD, OBDD.size]
  rw [foldl_pullback_length, List.length_nil, Nat.zero_add]

/-- `pullbackOBDD` maps `OBDD.falseConst N` to `OBDD.falseConst m`. -/
@[simp] theorem pullbackOBDD_falseConst {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N) :
    pullbackOBDD emb base (OBDD.falseConst N) = OBDD.falseConst m := rfl

private theorem pullbackOBDD_getD {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (D : OBDD N) {i : Nat} (hi : i < D.nodes.length)
    (hwf_i : (D.nodes.getD i .falseSink).wfAt i = true) :
    (pullbackOBDD emb base D).nodes.getD i .falseSink =
      match D.nodes.getD i .falseSink with
      | .falseSink => .falseSink
      | .trueSink => .trueSink
      | .branch w lo hi_c =>
          match invEmb? emb w with
          | some u => .branch u lo hi_c
          | none => (pullbackOBDD emb base D).nodes.getD (if base w then hi_c else lo) .falseSink := by
  have hsplit : D.nodes = D.nodes.take i ++ (D.nodes.getD i .falseSink :: D.nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i D.nodes).symm
    have hdrop : D.nodes.drop i = D.nodes[i] :: D.nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : D.nodes.getD i .falseSink = D.nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  let pre := D.nodes.take i
  let nd := D.nodes.getD i .falseSink
  let suf := D.nodes.drop (i + 1)
  have hpre_len : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let accPre := pre.foldl (pullbackNodesStep emb base) []
  have hacc_len : accPre.length = i := by
    rw [foldl_pullback_length, List.length_nil, Nat.zero_add, hpre_len]
  have hfull : (pullbackOBDD emb base D).nodes =
      suf.foldl (pullbackNodesStep emb base) (pullbackNodesStep emb base accPre nd) := by
    dsimp only [pullbackOBDD]; conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hi_lt : i < (pullbackNodesStep emb base accPre nd).length := by
    dsimp only [pullbackNodesStep]; rw [List.length_append, hacc_len, List.length_singleton]
    exact Nat.lt_succ_self i
  rw [hfull, foldl_pullback_prefix emb base suf _ hi_lt]
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
  · dsimp only [nd, pullbackNodesStep]; rw [hnd]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hacc_len),
      hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · dsimp only [nd, pullbackNodesStep]; rw [hnd]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hacc_len),
      hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [hnd] at hwf_i
    dsimp only [nd] at hfull ⊢
    rw [hnd] at hfull ⊢
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwf_i
    cases hinv : invEmb? emb w with
    | some u =>
        dsimp only [pullbackNodesStep]
        simp only [hinv, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_of_eq hacc_len),
          hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    | none =>
        have hlhs : (pullbackNodesStep emb base accPre (.branch w lo hi_c)).getD i .falseSink =
            accPre.getD (if base w then hi_c else lo) .falseSink := by
          dsimp only [pullbackNodesStep]
          simp only [hinv, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_of_eq hacc_len),
            hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hlhs]
        have hc : (if base w then hi_c else lo) < i := by
          cases base w <;> [exact hwf_i.1; exact hwf_i.2]
        have hc_acc : (if base w then hi_c else lo) < accPre.length := hacc_len.symm ▸ hc
        dsimp only
        have hc_step : (if base w then hi_c else lo) <
            (pullbackNodesStep emb base accPre (.branch w lo hi_c)).length := by
          dsimp only [pullbackNodesStep]; rw [List.length_append, List.length_singleton]; omega
        rw [foldl_pullback_prefix emb base suf _ hc_step]
        dsimp only [pullbackNodesStep]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hc_acc]

private def liftedNodeRank {m N : Nat} (π_big : Equiv.Perm (Fin N)) (emb : Fin m → Fin N) :
    OBDDNode m → Nat
  | .falseSink => N
  | .trueSink => N
  | .branch u _ _ => (π_big.symm (emb u)).val

/-- **Order Preservation & Evaluation of `pullbackOBDD`:** If `emb : Fin m → Fin N` strictly
reflects order from `π_big` to `π_small`, then `pullbackOBDD emb base D` is `π_small`-ordered
and evaluates to `evalOBDD D (liftAssign emb base x)` on every `x : Assignment m`. -/
theorem pullbackOBDD_spec {m N : Nat} {π_small : Equiv.Perm (Fin m)} {π_big : Equiv.Perm (Fin N)}
    (emb : Fin m → Fin N) (base : Assignment N)
    (hinj : Function.Injective emb)
    (hmono : ∀ u v : Fin m,
      (π_big.symm (emb u)).val < (π_big.symm (emb v)).val →
        (π_small.symm u).val < (π_small.symm v).val)
    {D : OBDD N} (hord : WellOrderedOBDD π_big D = true) :
    WellOrderedOBDD π_small (pullbackOBDD emb base D) = true ∧
    ∀ x : Assignment m, evalOBDD (pullbackOBDD emb base D) x = evalOBDD D (liftAssign emb base x) := by
  obtain ⟨hroot, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  have hlen : (pullbackOBDD emb base D).nodes.length = D.nodes.length :=
    pullbackOBDD_size emb base D
  have hinv : ∀ i : Nat, i < D.nodes.length →
      let nd' := (pullbackOBDD emb base D).nodes.getD i .falseSink
      nd'.orderedAt π_small (pullbackOBDD emb base D).nodes i = true ∧
      nodeRank π_big (D.nodes.getD i .falseSink) ≤ liftedNodeRank π_big emb nd' := by
    refine nat_strong_ind fun i ih hi => ?_
    dsimp only
    rw [pullbackOBDD_getD emb base D hi (hwf.2 i hi)]
    have ho := hnodes i hi
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
    · exact ⟨rfl, Nat.le_refl N⟩
    · exact ⟨rfl, Nat.le_refl N⟩
    · rw [hnd] at ho
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
      cases hinv_w : invEmb? emb w with
      | some u =>
          simp only [hinv_w]
          have hemb_u : emb u = w := invEmb?_some_imp hinv_w
          obtain ⟨_, hrk_lo⟩ := ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi)
          obtain ⟨_, hrk_hi⟩ := ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi)
          refine ⟨?_, ?_⟩
          · simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨⟨⟨ho.1.1.1, ho.1.1.2⟩, ?_⟩, ?_⟩
            · rcases hc : (pullbackOBDD emb base D).nodes.getD lo .falseSink with _ | _ | ⟨u', _, _⟩
              · exact (π_small.symm u).isLt
              · exact (π_small.symm u).isLt
              · rw [hc] at hrk_lo
                exact hmono u u' (hemb_u.symm ▸ Nat.lt_of_lt_of_le ho.1.2 hrk_lo)
            · rcases hc : (pullbackOBDD emb base D).nodes.getD hi_c .falseSink with _ | _ | ⟨u', _, _⟩
              · exact (π_small.symm u).isLt
              · exact (π_small.symm u).isLt
              · rw [hc] at hrk_hi
                exact hmono u u' (hemb_u.symm ▸ Nat.lt_of_lt_of_le ho.2 hrk_hi)
          · dsimp only [nodeRank, liftedNodeRank]
            rw [hemb_u]
      | none =>
          simp only [hinv_w]
          let c := if base w then hi_c else lo
          have hc_lt : c < i := by dsimp only [c]; cases base w <;> [exact ho.1.1.1; exact ho.1.1.2]
          have hc_rk : (π_big.symm w).val < nodeRank π_big (D.nodes.getD c .falseSink) := by
            dsimp only [c]; cases base w <;> [exact ho.1.2; exact ho.2]
          obtain ⟨ih_ord, ih_rk⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi)
          refine ⟨?_, Nat.le_of_lt (Nat.lt_of_lt_of_le hc_rk ih_rk)⟩
          rcases hc : (pullbackOBDD emb base D).nodes.getD c .falseSink with _ | _ | ⟨u', lo', hi'⟩
          · rfl
          · rfl
          · rw [hc] at ih_ord
            simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ih_ord ⊢
            exact ⟨⟨⟨Nat.lt_trans ih_ord.1.1.1 hc_lt, Nat.lt_trans ih_ord.1.1.2 hc_lt⟩,
              ih_ord.1.2⟩, ih_ord.2⟩
  have hord_sm : WellOrderedOBDD π_small (pullbackOBDD emb base D) = true :=
    wellOrderedOBDD_iff.mpr ⟨hlen.symm ▸ hroot, fun i hi => (hinv i (hlen ▸ hi)).1⟩
  refine ⟨hord_sm, fun x => ?_⟩
  have hwf_sm := (WellOrderedOBDD.wellFormed hord_sm).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf hwf_sm
  suffices hev : ∀ i : Nat, i < D.nodes.length →
      (evalOBDDNodes x (pullbackOBDD emb base D).nodes []).getD i false =
        (evalOBDDNodes (liftAssign emb base x) D.nodes []).getD i false from
    hev D.root hwf.1
  refine nat_strong_ind fun i ih hi => ?_
  have hi_sm : i < (pullbackOBDD emb base D).nodes.length := hlen.symm ▸ hi
  rw [evalOBDDNodes_getD_step x _ hi_sm (hwf_sm.2 i hi_sm),
    evalOBDDNodes_getD_step (liftAssign emb base x) D.nodes hi (hwf.2 i hi),
    pullbackOBDD_getD emb base D hi (hwf.2 i hi)]
  have hw := hwf.2 i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hw
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw
    cases hinv_w : invEmb? emb w with
    | some u =>
        simp only [hinv_w]
        have hlw : liftAssign emb base x w = x u := by dsimp only [liftAssign]; rw [hinv_w]
        dsimp only [OBDDNode.evalStep]
        rw [hlw, ih lo hw.1 (Nat.lt_trans hw.1 hi), ih hi_c hw.2 (Nat.lt_trans hw.2 hi)]
    | none =>
        simp only [hinv_w]
        have hlw : liftAssign emb base x w = base w := by dsimp only [liftAssign]; rw [hinv_w]
        let c := if base w then hi_c else lo
        have hc : c < i := by dsimp only [c]; cases base w <;> [exact hw.1; exact hw.2]
        have hc_sm : c < (pullbackOBDD emb base D).nodes.length := hlen.symm ▸ (Nat.lt_trans hc hi)
        change OBDDNode.evalStep x (evalOBDDNodes x (pullbackOBDD emb base D).nodes [])
          ((pullbackOBDD emb base D).nodes.getD c .falseSink) = _
        rw [← evalOBDDNodes_getD_step x _ hc_sm (hwf_sm.2 c hc_sm), ih c hc (Nat.lt_trans hc hi)]
        dsimp only [OBDDNode.evalStep, c]
        rw [hlw]
        cases base w <;> rfl

private def pullbackProjStep {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (mapClause : Clause N → Clause m) : OBDDProjStep N → OBDDProjStep m
  | .axiomClause C D => .axiomClause (mapClause C) (pullbackOBDD emb base D)
  | .conjImplies i j D => .conjImplies i j (pullbackOBDD emb base D)
  | .projImplies i _ D => .conjImplies i i (pullbackOBDD emb base D)

/-- **Size-Preserving Pullback of `OBDDProjProof` (`pullbackOBDDProjProof`):**
If `emb : Fin m → Fin N` strictly reflects order from `π_big` to `π_small` and `mapClause` maps
every clause `C ∈ cnf_big` to a clause `mapClause C ∈ cnf_small` semantically implying
`C ∘ liftAssign emb base`, then any `OBDDProjProof π_big cnf_big` pulls back to an
`OBDDProjProof π_small cnf_small` of **identical `totalSize`**. -/
def pullbackOBDDProjProof {m N : Nat} {π_small : Equiv.Perm (Fin m)} {π_big : Equiv.Perm (Fin N)}
    {cnf_small : CNF m} {cnf_big : CNF N}
    (emb : Fin m → Fin N) (base : Assignment N) (mapClause : Clause N → Clause m)
    (hinj : Function.Injective emb)
    (hmono : ∀ u v : Fin m,
      (π_big.symm (emb u)).val < (π_big.symm (emb v)).val →
        (π_small.symm u).val < (π_small.symm v).val)
    (hclause : ∀ C ∈ cnf_big, mapClause C ∈ cnf_small ∧
      ∀ x : Assignment m, (mapClause C).eval x = true → C.eval (liftAssign emb base x) = true)
    (P : OBDDProjProof π_big cnf_big) : OBDDProjProof π_small cnf_small where
  steps := P.steps.map (pullbackProjStep emb base mapClause)
  valid := by
    suffices h : ∀ (ss : List (OBDDProjStep N)) (prev : List (OBDD N)),
        (∀ D ∈ prev, WellOrderedOBDD π_big D = true) →
        obddProjStepsValid π_big cnf_big prev ss = true →
        obddProjStepsValid π_small cnf_small (prev.map (pullbackOBDD emb base))
          (ss.map (pullbackProjStep emb base mapClause)) = true from
      h P.steps [] (fun _ h => by cases h) P.valid
    intro ss
    induction ss with
    | nil => intro _ _ _; rfl
    | cons s ss ih =>
        intro prev hprev hv
        simp only [obddProjStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, obddProjStepsValid, Bool.and_eq_true]
        have hs_info : WellOrderedOBDD π_big s.obdd = true ∧
            (pullbackProjStep emb base mapClause s).isValid π_small cnf_small
              (prev.map (pullbackOBDD emb base)) = true ∧
            (pullbackProjStep emb base mapClause s).obdd = pullbackOBDD emb base s.obdd := by
          cases s with
          | axiomClause C D =>
              have hv1 := hv.1
              simp only [OBDDProjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv1
              obtain ⟨⟨hC, hD⟩, himp⟩ := hv1
              obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hD
              obtain ⟨hc_mem, hc_imp⟩ := hclause C hC
              refine ⟨hD, ?_, rfl⟩
              simp only [pullbackProjStep, OBDDProjStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨⟨hc_mem, hD_sm⟩, ?_⟩
              rw [(obddImplies_iff (wellOrdered_clauseOBDD π_small _) hD_sm).2]
              intro x hx
              rw [evalOBDD_clauseOBDD] at hx
              rw [hD_ev x]
              have hC_ev : evalOBDD (clauseOBDD π_big C) (liftAssign emb base x) = true := by
                rw [evalOBDD_clauseOBDD]; exact hc_imp x hx
              exact ((obddImplies_iff (wellOrdered_clauseOBDD π_big C) hD).2.mp himp) _ hC_ev
          | conjImplies i j D =>
              have hv1 := hv.1
              dsimp only [OBDDProjStep.isValid] at hv1
              rcases hi : prev[i]? with _ | D₁
              · rw [hi] at hv1; cases hv1
              · rcases hj : prev[j]? with _ | D₂
                · rw [hi, hj] at hv1; cases hv1
                · rw [hi, hj] at hv1
                  simp only [Bool.and_eq_true] at hv1
                  have hD₁ := hprev D₁ (List.mem_of_getElem? hi)
                  have hD₂ := hprev D₂ (List.mem_of_getElem? hj)
                  obtain ⟨hD₁_sm, hD₁_ev⟩ := pullbackOBDD_spec emb base hinj hmono hD₁
                  obtain ⟨hD₂_sm, hD₂_ev⟩ := pullbackOBDD_spec emb base hinj hmono hD₂
                  obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hv1.1
                  refine ⟨hv1.1, ?_, rfl⟩
                  dsimp only [pullbackProjStep, OBDDProjStep.isValid]
                  simp only [List.getElem?_map, hi, hj, Option.map_some, hD_sm, Bool.true_and]
                  rw [(obddImpliesPair_iff hD₁_sm hD₂_sm hD_sm).2]
                  intro x hx₁ hx₂
                  rw [hD₁_ev] at hx₁; rw [hD₂_ev] at hx₂; rw [hD_ev]
                  exact (obddImpliesPair_iff hD₁ hD₂ hv1.1).2.mp hv1.2 _ hx₁ hx₂
          | projImplies i v D =>
              have hv1 := hv.1
              dsimp only [OBDDProjStep.isValid] at hv1
              rcases hi : prev[i]? with _ | D₁
              · rw [hi] at hv1; cases hv1
              · rw [hi] at hv1
                simp only [Bool.and_eq_true] at hv1
                have hD₁ := hprev D₁ (List.mem_of_getElem? hi)
                obtain ⟨hD₁_sm, hD₁_ev⟩ := pullbackOBDD_spec emb base hinj hmono hD₁
                obtain ⟨hD_sm, hD_ev⟩ := pullbackOBDD_spec emb base hinj hmono hv1.1
                refine ⟨hv1.1, ?_, rfl⟩
                dsimp only [pullbackProjStep, OBDDProjStep.isValid]
                simp only [List.getElem?_map, hi, Option.map_some, hD_sm, Bool.true_and]
                rw [(obddImpliesPair_iff hD₁_sm hD₁_sm hD_sm).2]
                intro x hx₁ _
                rw [hD₁_ev] at hx₁; rw [hD_ev]
                have hex := evalOBDD_imp_obddExists hD₁ v hx₁
                exact ((obddImplies_iff (obddExists_spec hD₁ v).1 hv1.1).2.mp hv1.2) _ hex
        rw [hs_info.2.2, ← List.map_singleton (f := pullbackOBDD emb base), ← List.map_append]
        refine ⟨hs_info.2.1, ih (prev ++ [s.obdd]) (fun D hD => ?_) hv.2⟩
        rcases List.mem_append.mp hD with h | h
        · exact hprev D h
        · obtain rfl := List.mem_singleton.mp h; exact hs_info.1
  nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := by
    rw [List.getLast_map]
    have hobdd : (pullbackProjStep emb base mapClause (P.steps.getLast P.nonempty)).obdd =
        pullbackOBDD emb base (P.steps.getLast P.nonempty).obdd := by
      cases P.steps.getLast P.nonempty <;> rfl
    rw [hobdd, P.last_false, pullbackOBDD_falseConst]

/-- `pullbackOBDDProjProof` preserves exact `totalSize`. -/
@[simp] theorem pullbackOBDDProjProof_totalSize {m N : Nat}
    {π_small : Equiv.Perm (Fin m)} {π_big : Equiv.Perm (Fin N)}
    {cnf_small : CNF m} {cnf_big : CNF N}
    (emb : Fin m → Fin N) (base : Assignment N) (mapClause : Clause N → Clause m)
    (hinj : Function.Injective emb)
    (hmono : ∀ u v : Fin m,
      (π_big.symm (emb u)).val < (π_big.symm (emb v)).val →
        (π_small.symm u).val < (π_small.symm v).val)
    (hclause : ∀ C ∈ cnf_big, mapClause C ∈ cnf_small ∧
      ∀ x : Assignment m, (mapClause C).eval x = true → C.eval (liftAssign emb base x) = true)
    (P : OBDDProjProof π_big cnf_big) :
    (pullbackOBDDProjProof emb base mapClause hinj hmono hclause P).totalSize = P.totalSize := by
  dsimp only [OBDDProjProof.totalSize, pullbackOBDDProjProof]
  rw [foldl_size_map]
  congr 1; funext acc s; cases s <;> simp [pullbackProjStep, OBDDProjStep.obdd]

/-! ### Prefix-Suffix Rank Decomposition (`topTarget`) & Bryant's Cross-Section Theorem -/

private def topTargetStep {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat) (a : Assignment N)
    (acc : List Nat) (nd : OBDDNode N) : List Nat :=
  let u := acc.length
  let tgt := match nd with
    | .falseSink => u
    | .trueSink => u
    | .branch v lo hi =>
        if (π.symm v).val < K then acc.getD (if a v then hi else lo) 0 else u
  acc ++ [tgt]

/-- Bottom-up table mapping each node `i < D.size` to the first node index reached under `a`
whose `nodeRank π` is `≥ K`. -/
def topTargetTable {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat) (D : OBDD N)
    (a : Assignment N) : List Nat :=
  D.nodes.foldl (topTargetStep π K a) []

/-- Follow `a : Assignment N` through all branches of `D` with `π`-rank `< K`, returning the
index `< D.size` of the first node reached whose `nodeRank π` is `≥ K`. -/
def topTarget {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat) (D : OBDD N) (a : Assignment N) : Nat :=
  (topTargetTable π K D a).getD D.root 0

private theorem foldl_topTarget_length {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat)
    (a : Assignment N) (ns : List (OBDDNode N)) (acc : List Nat) :
    (ns.foldl (topTargetStep π K a) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [List.foldl_cons, topTargetStep] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem foldl_topTarget_prefix {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat)
    (a : Assignment N) (ns : List (OBDDNode N)) (acc : List Nat) {i : Nat} (hi : i < acc.length) :
    (ns.foldl (topTargetStep π K a) acc).getD i 0 = acc.getD i 0 := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (topTargetStep π K a acc nd).length := by
        dsimp only [topTargetStep]; rw [List.length_append, List.length_singleton]; omega
      simp only [List.foldl_cons] at ih ⊢
      rw [ih _ hi']
      dsimp only [topTargetStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem topTargetTable_getD {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat) (D : OBDD N)
    (a : Assignment N) {i : Nat} (hi : i < D.nodes.length)
    (hwf_i : (D.nodes.getD i .falseSink).wfAt i = true) :
    (topTargetTable π K D a).getD i 0 =
      match D.nodes.getD i .falseSink with
      | .falseSink => i
      | .trueSink => i
      | .branch v lo hi_c =>
          if (π.symm v).val < K then
            (topTargetTable π K D a).getD (if a v then hi_c else lo) 0
          else i := by
  have hsplit : D.nodes = D.nodes.take i ++ (D.nodes.getD i .falseSink :: D.nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i D.nodes).symm
    have hdrop : D.nodes.drop i = D.nodes[i] :: D.nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : D.nodes.getD i .falseSink = D.nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  let pre := D.nodes.take i
  let nd := D.nodes.getD i .falseSink
  let suf := D.nodes.drop (i + 1)
  have hpre_len : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let accPre := pre.foldl (topTargetStep π K a) []
  have hacc_len : accPre.length = i := by
    rw [foldl_topTarget_length, List.length_nil, Nat.zero_add, hpre_len]
  have hfull : topTargetTable π K D a =
      suf.foldl (topTargetStep π K a) (topTargetStep π K a accPre nd) := by
    dsimp only [topTargetTable]; conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hi_lt : i < (topTargetStep π K a accPre nd).length := by
    dsimp only [topTargetStep]; rw [List.length_append, hacc_len, List.length_singleton]
    exact Nat.lt_succ_self i
  rw [hfull, foldl_topTarget_prefix π K a suf _ hi_lt]
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · dsimp only [nd, topTargetStep]; rw [hnd]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hacc_len),
      hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · dsimp only [nd, topTargetStep]; rw [hnd]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hacc_len),
      hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [hnd] at hwf_i
    dsimp only [nd] at hfull ⊢
    rw [hnd] at hfull ⊢
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwf_i
    dcases hlt : (π.symm v).val < K
    · simp only [hlt, ↓reduceIte]
      have hlhs : (topTargetStep π K a accPre (.branch v lo hi_c)).getD i 0 =
          accPre.getD (if a v then hi_c else lo) 0 := by
        dsimp only [topTargetStep]
        simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_of_eq hacc_len),
          hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hlhs]
      have hc : (if a v then hi_c else lo) < i := by
        cases a v <;> [exact hwf_i.1; exact hwf_i.2]
      have hc_acc : (if a v then hi_c else lo) < accPre.length := hacc_len.symm ▸ hc
      have hc_step : (if a v then hi_c else lo) <
          (topTargetStep π K a accPre (.branch v lo hi_c)).length := by
        dsimp only [topTargetStep]; rw [List.length_append, List.length_singleton]; omega
      rw [foldl_topTarget_prefix π K a suf _ hc_step]
      dsimp only [topTargetStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hc_acc]
    · dsimp only [topTargetStep]
      simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_of_eq hacc_len),
        hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem evalOBDDNodes_congr_ge_rank {N : Nat} {π : Equiv.Perm (Fin N)} {D : OBDD N}
    (hord : WellOrderedOBDD π D = true) {r : Nat} {w₁ w₂ : Assignment N}
    (hag : ∀ v : Fin N, r ≤ (π.symm v).val → w₁ v = w₂ v) :
    ∀ i : Nat, i < D.nodes.length → r ≤ nodeRank π (D.nodes.getD i .falseSink) →
      (evalOBDDNodes w₁ D.nodes []).getD i false =
        (evalOBDDNodes w₂ D.nodes []).getD i false := by
  obtain ⟨_, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  refine nat_strong_ind fun i ih hi hrk => ?_
  rw [evalOBDDNodes_getD_step w₁ D.nodes hi (hwf.2 i hi),
    evalOBDDNodes_getD_step w₂ D.nodes hi (hwf.2 i hi)]
  have ho := hnodes i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at ho hrk
    dsimp only [nodeRank] at hrk
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    dsimp only [OBDDNode.evalStep]
    rw [hag v hrk,
      ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi) (Nat.le_of_lt (Nat.lt_of_le_of_lt hrk ho.1.2)),
      ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi) (Nat.le_of_lt (Nat.lt_of_le_of_lt hrk ho.2))]

private theorem topTargetTable_node_spec {N : Nat} {π : Equiv.Perm (Fin N)} (K : Nat)
    (hK : K ≤ N) {D : OBDD N} (hord : WellOrderedOBDD π D = true) (a : Assignment N) :
    ∀ i : Nat, i < D.nodes.length →
      let u := (topTargetTable π K D a).getD i 0
      u ≤ i ∧
      K ≤ nodeRank π (D.nodes.getD u .falseSink) ∧
      (∀ a' : Assignment N,
        (∀ v : Fin N, nodeRank π (D.nodes.getD i .falseSink) ≤ (π.symm v).val →
          (π.symm v).val < K → a v = a' v) →
        (topTargetTable π K D a').getD i 0 = u) ∧
      (∀ w b : Assignment N,
        (∀ v : Fin N, nodeRank π (D.nodes.getD i .falseSink) ≤ (π.symm v).val →
          (π.symm v).val < K → w v = a v) →
        (∀ v : Fin N, K ≤ (π.symm v).val → w v = b v) →
        (evalOBDDNodes w D.nodes []).getD i false =
          (evalOBDDNodes b D.nodes []).getD u false) := by
  obtain ⟨_, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  refine nat_strong_ind fun i ih hi => ?_
  dsimp only
  rw [topTargetTable_getD π K D a hi (hwf.2 i hi)]
  have ho := hnodes i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · refine ⟨Nat.le_refl i, by dsimp only; rw [hnd]; exact hK, fun a' _ => ?_, fun w b _ _ => ?_⟩
    · rw [topTargetTable_getD π K D a' hi (hwf.2 i hi), hnd]
    · rw [evalOBDDNodes_getD_step w D.nodes hi (hwf.2 i hi),
        evalOBDDNodes_getD_step b D.nodes hi (hwf.2 i hi), hnd]; rfl
  · refine ⟨Nat.le_refl i, by dsimp only; rw [hnd]; exact hK, fun a' _ => ?_, fun w b _ _ => ?_⟩
    · rw [topTargetTable_getD π K D a' hi (hwf.2 i hi), hnd]
    · rw [evalOBDDNodes_getD_step w D.nodes hi (hwf.2 i hi),
        evalOBDDNodes_getD_step b D.nodes hi (hwf.2 i hi), hnd]; rfl
  · rw [hnd] at ho
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    dcases hlt : (π.symm v).val < K
    · simp only [hlt, ↓reduceIte]
      let c := if a v then hi_c else lo
      have hc_lt : c < i := by dsimp only [c]; cases a v <;> [exact ho.1.1.1; exact ho.1.1.2]
      have hc_rk : (π.symm v).val < nodeRank π (D.nodes.getD c .falseSink) := by
        dsimp only [c]; cases a v <;> [exact ho.1.2; exact ho.2]
      obtain ⟨hle_c, hrk_c, hcong_c, hev_c⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi)
      refine ⟨Nat.le_trans hle_c (Nat.le_of_lt hc_lt), hrk_c, fun a' ha' => ?_, fun w b hw hb => ?_⟩
      · rw [topTargetTable_getD π K D a' hi (hwf.2 i hi), hnd]
        simp only [hlt, ↓reduceIte]
        have hav : a v = a' v := ha' v (Nat.le_refl _) hlt
        rw [← hav]
        exact hcong_c a' fun v' hv' hvK =>
          ha' v' (Nat.le_of_lt (Nat.lt_of_lt_of_le hc_rk hv')) hvK
      · rw [evalOBDDNodes_getD_step w D.nodes hi (hwf.2 i hi), hnd]
        dsimp only [OBDDNode.evalStep]
        have hwv : w v = a v := hw v (Nat.le_refl _) hlt
        rw [hwv]
        have heq_c := hev_c w b
          (fun v' hv' hvK => hw v' (Nat.le_of_lt (Nat.lt_of_lt_of_le hc_rk hv')) hvK) hb
        dsimp only [c] at heq_c
        cases hav : a v <;> (rw [hav] at heq_c; exact heq_c)
    · simp only [hlt, ↓reduceIte]
      have hge : K ≤ (π.symm v).val := Nat.le_of_not_lt hlt
      refine ⟨Nat.le_refl i, by rw [hnd]; exact hge, fun a' _ => ?_, fun w b _ hb => ?_⟩
      · rw [topTargetTable_getD π K D a' hi (hwf.2 i hi), hnd]; simp only [hlt, ↓reduceIte]
      · exact evalOBDDNodes_congr_ge_rank hord hb i hi (by rw [hnd]; exact hge)

/-- **Fundamental Prefix-Suffix Decomposition Lemma (`topTarget_spec`):**
For any `π`-ordered `D : OBDD N`, cut `K ≤ N`, and assignment `a : Assignment N`:
1. `topTarget π K D a < D.size` and `K ≤ nodeRank π (D.nodes.getD (topTarget π K D a) .falseSink)`;
2. `topTarget π K D a` depends only on variables `v` with `(π.symm v).val < K`;
3. For any `w, b : Assignment N` agreeing with `a` on `< K` and `b` on `≥ K`,
   `evalOBDD D w = (evalOBDDNodes b D.nodes []).getD (topTarget π K D a) false`. -/
theorem topTarget_spec {N : Nat} {π : Equiv.Perm (Fin N)} (K : Nat) (hK : K ≤ N)
    {D : OBDD N} (hord : WellOrderedOBDD π D = true) (a : Assignment N) :
    topTarget π K D a < D.size ∧
    K ≤ nodeRank π (D.nodes.getD (topTarget π K D a) .falseSink) ∧
    (∀ a' : Assignment N, (∀ v : Fin N, (π.symm v).val < K → a v = a' v) →
      topTarget π K D a' = topTarget π K D a) ∧
    (∀ w b : Assignment N,
      (∀ v : Fin N, (π.symm v).val < K → w v = a v) →
      (∀ v : Fin N, K ≤ (π.symm v).val → w v = b v) →
      evalOBDD D w = (evalOBDDNodes b D.nodes []).getD (topTarget π K D a) false) := by
  obtain ⟨hroot, _⟩ := wellOrderedOBDD_iff.mp hord
  obtain ⟨hle, hrk, hcong, hev⟩ := topTargetTable_node_spec K hK hord a D.root hroot
  exact ⟨Nat.lt_of_le_of_lt hle hroot, hrk,
    fun a' ha' => hcong a' (fun v _ hvK => ha' v hvK),
    fun w b hw hb => hev w b (fun v _ hvK => hw v hvK) hb⟩

/-- Splice prefix assignment `a` (on `π`-ranks `< K`) with suffix assignment `b` (on `π`-ranks `≥ K`). -/
def mergeByOrder {N : Nat} (π : Equiv.Perm (Fin N)) (K : Nat)
    (a b : Assignment N) : Assignment N :=
  fun v => if (π.symm v).val < K then a v else b v

/-- **Theorem 3A — Bryant's (1986) Exact Cross-Section / Subfunction Size Lower Bound:**
If `D` is any `π`-OBDD over `N` variables, `K ≤ N` is any cut position in `π`, and `a : Fin R → Assignment N`
is a family of `R` prefix assignments whose induced suffix subfunctions differ pairwise
(`∀ r₁ ≠ r₂, ∃ b, evalOBDD D (mergeByOrder π K (a r₁) b) ≠ evalOBDD D (mergeByOrder π K (a r₂) b)`),
then `R ≤ D.size`. -/
theorem obdd_size_ge_distinct_subfunctions {N R : Nat} (π : Equiv.Perm (Fin N))
    (K : Nat) (hK : K ≤ N) {D : OBDD N} (hord : WellOrderedOBDD π D = true)
    (a : Fin R → Assignment N)
    (hdist : ∀ r₁ r₂ : Fin R, r₁ ≠ r₂ →
      ∃ b : Assignment N,
        evalOBDD D (mergeByOrder π K (a r₁) b) ≠ evalOBDD D (mergeByOrder π K (a r₂) b)) :
    R ≤ D.size := by
  let f : Fin R → Fin D.size := fun r => ⟨topTarget π K D (a r), (topTarget_spec K hK hord (a r)).1⟩
  have hinj : Function.Injective f := by
    intro r₁ r₂ heq
    dcases hrr : r₁ = r₂
    · exact hrr
    · exfalso
      obtain ⟨b, hne⟩ := hdist r₁ r₂ hrr
      have ht_eq : topTarget π K D (a r₁) = topTarget π K D (a r₂) := congrArg Fin.val heq
      have hev₁ := (topTarget_spec K hK hord (a r₁)).2.2.2 (mergeByOrder π K (a r₁) b) b
        (fun v hv => by simp [mergeByOrder, hv])
        (fun v hv => by simp [mergeByOrder, Nat.not_lt.mpr hv])
      have hev₂ := (topTarget_spec K hK hord (a r₂)).2.2.2 (mergeByOrder π K (a r₂) b) b
        (fun v hv => by simp [mergeByOrder, hv])
        (fun v hv => by simp [mergeByOrder, Nat.not_lt.mpr hv])
      exact hne (hev₁.trans (ht_eq ▸ hev₂.symm))
  have hcard := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_fin] using hcard

/-! ## Section 2: Krajíček (2008) Feasible & Monotone Interpolation + `Clique–Coloring` Bound -/

/-- Anti-monotonicity hypothesis on `B`: every shared `z`-variable appears only negatively in `S.clausesB`. -/
def zNegOnlyInB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : Prop :=
  ∀ c ∈ S.clausesB, ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = false

/-- Every shared edge variable `z` appears only negatively in `clausesB` of `cliqueColoringSplitCNF n k`. -/
theorem cliqueColoringSplitCNF_zNegOnlyInB (n k : Nat) :
    zNegOnlyInB (cliqueColoringSplitCNF n k) := by
  intro c hc l hl hz
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hl
    dsimp only [isVarZ, splitVarY] at hz
    exact False.elim (( by omega : ¬ (k * n + n * (k - 1) ≤ k * n + (colorSlotVar n k u col).val))
      (of_decide_eq_true hz))
  · simp only [ccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    dcases huv : u = v
    · subst huv; simp at hmem
    · simp only [Ne, huv, not_false_eq_true, ↓reduceIte, List.mem_map] at hmem
      obtain ⟨col, _, rfl⟩ := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> rfl

/-- Split-order hypothesis (`A`-private before `B`-private): every private `X`-variable precedes
every private `Y`-variable in `π` (shared `Z`-variables may appear anywhere). -/
def XBeforeY (nA nB nZ : Nat) (π : Equiv.Perm (Fin (nA + nB + nZ))) : Prop :=
  ∀ (i : Fin nA) (j : Fin nB),
    (π.symm (splitVarX nA nB nZ i)).val < (π.symm (splitVarY nA nB nZ j)).val

/-- Stronger split-order hypothesis: every private `X`-variable precedes both `Y` and `Z` in `π`. -/
def XBeforeYZ (nA nB nZ : Nat) (π : Equiv.Perm (Fin (nA + nB + nZ))) : Prop :=
  XBeforeY nA nB nZ π ∧
  ∀ (i : Fin nA) (k : Fin nZ),
    (π.symm (splitVarX nA nB nZ i)).val < (π.symm (splitVarZ nA nB nZ k)).val

/-- The canonical identity order `Equiv.refl _` satisfies `XBeforeYZ` (and hence `XBeforeY`). -/
theorem xBeforeYZ_refl (nA nB nZ : Nat) :
    XBeforeYZ nA nB nZ (Equiv.refl (Fin (nA + nB + nZ))) := by
  refine ⟨fun i j => ?_, fun i k => ?_⟩
  · change i.val < nA + j.val; omega
  · change i.val < nA + nB + k.val; omega

/-- The canonical identity order `Equiv.refl _` satisfies `XBeforeY`. -/
theorem xBeforeY_refl (nA nB nZ : Nat) :
    XBeforeY nA nB nZ (Equiv.refl (Fin (nA + nB + nZ))) :=
  (xBeforeYZ_refl nA nB nZ).1

/-- Computable rank cut `xCutRank`: smallest rank strictly exceeding all `X`-variable ranks in `π`. -/
def xCutRank (nA nB nZ : Nat) (π : Equiv.Perm (Fin (nA + nB + nZ))) : Nat :=
  (List.finRange nA).foldl (fun m i => max m ((π.symm (splitVarX nA nB nZ i)).val + 1)) 0

private theorem xCutRank_spec (nA nB nZ : Nat) (π : Equiv.Perm (Fin (nA + nB + nZ))) :
    xCutRank nA nB nZ π ≤ nA + nB + nZ ∧
    (∀ i : Fin nA, (π.symm (splitVarX nA nB nZ i)).val < xCutRank nA nB nZ π) ∧
    (XBeforeY nA nB nZ π → ∀ j : Fin nB,
      xCutRank nA nB nZ π ≤ (π.symm (splitVarY nA nB nZ j)).val) ∧
    (XBeforeYZ nA nB nZ π → ∀ k : Fin nZ,
      xCutRank nA nB nZ π ≤ (π.symm (splitVarZ nA nB nZ k)).val) := by
  have hfold_ub : ∀ (is : List (Fin nA)) (acc B : Nat),
      acc ≤ B → (∀ i ∈ is, (π.symm (splitVarX nA nB nZ i)).val < B) →
      is.foldl (fun m i => max m ((π.symm (splitVarX nA nB nZ i)).val + 1)) acc ≤ B := by
    intro is; induction is with
    | nil => intro acc B hacc _; exact hacc
    | cons a is ih =>
        intro acc B hacc hall
        simp only [List.foldl_cons]
        refine ih _ B (Nat.max_le.mpr ⟨hacc, Nat.succ_le_of_lt (hall a List.mem_cons_self)⟩)
          fun i hi => hall i (List.mem_cons_of_mem _ hi)
  have hfold_lb : ∀ (is : List (Fin nA)) (acc : Nat),
      acc ≤ is.foldl (fun m i => max m ((π.symm (splitVarX nA nB nZ i)).val + 1)) acc ∧
      ∀ i ∈ is, (π.symm (splitVarX nA nB nZ i)).val <
        is.foldl (fun m i' => max m ((π.symm (splitVarX nA nB nZ i')).val + 1)) acc := by
    intro is; induction is with
    | nil => intro acc; exact ⟨Nat.le_refl acc, fun _ h => by cases h⟩
    | cons a is ih =>
        intro acc
        simp only [List.foldl_cons]
        obtain ⟨hm, hall⟩ := ih (max acc ((π.symm (splitVarX nA nB nZ a)).val + 1))
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) hm, fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hmem
        · exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)) hm
        · exact hall i hmem
  refine ⟨hfold_ub (List.finRange nA) 0 _ (Nat.zero_le _) (fun i _ => (π.symm _).isLt),
    fun i => (hfold_lb (List.finRange nA) 0).2 i (List.mem_finRange i),
    fun hXY j => hfold_ub (List.finRange nA) 0 _ (Nat.zero_le _) (fun i _ => hXY i j),
    fun hXYZ k => hfold_ub (List.finRange nA) 0 _ (Nat.zero_le _) (fun i _ => hXYZ.2 i k)⟩

private theorem splitVar_cases {nA nB nZ : Nat} (v : Fin (nA + nB + nZ)) :
    (∃ i : Fin nA, v = splitVarX nA nB nZ i) ∨
    (∃ j : Fin nB, v = splitVarY nA nB nZ j) ∨
    (∃ k : Fin nZ, v = splitVarZ nA nB nZ k) := by
  dcases hA : v.val < nA
  · exact Or.inl ⟨⟨v.val, hA⟩, Fin.ext rfl⟩
  · dcases hB : v.val < nA + nB
    · exact Or.inr (Or.inl ⟨⟨v.val - nA, by omega⟩, Fin.ext (by dsimp [splitVarY]; omega)⟩)
    · exact Or.inr (Or.inr ⟨⟨v.val - (nA + nB), by omega⟩, Fin.ext (by dsimp [splitVarZ]; omega)⟩)

private theorem evalB_antiMono_of_zNegOnlyInB {nA nB nZ : Nat} {S : SplitCNF nA nB nZ}
    (hneg : zNegOnlyInB S) (y : Assignment nB) {z z' : Assignment nZ}
    (hle : ∀ k : Fin nZ, z' k = true → z k = true) (hy : S.evalB y z = true) :
    S.evalB y z' = true := by
  dsimp only [SplitCNF.evalB] at hy ⊢
  rw [CNF.eval_eq_true_iff] at hy ⊢
  intro c hc
  have hB := S.onlyYZ c hc
  obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c _).mp (hy c hc)
  refine (Clause.eval_eq_true_iff c _).mpr ⟨l, hl, ?_⟩
  have hnx : isVarX nA nB nZ l.var = false := by
    have ha := List.all_eq_true.mp hB l hl
    simpa using ha
  rcases splitVar_cases l.var with ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨k, hk⟩
  · rw [hi] at hnx; dsimp only [isVarX, splitVarX] at hnx
    exact False.elim (by have := decide_eq_true i.isLt; rw [this] at hnx; cases hnx)
  · dsimp only [Lit.eval] at hlev ⊢
    rw [hj, splitAssign_varY] at hlev ⊢; exact hlev
  · have hz_b : isVarZ nA nB nZ l.var = true := by
      rw [hk]; dsimp only [isVarZ, splitVarZ]; exact decide_eq_true (by omega)
    have hsign := hneg c hc l hl hz_b
    dsimp only [Lit.eval] at hlev ⊢
    rw [hk, hsign, splitAssign_varZ] at hlev ⊢
    cases hzk' : z' k with
    | false => rfl
    | true =>
        have hzk := hle k hzk'
        rw [hzk] at hlev; cases hlev

private def zStepAllowed (exactZ zk b : Bool) : Bool :=
  if exactZ then b == zk else (!b || zk)

private def TopCompat {nA nB nZ : Nat} (exactZ : Bool)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (K : Nat) (z z' : Assignment nZ) : Prop :=
  (∀ k : Fin nZ, K ≤ (π.symm (splitVarZ nA nB nZ k)).val → z' k = z k) ∧
  (∀ k : Fin nZ, (π.symm (splitVarZ nA nB nZ k)).val < K →
    zStepAllowed exactZ (z k) (z' k) = true)

private theorem topCompat_refl {nA nB nZ : Nat} (exactZ : Bool)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (K : Nat) (z : Assignment nZ) :
    TopCompat exactZ π K z z :=
  ⟨fun _ _ => rfl, fun k _ => by dsimp only [zStepAllowed]; cases exactZ <;> cases z k <;> rfl⟩

private theorem topCompat_exact_eq {nA nB nZ : Nat}
    {π : Equiv.Perm (Fin (nA + nB + nZ))} {K : Nat} {z z' : Assignment nZ}
    (h : TopCompat true π K z z') : z' = z := by
  funext k
  dcases hlt : (π.symm (splitVarZ nA nB nZ k)).val < K
  · have hs := h.2 k hlt
    dsimp only [zStepAllowed] at hs
    exact beq_iff_eq.mp hs
  · exact h.1 k (Nat.le_of_not_lt hlt)

private theorem topCompat_le {nA nB nZ : Nat} {exactZ : Bool}
    {π : Equiv.Perm (Fin (nA + nB + nZ))} {K : Nat} {z z' : Assignment nZ}
    (h : TopCompat exactZ π K z z') (k : Fin nZ) (hk : z' k = true) : z k = true := by
  dcases hlt : (π.symm (splitVarZ nA nB nZ k)).val < K
  · have hs := h.2 k hlt
    dsimp only [zStepAllowed] at hs
    rw [hk] at hs
    cases exactZ <;> cases hzk : z k <;> rw [hzk] at hs <;> cases hs
  · rw [← h.1 k (Nat.le_of_not_lt hlt)]; exact hk

private structure CircuitOps (nZ : Nat) (W G : Type) where
  exactZ : Bool
  const : Bool → W
  mkOr : List G → W → W → List G × W
  mkAnd : List G → W → W → List G × W
  mkZBranch : List G → Fin nZ → W → W → List G × W
  mkZLitAnd : List G → Fin nZ → Bool → W → List G × W
  evalW : Assignment nZ → List G → W → Bool
  validW : Nat → W → Bool
  wfGs : List G → Prop

private def GsExtends {nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (gs₁ gs₂ : List G) : Prop :=
  gs₁.length ≤ gs₂.length ∧
  ops.wfGs gs₂ ∧
  ∀ w : W, ops.validW gs₁.length w = true →
    ops.validW gs₂.length w = true ∧
    ∀ z : Assignment nZ, ops.evalW z gs₂ w = ops.evalW z gs₁ w

private theorem GsExtends.refl {nZ : Nat} {W G : Type} {ops : CircuitOps nZ W G}
    {gs : List G} (hwf : ops.wfGs gs) : GsExtends ops gs gs :=
  ⟨Nat.le_refl _, hwf, fun _ hw => ⟨hw, fun _ => rfl⟩⟩

private theorem GsExtends.trans {nZ : Nat} {W G : Type} {ops : CircuitOps nZ W G}
    {gs₁ gs₂ gs₃ : List G} (h₁₂ : GsExtends ops gs₁ gs₂) (h₂₃ : GsExtends ops gs₂ gs₃) :
    GsExtends ops gs₁ gs₃ :=
  ⟨Nat.le_trans h₁₂.1 h₂₃.1, h₂₃.2.1, fun w hw =>
    let ⟨hw₂, hev₂⟩ := h₁₂.2.2 w hw
    let ⟨hw₃, hev₃⟩ := h₂₃.2.2 w hw₂
    ⟨hw₃, fun z => (hev₃ z).trans (hev₂ z)⟩⟩

private structure CircuitOpsLaws {nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G) : Prop where
  wfGs_nil : ops.wfGs []
  valid_const : ∀ (b : Bool) (n : Nat), ops.validW n (ops.const b) = true
  eval_const : ∀ (z : Assignment nZ) (gs : List G) (b : Bool), ops.evalW z gs (ops.const b) = b
  mkOr_spec : ∀ (gs : List G) (l r : W), ops.wfGs gs →
    ops.validW gs.length l = true → ops.validW gs.length r = true →
    let out := ops.mkOr gs l r
    GsExtends ops gs out.1 ∧ out.1.length ≤ gs.length + 1 ∧
    ops.validW out.1.length out.2 = true ∧
    ∀ z, ops.evalW z out.1 out.2 = (ops.evalW z gs l || ops.evalW z gs r)
  mkAnd_spec : ∀ (gs : List G) (l r : W), ops.wfGs gs →
    ops.validW gs.length l = true → ops.validW gs.length r = true →
    let out := ops.mkAnd gs l r
    GsExtends ops gs out.1 ∧ out.1.length ≤ gs.length + 1 ∧
    ops.validW out.1.length out.2 = true ∧
    ∀ z, ops.evalW z out.1 out.2 = (ops.evalW z gs l && ops.evalW z gs r)
  mkZBranch_spec : ∀ (gs : List G) (k : Fin nZ) (lo hi : W), ops.wfGs gs →
    ops.validW gs.length lo = true → ops.validW gs.length hi = true →
    let out := ops.mkZBranch gs k lo hi
    GsExtends ops gs out.1 ∧ out.1.length ≤ gs.length + 3 ∧
    ops.validW out.1.length out.2 = true ∧
    ∀ z, ops.evalW z out.1 out.2 =
      ((zStepAllowed ops.exactZ (z k) false && ops.evalW z gs lo) ||
       (zStepAllowed ops.exactZ (z k) true && ops.evalW z gs hi))
  mkZLitAnd_spec : ∀ (gs : List G) (k : Fin nZ) (sign : Bool) (w : W), ops.wfGs gs →
    ops.validW gs.length w = true →
    let out := ops.mkZLitAnd gs k sign w
    GsExtends ops gs out.1 ∧ out.1.length ≤ gs.length + 1 ∧
    ops.validW out.1.length out.2 = true ∧
    ∀ z, (ops.exactZ = true ∨ sign = true) →
      ops.evalW z out.1 out.2 = ((z k == sign) && ops.evalW z gs w)

private def genCircuitOps (nZ : Nat) : CircuitOps nZ (InterpWire nZ) (InterpGate nZ) where
  exactZ := true
  const := InterpWire.const
  mkOr gs l r := (gs ++ [.or l r], .gate gs.length)
  mkAnd gs l r := (gs ++ [.and l r], .gate gs.length)
  mkZBranch gs k lo hi :=
    let m := gs.length
    (gs ++ [.and (.lit k false) lo, .and (.lit k true) hi, .or (.gate m) (.gate (m + 1))],
      .gate (m + 2))
  mkZLitAnd gs k sign w := (gs ++ [.and (.lit k sign) w], .gate gs.length)
  evalW z gs w := w.eval z (evalInterpGates z gs [])
  validW n w := w.valid n
  wfGs gs := ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

private theorem gen_snoc_ext {nZ : Nat} {gs : List (InterpGate nZ)} (g : InterpGate nZ)
    (hwf : (genCircuitOps nZ).wfGs gs) (hg : g.valid gs.length = true) :
    GsExtends (genCircuitOps nZ) gs (gs ++ [g]) := by
  refine ⟨by simp, fun i hi => ?_, fun w hw => ⟨InterpWire.valid_mono (by simp) hw,
    fun z => InterpWire.eval_append z gs [g] hw⟩⟩
  rw [List.length_append, List.length_singleton] at hi
  dcases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf i hlt
  · have heq : i = gs.length := by omega
    subst heq; simp [hg]

private theorem genCircuitOps_laws (nZ : Nat) : CircuitOpsLaws (genCircuitOps nZ) where
  wfGs_nil := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  valid_const := fun _ _ => rfl
  eval_const := fun _ _ _ => rfl
  mkOr_spec gs l r hwf hl hr := by
    change l.valid gs.length = true at hl; change r.valid gs.length = true at hr
    have hg : (InterpGate.or l r).valid gs.length = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩
    refine ⟨gen_snoc_ext _ hwf hg, by simp [genCircuitOps],
      by simp [genCircuitOps, InterpWire.valid], fun z => ?_⟩
    dsimp only [genCircuitOps, InterpWire.eval]
    rw [evalInterpGates_snoc_getD]; rfl
  mkAnd_spec gs l r hwf hl hr := by
    change l.valid gs.length = true at hl; change r.valid gs.length = true at hr
    have hg : (InterpGate.and l r).valid gs.length = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩
    refine ⟨gen_snoc_ext _ hwf hg, by simp [genCircuitOps],
      by simp [genCircuitOps, InterpWire.valid], fun z => ?_⟩
    dsimp only [genCircuitOps, InterpWire.eval]
    rw [evalInterpGates_snoc_getD]; rfl
  mkZBranch_spec gs k lo hi hwf hlo hhi := by
    change lo.valid gs.length = true at hlo; change hi.valid gs.length = true at hhi
    let m := gs.length
    let g0 : InterpGate nZ := .and (.lit k false) lo
    let g1 : InterpGate nZ := .and (.lit k true) hi
    let g2 : InterpGate nZ := .or (.gate m) (.gate (m + 1))
    have e1 := gen_snoc_ext g0 hwf (by dsimp only [g0, InterpGate.valid, InterpWire.valid]; exact hlo)
    have hlen1 : (gs ++ [g0]).length = m + 1 := by simp [m]
    have hhi1 : hi.valid (m + 1) = true := InterpWire.valid_mono (Nat.le_succ m) hhi
    have e2 := gen_snoc_ext g1 e1.2.1 (by
      rw [hlen1]; dsimp only [g1, InterpGate.valid, InterpWire.valid]; exact hhi1)
    have hlen2 : ((gs ++ [g0]) ++ [g1]).length = m + 2 := by simp [m]
    have e3 := gen_snoc_ext g2 e2.2.1 (by
      rw [hlen2]; simp only [g2, InterpGate.valid, InterpWire.valid, Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩)
    have hassoc : ((gs ++ [g0]) ++ [g1]) ++ [g2] = gs ++ [g0, g1, g2] := by simp [List.append_assoc]
    have eall : GsExtends (genCircuitOps nZ) gs (gs ++ [g0, g1, g2]) :=
      hassoc ▸ GsExtends.trans e1 (GsExtends.trans e2 e3)
    refine ⟨eall, by simp [genCircuitOps],
      by simp only [genCircuitOps, InterpWire.valid, List.length_append, List.length_cons,
        List.length_nil]; exact decide_eq_true (by omega), fun z => ?_⟩
    change (evalInterpGates z (gs ++ [g0, g1, g2]) []).getD (m + 2) false = _
    rw [← hassoc, ← hlen2, evalInterpGates_snoc_getD]
    dsimp only [g2, InterpGate.eval]
    have hv0 : (@InterpWire.gate nZ m).eval z (evalInterpGates z ((gs ++ [g0]) ++ [g1]) []) =
        ((z k == false) && lo.eval z (evalInterpGates z gs [])) := by
      rw [InterpWire.eval_append z (gs ++ [g0]) [g1]
        (by rw [hlen1]; exact decide_eq_true (Nat.lt_succ_self m))]
      dsimp only [InterpWire.eval, m]; rw [evalInterpGates_snoc_getD]; rfl
    have hv1 : (@InterpWire.gate nZ (m + 1)).eval z (evalInterpGates z ((gs ++ [g0]) ++ [g1]) []) =
        ((z k == true) && hi.eval z (evalInterpGates z gs [])) := by
      dsimp only [InterpWire.eval]; rw [← hlen1, evalInterpGates_snoc_getD]
      dsimp only [g1, InterpGate.eval]
      rw [InterpWire.eval_append z gs [g0] hhi]; rfl
    rw [hv0, hv1]
    dsimp only [genCircuitOps, zStepAllowed]
    cases z k <;> simp
  mkZLitAnd_spec gs k sign w hwf hw := by
    change w.valid gs.length = true at hw
    have hg : (InterpGate.and (.lit k sign) w).valid gs.length = true := by
      dsimp only [InterpGate.valid, InterpWire.valid]; exact hw
    refine ⟨gen_snoc_ext _ hwf hg, by simp [genCircuitOps],
      by simp [genCircuitOps, InterpWire.valid], fun z _ => ?_⟩
    dsimp only [genCircuitOps, InterpWire.eval]
    rw [evalInterpGates_snoc_getD]; rfl

private def monoCircuitOps (nZ : Nat) : CircuitOps nZ (MonoWire nZ) (MonoGate nZ) where
  exactZ := false
  const := MonoWire.const
  mkOr gs l r := (gs ++ [.or l r], .gate gs.length)
  mkAnd gs l r := (gs ++ [.and l r], .gate gs.length)
  mkZBranch gs k lo hi :=
    let m := gs.length
    (gs ++ [.and (.var k) hi, .or lo (.gate m)], .gate (m + 1))
  mkZLitAnd gs k _ w := (gs ++ [.and (.var k) w], .gate gs.length)
  evalW z gs w := w.eval z (evalMonoGates z gs [])
  validW n w := w.valid n
  wfGs gs := ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

private theorem mono_snoc_ext {nZ : Nat} {gs : List (MonoGate nZ)} (g : MonoGate nZ)
    (hwf : (monoCircuitOps nZ).wfGs gs) (hg : g.valid gs.length = true) :
    GsExtends (monoCircuitOps nZ) gs (gs ++ [g]) := by
  refine ⟨by simp, fun i hi => ?_, fun w hw => ⟨MonoWire.valid_mono (by simp) hw,
    fun z => MonoWire.eval_append z gs [g] hw⟩⟩
  rw [List.length_append, List.length_singleton] at hi
  dcases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf i hlt
  · have heq : i = gs.length := by omega
    subst heq; simp [hg]

private theorem monoCircuitOps_laws (nZ : Nat) : CircuitOpsLaws (monoCircuitOps nZ) where
  wfGs_nil := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
  valid_const := fun _ _ => rfl
  eval_const := fun _ _ _ => rfl
  mkOr_spec gs l r hwf hl hr := by
    change l.valid gs.length = true at hl; change r.valid gs.length = true at hr
    have hg : (MonoGate.or l r).valid gs.length = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩
    refine ⟨mono_snoc_ext _ hwf hg, by simp [monoCircuitOps],
      by simp [monoCircuitOps, MonoWire.valid], fun z => ?_⟩
    dsimp only [monoCircuitOps, MonoWire.eval]
    rw [evalMonoGates_snoc_getD]; rfl
  mkAnd_spec gs l r hwf hl hr := by
    change l.valid gs.length = true at hl; change r.valid gs.length = true at hr
    have hg : (MonoGate.and l r).valid gs.length = true := Bool.and_eq_true_iff.mpr ⟨hl, hr⟩
    refine ⟨mono_snoc_ext _ hwf hg, by simp [monoCircuitOps],
      by simp [monoCircuitOps, MonoWire.valid], fun z => ?_⟩
    dsimp only [monoCircuitOps, MonoWire.eval]
    rw [evalMonoGates_snoc_getD]; rfl
  mkZBranch_spec gs k lo hi hwf hlo hhi := by
    change lo.valid gs.length = true at hlo; change hi.valid gs.length = true at hhi
    let m := gs.length
    let g0 : MonoGate nZ := .and (.var k) hi
    let g1 : MonoGate nZ := .or lo (.gate m)
    have e1 := mono_snoc_ext g0 hwf (by dsimp only [g0, MonoGate.valid, MonoWire.valid]; exact hhi)
    have hlen1 : (gs ++ [g0]).length = m + 1 := by simp [m]
    have e2 := mono_snoc_ext g1 e1.2.1 (by
      rw [hlen1]; simp only [g1, MonoGate.valid, Bool.and_eq_true]
      exact ⟨MonoWire.valid_mono (Nat.le_succ m) hlo, decide_eq_true (Nat.lt_succ_self m)⟩)
    have hassoc : (gs ++ [g0]) ++ [g1] = gs ++ [g0, g1] := by simp [List.append_assoc]
    have eall : GsExtends (monoCircuitOps nZ) gs (gs ++ [g0, g1]) :=
      hassoc ▸ GsExtends.trans e1 e2
    refine ⟨eall, by simp [monoCircuitOps],
      by simp only [monoCircuitOps, MonoWire.valid, List.length_append, List.length_cons,
        List.length_nil]; exact decide_eq_true (by omega), fun z => ?_⟩
    change (evalMonoGates z (gs ++ [g0, g1]) []).getD (m + 1) false = _
    rw [← hassoc, ← hlen1, evalMonoGates_snoc_getD]
    dsimp only [g1, MonoGate.eval]
    rw [MonoWire.eval_append z gs [g0] hlo]
    have hv0 : (@MonoWire.gate nZ m).eval z (evalMonoGates z (gs ++ [g0]) []) =
        (z k && hi.eval z (evalMonoGates z gs [])) := by
      dsimp only [MonoWire.eval, m]; rw [evalMonoGates_snoc_getD]; rfl
    rw [hv0]
    dsimp only [monoCircuitOps, zStepAllowed]
    cases z k <;> simp
  mkZLitAnd_spec gs k sign w hwf hw := by
    change w.valid gs.length = true at hw
    have hg : (MonoGate.and (.var k) w).valid gs.length = true := by
      dsimp only [MonoGate.valid, MonoWire.valid]; exact hw
    refine ⟨mono_snoc_ext _ hwf hg, by simp [monoCircuitOps],
      by simp [monoCircuitOps, MonoWire.valid], fun z hs => ?_⟩
    rcases hs with hex | rfl
    · cases hex
    · dsimp only [monoCircuitOps, MonoWire.eval]
      rw [evalMonoGates_snoc_getD]
      dsimp only [MonoGate.eval, MonoWire.eval]; simp

private abbrev TripleKey (S₁ S₂ S₃ : Nat) := Fin S₁ × Fin S₂ × Fin S₃

private def stepNodeAt {N : Nat} (D : OBDD N) (w : Fin N) (S : Nat) (v : Fin S) :
    Fin S × Fin S :=
  match D.nodes.getD v.val .falseSink with
  | .branch w' lo hi =>
      if w' = w then
        if hlo : lo < S then
          if hhi : hi < S then (⟨lo, hlo⟩, ⟨hi, hhi⟩) else (v, v)
        else (v, v)
      else (v, v)
  | _ => (v, v)

private def tripleCombineStep {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ))
    (wVar : Fin (nA + nB + nZ)) (gs2 : List G) (wLo wHi : W) : List G × W :=
  if hX : wVar.val < nA then
    let iX : Fin nA := ⟨wVar.val, hX⟩
    match xFilter with
    | some (i₀, s₀) =>
        if iX = i₀ then (gs2, if s₀ then wHi else wLo)
        else ops.mkOr gs2 wLo wHi
    | none => ops.mkOr gs2 wLo wHi
  else if _hY : wVar.val < nA + nB then
    (gs2, ops.const false)
  else
    let kZ : Fin nZ := ⟨wVar.val - (nA + nB), by omega⟩
    if zForce == some kZ then
      ops.mkZLitAnd gs2 kZ true wHi
    else
      ops.mkZBranch gs2 kZ wLo wHi

private def buildTripleMemo {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (K : Nat)
    (D₁ D₂ D₃ : OBDD (nA + nB + nZ)) (W₁ W₂ : List W)
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ)) (u : Nat) :
    Nat → TripleKey D₁.size D₂.size D₃.size →
    (List G × List (TripleKey D₁.size D₂.size D₃.size × W)) →
    (List G × List (TripleKey D₁.size D₂.size D₃.size × W)) × W
  | 0, key, (gs, memo) =>
      match memo.find? (fun p => decide (p.1 = key)) with
      | some (_, w) => ((gs, memo), w)
      | none =>
          let (v₁, v₂, v₃) := key
          let r₁ := nodeRank π (D₁.nodes.getD v₁.val .falseSink)
          let r₂ := nodeRank π (D₂.nodes.getD v₂.val .falseSink)
          let r₃ := nodeRank π (D₃.nodes.getD v₃.val .falseSink)
          let r := min r₁ (min r₂ r₃)
          if r < K then
            ((gs, memo), ops.const false)
          else
            let out :=
              if v₃.val = u then
                ops.mkAnd gs (W₁.getD v₁.val (ops.const false)) (W₂.getD v₂.val (ops.const false))
              else
                (gs, ops.const false)
            ((out.1, (key, out.2) :: memo), out.2)
  | fuel' + 1, key, (gs, memo) =>
      match memo.find? (fun p => decide (p.1 = key)) with
      | some (_, w) => ((gs, memo), w)
      | none =>
          let (v₁, v₂, v₃) := key
          let r₁ := nodeRank π (D₁.nodes.getD v₁.val .falseSink)
          let r₂ := nodeRank π (D₂.nodes.getD v₂.val .falseSink)
          let r₃ := nodeRank π (D₃.nodes.getD v₃.val .falseSink)
          let r := min r₁ (min r₂ r₃)
          if hr : r < K then
            if hrN : r < nA + nB + nZ then
              let wVar := π ⟨r, hrN⟩
              let s1 := stepNodeAt D₁ wVar D₁.size v₁
              let s2 := stepNodeAt D₂ wVar D₂.size v₂
              let s3 := stepNodeAt D₃ wVar D₃.size v₃
              let st1 :=
                buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u fuel'
                  (s1.1, s2.1, s3.1) (gs, memo)
              let st2 :=
                buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u fuel'
                  (s1.2, s2.2, s3.2) st1.1
              let out := tripleCombineStep ops xFilter zForce wVar st2.1.1 st1.2 st2.2
              ((out.1, (key, out.2) :: st2.1.2), out.2)
            else
              ((gs, memo), ops.const false)
          else
            let out :=
              if v₃.val = u then
                ops.mkAnd gs (W₁.getD v₁.val (ops.const false)) (W₂.getD v₂.val (ops.const false))
              else
                (gs, ops.const false)
            ((out.1, (key, out.2) :: memo), out.2)

private def XAllowed {nA : Nat} (xFilter : Option (Fin nA × Bool)) (x : Assignment nA) : Prop :=
  match xFilter with
  | none => True
  | some (i₀, s₀) => x i₀ = s₀

private def TripleNodeSpec {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (K : Nat)
    (D₁ D₂ D₃ : OBDD (nA + nB + nZ)) (W₁ W₂ : List W)
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ)) (u : Nat)
    (gs_in : List G) (key : TripleKey D₁.size D₂.size D₃.size)
    (gs : List G) (w : W) : Prop :=
  let (v₁, v₂, v₃) := key
  ∀ z : Assignment nZ, (∀ k₀, zForce = some k₀ → z k₀ = true) →
    ((∀ x : Assignment nA, XAllowed xFilter x →
        let a := splitAssign x (fun _ => false) z
        ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁ a).getD v₁.val 0) (ops.const false)) = true →
        ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂ a).getD v₂.val 0) (ops.const false)) = true →
        (topTargetTable π K D₃ a).getD v₃.val 0 = u →
        ops.evalW z gs w = true) ∧
     (ops.evalW z gs w = true →
        ∃ (x' : Assignment nA) (z' : Assignment nZ),
          XAllowed xFilter x' ∧
          (∀ k₀, zForce = some k₀ → z' k₀ = true) ∧
          TopCompat ops.exactZ π K z z' ∧
          let a' := splitAssign x' (fun _ => false) z'
          ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁ a').getD v₁.val 0) (ops.const false)) = true ∧
          ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂ a').getD v₂.val 0) (ops.const false)) = true ∧
          (topTargetTable π K D₃ a').getD v₃.val 0 = u))

private theorem stepNodeAt_spec {N : Nat} {π : Equiv.Perm (Fin N)} {D : OBDD N}
    (hord : WellOrderedOBDD π D = true) {r K : Nat} (hrN : r < N) (hrK : r < K)
    (v : Fin D.size) (hr_le : r ≤ nodeRank π (D.nodes.getD v.val .falseSink)) :
    let wVar := π ⟨r, hrN⟩
    let p := stepNodeAt D wVar D.size v
    (p.1.val ≤ v.val ∧ p.2.val ≤ v.val) ∧
    (nodeRank π (D.nodes.getD v.val .falseSink) = r → p.1.val < v.val ∧ p.2.val < v.val) ∧
    r < nodeRank π (D.nodes.getD p.1.val .falseSink) ∧
    r < nodeRank π (D.nodes.getD p.2.val .falseSink) ∧
    (∀ a : Assignment N,
      (topTargetTable π K D a).getD v.val 0 =
        (topTargetTable π K D a).getD (if a wVar then p.2.val else p.1.val) 0) := by
  obtain ⟨_, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  have hv_lt : v.val < D.nodes.length := v.isLt
  have ho := hnodes v.val hv_lt
  dsimp only
  dsimp only [stepNodeAt]
  rcases hnd : D.nodes.getD v.val .falseSink with _ | _ | ⟨w', lo_c, hi_c⟩
  · refine ⟨⟨Nat.le_refl _, Nat.le_refl _⟩,
      fun heq => False.elim (by dsimp [nodeRank] at heq; omega),
      by dsimp only; rw [hnd]; exact hrN,
      by dsimp only; rw [hnd]; exact hrN,
      fun a => by cases a (π ⟨r, hrN⟩) <;> rfl⟩
  · refine ⟨⟨Nat.le_refl _, Nat.le_refl _⟩,
      fun heq => False.elim (by dsimp [nodeRank] at heq; omega),
      by dsimp only; rw [hnd]; exact hrN,
      by dsimp only; rw [hnd]; exact hrN,
      fun a => by cases a (π ⟨r, hrN⟩) <;> rfl⟩
  · rw [hnd] at ho hr_le
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    dsimp only [nodeRank] at hr_le ⊢
    dcases hww : w' = π ⟨r, hrN⟩
    · have hlo_s : lo_c < D.size := Nat.lt_trans ho.1.1.1 hv_lt
      have hhi_s : hi_c < D.size := Nat.lt_trans ho.1.1.2 hv_lt
      simp only [hww, hlo_s, hhi_s, ↓reduceIte, ↓reduceDIte]
      have hr_eq : (π.symm (π ⟨r, hrN⟩)).val = r := by simp
      rw [hww, hr_eq] at ho
      refine ⟨⟨Nat.le_of_lt ho.1.1.1, Nat.le_of_lt ho.1.1.2⟩,
        fun _ => ⟨ho.1.1.1, ho.1.1.2⟩, ho.1.2, ho.2, fun a => ?_⟩
      rw [topTargetTable_getD π K D a hv_lt (hwf.2 v.val hv_lt), hnd]
      simp only [hww, hr_eq, hrK, ↓reduceIte]
    · simp only [hww, ↓reduceIte]
      have hne_rk : (π.symm w').val ≠ r := fun heq => hww (by
        have hf : π.symm w' = ⟨r, hrN⟩ := Fin.ext heq
        simpa using congrArg π hf)
      have hgt : r < (π.symm w').val := by omega
      refine ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, fun heq => False.elim (hne_rk heq), ?_, ?_,
        fun a => by cases a (π ⟨r, hrN⟩) <;> rfl⟩
      · rw [hnd]; exact hgt
      · rw [hnd]; exact hgt

private theorem topTargetTable_congr_ne_rank {N : Nat} {π : Equiv.Perm (Fin N)} {K : Nat}
    (hK : K ≤ N) {D : OBDD N} (hord : WellOrderedOBDD π D = true)
    {r : Nat} (hrN : r < N) (c : Fin D.size)
    (hgt : r < nodeRank π (D.nodes.getD c.val .falseSink))
    {a₁ a₂ : Assignment N} (hne : ∀ v : Fin N, v ≠ π ⟨r, hrN⟩ → a₁ v = a₂ v) :
    (topTargetTable π K D a₁).getD c.val 0 = (topTargetTable π K D a₂).getD c.val 0 :=
  ((topTargetTable_node_spec K hK hord a₁ c.val c.isLt).2.2.1 a₂ fun v hv _ =>
    hne v fun heq => by
      have hvr : (π.symm v).val = r := by rw [heq]; simp
      omega).symm

private theorem tripleCombineStep_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    {D₁ D₂ D₃ : OBDD (nA + nB + nZ)}
    (hord₁ : WellOrderedOBDD π D₁ = true)
    (hord₂ : WellOrderedOBDD π D₂ = true)
    (hord₃ : WellOrderedOBDD π D₃ = true)
    {gs_in : List G} {W₁ W₂ : List W}
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ)) (u : Nat)
    (v₁ : Fin D₁.size) (v₂ : Fin D₂.size) (v₃ : Fin D₃.size)
    {r : Nat} (hr : r < xCutRank nA nB nZ π)
    (hr1_le : r ≤ nodeRank π (D₁.nodes.getD v₁.val .falseSink))
    (hr2_le : r ≤ nodeRank π (D₂.nodes.getD v₂.val .falseSink))
    (hr3_le : r ≤ nodeRank π (D₃.nodes.getD v₃.val .falseSink))
    (gs2 : List G) (wLo wHi : W)
    (hwf2 : ops.wfGs gs2)
    (hvalLo : ops.validW gs2.length wLo = true)
    (hvalHi : ops.validW gs2.length wHi = true)
    (hspLo : TripleNodeSpec ops π (xCutRank nA nB nZ π) D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
      ((stepNodeAt D₁ (π ⟨r, Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1⟩) D₁.size v₁).1,
       (stepNodeAt D₂ (π ⟨r, Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1⟩) D₂.size v₂).1,
       (stepNodeAt D₃ (π ⟨r, Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1⟩) D₃.size v₃).1)
      gs2 wLo)
    (hspHi : TripleNodeSpec ops π (xCutRank nA nB nZ π) D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
      ((stepNodeAt D₁ (π ⟨r, Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1⟩) D₁.size v₁).2,
       (stepNodeAt D₂ (π ⟨r, Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1⟩) D₂.size v₂).2,
       (stepNodeAt D₃ (π ⟨r, Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1⟩) D₃.size v₃).2)
      gs2 wHi) :
    let K := xCutRank nA nB nZ π
    let hrN := Nat.lt_of_lt_of_le hr (xCutRank_spec nA nB nZ π).1
    let out := tripleCombineStep ops xFilter zForce (π ⟨r, hrN⟩) gs2 wLo wHi
    GsExtends ops gs2 out.1 ∧
    out.1.length ≤ gs2.length + 3 ∧
    ops.validW out.1.length out.2 = true ∧
    TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
      (v₁, v₂, v₃) out.1 out.2 := by
  intro K hrN out
  dsimp only [out]
  obtain ⟨hK_le, _, hY_ge, _⟩ := xCutRank_spec nA nB nZ π
  have hw_rk_raw : (π.symm (π ⟨r, hrN⟩)).val = r := by simp
  have hs1 := stepNodeAt_spec hord₁ hrN hr v₁ hr1_le
  have hs2 := stepNodeAt_spec hord₂ hrN hr v₂ hr2_le
  have hs3 := stepNodeAt_spec hord₃ hrN hr v₃ hr3_le
  dsimp only at hs1 hs2 hs3
  set wVar := π ⟨r, hrN⟩
  have hw_rk : (π.symm wVar).val = r := hw_rk_raw
  let lo₁ := (stepNodeAt D₁ wVar D₁.size v₁).1
  let hi₁ := (stepNodeAt D₁ wVar D₁.size v₁).2
  let lo₂ := (stepNodeAt D₂ wVar D₂.size v₂).1
  let hi₂ := (stepNodeAt D₂ wVar D₂.size v₂).2
  let lo₃ := (stepNodeAt D₃ wVar D₃.size v₃).1
  let hi₃ := (stepNodeAt D₃ wVar D₃.size v₃).2
  have hstep_fwd : ∀ (x : Assignment nA) (z : Assignment nZ),
      (∀ k₀, zForce = some k₀ → z k₀ = true) →
      XAllowed xFilter x →
      ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁
        (splitAssign x (fun (_ : Fin nB) => false) z)).getD v₁.val 0)
        (ops.const false)) = true →
      ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂
        (splitAssign x (fun (_ : Fin nB) => false) z)).getD v₂.val 0)
        (ops.const false)) = true →
      (topTargetTable π K D₃ (splitAssign x (fun (_ : Fin nB) => false) z)).getD v₃.val 0 = u →
      (if splitAssign x (fun (_ : Fin nB) => false) z wVar
        then ops.evalW z gs2 wHi else ops.evalW z gs2 wLo) = true := by
    intro x z hzf hx h1 h2 h3
    let a := splitAssign x (fun (_ : Fin nB) => false) z
    rw [hs1.2.2.2.2 a] at h1
    rw [hs2.2.2.2.2 a] at h2
    rw [hs3.2.2.2.2 a] at h3
    cases haw : a wVar with
    | false =>
        rw [haw] at h1 h2 h3; dsimp only [a] at haw; rw [haw]
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 h3 ⊢
        exact (hspLo z hzf).1 x hx h1 h2 h3
    | true =>
        rw [haw] at h1 h2 h3; dsimp only [a] at haw; rw [haw]
        simp only [↓reduceIte] at h1 h2 h3 ⊢
        exact (hspHi z hzf).1 x hx h1 h2 h3
  dsimp only [tripleCombineStep]
  dcases hX : wVar.val < nA
  · simp only [hX, ↓reduceDIte]
    let iX : Fin nA := ⟨wVar.val, hX⟩
    have hw_eqX : wVar = splitVarX nA nB nZ iX := Fin.ext rfl
    have hbackX : ∀ (z : Assignment nZ) (hzf : ∀ k₀, zForce = some k₀ → z k₀ = true)
        (b : Bool) (hxf : ∀ i₀ s₀, xFilter = some (i₀, s₀) → iX = i₀ → b = s₀)
        (hbranch : (if b then ops.evalW z gs2 wHi else ops.evalW z gs2 wLo) = true),
        ∃ (x'' : Assignment nA) (z' : Assignment nZ),
          XAllowed xFilter x'' ∧
          (∀ k₀, zForce = some k₀ → z' k₀ = true) ∧
          TopCompat ops.exactZ π K z z' ∧
          let a'' := splitAssign x'' (fun _ => false) z'
          ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁ a'').getD v₁.val 0)
            (ops.const false)) = true ∧
          ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂ a'').getD v₂.val 0)
            (ops.const false)) = true ∧
          (topTargetTable π K D₃ a'').getD v₃.val 0 = u := by
      intro z hzf b hxf hbranch
      have hchild : ∃ (x' : Assignment nA) (z' : Assignment nZ),
          XAllowed xFilter x' ∧ (∀ k₀, zForce = some k₀ → z' k₀ = true) ∧
          TopCompat ops.exactZ π K z z' ∧
          let a' := splitAssign x' (fun _ => false) z'
          let c₁ := if b then hi₁ else lo₁
          let c₂ := if b then hi₂ else lo₂
          let c₃ := if b then hi₃ else lo₃
          ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁ a').getD c₁.val 0)
            (ops.const false)) = true ∧
          ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂ a').getD c₂.val 0)
            (ops.const false)) = true ∧
          (topTargetTable π K D₃ a').getD c₃.val 0 = u := by
        cases b with
        | false => exact (hspLo z hzf).2 hbranch
        | true => exact (hspHi z hzf).2 hbranch
      obtain ⟨x', z', hx', hzf', htc, hc1, hc2, hc3⟩ := hchild
      let x'' := Function.update x' iX b
      have hx'' : XAllowed xFilter x'' := by
        cases hxf_c : xFilter with
        | none => trivial
        | some p =>
            rcases p with ⟨i₀, s₀⟩
            dsimp only [XAllowed, x'']
            dcases hii : iX = i₀
            · subst hii; simp [Function.update, hxf iX s₀ hxf_c rfl]
            · have hne : i₀ ≠ iX := fun h => hii h.symm
              rw [Function.update_of_ne hne]; rw [hxf_c] at hx'; exact hx'
      let a'' := splitAssign x'' (fun (_ : Fin nB) => false) z'
      let a' := splitAssign x' (fun (_ : Fin nB) => false) z'
      have ha_ne : ∀ v : Fin (nA + nB + nZ), v ≠ wVar → a'' v = a' v := by
        intro v hne
        dsimp only [a'', a', splitAssign]
        dcases hvA : v.val < nA
        · simp only [hvA, ↓reduceDIte]
          have hne_i : (⟨v.val, hvA⟩ : Fin nA) ≠ iX := fun heq =>
            hne (by have hv := congrArg Fin.val heq; exact Fin.ext hv)
          exact Function.update_of_ne hne_i b x'
        · simp only [hvA, ↓reduceDIte]
      have haw'' : a'' wVar = b := by
        rw [hw_eqX]; dsimp only [a'']; rw [splitAssign_varX]; simp [x'']
      have hrk_c1 : r < nodeRank π (D₁.nodes.getD (if b then hi₁ else lo₁).val .falseSink) := by
        cases b <;> [exact hs1.2.2.1; exact hs1.2.2.2.1]
      have hrk_c2 : r < nodeRank π (D₂.nodes.getD (if b then hi₂ else lo₂).val .falseSink) := by
        cases b <;> [exact hs2.2.2.1; exact hs2.2.2.2.1]
      have hrk_c3 : r < nodeRank π (D₃.nodes.getD (if b then hi₃ else lo₃).val .falseSink) := by
        cases b <;> [exact hs3.2.2.1; exact hs3.2.2.2.1]
      have heq1 := topTargetTable_congr_ne_rank hK_le hord₁ hrN (if b then hi₁ else lo₁) hrk_c1 ha_ne
      have heq2 := topTargetTable_congr_ne_rank hK_le hord₂ hrN (if b then hi₂ else lo₂) hrk_c2 ha_ne
      have heq3 := topTargetTable_congr_ne_rank hK_le hord₃ hrN (if b then hi₃ else lo₃) hrk_c3 ha_ne
      refine ⟨x'', z', hx'', hzf', htc, ?_, ?_, ?_⟩
      · rw [hs1.2.2.2.2 a'', haw'']
        cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at heq1 hc1 ⊢; rw [heq1]; exact hc1)
      · rw [hs2.2.2.2.2 a'', haw'']
        cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at heq2 hc2 ⊢; rw [heq2]; exact hc2)
      · rw [hs3.2.2.2.2 a'', haw'']
        cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at heq3 hc3 ⊢; rw [heq3]; exact hc3)
    cases hxf_eq : xFilter with
    | none =>
        dsimp only
        rw [hxf_eq] at hbackX
        obtain ⟨hextO, hlenO, hvalO, hevO⟩ := laws.mkOr_spec gs2 wLo wHi hwf2 hvalLo hvalHi
        refine ⟨hextO, by omega, hvalO, fun z hzf => ?_⟩
        rw [hevO z]
        refine ⟨fun x hx h1 h2 h3 => ?_, fun hor => ?_⟩
        · have hf := hstep_fwd x z hzf (hxf_eq ▸ hx) h1 h2 h3
          cases hb : splitAssign x (fun (_ : Fin nB) => false) z wVar <;>
            (rw [hb] at hf; simp at hf; simp [hf])
        · rcases Bool.or_eq_true_iff.mp hor with hL | hR
          · exact hbackX z hzf false (fun _ _ h => by cases h) hL
          · exact hbackX z hzf true (fun _ _ h => by cases h) hR
    | some p =>
        rcases p with ⟨i₀, s₀⟩
        dsimp only
        rw [hxf_eq] at hbackX
        dcases hii : (⟨wVar.val, hX⟩ : Fin nA) = i₀
        · simp only [hii, ↓reduceIte]
          have hval_s : ops.validW gs2.length (if s₀ then wHi else wLo) = true := by
            cases s₀ <;> [exact hvalLo; exact hvalHi]
          refine ⟨GsExtends.refl hwf2, by omega, hval_s, fun z hzf => ?_⟩
          refine ⟨fun x hx h1 h2 h3 => ?_, fun hbr => ?_⟩
          · have hf := hstep_fwd x z hzf (hxf_eq ▸ hx) h1 h2 h3
            have hxi : x iX = s₀ := by
              have hii' : iX = i₀ := hii
              rw [hii']; exact hx
            have haw : splitAssign x (fun (_ : Fin nB) => false) z wVar = s₀ := by
              rw [hw_eqX, splitAssign_varX, hxi]
            rw [haw] at hf
            cases s₀ <;> simpa using hf
          · have hbr' : (if s₀ then ops.evalW z gs2 wHi else ops.evalW z gs2 wLo) = true := by
              cases s₀ <;> simpa using hbr
            exact hbackX z hzf s₀
              (fun _ s₁ h _ => by cases h; rfl)
              hbr'
        · simp only [hii, ↓reduceIte]
          obtain ⟨hextO, hlenO, hvalO, hevO⟩ := laws.mkOr_spec gs2 wLo wHi hwf2 hvalLo hvalHi
          refine ⟨hextO, by omega, hvalO, fun z hzf => ?_⟩
          rw [hevO z]
          refine ⟨fun x hx h1 h2 h3 => ?_, fun hor => ?_⟩
          · have hf := hstep_fwd x z hzf (hxf_eq ▸ hx) h1 h2 h3
            cases hb : splitAssign x (fun (_ : Fin nB) => false) z wVar <;>
              (rw [hb] at hf; simp at hf; simp [hf])
          · rcases Bool.or_eq_true_iff.mp hor with hL | hR
            · exact hbackX z hzf false
                (fun i₁ _ h heq => False.elim (hii (by
                  injection h with hp; injection hp with hi _; exact heq.trans hi.symm))) hL
            · exact hbackX z hzf true
                (fun i₁ _ h heq => False.elim (hii (by
                  injection h with hp; injection hp with hi _; exact heq.trans hi.symm))) hR
  · dcases hY : wVar.val < nA + nB
    · exfalso
      let jY : Fin nB := ⟨wVar.val - nA, by omega⟩
      have hw_eqY : wVar = splitVarY nA nB nZ jY := Fin.ext (by dsimp [splitVarY, jY]; omega)
      have hge_K := hY_ge hXY jY
      rw [← hw_eqY, hw_rk] at hge_K; omega
    · simp only [hX, hY, ↓reduceDIte]
      let kZ : Fin nZ := ⟨wVar.val - (nA + nB), by omega⟩
      have hw_eqZ : wVar = splitVarZ nA nB nZ kZ := Fin.ext (by dsimp [splitVarZ, kZ]; omega)
      have hbackZ : ∀ (z : Assignment nZ) (hzf : ∀ k₀, zForce = some k₀ → z k₀ = true)
          (b : Bool) (hstep_ok : zStepAllowed ops.exactZ (z kZ) b = true)
          (hzf_b : zForce = some kZ → b = true)
          (hbranch : (if b then ops.evalW z gs2 wHi else ops.evalW z gs2 wLo) = true),
          ∃ (x' : Assignment nA) (z'' : Assignment nZ),
            XAllowed xFilter x' ∧
            (∀ k₀, zForce = some k₀ → z'' k₀ = true) ∧
            TopCompat ops.exactZ π K z z'' ∧
            let a'' := splitAssign x' (fun _ => false) z''
            ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁ a'').getD v₁.val 0)
              (ops.const false)) = true ∧
            ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂ a'').getD v₂.val 0)
              (ops.const false)) = true ∧
            (topTargetTable π K D₃ a'').getD v₃.val 0 = u := by
        intro z hzf b hstep_ok hzf_b hbranch
        have hchild : ∃ (x' : Assignment nA) (z' : Assignment nZ),
            XAllowed xFilter x' ∧ (∀ k₀, zForce = some k₀ → z' k₀ = true) ∧
            TopCompat ops.exactZ π K z z' ∧
            let a' := splitAssign x' (fun _ => false) z'
            let c₁ := if b then hi₁ else lo₁
            let c₂ := if b then hi₂ else lo₂
            let c₃ := if b then hi₃ else lo₃
            ops.evalW z gs_in (W₁.getD ((topTargetTable π K D₁ a').getD c₁.val 0)
              (ops.const false)) = true ∧
            ops.evalW z gs_in (W₂.getD ((topTargetTable π K D₂ a').getD c₂.val 0)
              (ops.const false)) = true ∧
            (topTargetTable π K D₃ a').getD c₃.val 0 = u := by
          cases b with
          | false => exact (hspLo z hzf).2 hbranch
          | true => exact (hspHi z hzf).2 hbranch
        obtain ⟨x', z', hx', hzf', htc, hc1, hc2, hc3⟩ := hchild
        let z'' := Function.update z' kZ b
        have hzf'' : ∀ k₀, zForce = some k₀ → z'' k₀ = true := by
          intro k₀ hk₀; dsimp only [z'']
          dcases hkk : k₀ = kZ
          · subst hkk; simp [hzf_b hk₀]
          · rw [Function.update_of_ne hkk]; exact hzf' k₀ hk₀
        have htc'' : TopCompat ops.exactZ π K z z'' := by
          refine ⟨fun k hk_ge => ?_, fun k hk_lt => ?_⟩
          · have hne_k : k ≠ kZ := fun heq => by rw [heq, ← hw_eqZ, hw_rk] at hk_ge; omega
            dsimp only [z'']; rw [Function.update_of_ne hne_k]; exact htc.1 k hk_ge
          · dsimp only [z'']
            dcases hkk : k = kZ
            · subst hkk; simp [hstep_ok]
            · rw [Function.update_of_ne hkk]; exact htc.2 k hk_lt
        let a'' := splitAssign x' (fun (_ : Fin nB) => false) z''
        let a' := splitAssign x' (fun (_ : Fin nB) => false) z'
        have ha_ne : ∀ v : Fin (nA + nB + nZ), v ≠ wVar → a'' v = a' v := by
          intro v hne
          dsimp only [a'', a', splitAssign]
          dcases hvA : v.val < nA
          · simp only [hvA, ↓reduceDIte]
          · dcases hvB : v.val < nA + nB
            · simp only [hvA, hvB, ↓reduceDIte]
            · simp only [hvA, hvB, ↓reduceDIte]
              have hne_k : (⟨v.val - (nA + nB), by omega⟩ : Fin nZ) ≠ kZ := fun heq =>
                hne (by
                  rw [hw_eqZ]; apply Fin.ext
                  have hv_eq := congrArg Fin.val heq
                  dsimp only [splitVarZ] at hv_eq ⊢; omega)
              exact Function.update_of_ne hne_k b z'
        have haw'' : a'' wVar = b := by
          rw [hw_eqZ]; dsimp only [a'']; rw [splitAssign_varZ]; simp [z'']
        have hrk_c1 : r < nodeRank π (D₁.nodes.getD (if b then hi₁ else lo₁).val .falseSink) := by
          cases b <;> [exact hs1.2.2.1; exact hs1.2.2.2.1]
        have hrk_c2 : r < nodeRank π (D₂.nodes.getD (if b then hi₂ else lo₂).val .falseSink) := by
          cases b <;> [exact hs2.2.2.1; exact hs2.2.2.2.1]
        have hrk_c3 : r < nodeRank π (D₃.nodes.getD (if b then hi₃ else lo₃).val .falseSink) := by
          cases b <;> [exact hs3.2.2.1; exact hs3.2.2.2.1]
        have heq1 := topTargetTable_congr_ne_rank hK_le hord₁ hrN (if b then hi₁ else lo₁) hrk_c1 ha_ne
        have heq2 := topTargetTable_congr_ne_rank hK_le hord₂ hrN (if b then hi₂ else lo₂) hrk_c2 ha_ne
        have heq3 := topTargetTable_congr_ne_rank hK_le hord₃ hrN (if b then hi₃ else lo₃) hrk_c3 ha_ne
        refine ⟨x', z'', hx', hzf'', htc'', ?_, ?_, ?_⟩
        · rw [hs1.2.2.2.2 a'', haw'']
          cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at heq1 hc1 ⊢; rw [heq1]; exact hc1)
        · rw [hs2.2.2.2.2 a'', haw'']
          cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at heq2 hc2 ⊢; rw [heq2]; exact hc2)
        · rw [hs3.2.2.2.2 a'', haw'']
          cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte] at heq3 hc3 ⊢; rw [heq3]; exact hc3)
      dcases hzf_k : (zForce == some (⟨wVar.val - (nA + nB), by omega⟩ : Fin nZ)) = true
      · simp only [hzf_k, ↓reduceIte]
        have hzf_eq : zForce = some kZ := beq_iff_eq.mp hzf_k
        obtain ⟨hextL, hlenL, hvalL, hevL⟩ := laws.mkZLitAnd_spec gs2 kZ true wHi hwf2 hvalHi
        refine ⟨hextL, by dsimp only [kZ] at hlenL; omega, hvalL, fun z hzf => ?_⟩
        rw [hevL z (Or.inr rfl)]
        refine ⟨fun x hx h1 h2 h3 => ?_, fun hand => ?_⟩
        · have hzk : z kZ = true := hzf kZ hzf_eq
          have hf := hstep_fwd x z hzf hx h1 h2 h3
          have haw : splitAssign x (fun (_ : Fin nB) => false) z wVar = true := by
            rw [hw_eqZ, splitAssign_varZ, hzk]
          rw [haw] at hf; simp [hzk]; simpa using hf
        · obtain ⟨hzk_b, hhi_t⟩ := Bool.and_eq_true_iff.mp hand
          have hzk : z kZ = true := beq_iff_eq.mp hzk_b
          have hst_ok : zStepAllowed ops.exactZ (z kZ) true = true := by
            rw [hzk]; dsimp [zStepAllowed]; cases ops.exactZ <;> rfl
          exact hbackZ z hzf true hst_ok (fun _ => rfl) hhi_t
      · have hzf_f : (zForce == some (⟨wVar.val - (nA + nB), by omega⟩ : Fin nZ)) = false :=
          Bool.eq_false_iff.mpr hzf_k
        simp only [hzf_f, Bool.false_eq_true, ↓reduceIte]
        have hzf_ne : zForce ≠ some kZ := fun h => hzf_k (beq_iff_eq.mpr h)
        obtain ⟨hextZ, hlenZ, hvalZ, hevZ⟩ := laws.mkZBranch_spec gs2 kZ wLo wHi hwf2 hvalLo hvalHi
        refine ⟨hextZ, hlenZ, hvalZ, fun z hzf => ?_⟩
        rw [hevZ z]
        refine ⟨fun x hx h1 h2 h3 => ?_, fun hor => ?_⟩
        · have hf := hstep_fwd x z hzf hx h1 h2 h3
          have haw : splitAssign x (fun (_ : Fin nB) => false) z wVar = z kZ := by
            rw [hw_eqZ, splitAssign_varZ]
          rw [haw] at hf
          cases hzk : z kZ with
          | false =>
              rw [hzk] at hf
              have hs : zStepAllowed ops.exactZ false false = true := by
                dsimp [zStepAllowed]; cases ops.exactZ <;> rfl
              simp only [hs, Bool.true_and, Bool.or_eq_true]
              exact Or.inl (by simpa using hf)
          | true =>
              rw [hzk] at hf
              have hs : zStepAllowed ops.exactZ true true = true := by
                dsimp [zStepAllowed]; cases ops.exactZ <;> rfl
              simp only [hs, Bool.true_and, Bool.or_eq_true]
              exact Or.inr (by simpa using hf)
        · rcases Bool.or_eq_true_iff.mp hor with hL | hR
          · obtain ⟨hs, hlo_t⟩ := Bool.and_eq_true_iff.mp hL
            exact hbackZ z hzf false hs (fun h => False.elim (hzf_ne h)) hlo_t
          · obtain ⟨hs, hhi_t⟩ := Bool.and_eq_true_iff.mp hR
            exact hbackZ z hzf true hs (fun _ => rfl) hhi_t

private theorem buildTripleMemo_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    {D₁ D₂ D₃ : OBDD (nA + nB + nZ)}
    (hord₁ : WellOrderedOBDD π D₁ = true)
    (hord₂ : WellOrderedOBDD π D₂ = true)
    (hord₃ : WellOrderedOBDD π D₃ = true)
    {gs_in : List G} {W₁ W₂ : List W}
    (hW₁ : ∀ i < D₁.size, ops.validW gs_in.length (W₁.getD i (ops.const false)) = true)
    (hW₂ : ∀ i < D₂.size, ops.validW gs_in.length (W₂.getD i (ops.const false)) = true)
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ)) (u : Nat) :
    let K := xCutRank nA nB nZ π
    ∀ (fuel : Nat) (key : TripleKey D₁.size D₂.size D₃.size)
      (gs : List G) (memo : List (TripleKey D₁.size D₂.size D₃.size × W)),
      key.1.val + key.2.1.val + key.2.2.val ≤ fuel →
      GsExtends ops gs_in gs →
      (memo.map Prod.fst).Nodup →
      (∀ p ∈ memo, ops.validW gs.length p.2 = true ∧
        TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs p.2) →
      let res := buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u fuel key (gs, memo)
      let gs_out := res.1.1
      let memo_out := res.1.2
      let w_out := res.2
      GsExtends ops gs gs_out ∧
      memo.length ≤ memo_out.length ∧
      (∀ k', k' ∈ memo_out.map Prod.fst →
        k' ∈ memo.map Prod.fst ∨
          k'.1.val + k'.2.1.val + k'.2.2.val ≤ key.1.val + key.2.1.val + key.2.2.val) ∧
      gs_out.length ≤ gs.length + 3 * (memo_out.length - memo.length) ∧
      (memo_out.map Prod.fst).Nodup ∧
      (∀ p ∈ memo_out, ops.validW gs_out.length p.2 = true ∧
        TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs_out p.2) ∧
      ops.validW gs_out.length w_out = true ∧
      TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in key gs_out w_out := by
  intro K
  obtain ⟨hK_le, hX_lt, hY_ge, _⟩ := xCutRank_spec nA nB nZ π
  have hpush_memo : ∀ {gs₁ gs₂ : List G} {m : List (TripleKey D₁.size D₂.size D₃.size × W)}
      (hext : GsExtends ops gs₁ gs₂)
      (hm : ∀ p ∈ m, ops.validW gs₁.length p.2 = true ∧
        TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs₁ p.2),
      ∀ p ∈ m, ops.validW gs₂.length p.2 = true ∧
        TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs₂ p.2 := by
    intro gs₁ gs₂ m hext hm p hp
    obtain ⟨hvw, hsp⟩ := hm p hp
    obtain ⟨hvw2, heq2⟩ := hext.2.2 p.2 hvw
    refine ⟨hvw2, fun z hzf => ?_⟩
    rw [heq2 z]; exact hsp z hzf
  have ht_self : ∀ {D : OBDD (nA + nB + nZ)} (hord : WellOrderedOBDD π D = true)
      (v : Fin D.size), K ≤ nodeRank π (D.nodes.getD v.val .falseSink) →
      ∀ a, (topTargetTable π K D a).getD v.val 0 = v.val := by
    intro D hord v hge a
    have hwf := (WellOrderedOBDD.wellFormed hord).1
    simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
    rw [topTargetTable_getD π K D a v.isLt (hwf.2 v.val v.isLt)]
    rcases hndD : D.nodes.getD v.val .falseSink with _ | _ | ⟨wv, _, _⟩
    · rfl
    · rfl
    · rw [hndD] at hge; dsimp only [nodeRank] at hge
      simp [Nat.not_lt.mpr hge]
  let xBase : Assignment nA := fun a =>
    match xFilter with | some (a₀, s₀) => if a = a₀ then s₀ else false | none => false
  have hxBase : XAllowed xFilter xBase := by
    cases xFilter with | none => trivial | some p => simp [XAllowed, xBase]
  have hbase_branch : ∀ (v₁ : Fin D₁.size) (v₂ : Fin D₂.size) (v₃ : Fin D₃.size)
      (gs : List G) (memo : List (TripleKey D₁.size D₂.size D₃.size × W)),
      GsExtends ops gs_in gs →
      (memo.map Prod.fst).Nodup →
      (v₁, v₂, v₃) ∉ memo.map Prod.fst →
      (∀ p ∈ memo, ops.validW gs.length p.2 = true ∧
        TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs p.2) →
      ¬ (min (nodeRank π (D₁.nodes.getD v₁.val .falseSink))
          (min (nodeRank π (D₂.nodes.getD v₂.val .falseSink))
            (nodeRank π (D₃.nodes.getD v₃.val .falseSink))) < K) →
      let out :=
        if v₃.val = u then
          ops.mkAnd gs (W₁.getD v₁.val (ops.const false)) (W₂.getD v₂.val (ops.const false))
        else (gs, ops.const false)
      let gs' := out.1
      let wOut := out.2
      let memo' := ((v₁, v₂, v₃), wOut) :: memo
      GsExtends ops gs gs' ∧
      memo.length ≤ memo'.length ∧
      (∀ k', k' ∈ memo'.map Prod.fst →
        k' ∈ memo.map Prod.fst ∨
          k'.1.val + k'.2.1.val + k'.2.2.val ≤ v₁.val + v₂.val + v₃.val) ∧
      gs'.length ≤ gs.length + 3 * (memo'.length - memo.length) ∧
      (memo'.map Prod.fst).Nodup ∧
      (∀ p ∈ memo', ops.validW gs'.length p.2 = true ∧
        TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs' p.2) ∧
      ops.validW gs'.length wOut = true ∧
      TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in (v₁, v₂, v₃) gs' wOut := by
    intro v₁ v₂ v₃ gs memo hext_in hnd hnin hmemo hnr
    dsimp only
    have hge123 : K ≤ nodeRank π (D₁.nodes.getD v₁.val .falseSink) ∧
        K ≤ nodeRank π (D₂.nodes.getD v₂.val .falseSink) ∧
        K ≤ nodeRank π (D₃.nodes.getD v₃.val .falseSink) := by
      have := Nat.le_of_not_lt hnr
      exact ⟨Nat.le_trans this (Nat.min_le_left _ _),
        Nat.le_trans this (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)),
        Nat.le_trans this (Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _))⟩
    dcases hvu : v₃.val = u
    · simp only [hvu, ↓reduceIte]
      let w1_in := W₁.getD v₁.val (ops.const false)
      let w2_in := W₂.getD v₂.val (ops.const false)
      have hw1 := hext_in.2.2 w1_in (hW₁ v₁.val v₁.isLt)
      have hw2 := hext_in.2.2 w2_in (hW₂ v₂.val v₂.isLt)
      obtain ⟨hextA, hlenA, hvalA, hevA⟩ := laws.mkAnd_spec gs w1_in w2_in hext_in.2.1 hw1.1 hw2.1
      have hspec : TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
          (v₁, v₂, v₃) (ops.mkAnd gs w1_in w2_in).1 (ops.mkAnd gs w1_in w2_in).2 := by
        intro z hzf
        rw [hevA z, hw1.2 z, hw2.2 z]
        refine ⟨fun x _ h1 h2 _ => ?_, fun hand => ?_⟩
        · rw [ht_self hord₁ v₁ hge123.1] at h1
          rw [ht_self hord₂ v₂ hge123.2.1] at h2
          exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩
        · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hand
          refine ⟨xBase, z, hxBase, hzf, topCompat_refl _ _ _ z, ?_, ?_, ?_⟩
          · rw [ht_self hord₁ v₁ hge123.1]; exact h1
          · rw [ht_self hord₂ v₂ hge123.2.1]; exact h2
          · rw [ht_self hord₃ v₃ hge123.2.2]; exact hvu
      refine ⟨hextA, Nat.le_succ _, ?_,
        by dsimp only [w1_in, w2_in] at hlenA; simp only [List.length_cons]; omega,
        List.nodup_cons.mpr ⟨hnin, hnd⟩, ?_, hvalA, hspec⟩
      · intro k' hk'; rcases List.mem_cons.mp hk' with rfl | h
        · exact Or.inr (by dsimp only; omega)
        · exact Or.inl h
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨hvalA, hspec⟩
        · exact hpush_memo hextA hmemo p hmem
    · simp only [hvu, ↓reduceIte]
      have hvalF := laws.valid_const false gs.length
      have hspec : TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
          (v₁, v₂, v₃) gs (ops.const false) := by
        intro z _
        rw [laws.eval_const]
        refine ⟨fun x _ _ _ ht3 => ?_, fun hf => by cases hf⟩
        rw [ht_self hord₃ v₃ hge123.2.2] at ht3
        exact False.elim (hvu ht3)
      refine ⟨GsExtends.refl hext_in.2.1, Nat.le_succ _, ?_,
        by simp only [List.length_cons]; omega,
        List.nodup_cons.mpr ⟨hnin, hnd⟩, ?_, hvalF, hspec⟩
      · intro k' hk'; rcases List.mem_cons.mp hk' with rfl | h
        · exact Or.inr (Nat.le_refl _)
        · exact Or.inl h
      · intro p hp; rcases List.mem_cons.mp hp with rfl | hmem
        · exact ⟨hvalF, hspec⟩
        · exact hmemo p hmem
  intro fuel
  induction fuel with
  | zero =>
      intro ⟨v₁, v₂, v₃⟩ gs memo hfuel hext_in hnd hmemo
      dsimp only at hfuel ⊢
      dsimp only [buildTripleMemo]
      cases hfind : memo.find? (fun p => decide (p.1 = (v₁, v₂, v₃))) with
      | some pw =>
          have hmem := List.mem_of_find?_eq_some hfind
          have hk_eq : pw.1 = (v₁, v₂, v₃) := of_decide_eq_true
            (List.find?_some (p := fun (p : TripleKey D₁.size D₂.size D₃.size × W) =>
              decide (p.1 = (v₁, v₂, v₃))) hfind)
          rcases pw with ⟨k', w'⟩; dsimp only at hk_eq ⊢; subst hk_eq
          obtain ⟨hvw, hsp⟩ := hmemo _ hmem
          exact ⟨GsExtends.refl hext_in.2.1, Nat.le_refl _, fun _ h => Or.inl h,
            by omega, hnd, hmemo, hvw, hsp⟩
      | none =>
          dsimp only
          have hv0 : v₁.val = 0 ∧ v₂.val = 0 ∧ v₃.val = 0 := by omega
          have hrk0 : ∀ {D : OBDD (nA + nB + nZ)}, WellOrderedOBDD π D = true →
              nodeRank π (D.nodes.getD 0 .falseSink) = nA + nB + nZ := by
            intro D hord
            obtain ⟨hroot, _⟩ := wellOrderedOBDD_iff.mp hord
            have hwf := (WellOrderedOBDD.wellFormed hord).1
            simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
            have hw0 := hwf.2 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hroot)
            rcases hnd0 : D.nodes.getD 0 .falseSink with _ | _ | ⟨_, lo, _⟩
            · rfl
            · rfl
            · rw [hnd0] at hw0
              simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw0; omega
          have hnr : ¬ (min (nodeRank π (D₁.nodes.getD v₁.val .falseSink))
              (min (nodeRank π (D₂.nodes.getD v₂.val .falseSink))
                (nodeRank π (D₃.nodes.getD v₃.val .falseSink))) < K) := by
            rw [hv0.1, hv0.2.1, hv0.2.2, hrk0 hord₁, hrk0 hord₂, hrk0 hord₃]
            simp only [Nat.min_self]; omega
          simp only [hnr, ↓reduceIte]
          have hnin : (v₁, v₂, v₃) ∉ memo.map Prod.fst := by
            intro hm; obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
            exact List.find?_eq_none.mp hfind p hp (decide_eq_true heq)
          exact hbase_branch v₁ v₂ v₃ gs memo hext_in hnd hnin hmemo hnr
  | succ fuel' ih =>
      intro ⟨v₁, v₂, v₃⟩ gs memo hfuel hext_in hnd hmemo
      dsimp only at hfuel ⊢
      dsimp only [buildTripleMemo]
      cases hfind : memo.find? (fun p => decide (p.1 = (v₁, v₂, v₃))) with
      | some pw =>
          have hmem := List.mem_of_find?_eq_some hfind
          have hk_eq : pw.1 = (v₁, v₂, v₃) := of_decide_eq_true
            (List.find?_some (p := fun (p : TripleKey D₁.size D₂.size D₃.size × W) =>
              decide (p.1 = (v₁, v₂, v₃))) hfind)
          rcases pw with ⟨k', w'⟩; dsimp only at hk_eq ⊢; subst hk_eq
          obtain ⟨hvw, hsp⟩ := hmemo _ hmem
          exact ⟨GsExtends.refl hext_in.2.1, Nat.le_refl _, fun _ h => Or.inl h,
            by omega, hnd, hmemo, hvw, hsp⟩
      | none =>
          dsimp only
          have hnin0 : (v₁, v₂, v₃) ∉ memo.map Prod.fst := by
            intro hm; obtain ⟨p, hp, heq⟩ := List.mem_map.mp hm
            exact List.find?_eq_none.mp hfind p hp (decide_eq_true heq)
          let r₁ := nodeRank π (D₁.nodes.getD v₁.val .falseSink)
          let r₂ := nodeRank π (D₂.nodes.getD v₂.val .falseSink)
          let r₃ := nodeRank π (D₃.nodes.getD v₃.val .falseSink)
          let r := min r₁ (min r₂ r₃)
          dcases hr : r < K
          · have hrN : r < nA + nB + nZ := Nat.lt_of_lt_of_le hr hK_le
            have hr_u : min (nodeRank π (D₁.nodes.getD v₁.val .falseSink))
                (min (nodeRank π (D₂.nodes.getD v₂.val .falseSink))
                  (nodeRank π (D₃.nodes.getD v₃.val .falseSink))) < K := hr
            have hrN_u : min (nodeRank π (D₁.nodes.getD v₁.val .falseSink))
                (min (nodeRank π (D₂.nodes.getD v₂.val .falseSink))
                  (nodeRank π (D₃.nodes.getD v₃.val .falseSink))) < nA + nB + nZ := hrN
            simp only [hr_u, hrN_u, ↓reduceDIte]
            let wVar := π ⟨r, hrN⟩
            have hw_rk : (π.symm wVar).val = r := by dsimp only [wVar]; simp
            have hr1_le : r ≤ r₁ := Nat.min_le_left _ _
            have hr2_le : r ≤ r₂ := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)
            have hr3_le : r ≤ r₃ := Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
            have hs1 := stepNodeAt_spec hord₁ hrN hr v₁ hr1_le
            have hs2 := stepNodeAt_spec hord₂ hrN hr v₂ hr2_le
            have hs3 := stepNodeAt_spec hord₃ hrN hr v₃ hr3_le
            let lo₁ := (stepNodeAt D₁ wVar D₁.size v₁).1
            let hi₁ := (stepNodeAt D₁ wVar D₁.size v₁).2
            let lo₂ := (stepNodeAt D₂ wVar D₂.size v₂).1
            let hi₂ := (stepNodeAt D₂ wVar D₂.size v₂).2
            let lo₃ := (stepNodeAt D₃ wVar D₃.size v₃).1
            let hi₃ := (stepNodeAt D₃ wVar D₃.size v₃).2
            have hr_eq_one : r₁ = r ∨ r₂ = r ∨ r₃ = r := by
              dcases h23 : r₂ ≤ r₃
              · have hm23 : min r₂ r₃ = r₂ := Nat.min_eq_left h23
                dcases h12 : r₁ ≤ r₂
                · exact Or.inl (by dsimp only [r]; rw [hm23, Nat.min_eq_left h12])
                · exact Or.inr (Or.inl (by dsimp only [r]; rw [hm23, Nat.min_eq_right (Nat.le_of_not_le h12)]))
              · have hm23 : min r₂ r₃ = r₃ := Nat.min_eq_right (Nat.le_of_not_le h23)
                dcases h13 : r₁ ≤ r₃
                · exact Or.inl (by dsimp only [r]; rw [hm23, Nat.min_eq_left h13])
                · exact Or.inr (Or.inr (by dsimp only [r]; rw [hm23, Nat.min_eq_right (Nat.le_of_not_le h13)]))
            have hlt_lo : lo₁.val + lo₂.val + lo₃.val < v₁.val + v₂.val + v₃.val := by
              rcases hr_eq_one with h1 | h2 | h3
              · have ha := (hs1.2.1 h1).1; have hb := hs2.1.1; have hc := hs3.1.1
                dsimp only [lo₁, lo₂, lo₃, wVar] at ha hb hc ⊢; omega
              · have ha := hs1.1.1; have hb := (hs2.2.1 h2).1; have hc := hs3.1.1
                dsimp only [lo₁, lo₂, lo₃, wVar] at ha hb hc ⊢; omega
              · have ha := hs1.1.1; have hb := hs2.1.1; have hc := (hs3.2.1 h3).1
                dsimp only [lo₁, lo₂, lo₃, wVar] at ha hb hc ⊢; omega
            have hlt_hi : hi₁.val + hi₂.val + hi₃.val < v₁.val + v₂.val + v₃.val := by
              rcases hr_eq_one with h1 | h2 | h3
              · have ha := (hs1.2.1 h1).2; have hb := hs2.1.2; have hc := hs3.1.2
                dsimp only [hi₁, hi₂, hi₃, wVar] at ha hb hc ⊢; omega
              · have ha := hs1.1.2; have hb := (hs2.2.1 h2).2; have hc := hs3.1.2
                dsimp only [hi₁, hi₂, hi₃, wVar] at ha hb hc ⊢; omega
              · have ha := hs1.1.2; have hb := hs2.1.2; have hc := (hs3.2.1 h3).2
                dsimp only [hi₁, hi₂, hi₃, wVar] at ha hb hc ⊢; omega
            obtain ⟨hext1, hmle1, hkeys1, hgs1, hnd1, hmemo1, hvalLo, hspLo⟩ :=
              ih (lo₁, lo₂, lo₃) gs memo (by dsimp only; omega) hext_in hnd hmemo
            set st1 := buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u fuel'
              (lo₁, lo₂, lo₃) (gs, memo)
            have hst1_eta : (st1.1.1, st1.1.2) = st1.1 := rfl
            obtain ⟨hext2, hmle2, hkeys2, hgs2, hnd2, hmemo2, hvalHi, hspHi⟩ :=
              ih (hi₁, hi₂, hi₃) st1.1.1 st1.1.2 (by dsimp only; omega)
                (GsExtends.trans hext_in hext1) hnd1 hmemo1
            rw [hst1_eta] at hext2 hmle2 hkeys2 hgs2 hnd2 hmemo2 hvalHi hspHi
            set st2 := buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u fuel'
              (hi₁, hi₂, hi₃) st1.1
            have hvalLo2 : ops.validW st2.1.1.length st1.2 = true := (hext2.2.2 st1.2 hvalLo).1
            have hspLo2 : TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
                (lo₁, lo₂, lo₃) st2.1.1 st1.2 := by
              intro z hzf; rw [(hext2.2.2 st1.2 hvalLo).2 z]; exact hspLo z hzf
            have hkeys12 : ∀ k', k' ∈ st2.1.2.map Prod.fst →
                k' ∈ memo.map Prod.fst ∨
                  k'.1.val + k'.2.1.val + k'.2.2.val < v₁.val + v₂.val + v₃.val := by
              intro k' hk'
              rcases hkeys2 k' hk' with hk1 | hle2
              · rcases hkeys1 k' hk1 with hk0 | hle1
                · exact Or.inl hk0
                · exact Or.inr (Nat.lt_of_le_of_lt hle1 hlt_lo)
              · exact Or.inr (Nat.lt_of_le_of_lt hle2 hlt_hi)
            have hnin2 : (v₁, v₂, v₃) ∉ st2.1.2.map Prod.fst := by
              intro hm
              rcases hkeys12 (v₁, v₂, v₃) hm with h0 | hlt
              · exact hnin0 h0
              · exact Nat.lt_irrefl _ hlt
            have hwrap : ∀ (gs3 : List G) (wOut : W),
                GsExtends ops st2.1.1 gs3 →
                gs3.length ≤ st2.1.1.length + 3 →
                ops.validW gs3.length wOut = true →
                TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
                  (v₁, v₂, v₃) gs3 wOut →
                let memo_out := ((v₁, v₂, v₃), wOut) :: st2.1.2
                GsExtends ops gs gs3 ∧
                memo.length ≤ memo_out.length ∧
                (∀ k', k' ∈ memo_out.map Prod.fst →
                  k' ∈ memo.map Prod.fst ∨
                    k'.1.val + k'.2.1.val + k'.2.2.val ≤ v₁.val + v₂.val + v₃.val) ∧
                gs3.length ≤ gs.length + 3 * (memo_out.length - memo.length) ∧
                (memo_out.map Prod.fst).Nodup ∧
                (∀ p ∈ memo_out, ops.validW gs3.length p.2 = true ∧
                  TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in p.1 gs3 p.2) ∧
                ops.validW gs3.length wOut = true ∧
                TripleNodeSpec ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs_in
                  (v₁, v₂, v₃) gs3 wOut := by
              intro gs3 wOut hext3 hgs3 hval3 hsp3
              have hm12 := Nat.le_trans hmle1 hmle2
              refine ⟨GsExtends.trans hext1 (GsExtends.trans hext2 hext3),
                Nat.le_succ_of_le hm12, ?_,
                by
                  simp only [List.length_cons]
                  change st1.1.1.length ≤ gs.length + 3 * (st1.1.2.length - memo.length) at hgs1
                  change st2.1.1.length ≤ st1.1.1.length + 3 * (st2.1.2.length - st1.1.2.length) at hgs2
                  change memo.length ≤ st1.1.2.length at hmle1
                  change st1.1.2.length ≤ st2.1.2.length at hmle2
                  omega,
                List.nodup_cons.mpr ⟨hnin2, hnd2⟩, ?_, hval3, hsp3⟩
              · intro k' hk'
                rcases List.mem_cons.mp hk' with rfl | hmem
                · exact Or.inr (Nat.le_refl _)
                · rcases hkeys12 k' hmem with h0 | hlt
                  · exact Or.inl h0
                  · exact Or.inr (Nat.le_of_lt hlt)
              · intro p hp
                rcases List.mem_cons.mp hp with rfl | hmem
                · exact ⟨hval3, hsp3⟩
                · exact hpush_memo hext3 hmemo2 p hmem
            have hcomb := tripleCombineStep_spec laws hXY hord₁ hord₂ hord₃
              xFilter zForce u v₁ v₂ v₃ hr hr1_le hr2_le hr3_le
              st2.1.1 st1.2 st2.2
              (GsExtends.trans hext_in (GsExtends.trans hext1 hext2)).2.1
              hvalLo2 hvalHi hspLo2 hspHi
            exact hwrap _ _ hcomb.1 hcomb.2.1 hcomb.2.2.1 hcomb.2.2.2
          · have hr_u : ¬ min (nodeRank π (D₁.nodes.getD v₁.val .falseSink))
                (min (nodeRank π (D₂.nodes.getD v₂.val .falseSink))
                  (nodeRank π (D₃.nodes.getD v₃.val .falseSink))) < K := hr
            simp only [hr_u, ↓reduceDIte]
            exact hbase_branch v₁ v₂ v₃ gs memo hext_in hnd hnin0 hmemo hr_u

private def evalTripleRoot {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ)))
    (D₁ D₂ D₃ : OBDD (nA + nB + nZ)) (W₁ W₂ : List W)
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ))
    (u : Nat) (gs : List G) : List G × W :=
  if h1 : D₁.root < D₁.size then
    if h2 : D₂.root < D₂.size then
      if h3 : D₃.root < D₃.size then
        let res := buildTripleMemo ops π (xCutRank nA nB nZ π) D₁ D₂ D₃ W₁ W₂
          xFilter zForce u (D₁.root + D₂.root + D₃.root)
          (⟨D₁.root, h1⟩, ⟨D₂.root, h2⟩, ⟨D₃.root, h3⟩) (gs, [])
        (res.1.1, res.2)
      else (gs, ops.const false)
    else (gs, ops.const false)
  else (gs, ops.const false)

private theorem evalTripleRoot_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    {D₁ D₂ D₃ : OBDD (nA + nB + nZ)}
    (hord₁ : WellOrderedOBDD π D₁ = true)
    (hord₂ : WellOrderedOBDD π D₂ = true)
    (hord₃ : WellOrderedOBDD π D₃ = true)
    {gs_in gs : List G} {W₁ W₂ : List W}
    (hext_in : GsExtends ops gs_in gs)
    (hW₁ : ∀ i < D₁.size, ops.validW gs_in.length (W₁.getD i (ops.const false)) = true)
    (hW₂ : ∀ i < D₂.size, ops.validW gs_in.length (W₂.getD i (ops.const false)) = true)
    (xFilter : Option (Fin nA × Bool)) (zForce : Option (Fin nZ)) (u : Nat) :
    let K := xCutRank nA nB nZ π
    let r := evalTripleRoot ops π D₁ D₂ D₃ W₁ W₂ xFilter zForce u gs
    GsExtends ops gs r.1 ∧
    r.1.length ≤ gs.length + 3 * D₁.size * D₂.size * D₃.size ∧
    ops.validW r.1.length r.2 = true ∧
    (∀ z : Assignment nZ, (∀ k₀, zForce = some k₀ → z k₀ = true) →
      ((∀ x : Assignment nA, XAllowed xFilter x →
          let a := splitAssign x (fun (_ : Fin nB) => false) z
          ops.evalW z gs_in (W₁.getD (topTarget π K D₁ a) (ops.const false)) = true →
          ops.evalW z gs_in (W₂.getD (topTarget π K D₂ a) (ops.const false)) = true →
          topTarget π K D₃ a = u →
          ops.evalW z r.1 r.2 = true) ∧
       (ops.evalW z r.1 r.2 = true →
          ∃ (x' : Assignment nA) (z' : Assignment nZ),
            XAllowed xFilter x' ∧
            (∀ k₀, zForce = some k₀ → z' k₀ = true) ∧
            TopCompat ops.exactZ π K z z' ∧
            let a' := splitAssign x' (fun (_ : Fin nB) => false) z'
            ops.evalW z gs_in (W₁.getD (topTarget π K D₁ a') (ops.const false)) = true ∧
            ops.evalW z gs_in (W₂.getD (topTarget π K D₂ a') (ops.const false)) = true ∧
            topTarget π K D₃ a' = u))) := by
  intro K r
  have h1 : D₁.root < D₁.size := (wellOrderedOBDD_iff.mp hord₁).1
  have h2 : D₂.root < D₂.size := (wellOrderedOBDD_iff.mp hord₂).1
  have h3 : D₃.root < D₃.size := (wellOrderedOBDD_iff.mp hord₃).1
  dsimp only [r, evalTripleRoot]
  simp only [h1, h2, h3, ↓reduceDIte]
  obtain ⟨hext, _, _, hlen, hnd, _, hval, hsp⟩ :=
    buildTripleMemo_spec laws hXY hord₁ hord₂ hord₃ hW₁ hW₂ xFilter zForce u
      (D₁.root + D₂.root + D₃.root) (⟨D₁.root, h1⟩, ⟨D₂.root, h2⟩, ⟨D₃.root, h3⟩)
      gs [] (Nat.le_refl _) hext_in List.nodup_nil (fun _ hp => by cases hp)
  have hcard : (buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u
      (D₁.root + D₂.root + D₃.root) (⟨D₁.root, h1⟩, ⟨D₂.root, h2⟩, ⟨D₃.root, h3⟩)
      (gs, [])).1.2.length ≤ D₁.size * D₂.size * D₃.size := by
    have hmap := List.Nodup.length_le_card hnd
    rw [List.length_map] at hmap
    simpa [TripleKey, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc] using hmap
  have hlen' : (buildTripleMemo ops π K D₁ D₂ D₃ W₁ W₂ xFilter zForce u
      (D₁.root + D₂.root + D₃.root) (⟨D₁.root, h1⟩, ⟨D₂.root, h2⟩, ⟨D₃.root, h3⟩)
      (gs, [])).1.1.length ≤ gs.length + 3 * D₁.size * D₂.size * D₃.size := by
    simp only [List.length_nil, Nat.sub_zero] at hlen
    calc _ ≤ gs.length + 3 * (D₁.size * D₂.size * D₃.size) :=
        Nat.le_trans hlen (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hcard) _)
      _ = gs.length + 3 * D₁.size * D₂.size * D₃.size := by
        simp only [Nat.mul_assoc]
  exact ⟨hext, hlen', hval, hsp⟩

private theorem evalOBDD_splitAssign_topCompat {nA nB nZ : Nat} {exactZ : Bool}
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    {D : OBDD (nA + nB + nZ)} (hord : WellOrderedOBDD π D = true)
    (x' : Assignment nA) (y : Assignment nB) (z z' : Assignment nZ)
    (htc : TopCompat exactZ π (xCutRank nA nB nZ π) z z') :
    let K := xCutRank nA nB nZ π
    evalOBDD D (splitAssign x' y z') =
      (evalOBDDNodes (splitAssign (fun _ => false) y z) D.nodes []).getD
        (topTarget π K D (splitAssign x' (fun _ => false) z')) false := by
  intro K
  obtain ⟨hK_le, hX_lt, hY_ge, _⟩ := xCutRank_spec nA nB nZ π
  refine (topTarget_spec K hK_le hord (splitAssign x' (fun _ => false) z')).2.2.2
    (splitAssign x' y z') (splitAssign (fun _ => false) y z) (fun v hv => ?_) (fun v hv => ?_)
  · rcases splitVar_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simp only [splitAssign_varX]
    · exfalso; have := hY_ge hXY j; omega
    · simp only [splitAssign_varZ]
  · rcases splitVar_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · exfalso; have := hX_lt i; omega
    · simp only [splitAssign_varY]
    · simp only [splitAssign_varZ]; exact htc.1 k hv

private def buildNodeTable {W G : Type} (stepU : Nat → List G → List G × W)
    (sz : Nat) (gs : List G) : List G × List W :=
  (List.range sz).foldl
    (fun st u =>
      let r := stepU u st.1
      (r.1, st.2 ++ [r.2]))
    (gs, [])

private theorem buildNodeTable_spec {nZ : Nat} {W G : Type} {ops : CircuitOps nZ W G}
    {gs_in : List G} {P : Nat → List G → W → Prop}
    (hpush : ∀ u {gs₁ gs₂ : List G} {w : W},
      GsExtends ops gs₁ gs₂ → ops.validW gs₁.length w = true →
      P u gs₁ w → P u gs₂ w)
    (stepU : Nat → List G → List G × W) (M sz : Nat)
    (hstep : ∀ u < sz, ∀ gs₁ : List G, GsExtends ops gs_in gs₁ →
      let r := stepU u gs₁
      GsExtends ops gs₁ r.1 ∧
      r.1.length ≤ gs₁.length + M ∧
      ops.validW r.1.length r.2 = true ∧
      P u r.1 r.2)
    (gs : List G) (hext_in : GsExtends ops gs_in gs) :
    let res := buildNodeTable stepU sz gs
    GsExtends ops gs res.1 ∧
    res.1.length ≤ gs.length + M * sz ∧
    res.2.length = sz ∧
    (∀ u < sz, ops.validW res.1.length (res.2.getD u (ops.const false)) = true ∧
      P u res.1 (res.2.getD u (ops.const false))) := by
  suffices haux : ∀ (k : Nat), k ≤ sz →
      let res := (List.range k).foldl (fun st u => let r := stepU u st.1; (r.1, st.2 ++ [r.2])) (gs, [])
      GsExtends ops gs res.1 ∧
      res.1.length ≤ gs.length + M * k ∧
      res.2.length = k ∧
      (∀ u < k, ops.validW res.1.length (res.2.getD u (ops.const false)) = true ∧
        P u res.1 (res.2.getD u (ops.const false))) from
    haux sz (Nat.le_refl sz)
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨GsExtends.refl hext_in.2.1, by simp, rfl, fun _ hu => False.elim (Nat.not_lt_zero _ hu)⟩
  | succ k' ih =>
      intro hk_le
      obtain ⟨hext1, hlen1, hWlen1, hW1⟩ := ih (Nat.le_of_lt hk_le)
      dsimp only at hlen1 hWlen1 hW1 ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st := (List.range k').foldl (fun st u => let r := stepU u st.1; (r.1, st.2 ++ [r.2])) (gs, [])
      obtain ⟨hext2, hlen2, hval2, hp2⟩ := hstep k' hk_le st.1 (GsExtends.trans hext_in hext1)
      set r := stepU k' st.1
      dsimp only
      refine ⟨GsExtends.trans hext1 hext2,
        by rw [Nat.mul_succ]; omega,
        by simp [hWlen1],
        fun u hu => ?_⟩
      dcases huk : u < k'
      · have hu_len : u < st.2.length := hWlen1.symm ▸ huk
        have hget : (st.2 ++ [r.2]).getD u (ops.const false) = st.2.getD u (ops.const false) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hu_len]
        rw [hget]
        obtain ⟨hv_old, hp_old⟩ := hW1 u huk
        exact ⟨(hext2.2.2 _ hv_old).1, hpush u hext2 hv_old hp_old⟩
      · have heq : u = k' := by omega
        subst heq
        have hget : (st.2 ++ [r.2]).getD st.2.length (ops.const false) = r.2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [hWlen1] at hget; rw [hget]
        exact ⟨hval2, hp2⟩

private def LineWiresSpec {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (S : SplitCNF nA nB nZ)
    (D : OBDD (nA + nB + nZ)) (gs : List G) (Ws : List W) : Prop :=
  let K := xCutRank nA nB nZ π
  Ws.length = D.size ∧
  (∀ u < D.size, ops.validW gs.length (Ws.getD u (ops.const false)) = true) ∧
  (∀ (x : Assignment nA) (z : Assignment nZ), S.evalA x z = true →
    ops.evalW z gs (Ws.getD (topTarget π K D (splitAssign x (fun _ => false) z))
      (ops.const false)) = true) ∧
  (∀ (z : Assignment nZ) (u : Nat), u < D.size →
    ops.evalW z gs (Ws.getD u (ops.const false)) = true →
    ∀ y : Assignment nB, S.evalB y z = true →
      (evalOBDDNodes (splitAssign (fun _ => false) y z) D.nodes []).getD u false = true)

private theorem LineWiresSpec.mono {nA nB nZ : Nat} {W G : Type} {ops : CircuitOps nZ W G}
    {π : Equiv.Perm (Fin (nA + nB + nZ))} {S : SplitCNF nA nB nZ}
    {D : OBDD (nA + nB + nZ)} (hord : WellOrderedOBDD π D = true)
    {gs₁ gs₂ : List G} {Ws : List W}
    (hext : GsExtends ops gs₁ gs₂) (hspec : LineWiresSpec ops π S D gs₁ Ws) :
    LineWiresSpec ops π S D gs₂ Ws := by
  obtain ⟨hlen, hval, hA, hB⟩ := hspec
  obtain ⟨hK_le, _, _, _⟩ := xCutRank_spec nA nB nZ π
  refine ⟨hlen, fun u hu => (hext.2.2 _ (hval u hu)).1, fun x z hx => ?_, fun z u hu hw y hy => ?_⟩
  · have ht_lt := (topTarget_spec (xCutRank nA nB nZ π) hK_le hord (splitAssign x (fun _ => false) z)).1
    rw [(hext.2.2 _ (hval _ ht_lt)).2 z]
    exact hA x z hx
  · rw [(hext.2.2 _ (hval u hu)).2 z] at hw
    exact hB z u hu hw y hy

private def interpPairTable {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ)))
    (D₁ D₂ D₃ : OBDD (nA + nB + nZ)) (W₁ W₂ : List W) (gs : List G) : List G × List W :=
  buildNodeTable (fun u g => evalTripleRoot ops π D₁ D₂ D₃ W₁ W₂ none none u g) D₃.size gs

private theorem interpPairTable_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    (S : SplitCNF nA nB nZ)
    {D₁ D₂ D₃ : OBDD (nA + nB + nZ)}
    (hord₁ : WellOrderedOBDD π D₁ = true)
    (hord₂ : WellOrderedOBDD π D₂ = true)
    (hord₃ : WellOrderedOBDD π D₃ = true)
    {gs : List G} {W₁ W₂ : List W} (hwf : ops.wfGs gs)
    (hL₁ : LineWiresSpec ops π S D₁ gs W₁)
    (hL₂ : LineWiresSpec ops π S D₂ gs W₂)
    (himp : ∀ (x' : Assignment nA) (y : Assignment nB) (z z' : Assignment nZ),
      S.evalB y z = true →
      TopCompat ops.exactZ π (xCutRank nA nB nZ π) z z' →
      evalOBDD D₁ (splitAssign x' y z') = true →
      evalOBDD D₂ (splitAssign x' y z') = true →
      evalOBDD D₃ (splitAssign x' y z') = true) :
    let res := interpPairTable ops π D₁ D₂ D₃ W₁ W₂ gs
    GsExtends ops gs res.1 ∧
    res.1.length ≤ gs.length + 3 * D₁.size * D₂.size * D₃.size * D₃.size ∧
    LineWiresSpec ops π S D₃ res.1 res.2 := by
  let K := xCutRank nA nB nZ π
  obtain ⟨hK_le, _, _, _⟩ := xCutRank_spec nA nB nZ π
  let P : Nat → List G → W → Prop := fun u g w =>
    (∀ x z, S.evalA x z = true →
      topTarget π K D₃ (splitAssign x (fun _ => false) z) = u →
      ops.evalW z g w = true) ∧
    (∀ z, ops.evalW z g w = true →
      ∀ y, S.evalB y z = true →
        (evalOBDDNodes (splitAssign (fun _ => false) y z) D₃.nodes []).getD u false = true)
  have hbt := buildNodeTable_spec (ops := ops) (gs_in := gs) (P := P)
    (fun u _ _ _ hext hv hp =>
      ⟨fun x z hx ht => by rw [(hext.2.2 _ hv).2 z]; exact hp.1 x z hx ht,
       fun z hw y hy => by rw [(hext.2.2 _ hv).2 z] at hw; exact hp.2 z hw y hy⟩)
    (fun u g => evalTripleRoot ops π D₁ D₂ D₃ W₁ W₂ none none u g)
    (3 * D₁.size * D₂.size * D₃.size) D₃.size
    (fun u _ gs₁ hext₁ => by
      obtain ⟨hextR, hlenR, hvalR, hspR⟩ :=
        evalTripleRoot_spec laws hXY hord₁ hord₂ hord₃ hext₁ hL₁.2.1 hL₂.2.1 none none u
      refine ⟨hextR, hlenR, hvalR, fun x z hx ht => ?_, fun z hw y hy => ?_⟩
      · exact (hspR z (fun _ h => by cases h)).1 x trivial (hL₁.2.2.1 x z hx) (hL₂.2.2.1 x z hx) ht
      · obtain ⟨x', z', _, _, htc, hw1, hw2, ht3⟩ := (hspR z (fun _ h => by cases h)).2 hw
        let a' := splitAssign x' (fun (_ : Fin nB) => false) z'
        have hb1 := hL₁.2.2.2 z (topTarget π K D₁ a') (topTarget_spec K hK_le hord₁ a').1 hw1 y hy
        have hb2 := hL₂.2.2.2 z (topTarget π K D₂ a') (topTarget_spec K hK_le hord₂ a').1 hw2 y hy
        rw [← evalOBDD_splitAssign_topCompat hXY hord₁ x' y z z' htc] at hb1
        rw [← evalOBDD_splitAssign_topCompat hXY hord₂ x' y z z' htc] at hb2
        have hb3 := himp x' y z z' hy htc hb1 hb2
        rw [evalOBDD_splitAssign_topCompat hXY hord₃ x' y z z' htc, ht3] at hb3
        exact hb3)
    gs (GsExtends.refl hwf)
  obtain ⟨hext, hlen, hWlen, hW⟩ := hbt
  dsimp only [interpPairTable]
  refine ⟨hext, ?_, hWlen, fun u hu => (hW u hu).1,
    fun x z hx => ?_, fun z u hu hw y hy => (hW u hu).2.2 z hw y hy⟩
  · simpa only [Nat.mul_assoc] using hlen
  · have ht_lt := (topTarget_spec K hK_le hord₃ (splitAssign x (fun _ => false) z)).1
    exact (hW _ ht_lt).2.1 x z hx rfl

private theorem lineWiresSpec_trueConst {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (S : SplitCNF nA nB nZ) (gs : List G) :
    WellOrderedOBDD π (OBDD.trueConst (nA + nB + nZ)) = true ∧
    LineWiresSpec ops π S (OBDD.trueConst (nA + nB + nZ)) gs [ops.const true] := by
  have hord : WellOrderedOBDD π (OBDD.trueConst (nA + nB + nZ)) = true := by
    simp [WellOrderedOBDD, OBDD.trueConst, OBDDNode.orderedAt]
  obtain ⟨hK_le, _, _, _⟩ := xCutRank_spec nA nB nZ π
  refine ⟨hord, rfl, ?_, ?_, ?_⟩
  · intro u hu
    have hu0 : u = 0 := by change u < 1 at hu; omega
    subst hu0; exact laws.valid_const true gs.length
  · intro x z _
    have ht_lt := (topTarget_spec (xCutRank nA nB nZ π) hK_le hord (splitAssign x (fun _ => false) z)).1
    have ht0 : topTarget π (xCutRank nA nB nZ π) (OBDD.trueConst (nA + nB + nZ))
        (splitAssign x (fun _ => false) z) = 0 := by
      change _ < 1 at ht_lt; omega
    rw [ht0]; exact laws.eval_const z gs true
  · intro _ u hu _ _ _
    have hu0 : u = 0 := by change u < 1 at hu; omega
    subst hu0; rfl

private def activeClauseLits {N : Nat} (c : Clause N) (D : OBDD N) : List (Lit N) :=
  D.nodes.flatMap fun nd =>
    match nd with
    | .branch v _ _ =>
        (if decide ((⟨v, false⟩ : Lit N) ∈ c) then [⟨v, false⟩] else []) ++
        (if decide ((⟨v, true⟩ : Lit N) ∈ c) then [⟨v, true⟩] else [])
    | _ => []

private theorem activeClauseLits_spec {N : Nat} (c : Clause N) (D : OBDD N) :
    (activeClauseLits c D).length ≤ 2 * D.size ∧
    (∀ l ∈ activeClauseLits c D, l ∈ c) ∧
    (c.any (fun l => !appearsInOBDD l.var D) = false →
      ∀ l ∈ c, l ∈ activeClauseLits c D) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [activeClauseLits, OBDD.size]
    induction D.nodes with
    | nil => simp
    | cons nd ns ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons]
        rcases nd with _ | _ | ⟨v, _, _⟩
        · simp only [List.length_nil]; omega
        · simp only [List.length_nil]; omega
        · have h1 : (if decide ((⟨v, false⟩ : Lit N) ∈ c) then [(⟨v, false⟩ : Lit N)] else []).length ≤ 1 := by
            dcases hf : ((⟨v, false⟩ : Lit N) ∈ c) <;> simp [hf]
          have h2 : (if decide ((⟨v, true⟩ : Lit N) ∈ c) then [(⟨v, true⟩ : Lit N)] else []).length ≤ 1 := by
            dcases ht : ((⟨v, true⟩ : Lit N) ∈ c) <;> simp [ht]
          rw [List.length_append]; omega
  · intro l hl
    simp only [activeClauseLits, List.mem_flatMap] at hl
    obtain ⟨nd, _, hnd⟩ := hl
    rcases nd with _ | _ | ⟨v, _, _⟩
    · cases hnd
    · cases hnd
    · rcases List.mem_append.mp hnd with hL | hR
      · dcases hf : ((⟨v, false⟩ : Lit N) ∈ c)
        · simp only [decide_eq_true hf, ↓reduceIte, List.mem_singleton] at hL; exact hL ▸ hf
        · simp only [decide_eq_false hf, Bool.false_eq_true, ↓reduceIte] at hL; cases hL
      · dcases ht : ((⟨v, true⟩ : Lit N) ∈ c)
        · simp only [decide_eq_true ht, ↓reduceIte, List.mem_singleton] at hR; exact hR ▸ ht
        · simp only [decide_eq_false ht, Bool.false_eq_true, ↓reduceIte] at hR; cases hR
  · intro hany l hlc
    have hap : appearsInOBDD l.var D = true := by
      cases h : appearsInOBDD l.var D with
      | true => rfl
      | false =>
          have ha : c.any (fun lt => !appearsInOBDD lt.var D) = true :=
            List.any_eq_true.mpr ⟨l, hlc, by simp [h]⟩
          rw [hany] at ha; cases ha
    simp only [appearsInOBDD, List.any_eq_true] at hap
    obtain ⟨nd, hnd_mem, hnd_eq⟩ := hap
    rcases nd with _ | _ | ⟨v, lo, hi⟩
    · cases hnd_eq
    · cases hnd_eq
    · have hvl : v = l.var := of_decide_eq_true hnd_eq
      subst hvl
      simp only [activeClauseLits, List.mem_flatMap]
      refine ⟨.branch l.var lo hi, hnd_mem, List.mem_append.mpr ?_⟩
      rcases l with ⟨v, s⟩
      cases s with
      | false => exact Or.inl (by simp [decide_eq_true hlc])
      | true => exact Or.inr (by simp [decide_eq_true hlc])

private def interpAClauseLit {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (D₃ : OBDD (nA + nB + nZ))
    (u : Nat) (l : Lit (nA + nB + nZ)) (gs : List G) : List G × W :=
  let tC := OBDD.trueConst (nA + nB + nZ)
  let tW := [ops.const true]
  if hX : l.var.val < nA then
    evalTripleRoot ops π tC tC D₃ tW tW (some (⟨l.var.val, hX⟩, l.sign)) none u gs
  else if _hY : l.var.val < nA + nB then
    (gs, ops.const false)
  else
    let k₀ : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
    let zf := if ops.exactZ then none else some k₀
    let s₀ := if ops.exactZ then l.sign else true
    let r1 := evalTripleRoot ops π tC tC D₃ tW tW none zf u gs
    ops.mkZLitAnd r1.1 k₀ s₀ r1.2

private def interpAClauseNode {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (D₃ : OBDD (nA + nB + nZ)) :
    List (Lit (nA + nB + nZ)) → Nat → List G → List G × W
  | [], _, gs => (gs, ops.const false)
  | l :: ls, u, gs =>
      let r1 := interpAClauseLit ops π D₃ u l gs
      let r2 := interpAClauseNode ops π D₃ ls u r1.1
      ops.mkOr r2.1 r1.2 r2.2

private theorem interpAClauseTable_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    (S : SplitCNF nA nB nZ)
    (hzA : ops.exactZ = true ∨ S.zPosOnlyInA)
    {c : Clause (nA + nB + nZ)} (hcA : c ∈ S.clausesA)
    {D₃ : OBDD (nA + nB + nZ)} (hord₃ : WellOrderedOBDD π D₃ = true)
    (himp_c : ∀ a : Assignment (nA + nB + nZ), c.eval a = true → evalOBDD D₃ a = true)
    (hany_f : c.any (fun l => !appearsInOBDD l.var D₃) = false)
    {gs : List G} (hwf : ops.wfGs gs) :
    let lits := activeClauseLits c D₃
    let res := buildNodeTable (interpAClauseNode ops π D₃ lits) D₃.size gs
    GsExtends ops gs res.1 ∧
    res.1.length ≤ gs.length + 10 * D₃.size * D₃.size * D₃.size ∧
    LineWiresSpec ops π S D₃ res.1 res.2 := by
  intro lits res
  dsimp only [res]
  let K := xCutRank nA nB nZ π
  obtain ⟨hK_le, _, _, _⟩ := xCutRank_spec nA nB nZ π
  obtain ⟨hlits_len, hlits_in, hlits_all⟩ := activeClauseLits_spec c D₃
  have hc_onlyXZ : isAClause nA nB nZ c = true := S.onlyXZ c hcA
  have hsz_pos : 1 ≤ D₃.size :=
    Nat.succ_le_of_lt (Nat.zero_lt_of_lt (wellOrderedOBDD_iff.mp hord₃).1)
  have hlit_step : ∀ (u : Nat) (l : Lit (nA + nB + nZ)), l ∈ c →
      ∀ gs₁ : List G, ops.wfGs gs₁ →
        let r := interpAClauseLit ops π D₃ u l gs₁
        GsExtends ops gs₁ r.1 ∧
        r.1.length ≤ gs₁.length + (3 * D₃.size + 1) ∧
        ops.validW r.1.length r.2 = true ∧
        (∀ x z, l.eval (splitAssign x (fun _ => false) z) = true →
          topTarget π K D₃ (splitAssign x (fun _ => false) z) = u →
          ops.evalW z r.1 r.2 = true) ∧
        (∀ z, ops.evalW z r.1 r.2 = true →
          ∀ y : Assignment nB,
            (evalOBDDNodes (splitAssign (fun _ => false) y z) D₃.nodes []).getD u false = true) := by
    intro u l hlc gs₁ hwf₁
    obtain ⟨htord, htSpec⟩ := lineWiresSpec_trueConst laws π S gs₁
    dsimp only [interpAClauseLit]
    dcases hX : l.var.val < nA
    · simp only [hX, ↓reduceDIte]
      let i₀ : Fin nA := ⟨l.var.val, hX⟩
      have hlv : l.var = splitVarX nA nB nZ i₀ := Fin.ext rfl
      obtain ⟨hextR, hlenR, hvalR, hspR⟩ :=
        evalTripleRoot_spec laws hXY htord htord hord₃ (GsExtends.refl hwf₁)
          htSpec.2.1 htSpec.2.1 (some (i₀, l.sign)) none u
      have ht_sz : (OBDD.trueConst (nA + nB + nZ)).size = 1 := rfl
      rw [ht_sz] at hlenR
      simp only [Nat.mul_one, Nat.one_mul] at hlenR
      refine ⟨hextR, by dsimp only [i₀] at hlenR; omega, hvalR,
        fun x z hl_ev ht => ?_, fun z hw y => ?_⟩
      · have hxi : x i₀ = l.sign := by
          dsimp only [Lit.eval] at hl_ev
          rw [hlv, splitAssign_varX] at hl_ev
          exact beq_iff_eq.mp hl_ev
        refine (hspR z (fun _ h => by cases h)).1 x hxi ?_ ?_ ht
        · have h0 := (topTarget_spec K hK_le htord (splitAssign x (fun _ => false) z)).1
          have hz0 : topTarget π K (OBDD.trueConst (nA + nB + nZ)) (splitAssign x (fun _ => false) z) = 0 := by
            rw [ht_sz] at h0; omega
          rw [hz0]; exact laws.eval_const z gs₁ true
        · have h0 := (topTarget_spec K hK_le htord (splitAssign x (fun _ => false) z)).1
          have hz0 : topTarget π K (OBDD.trueConst (nA + nB + nZ)) (splitAssign x (fun _ => false) z) = 0 := by
            rw [ht_sz] at h0; omega
          rw [hz0]; exact laws.eval_const z gs₁ true
      · obtain ⟨x', z', hxi', _, htc, _, _, ht3⟩ := (hspR z (fun _ h => by cases h)).2 hw
        have hl_sat : l.eval (splitAssign x' y z') = true := by
          dsimp only [Lit.eval]; rw [hlv, splitAssign_varX, hxi']; exact beq_self_eq_true _
        have hc_sat : c.eval (splitAssign x' y z') = true :=
          (Clause.eval_eq_true_iff c _).mpr ⟨l, hlc, hl_sat⟩
        have hd3 := himp_c (splitAssign x' y z') hc_sat
        rw [evalOBDD_splitAssign_topCompat hXY hord₃ x' y z z' htc, ht3] at hd3
        exact hd3
    · dcases hY : l.var.val < nA + nB
      · exfalso
        have hnotY : (!isVarY nA nB nZ l.var) = true := (List.all_eq_true.mp hc_onlyXZ) l hlc
        dsimp only [isVarY] at hnotY
        have hT : (decide (nA ≤ l.var.val) && decide (l.var.val < nA + nB)) = true :=
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true (Nat.le_of_not_lt hX), decide_eq_true hY⟩
        rw [hT] at hnotY; cases hnotY
      · simp only [hX, hY, ↓reduceDIte]
        let k₀ : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
        have hlv : l.var = splitVarZ nA nB nZ k₀ := Fin.ext (by dsimp [splitVarZ, k₀]; omega)
        have hsign_eq : (if ops.exactZ then l.sign else true) = l.sign := by
          rcases hzA with hex | hposA
          · rw [hex]; rfl
          · have hZ : isVarZ nA nB nZ l.var = true := by dsimp [isVarZ]; exact decide_eq_true (by omega)
            rw [hposA c hcA l hlc hZ]; cases ops.exactZ <;> rfl
        let zf := if ops.exactZ then none else some k₀
        let s₀ := if ops.exactZ then l.sign else true
        let r1 := evalTripleRoot ops π (OBDD.trueConst (nA + nB + nZ)) (OBDD.trueConst (nA + nB + nZ))
          D₃ [ops.const true] [ops.const true] none zf u gs₁
        obtain ⟨hextR, hlenR, hvalR, hspR⟩ :=
          evalTripleRoot_spec laws hXY htord htord hord₃ (GsExtends.refl hwf₁)
            htSpec.2.1 htSpec.2.1 none zf u
        have ht_sz : (OBDD.trueConst (nA + nB + nZ)).size = 1 := rfl
        have hlenR' : r1.1.length ≤ gs₁.length + 3 * D₃.size := by
          change (evalTripleRoot ops π (OBDD.trueConst (nA + nB + nZ)) (OBDD.trueConst (nA + nB + nZ))
            D₃ [ops.const true] [ops.const true] none zf u gs₁).1.length ≤ _
          rw [ht_sz] at hlenR; simpa using hlenR
        obtain ⟨hextL, hlenL, hvalL, hevL⟩ :=
          laws.mkZLitAnd_spec r1.1 k₀ s₀ r1.2 hextR.2.1 hvalR
        have hs0_ok : ops.exactZ = true ∨ s₀ = true := by
          dsimp only [s₀]; cases ops.exactZ <;> [exact Or.inr rfl; exact Or.inl rfl]
        refine ⟨GsExtends.trans hextR hextL,
          by
            have hL' : (ops.mkZLitAnd r1.1 k₀ s₀ r1.2).1.length ≤ r1.1.length + 1 := hlenL
            exact Nat.le_trans hL' (by omega),
          hvalL, fun x z hl_ev ht => ?_, fun z hw y => ?_⟩
        · rw [hevL z hs0_ok]
          have hzk : z k₀ = l.sign := by
            dsimp only [Lit.eval] at hl_ev; rw [hlv, splitAssign_varZ] at hl_ev
            exact beq_iff_eq.mp hl_ev
          have hzf_sat : ∀ k₁, zf = some k₁ → z k₁ = true := by
            intro k₁ hk₁; dsimp only [zf] at hk₁
            cases hex : ops.exactZ
            · rw [hex] at hk₁ hsign_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hk₁ hsign_eq
              injection hk₁ with heq; subst heq; rw [hzk, ← hsign_eq]
            · rw [hex] at hk₁; simp at hk₁
          have hr1_t : ops.evalW z r1.1 r1.2 = true := by
            refine (hspR z hzf_sat).1 x trivial ?_ ?_ ht
            · have h0 := (topTarget_spec K hK_le htord (splitAssign x (fun _ => false) z)).1
              have hz0 : topTarget π K (OBDD.trueConst (nA + nB + nZ)) (splitAssign x (fun _ => false) z) = 0 := by
                rw [ht_sz] at h0; omega
              rw [hz0]; exact laws.eval_const z gs₁ true
            · have h0 := (topTarget_spec K hK_le htord (splitAssign x (fun _ => false) z)).1
              have hz0 : topTarget π K (OBDD.trueConst (nA + nB + nZ)) (splitAssign x (fun _ => false) z) = 0 := by
                rw [ht_sz] at h0; omega
              rw [hz0]; exact laws.eval_const z gs₁ true
          exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (by dsimp only [s₀]; rw [hzk, hsign_eq]), hr1_t⟩
        · rw [hevL z hs0_ok] at hw
          obtain ⟨hzk_b, hr1_t⟩ := Bool.and_eq_true_iff.mp hw
          have hzk : z k₀ = l.sign := by
            have := beq_iff_eq.mp hzk_b; dsimp only [s₀] at this; rwa [hsign_eq] at this
          have hzf_sat : ∀ k₁, zf = some k₁ → z k₁ = true := by
            intro k₁ hk₁; dsimp only [zf] at hk₁
            cases hex : ops.exactZ
            · rw [hex] at hk₁ hsign_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hk₁ hsign_eq
              injection hk₁ with heq; subst heq; rw [hzk, ← hsign_eq]
            · rw [hex] at hk₁; simp at hk₁
          obtain ⟨x', z', _, hzf', htc, _, _, ht3⟩ := (hspR z hzf_sat).2 hr1_t
          have hzk' : z' k₀ = l.sign := by
            cases hex : ops.exactZ
            · have hk_true : z' k₀ = true := by
                apply hzf' k₀; dsimp only [zf]; simp [hex]
              rw [hex] at hsign_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hsign_eq
              rw [hk_true, ← hsign_eq]
            · dcases hrk_k : K ≤ (π.symm (splitVarZ nA nB nZ k₀)).val
              · rw [htc.1 k₀ hrk_k, hzk]
              · have hstep_z := htc.2 k₀ (Nat.lt_of_not_le hrk_k)
                rw [hex] at hstep_z
                have hz'_eq : z' k₀ = z k₀ := beq_iff_eq.mp (by simpa [zStepAllowed] using hstep_z)
                rw [hz'_eq, hzk]
          have hl_sat : l.eval (splitAssign x' y z') = true := by
            dsimp only [Lit.eval]; rw [hlv, splitAssign_varZ, hzk']; exact beq_self_eq_true _
          have hc_sat : c.eval (splitAssign x' y z') = true :=
            (Clause.eval_eq_true_iff c _).mpr ⟨l, hlc, hl_sat⟩
          have hd3 := himp_c (splitAssign x' y z') hc_sat
          rw [evalOBDD_splitAssign_topCompat hXY hord₃ x' y z z' htc, ht3] at hd3
          exact hd3
  have hfold_lits : ∀ (u : Nat) (ls : List (Lit (nA + nB + nZ))),
      (∀ l ∈ ls, l ∈ c) →
      ∀ gs₁ : List G, ops.wfGs gs₁ →
        let r := interpAClauseNode ops π D₃ ls u gs₁
        GsExtends ops gs₁ r.1 ∧
        r.1.length ≤ gs₁.length + (3 * D₃.size + 2) * ls.length ∧
        ops.validW r.1.length r.2 = true ∧
        (∀ x z, (∃ l ∈ ls, l.eval (splitAssign x (fun _ => false) z) = true) →
          topTarget π K D₃ (splitAssign x (fun _ => false) z) = u →
          ops.evalW z r.1 r.2 = true) ∧
        (∀ z, ops.evalW z r.1 r.2 = true →
          ∀ y : Assignment nB,
            (evalOBDDNodes (splitAssign (fun _ => false) y z) D₃.nodes []).getD u false = true) := by
    intro u ls
    induction ls with
    | nil =>
        intro _ gs₁ hwf₁
        dsimp only [interpAClauseNode]
        refine ⟨GsExtends.refl hwf₁, by simp, laws.valid_const false gs₁.length,
          (fun _ _ ⟨_, hl, _⟩ _ => by cases hl),
          (fun z hw _ => by rw [laws.eval_const] at hw; cases hw)⟩
    | cons l ls' ih =>
        intro hls gs₁ hwf₁
        dsimp only [interpAClauseNode]
        obtain ⟨hext1, hlen1, hval1, hA1, hB1⟩ := hlit_step u l (hls l List.mem_cons_self) gs₁ hwf₁
        set r1 := interpAClauseLit ops π D₃ u l gs₁
        obtain ⟨hext2, hlen2, hval2, hA2, hB2⟩ :=
          ih (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')) r1.1 hext1.2.1
        set r2 := interpAClauseNode ops π D₃ ls' u r1.1
        have hv1_2 := hext2.2.2 r1.2 hval1
        obtain ⟨hextO, hlenO, hvalO, hevO⟩ := laws.mkOr_spec r2.1 r1.2 r2.2 hext2.2.1 hv1_2.1 hval2
        refine ⟨GsExtends.trans hext1 (GsExtends.trans hext2 hextO),
          by
            have h3 : (ops.mkOr r2.1 r1.2 r2.2).1.length ≤ r2.1.length + 1 := hlenO
            simp only [List.length_cons, Nat.mul_succ]; omega,
          hvalO, fun x z ⟨l', hl', hev_l'⟩ ht => ?_, fun z hw y => ?_⟩
        · rw [hevO z]
          rcases List.mem_cons.mp hl' with rfl | hmem
          · rw [hv1_2.2 z, hA1 x z hev_l' ht]; rfl
          · rw [hA2 x z ⟨l', hmem, hev_l'⟩ ht, Bool.or_true]
        · rw [hevO z] at hw
          rcases Bool.or_eq_true_iff.mp hw with hL | hR
          · rw [hv1_2.2 z] at hL; exact hB1 z hL y
          · exact hB2 z hR y
  have hM_le : (3 * D₃.size + 2) * lits.length ≤ 10 * D₃.size * D₃.size := by
    let s := D₃.size
    calc (3 * s + 2) * lits.length ≤ (3 * s + 2) * (2 * s) := Nat.mul_le_mul_left _ hlits_len
      _ = 3 * s * (2 * s) + 2 * (2 * s) := Nat.add_mul _ _ _
      _ = 6 * s * s + 4 * s := by
        have h6 : 3 * s * (2 * s) = 6 * s * s := by
          calc 3 * s * (2 * s) = 3 * (s * (2 * s)) := Nat.mul_assoc _ _ _
            _ = 3 * (2 * s * s) := by rw [Nat.mul_comm s (2 * s), Nat.mul_assoc]
            _ = 6 * s * s := by simp [← Nat.mul_assoc]
        have h4 : 2 * (2 * s) = 4 * s := by simp [← Nat.mul_assoc]
        rw [h6, h4]
      _ ≤ 6 * s * s + 4 * s * s := by
        have : 4 * s ≤ 4 * s * s := by simpa [Nat.mul_one] using Nat.mul_le_mul_left (4 * s) hsz_pos
        omega
      _ = 10 * s * s := by rw [← Nat.add_mul, ← Nat.add_mul]
  let P : Nat → List G → W → Prop := fun u g w =>
    (∀ x z, S.evalA x z = true →
      topTarget π K D₃ (splitAssign x (fun _ => false) z) = u →
      ops.evalW z g w = true) ∧
    (∀ z, ops.evalW z g w = true →
      ∀ y, S.evalB y z = true →
        (evalOBDDNodes (splitAssign (fun _ => false) y z) D₃.nodes []).getD u false = true)
  have hbt := buildNodeTable_spec (ops := ops) (gs_in := gs) (P := P)
    (fun u _ _ _ hext hv hp =>
      ⟨fun x z hx ht => by rw [(hext.2.2 _ hv).2 z]; exact hp.1 x z hx ht,
       fun z hw y hy => by rw [(hext.2.2 _ hv).2 z] at hw; exact hp.2 z hw y hy⟩)
    (interpAClauseNode ops π D₃ lits) (10 * D₃.size * D₃.size) D₃.size
    (fun u _ gs₁ hext₁ => by
      obtain ⟨hextF, hlenF, hvalF, hAF, hBF⟩ := hfold_lits u lits hlits_in gs₁ hext₁.2.1
      refine ⟨hextF, Nat.le_trans hlenF (Nat.add_le_add_left hM_le _), hvalF,
        fun x z hx ht => ?_, fun z hw y _ => hBF z hw y⟩
      have hc_ev : c.eval (splitAssign x (fun _ => false) z) = true :=
        (CNF.eval_eq_true_iff S.clausesA _).mp hx c hcA
      obtain ⟨l, hlc, hlev⟩ := (Clause.eval_eq_true_iff c _).mp hc_ev
      exact hAF x z ⟨l, hlits_all hany_f l hlc, hlev⟩ ht)
    gs (GsExtends.refl hwf)
  obtain ⟨hext, hlen, hWlen, hW⟩ := hbt
  refine ⟨hext, ?_, hWlen, fun u hu => (hW u hu).1,
    fun x z hx => ?_, fun z u hu hw y hy => (hW u hu).2.2 z hw y hy⟩
  · simpa only [Nat.mul_assoc] using hlen
  · have ht_lt := (topTarget_spec K hK_le hord₃ (splitAssign x (fun _ => false) z)).1
    exact (hW _ ht_lt).2.1 x z hx rfl

private def interpOBDDStep {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (S : SplitCNF nA nB nZ)
    (prev : List (OBDD (nA + nB + nZ) × List W))
    (gs : List G) (s : OBDDProjStep (nA + nB + nZ)) : List G × List W :=
  let tC := OBDD.trueConst (nA + nB + nZ)
  let tW := [ops.const true]
  match s with
  | .axiomClause c D₃ =>
      if decide (c ∈ S.clausesA) then
        if c.any (fun l => !appearsInOBDD l.var D₃) then
          interpPairTable ops π tC tC D₃ tW tW gs
        else
          buildNodeTable (interpAClauseNode ops π D₃ (activeClauseLits c D₃)) D₃.size gs
      else
        interpPairTable ops π tC tC D₃ tW tW gs
  | .conjImplies i j D₃ =>
      match prev[i]?, prev[j]? with
      | some (D₁, W₁), some (D₂, W₂) => interpPairTable ops π D₁ D₂ D₃ W₁ W₂ gs
      | _, _ => (gs, List.replicate D₃.size (ops.const false))
  | .projImplies i _ D₃ =>
      match prev[i]? with
      | some (D₁, W₁) => interpPairTable ops π D₁ D₁ D₃ W₁ W₁ gs
      | none => (gs, List.replicate D₃.size (ops.const false))

private theorem interpOBDDStep_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    (S : SplitCNF nA nB nZ)
    (hzA : ops.exactZ = true ∨ S.zPosOnlyInA)
    (hzB : ops.exactZ = true ∨ zNegOnlyInB S ∨ XBeforeYZ nA nB nZ π)
    (totalBnd : Nat)
    {prev : List (OBDD (nA + nB + nZ) × List W)} {gs : List G}
    (hwf : ops.wfGs gs)
    (hprev : ∀ p ∈ prev, p.1.size ≤ totalBnd ∧ WellOrderedOBDD π p.1 = true ∧
      LineWiresSpec ops π S p.1 gs p.2)
    {s : OBDDProjStep (nA + nB + nZ)}
    (hs_val : s.isValid π S.toCNF (prev.map Prod.fst) = true)
    (hs_sz : s.obdd.size ≤ totalBnd) :
    let res := interpOBDDStep ops π S prev gs s
    GsExtends ops gs res.1 ∧
    res.1.length ≤ gs.length + 10 * (totalBnd + 1) ^ 3 * s.obdd.size ∧
    WellOrderedOBDD π s.obdd = true ∧
    LineWiresSpec ops π S s.obdd res.1 res.2 := by
  intro res; dsimp only [res]
  have h10_cube : ∀ a b c : Nat, a ≤ totalBnd → b ≤ totalBnd → c ≤ totalBnd →
      3 * a * b * c * s.obdd.size ≤ 10 * (totalBnd + 1) ^ 3 * s.obdd.size := by
    intro a b c ha hb hc
    have habc : a * b * c ≤ (totalBnd + 1) ^ 3 := by
      calc a * b * c ≤ (totalBnd + 1) * (totalBnd + 1) * (totalBnd + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb))
            (Nat.le_succ_of_le hc)
        _ = (totalBnd + 1) ^ 3 := by simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
    calc 3 * a * b * c * s.obdd.size = 3 * (a * b * c) * s.obdd.size := by simp [Nat.mul_assoc]
      _ ≤ 10 * ((totalBnd + 1) ^ 3) * s.obdd.size :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) habc)
      _ = 10 * (totalBnd + 1) ^ 3 * s.obdd.size := by simp [Nat.mul_assoc]
  cases s with
  | axiomClause c D₃ =>
      simp only [OBDDProjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs_val
      obtain ⟨⟨hc_mem, hord₃⟩, himp⟩ := hs_val
      have himp_c : ∀ a, c.eval a = true → evalOBDD D₃ a = true := fun a hce =>
        ((obddImplies_iff (wellOrdered_clauseOBDD π c) hord₃).2.mp himp) a
          (by rw [evalOBDD_clauseOBDD]; exact hce)
      dsimp only [interpOBDDStep, OBDDProjStep.obdd] at hs_sz ⊢
      obtain ⟨htord, htSpec⟩ := lineWiresSpec_trueConst laws π S gs
      have ht_sz : (OBDD.trueConst (nA + nB + nZ)).size ≤ totalBnd + 1 := by
        change 1 ≤ totalBnd + 1; omega
      dcases hcA : c ∈ S.clausesA
      · simp only [decide_eq_true hcA, ↓reduceIte]
        cases hany : c.any (fun l => !appearsInOBDD l.var D₃) with
        | true =>
            simp only [↓reduceIte]
            obtain ⟨l₀, hl₀_mem, hl₀_na⟩ := List.any_eq_true.mp hany
            have hna : appearsInOBDD l₀.var D₃ = false := Bool.eq_false_iff.mpr (by simpa using hl₀_na)
            have htaut : ∀ a, evalOBDD D₃ a = true := by
              intro a
              have hup := evalOBDD_update_of_not_appears (WellOrderedOBDD.wellFormed hord₃).1 hna a l₀.sign
              rw [← hup]
              apply himp_c
              refine (Clause.eval_eq_true_iff c _).mpr ⟨l₀, hl₀_mem, ?_⟩
              simp [Lit.eval]
            obtain ⟨hext, hlen, hspec⟩ := interpPairTable_spec laws hXY S htord htord hord₃ hwf
              htSpec htSpec (fun x' y _ z' _ _ _ _ => htaut (splitAssign x' y z'))
            have hsz_b : 3 * 1 * 1 * D₃.size * D₃.size ≤ 10 * (totalBnd + 1) ^ 3 * D₃.size := by
              have h1 : 1 * D₃.size ≤ (totalBnd + 1) ^ 3 := by
                calc 1 * D₃.size ≤ 1 * (totalBnd + 1) * 1 := by simp; omega
                  _ ≤ (totalBnd + 1) * (totalBnd + 1) * (totalBnd + 1) :=
                    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.le_refl _)) (by omega)
                  _ = (totalBnd + 1) ^ 3 := by simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
              calc 3 * 1 * 1 * D₃.size * D₃.size = 3 * (1 * D₃.size) * D₃.size := by simp [Nat.mul_assoc]
                _ ≤ 10 * (totalBnd + 1) ^ 3 * D₃.size :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
            exact ⟨hext, Nat.le_trans hlen (Nat.add_le_add_left hsz_b _), hord₃, hspec⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hext, hlen, hspec⟩ :=
              interpAClauseTable_spec laws hXY S hzA hcA hord₃ himp_c hany hwf
            have hsz_b : 10 * D₃.size * D₃.size * D₃.size ≤ 10 * (totalBnd + 1) ^ 3 * D₃.size := by
              have hsq : D₃.size * D₃.size ≤ (totalBnd + 1) ^ 3 := by
                have h12 : D₃.size * D₃.size ≤ (totalBnd + 1) * (totalBnd + 1) :=
                  Nat.mul_le_mul (Nat.le_succ_of_le hs_sz) (Nat.le_succ_of_le hs_sz)
                calc D₃.size * D₃.size ≤ (totalBnd + 1) * (totalBnd + 1) * 1 := by simpa using h12
                  _ ≤ (totalBnd + 1) * (totalBnd + 1) * (totalBnd + 1) :=
                    Nat.mul_le_mul_left _ (by omega)
                  _ = (totalBnd + 1) ^ 3 := by simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
              calc 10 * D₃.size * D₃.size * D₃.size = 10 * (D₃.size * D₃.size) * D₃.size := by simp [Nat.mul_assoc]
                _ ≤ 10 * (totalBnd + 1) ^ 3 * D₃.size :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hsq)
            exact ⟨hext, Nat.le_trans hlen (Nat.add_le_add_left hsz_b _), hord₃, hspec⟩
      · simp only [decide_eq_false hcA, Bool.false_eq_true, ↓reduceIte]
        have hcB : c ∈ S.clausesB := by
          rcases List.mem_append.mp hc_mem with hA | hB
          · exact False.elim (hcA hA)
          · exact hB
        obtain ⟨hext, hlen, hspec⟩ := interpPairTable_spec laws hXY S htord htord hord₃ hwf
          htSpec htSpec (fun x' y z z' hy htc _ _ => by
            have hy' : S.evalB y z' = true := by
              rcases hzB with hex | hnegB | hXYZ
              · have hzeq : z' = z := by
                  funext k
                  dcases hk : xCutRank nA nB nZ π ≤ (π.symm (splitVarZ nA nB nZ k)).val
                  · exact htc.1 k hk
                  · have hs := htc.2 k (Nat.lt_of_not_le hk)
                    rw [hex] at hs; exact beq_iff_eq.mp (by simpa [zStepAllowed] using hs)
                rwa [hzeq]
              · refine evalB_antiMono_of_zNegOnlyInB hnegB y (fun k hzk' => ?_) hy
                dcases hk : xCutRank nA nB nZ π ≤ (π.symm (splitVarZ nA nB nZ k)).val
                · rw [← htc.1 k hk]; exact hzk'
                · have hs := htc.2 k (Nat.lt_of_not_le hk)
                  dsimp only [zStepAllowed] at hs
                  cases hex : ops.exactZ
                  · rw [hex, hzk'] at hs; simpa using hs
                  · rw [hex] at hs; exact (beq_iff_eq.mp (by simpa using hs)).symm.trans hzk'
              · have hzeq : z' = z := funext fun k =>
                  htc.1 k ((xCutRank_spec nA nB nZ π).2.2.2 hXYZ k)
                rwa [hzeq]
            have hce : c.eval (splitAssign x' y z') = true := by
              rw [clause_eval_splitAssign_of_isBClause (S.onlyYZ c hcB) x' (fun _ => false) y z']
              exact (CNF.eval_eq_true_iff S.clausesB _).mp hy' c hcB
            exact himp_c _ hce)
        have hsz_b : 3 * 1 * 1 * D₃.size * D₃.size ≤ 10 * (totalBnd + 1) ^ 3 * D₃.size := by
          have h1 : 1 * D₃.size ≤ (totalBnd + 1) ^ 3 := by
            calc 1 * D₃.size ≤ 1 * (totalBnd + 1) * 1 := by simp; omega
              _ ≤ (totalBnd + 1) * (totalBnd + 1) * (totalBnd + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.le_refl _)) (by omega)
              _ = (totalBnd + 1) ^ 3 := by simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
          calc 3 * 1 * 1 * D₃.size * D₃.size = 3 * (1 * D₃.size) * D₃.size := by simp [Nat.mul_assoc]
            _ ≤ 10 * (totalBnd + 1) ^ 3 * D₃.size :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) h1)
        exact ⟨hext, Nat.le_trans hlen (Nat.add_le_add_left hsz_b _), hord₃, hspec⟩
  | conjImplies i j D₃ =>
      dsimp only [OBDDProjStep.isValid, OBDDProjStep.obdd] at hs_val hs_sz ⊢
      dsimp only [interpOBDDStep]
      simp only [List.getElem?_map] at hs_val
      rcases hi : prev[i]? with _ | ⟨D₁, W₁⟩
      · rw [hi] at hs_val; cases hs_val
      · rcases hj : prev[j]? with _ | ⟨D₂, W₂⟩
        · rw [hi, hj] at hs_val; cases hs_val
        · rw [hi, hj] at hs_val
          simp only [Option.map_some, Bool.and_eq_true] at hs_val
          obtain ⟨hord₃, himpP⟩ := hs_val
          obtain ⟨hsz₁, hord₁, hL₁⟩ := hprev _ (List.mem_of_getElem? hi)
          obtain ⟨hsz₂, hord₂, hL₂⟩ := hprev _ (List.mem_of_getElem? hj)
          have himp12 := (obddImpliesPair_iff hord₁ hord₂ hord₃).2.mp himpP
          obtain ⟨hext, hlen, hspec⟩ := interpPairTable_spec laws hXY S hord₁ hord₂ hord₃ hwf hL₁ hL₂
            (fun x' y _ z' _ _ h1 h2 => himp12 (splitAssign x' y z') h1 h2)
          exact ⟨hext, Nat.le_trans hlen (Nat.add_le_add_left (h10_cube _ _ _ hsz₁ hsz₂ hs_sz) _),
            hord₃, hspec⟩
  | projImplies i v D₃ =>
      dsimp only [OBDDProjStep.isValid, OBDDProjStep.obdd] at hs_val hs_sz ⊢
      dsimp only [interpOBDDStep]
      simp only [List.getElem?_map] at hs_val
      rcases hi : prev[i]? with _ | ⟨D₁, W₁⟩
      · rw [hi] at hs_val; cases hs_val
      · rw [hi] at hs_val
        simp only [Option.map_some, Bool.and_eq_true] at hs_val
        obtain ⟨hord₃, himpE⟩ := hs_val
        obtain ⟨hsz₁, hord₁, hL₁⟩ := hprev _ (List.mem_of_getElem? hi)
        have hordE := (obddExists_spec hord₁ v).1
        have himp1 := (obddImplies_iff hordE hord₃).2.mp himpE
        obtain ⟨hext, hlen, hspec⟩ := interpPairTable_spec laws hXY S hord₁ hord₁ hord₃ hwf hL₁ hL₁
          (fun x' y _ z' _ _ h1 _ =>
            himp1 (splitAssign x' y z') (evalOBDD_imp_obddExists hord₁ v h1))
        exact ⟨hext, Nat.le_trans hlen (Nat.add_le_add_left (h10_cube _ _ _ hsz₁ hsz₁ hs_sz) _),
          hord₃, hspec⟩

private def interpOBDDProofRun {nA nB nZ : Nat} {W G : Type} (ops : CircuitOps nZ W G)
    (π : Equiv.Perm (Fin (nA + nB + nZ))) (S : SplitCNF nA nB nZ)
    (steps : List (OBDDProjStep (nA + nB + nZ))) :
    List G × List (OBDD (nA + nB + nZ) × List W) :=
  steps.foldl
    (fun st s =>
      let r := interpOBDDStep ops π S st.2 st.1 s
      (r.1, st.2 ++ [(s.obdd, r.2)]))
    ([], [])

private def lastRootWire {α W : Type} (defaultW : W) (ps : List (α × List W)) : W :=
  match ps.getLast? with
  | some (_, Ws) => Ws.getD 0 defaultW
  | none => defaultW

private theorem interpOBDDProofRun_spec {nA nB nZ : Nat} {W G : Type}
    {ops : CircuitOps nZ W G} (laws : CircuitOpsLaws ops)
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    (S : SplitCNF nA nB nZ)
    (hzA : ops.exactZ = true ∨ S.zPosOnlyInA)
    (hzB : ops.exactZ = true ∨ zNegOnlyInB S ∨ XBeforeYZ nA nB nZ π)
    (P : OBDDProjProof π S.toCNF) :
    let res := interpOBDDProofRun ops π S P.steps
    let wOut := lastRootWire (ops.const false) res.2
    ops.wfGs res.1 ∧
    ops.validW res.1.length wOut = true ∧
    res.1.length ≤ 10 * (P.totalSize + 1) ^ 3 * P.totalSize ∧
    (∀ z : Assignment nZ, (∃ x : Assignment nA, S.evalA x z = true) →
      ops.evalW z res.1 wOut = true) ∧
    (∀ z : Assignment nZ, (∃ y : Assignment nB, S.evalB y z = true) →
      ops.evalW z res.1 wOut = false) := by
  let B := P.totalSize
  have hloop : ∀ (ss : List (OBDDProjStep (nA + nB + nZ)))
      (prev : List (OBDD (nA + nB + nZ) × List W)) (gs : List G),
      ops.wfGs gs →
      (∀ p ∈ prev, p.1.size ≤ B ∧ WellOrderedOBDD π p.1 = true ∧
        LineWiresSpec ops π S p.1 gs p.2) →
      obddProjStepsValid π S.toCNF (prev.map Prod.fst) ss = true →
      prev.foldl (fun acc p => acc + p.1.size) 0 +
        ss.foldl (fun acc s => acc + s.obdd.size) 0 ≤ B →
      let st := ss.foldl (fun st s => let r := interpOBDDStep ops π S st.2 st.1 s
        (r.1, st.2 ++ [(s.obdd, r.2)])) (gs, prev)
      ops.wfGs st.1 ∧
      st.2.map Prod.fst = prev.map Prod.fst ++ ss.map OBDDProjStep.obdd ∧
      st.1.length ≤ gs.length + 10 * (B + 1) ^ 3 * ss.foldl (fun acc s => acc + s.obdd.size) 0 ∧
      (∀ p ∈ st.2, p.1.size ≤ B ∧ WellOrderedOBDD π p.1 = true ∧
        LineWiresSpec ops π S p.1 st.1 p.2) := by
    intro ss
    induction ss with
    | nil =>
        intro prev gs hwf hprev _ _
        exact ⟨hwf, by simp, by simp, hprev⟩
    | cons s ss' ih =>
        intro prev gs hwf hprev hval hsum
        simp only [obddProjStepsValid, Bool.and_eq_true] at hval
        simp only [List.foldl_cons, Nat.zero_add] at hsum
        rw [foldl_size_add_init (fun x : OBDDProjStep (nA + nB + nZ) => x.obdd.size) ss' s.obdd.size] at hsum
        have hs_sz : s.obdd.size ≤ B := by omega
        obtain ⟨hextS, hlenS, hordS, hLS⟩ :=
          interpOBDDStep_spec laws hXY S hzA hzB B hwf hprev hval.1 hs_sz
        dsimp only [List.foldl_cons]
        set r := interpOBDDStep ops π S prev gs s
        have hprev' : ∀ p ∈ prev ++ [(s.obdd, r.2)],
            p.1.size ≤ B ∧ WellOrderedOBDD π p.1 = true ∧ LineWiresSpec ops π S p.1 r.1 p.2 := by
          intro p hp
          rcases List.mem_append.mp hp with hp0 | hp1
          · obtain ⟨hsz0, hord0, hL0⟩ := hprev p hp0
            exact ⟨hsz0, hord0, LineWiresSpec.mono hord0 hextS hL0⟩
          · obtain rfl := List.mem_singleton.mp hp1
            exact ⟨hs_sz, hordS, hLS⟩
        have hmap_prev' : (prev ++ [(s.obdd, r.2)]).map Prod.fst = prev.map Prod.fst ++ [s.obdd] := by
          rw [List.map_append]; rfl
        have hsum' : (prev ++ [(s.obdd, r.2)]).foldl (fun acc p => acc + p.1.size) 0 +
            ss'.foldl (fun acc x => acc + x.obdd.size) 0 ≤ B := by
          rw [foldl_size_append (fun p => p.1.size) prev [(s.obdd, r.2)]]
          simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
          omega
        obtain ⟨hwf_f, hmap_f, hlen_f, hall_f⟩ :=
          ih (prev ++ [(s.obdd, r.2)]) r.1 hextS.2.1 hprev' (hmap_prev'.symm ▸ hval.2) hsum'
        dsimp only at hwf_f hmap_f hlen_f hall_f
        refine ⟨hwf_f, ?_, ?_, hall_f⟩
        · rw [hmap_f, hmap_prev', List.append_assoc]; rfl
        · simp only [List.foldl_cons, Nat.zero_add]
          rw [foldl_size_add_init (fun x : OBDDProjStep (nA + nB + nZ) => x.obdd.size) ss' s.obdd.size]
          rw [Nat.mul_add]; omega
  obtain ⟨hwf_out, hmap_out, hlen_out, hall_out⟩ :=
    hloop P.steps [] [] laws.wfGs_nil (fun _ h => by cases h) P.valid (by simp [B, OBDDProjProof.totalSize])
  dsimp only [interpOBDDProofRun] at *
  set res := P.steps.foldl (fun st s => let r := interpOBDDStep ops π S st.2 st.1 s
    (r.1, st.2 ++ [(s.obdd, r.2)])) ([], [])
  have hne_res : res.2 ≠ [] := by
    intro h
    have hm := congrArg List.length hmap_out
    rw [h] at hm
    simp only [List.length_nil, List.map_nil, List.nil_append, List.length_map] at hm
    exact P.nonempty (List.eq_nil_of_length_eq_zero hm.symm)
  dsimp only [lastRootWire]
  rw [List.getLast?_eq_some_getLast hne_res]
  rcases hgl_eq : res.2.getLast hne_res with ⟨lastD, lastW⟩
  dsimp only
  have hlast_mem : (lastD, lastW) ∈ res.2 := hgl_eq ▸ List.getLast_mem hne_res
  obtain ⟨_, hlast_ord, hlast_spec⟩ := hall_out (lastD, lastW) hlast_mem
  have hlast_fst : lastD = OBDD.falseConst (nA + nB + nZ) := by
    have hgl_map : (res.2.map Prod.fst).getLast? = (P.steps.map OBDDProjStep.obdd).getLast? := by
      rw [hmap_out]; rfl
    rw [List.getLast?_map, List.getLast?_eq_some_getLast hne_res, hgl_eq,
      List.getLast?_map, List.getLast?_eq_some_getLast P.nonempty] at hgl_map
    simp only [Option.map_some, Option.some.injEq] at hgl_map
    exact hgl_map.trans P.last_false
  have hf_sz : lastD.size = 1 := by rw [hlast_fst]; rfl
  dsimp only at hlast_ord hlast_spec
  have hval0 : ops.validW res.1.length (lastW.getD 0 (ops.const false)) = true :=
    hlast_spec.2.1 0 (by rw [hf_sz]; exact Nat.zero_lt_one)
  obtain ⟨hK_le, _, _, _⟩ := xCutRank_spec nA nB nZ π
  refine ⟨hwf_out, hval0, by simpa [B, OBDDProjProof.totalSize] using hlen_out,
    fun z ⟨x, hx⟩ => ?_, fun z ⟨y, hy⟩ => ?_⟩
  · have ht_lt := (topTarget_spec (xCutRank nA nB nZ π) hK_le hlast_ord
      (splitAssign x (fun _ => false) z)).1
    have ht0 : topTarget π (xCutRank nA nB nZ π) lastD (splitAssign x (fun _ => false) z) = 0 := by
      rw [hf_sz] at ht_lt; omega
    have hA := hlast_spec.2.2.1 x z hx
    rwa [ht0] at hA
  · cases hw : ops.evalW z res.1 (lastW.getD 0 (ops.const false)) with
    | false => rfl
    | true =>
        exfalso
        have hB := hlast_spec.2.2.2 z 0 (by rw [hf_sz]; exact Nat.zero_lt_one) hw y hy
        rw [hlast_fst] at hB
        cases hB

/-- Extract a general Boolean interpolant circuit (`InterpCircuit nZ`, outputting `false` on `A` and
`true` on `B`) from an `OBDD(∧, ∃)` refutation `P : OBDDProjProof π S.toCNF`. -/
def extractOBDDInterpolant {nA nB nZ : Nat} {π : Equiv.Perm (Fin (nA + nB + nZ))}
    (S : SplitCNF nA nB nZ) (P : OBDDProjProof π S.toCNF) : InterpCircuit nZ :=
  let res := interpOBDDProofRun (genCircuitOps nZ) π S P.steps
  let wPos := lastRootWire (.const false) res.2
  { gates := res.1 ++ [.not wPos], output := .gate res.1.length }

/-- **Theorem 2A — Krajíček's Feasible Interpolation for `OBDD(∧, ∃)` (`XBeforeY` Variable Orders):**
For any split CNF `S = A(x, z) ∧ B(y, z)`, any variable order `π` placing all private `X`-variables
before all private `Y`-variables (`XBeforeY nA nB nZ π`, with shared `Z`-variables interleaved at
arbitrary positions), and any `OBDDProjProof π S.toCNF` of total OBDD size `P.totalSize`,
`extractOBDDInterpolant S P` is a well-formed Boolean circuit of gate count
`≤ 10 * (P.totalSize + 1) ^ 4` outputting `false` whenever `∃ x, S.evalA x z = true` and `true`
whenever `∃ y, S.evalB y z = true`. -/
theorem obddProj_feasible_interpolation {nA nB nZ : Nat}
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    (S : SplitCNF nA nB nZ) (P : OBDDProjProof π S.toCNF) :
    let I := extractOBDDInterpolant S P
    I.WellFormed ∧
    I.size ≤ 10 * (P.totalSize + 1) ^ 4 ∧
    S.toCNF.Unsatisfiable ∧
    (∀ z : Assignment nZ, (∃ x : Assignment nA, S.evalA x z = true) → I.eval z = false) ∧
    (∀ z : Assignment nZ, (∃ y : Assignment nB, S.evalB y z = true) → I.eval z = true) := by
  intro I
  have hrun := interpOBDDProofRun_spec (genCircuitOps_laws nZ) hXY S (Or.inl rfl) (Or.inl rfl) P
  dsimp only [I, extractOBDDInterpolant]
  dsimp only at hrun
  set res := interpOBDDProofRun (genCircuitOps nZ) π S P.steps
  obtain ⟨hwf, hval0, hlen, hA, hB⟩ := hrun
  dsimp only [genCircuitOps] at hwf hval0 hA hB
  let wPos : InterpWire nZ := lastRootWire (.const false) res.2
  have hwfI : ({ gates := res.1 ++ [InterpGate.not wPos], output := InterpWire.gate res.1.length } :
      InterpCircuit nZ).WellFormed := by
    refine ⟨by simp [InterpWire.valid], fun i hi => ?_⟩
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_or_ge i res.1.length with hlt | hge
    · rw [List.getElem_append_left hlt]; exact hwf i hlt
    · have heq : i = res.1.length := by omega
      subst heq
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
      exact hval0
  have hszI : (res.1 ++ [InterpGate.not wPos]).length ≤ 10 * (P.totalSize + 1) ^ 4 := by
    rw [List.length_append, List.length_singleton]
    have hpow : 10 * (P.totalSize + 1) ^ 4 =
        10 * (P.totalSize + 1) ^ 3 * P.totalSize + 10 * (P.totalSize + 1) ^ 3 := by
      calc 10 * (P.totalSize + 1) ^ 4 = 10 * ((P.totalSize + 1) ^ 3 * (P.totalSize + 1)) := by
            rw [Nat.pow_succ]
        _ = 10 * (P.totalSize + 1) ^ 3 * (P.totalSize + 1) := by rw [Nat.mul_assoc]
        _ = 10 * (P.totalSize + 1) ^ 3 * P.totalSize + 10 * (P.totalSize + 1) ^ 3 := by
            rw [Nat.mul_add, Nat.mul_one]
    have hpos3 : 1 ≤ (P.totalSize + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
    have h10 : 1 ≤ 10 * (P.totalSize + 1) ^ 3 := Nat.le_trans hpos3 (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hevI : ∀ z : Assignment nZ,
      ({ gates := res.1 ++ [InterpGate.not wPos], output := InterpWire.gate res.1.length } :
        InterpCircuit nZ).eval z = !(wPos.eval z (evalInterpGates z res.1 [])) := by
    intro z
    dsimp only [InterpCircuit.eval, InterpWire.eval]
    rw [evalInterpGates_snoc_getD]
    rfl
  refine ⟨hwfI, hszI, obddProj_sound P, fun z hx => ?_, fun z hy => ?_⟩
  · rw [hevI z, hA z hx]; rfl
  · rw [hevI z, hB z hy]; rfl

/-- `obddProjCNFSystem` (and `obddConjCNFSystem`) satisfies `AdmitsFeasibleInterpolation` with
polynomial parameters `(c = 10, k = 4)`, transferring circuit/cryptographic separator barriers
directly via `feasible_interpolation_transfers_circuit_lower_bound`. -/
theorem obddProj_admits_feasible_interpolation :
    AdmitsFeasibleInterpolation obddProjCNFSystem 10 4 ∧
    AdmitsFeasibleInterpolation obddConjCNFSystem 10 4 := by
  refine ⟨fun split P => ?_, fun split P => ?_⟩
  · obtain ⟨hwf, hsz, _, hA, hB⟩ := obddProj_feasible_interpolation (xBeforeY_refl _ _ _) split P
    exact ⟨extractOBDDInterpolant split P, hwf, hsz, hA, hB⟩
  · let P' := obddConj_embeds_in_obddProj P
    obtain ⟨hwf, hsz, _, hA, hB⟩ := obddProj_feasible_interpolation (xBeforeY_refl _ _ _) split P'
    rw [(obddConj_embeds_in_obddProj_size P).1] at hsz
    exact ⟨extractOBDDInterpolant split P', hwf, hsz, hA, hB⟩

/-- Extract a negation-free `MonotoneCircuit nZ` (outputting `true` on `A` and `false` on `B`)
from an `OBDD(∧, ∃)` refutation `P : OBDDProjProof π S.toCNF`. -/
def extractMonotoneOBDDInterpolant {nA nB nZ : Nat} {π : Equiv.Perm (Fin (nA + nB + nZ))}
    (S : SplitCNF nA nB nZ) (P : OBDDProjProof π S.toCNF) : MonotoneCircuit nZ :=
  let res := interpOBDDProofRun (monoCircuitOps nZ) π S P.steps
  { gates := res.1, output := lastRootWire (.const false) res.2 }

/-- **Theorem 2B — Monotone Feasible Interpolation for `OBDD(∧, ∃)` (Krajíček 2008):**
Whenever shared `Z`-variables appear positively in `A` (`S.zPosOnlyInA`) and either negatively in
`B` (`zNegOnlyInB S`, allowing arbitrary `Z`-interleaving under `XBeforeY`) or after `X` in `π`
(`XBeforeYZ nA nB nZ π`), every `OBDDProjProof π S.toCNF` yields a well-formed negation-free
`MonotoneCircuit nZ` of size `≤ 10 * (P.totalSize + 1) ^ 4` separating `A` (`true`) from `B` (`false`). -/
theorem obddProj_monotone_feasible_interpolation {nA nB nZ : Nat}
    {π : Equiv.Perm (Fin (nA + nB + nZ))} (hXY : XBeforeY nA nB nZ π)
    (S : SplitCNF nA nB nZ) (hzPosA : S.zPosOnlyInA)
    (hzB : zNegOnlyInB S ∨ XBeforeYZ nA nB nZ π)
    (P : OBDDProjProof π S.toCNF) :
    let I := extractMonotoneOBDDInterpolant S P
    I.WellFormed ∧
    I.size ≤ 10 * (P.totalSize + 1) ^ 4 ∧
    S.toCNF.Unsatisfiable ∧
    (∀ z : Assignment nZ, (∃ x : Assignment nA, S.evalA x z = true) → I.eval z = true) ∧
    (∀ z : Assignment nZ, (∃ y : Assignment nB, S.evalB y z = true) → I.eval z = false) := by
  intro I
  have hrun := interpOBDDProofRun_spec (monoCircuitOps_laws nZ) hXY S (Or.inr hzPosA) (Or.inr hzB) P
  dsimp only [I, extractMonotoneOBDDInterpolant, MonotoneCircuit.WellFormed,
    MonotoneCircuit.size, MonotoneCircuit.eval]
  dsimp only at hrun
  set res := interpOBDDProofRun (monoCircuitOps nZ) π S P.steps
  obtain ⟨hwf, hval0, hlen, hA, hB⟩ := hrun
  dsimp only [monoCircuitOps] at hwf hval0 hA hB
  have hszI : res.1.length ≤ 10 * (P.totalSize + 1) ^ 4 := by
    have h4 : 10 * (P.totalSize + 1) ^ 3 * P.totalSize ≤ 10 * (P.totalSize + 1) ^ 4 := by
      calc 10 * (P.totalSize + 1) ^ 3 * P.totalSize
          ≤ 10 * (P.totalSize + 1) ^ 3 * (P.totalSize + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
        _ = 10 * ((P.totalSize + 1) ^ 3 * (P.totalSize + 1)) := by rw [Nat.mul_assoc]
        _ = 10 * (P.totalSize + 1) ^ 4 := by rw [← Nat.pow_succ]
    exact Nat.le_trans hlen h4
  exact ⟨⟨hval0, hwf⟩, hszI, obddProj_sound P, hA, hB⟩

/-- **Theorem 2C — Unconditional `2 ^ Ω(n ^ (1/8))` Exponential `OBDD(∧, ∃)` Lower Bound on
`Clique–Coloring` (`XBeforeY` Variable Orders):**
For every `t ≥ 2`, `n ≥ 256 * t ^ 8`, every variable order `π` placing private clique-witness
variables before private coloring-witness variables (`XBeforeY`, with the `n^2` edge variables
in **any** positions!), and every `OBDDProjProof π (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF`,
`2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4` (and hence `2 ^ (t / 4 - 1) ≤ P.totalSize`). -/
theorem obddProj_clique_coloring_exp_lower_bound {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {π : Equiv.Perm (Fin (ccTotalVars n (t ^ 2 + 1)))}
    (hXY : XBeforeY ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π)
    (P : OBDDProjProof π (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4 ∧
    (8 ≤ t → 2 ^ (t / 4 - 1) ≤ P.totalSize) := by
  let S := cliqueColoringSplitCNF n (t ^ 2 + 1)
  obtain ⟨_, hsz, _, hA, hB⟩ := obddProj_monotone_feasible_interpolation hXY S
    (cliqueColoringSplitCNF_zPosOnlyInA n (t ^ 2 + 1))
    (Or.inl (cliqueColoringSplitCNF_zNegOnlyInB n (t ^ 2 + 1))) P
  let I := extractMonotoneOBDDInterpolant S P
  have hsep : SeparatesCliqueColoring n (t ^ 2 + 1) I :=
    ⟨fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
     fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
  have hlow : 2 ^ t ≤ I.size := razborov_alon_boppana_exp_bound ht hn hsep
  have h1 : 2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4 := Nat.le_trans hlow hsz
  refine ⟨h1, fun ht8 => ?_⟩
  dcases hlt : P.totalSize < 2 ^ (t / 4 - 1)
  · exfalso
    have hq : t / 4 ≥ 2 := by omega
    have hle_pow : P.totalSize + 1 ≤ 2 ^ (t / 4 - 1) := Nat.succ_le_of_lt hlt
    have hp4 : (P.totalSize + 1) ^ 4 ≤ 2 ^ (4 * (t / 4 - 1)) := by
      calc (P.totalSize + 1) ^ 4 ≤ (2 ^ (t / 4 - 1)) ^ 4 := Nat.pow_le_pow_left hle_pow 4
        _ = 2 ^ ((t / 4 - 1) * 4) := (Nat.pow_mul 2 (t / 4 - 1) 4).symm
        _ = 2 ^ (4 * (t / 4 - 1)) := by rw [Nat.mul_comm]
    have h16 : 10 * (P.totalSize + 1) ^ 4 < 16 * 2 ^ (4 * (t / 4 - 1)) := by
      have hpos : 1 ≤ 2 ^ (4 * (t / 4 - 1)) := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul_left 10 hp4
      omega
    have h16_eq : 16 * 2 ^ (4 * (t / 4 - 1)) = 2 ^ (4 * (t / 4)) := by
      have hexp : 4 * (t / 4) = 4 * (t / 4 - 1) + 4 := by omega
      rw [hexp, Nat.pow_add, Nat.mul_comm]
    have hpow_le : 2 ^ (4 * (t / 4)) ≤ 2 ^ t :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_div_le t 4)
    omega
  · exact Nat.le_of_not_lt hlt

/-- **Superpolynomial `OBDD(∧, ∃)` Lower Bound on `Clique–Coloring` (`AdmitsBoolMonotoneInterpolation`):**
Wires `obddProj_monotone_feasible_interpolation` directly into `boolMonotoneInterpolation_superpoly_lower_bound`:
for every degree `d` and constant `A`, for all sufficiently large `n`, there exists `k ≤ n` such that
every `OBDDProjProof π` of `cliqueColoringSplitCNF n k` under any `XBeforeY` variable order `π`
has `totalSize > A * n ^ d`. -/
theorem obddProj_clique_coloring_superpoly_lower_bound (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ (π : Equiv.Perm (Fin (ccTotalVars n k))),
          XBeforeY (k * n) (n * (k - 1)) (n * n) π →
          ∀ P : OBDDProjProof π (cliqueColoringSplitCNF n k).toCNF,
            A * n ^ d < P.totalSize := by
  let RefSize : Nat → Nat → Nat → Prop := fun n k s =>
    ∃ (π : Equiv.Perm (Fin (ccTotalVars n k))),
      XBeforeY (k * n) (n * (k - 1)) (n * n) π ∧
      ∃ P : OBDDProjProof π (cliqueColoringSplitCNF n k).toCNF, P.totalSize = s
  have hinterp : AdmitsBoolMonotoneInterpolation RefSize 160 4 := by
    rintro n k s ⟨π, hXY, P, rfl⟩
    let S := cliqueColoringSplitCNF n k
    obtain ⟨_, hsz, _, hA, hB⟩ := obddProj_monotone_feasible_interpolation hXY S
      (cliqueColoringSplitCNF_zPosOnlyInA n k)
      (Or.inl (cliqueColoringSplitCNF_zNegOnlyInB n k)) P
    set I := extractMonotoneOBDDInterpolant S P
    refine ⟨I, ?_,
      fun K hK => hA (cliqueAssign K) (cliqueColoringSplitCNF_evalA_of_clique hK),
      fun col => hB (coloringAssign col) (cliqueColoringSplitCNF_evalB_of_coloring col)⟩
    dcases hs0 : P.totalSize = 0
    · rw [hs0] at hsz ⊢; omega
    · have h2s : P.totalSize + 1 ≤ 2 * P.totalSize := by omega
      calc I.size ≤ 10 * (P.totalSize + 1) ^ 4 := hsz
        _ ≤ 10 * (2 * P.totalSize) ^ 4 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left h2s 4)
        _ = 10 * (2 ^ 4 * P.totalSize ^ 4) := by rw [Nat.mul_pow]
        _ = 160 * P.totalSize ^ 4 := by omega
        _ ≤ 160 * P.totalSize ^ 4 + 160 := Nat.le_add_right _ _
  obtain ⟨N, hN⟩ := boolMonotoneInterpolation_superpoly_lower_bound hinterp A d
  exact ⟨N, fun n hn =>
    let ⟨k, hkn, hk⟩ := hN n hn
    ⟨k, hkn, fun π hXY P => hk P.totalSize ⟨π, hXY, P, rfl⟩⟩⟩

end PNP.OBDDFeasibleInterpolation
