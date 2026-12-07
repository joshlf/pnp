/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Jones83RelyGuaranteeSemCore

/-!
# Compositional Rely-Guarantee Proof System (Jones 1983)

This module formalizes the compositional Rely-Guarantee proof system `RGProof P R G Q c` of
Cliff B. Jones (*Tentative steps toward a development method for interfering programs*,
*ACM Transactions on Programming Languages and Systems* **5**(4):596–619, October 1983,
`doi:10.1145/69575.69577`), together with derived compositional combinators (symmetric and
`n`-thread parallel rules) and weakened proof systems isolating the necessity of stability and
rely/guarantee compatibility.

## Architecture

1. **Compositional Rely-Guarantee Proof Rules (`RGProof`):**
   - `skip`, `assign`, `cas`, `await`: atomic rules checking precondition stability `Stable P R`,
     single-step guarantee conformance `G`, single-step postcondition establishment `Q`, and
     relational postcondition stability `StableRel Q R`.
   - `seq`: sequential composition via relational composition `RelComp Q₁ Q₂`.
   - `if_`: conditional rule preserving left-stability `StableLeft Q R` across pre-branch
     environment interference.
   - `while_`: loop rule with stable invariant `I`, reflexive-transitive body relation `Q_iter`
     containing both `R` and `Q_body`, and stable exit assertion `P_exit`.
   - `par` (**Flagship Compositional Parallel Rule**): from `RGProof P R₁ G₁ Q₁ c₁` and
     `RGProof P R₂ G₂ Q₂ c₂` with mutual compatibility `SubRel G₁ R₂` (`G₁ ⊆ R₂`) and
     `SubRel G₂ R₁` (`G₂ ⊆ R₁`), deduce
     `RGProof P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)`.
   - `conseq`: strengthening `P` and `R` (`R ⊆ R'`), weakening `G` (`G' ⊆ G`) and `Q` (with
     access to initial `P σ₀`).
2. **Derived Compositional Combinators (`parList`, `parN`, `rgProof_parList`):**
   - Unlike the Owicki–Gries (1976) method, which requires pairwise interference-freedom checks
     across every proof outline assertion (`O(m · n)` checks across `2` threads, quadratic in the
     number of threads), `RGProof.par` inspects only the abstract `(Rᵢ, Gᵢ)` contracts.
   - `rgProof_parList` and `rgProof_parN` verify arbitrary `n`-thread parallel compositions in
     linearly many independent component proofs (`n` proofs under a shared self-compatible
     contract `SubRel G R`).
3. **Defective Variants for Sharpness Analysis:**
   - `RGProofNoCompat`: omits `SubRel G₁ R₂` from the parallel rule (retaining `SubRel G₂ R₁`).
   - `RGProofUnstablePre`: omits `Stable P R` from `assign` (retaining `StableRel Q R`).
   - `RGProofUnstablePost`: omits `StableRight Q R` from `assign` (retaining `Stable P R` and
     `StableLeft Q R`).

## Prior Art

Based on Cliff B. Jones (1981 PhD; 1983 TOPLAS, `doi:10.1145/69575.69577`), Xu, de Roever, and
He (1997, *The rely-guarantee method for verifying shared variable concurrent programs*), Leonor
Prensa Nieto's Isabelle/HOL mechanization (`HOL-Rely_Guarantee`, 2003), and Vafeiadis and
Parkinson's RGSep (2007).
-/

set_option autoImplicit false

namespace PNP.Jones83CompositionalProofRulesCore

open PNP.Jones83RelyGuaranteeSemCore

/-! ### Section 1: The Compositional Rely-Guarantee Proof System (`RGProof`) -/

/-- **Compositional Rely-Guarantee Proof System (`RGProof P R G Q c`):**
Derives that command `c`, started in any state satisfying `P` under environment transitions
satisfying `R`, guarantees every program transition satisfies `G` and every terminating
execution links initial and final states by `Q`. -/
inductive RGProof {Var : Type} [DecidableEq Var] :
    Pred Var → Rel Var → Rel Var → Rel Var → Cmd Var → Prop where
  | skip {P : Pred Var} {R G Q : Rel Var}
      (hP : Stable P R)
      (hG : ∀ σ, P σ → G σ σ)
      (hQ : ∀ σ, P σ → Q σ σ)
      (hQR : StableRight Q R) :
      RGProof P R G Q .skip
  | assign {P : Pred Var} {R G Q : Rel Var} (x : Var) (e : AExpr Var)
      (hP : Stable P R)
      (hG : ∀ σ, P σ → G σ (updateState σ x (e.eval σ)))
      (hQ : ∀ σ, P σ → Q σ (updateState σ x (e.eval σ)))
      (hQStab : StableRel Q R) :
      RGProof P R G Q (.assign x e)
  | cas {P : Pred Var} {R G Q : Rel Var}
      (x : Var) (expected desired : AExpr Var) (res : Option Var)
      (hP : Stable P R)
      (hG : ∀ σ, P σ → G σ (casUpdate x expected desired res σ))
      (hQ : ∀ σ, P σ → Q σ (casUpdate x expected desired res σ))
      (hQStab : StableRel Q R) :
      RGProof P R G Q (.cas x expected desired res)
  | await {P : Pred Var} {R G Q : Rel Var}
      (b : BExpr Var) (f : State Var → State Var)
      (hP : Stable P R)
      (hG : ∀ σ, P σ → b.eval σ = true → G σ (f σ))
      (hQ : ∀ σ, P σ → b.eval σ = true → Q σ (f σ))
      (hQStab : StableRel Q R) :
      RGProof P R G Q (.await b f)
  | seq {P M : Pred Var} {R G Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
      (h₁ : RGProof P R G Q₁ c₁)
      (h₂ : RGProof M R G Q₂ c₂)
      (hMid : ∀ σ₀ σ₁, P σ₀ → Q₁ σ₀ σ₁ → M σ₁) :
      RGProof P R G (RelComp Q₁ Q₂) (.seq c₁ c₂)
  | if_ {P P_t P_f : Pred Var} {R G Q : Rel Var} {b : BExpr Var} {c₁ c₂ : Cmd Var}
      (hP : Stable P R)
      (hG : ∀ σ, P σ → G σ σ)
      (hPT : ∀ σ, P σ → b.eval σ = true → P_t σ)
      (hPF : ∀ σ, P σ → b.eval σ = false → P_f σ)
      (hT : RGProof P_t R G Q c₁)
      (hF : RGProof P_f R G Q c₂)
      (hQL : StableLeft Q R) :
      RGProof P R G Q (.if_ b c₁ c₂)
  | while_ {I P_body P_exit : Pred Var} {R G Q_body Q_iter : Rel Var}
      {b : BExpr Var} {c : Cmd Var}
      (hI : Stable I R)
      (hG : ∀ σ, I σ → G σ σ)
      (hPB : ∀ σ, I σ → b.eval σ = true → P_body σ)
      (hBody : RGProof P_body R G Q_body c)
      (hPres : ∀ σ σ', P_body σ → Q_body σ σ' → I σ')
      (hQRefl : ReflRel Q_iter)
      (hQTrans : TransRel Q_iter)
      (hQR : SubRel R Q_iter)
      (hQBody : SubRel Q_body Q_iter)
      (hPE : Stable P_exit R)
      (hExit : ∀ σ, I σ → b.eval σ = false → P_exit σ) :
      RGProof I R G (fun σ₀ σ_f => Q_iter σ₀ σ_f ∧ P_exit σ_f) (.while_ b c)
  | par {P : Pred Var} {R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
      (h₁ : RGProof P R₁ G₁ Q₁ c₁)
      (h₂ : RGProof P R₂ G₂ Q₂ c₂)
      (hCompat₁ : SubRel G₁ R₂)
      (hCompat₂ : SubRel G₂ R₁) :
      RGProof P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)
  | conseq {P P' : Pred Var} {R R' G G' Q Q' : Rel Var} {c : Cmd Var}
      (hProof : RGProof P' R' G' Q' c)
      (hP : SubPred P P')
      (hR : SubRel R R')
      (hG : SubRel G' G)
      (hQ : ∀ σ₀ σ_f, P σ₀ → Q' σ₀ σ_f → Q σ₀ σ_f) :
      RGProof P R G Q c

/-! ### Section 2: Derived Compositional Proof Rules & Combinators -/

/-- Weakens only the postcondition `Q'` to `Q` (with access to precondition `P`). -/
theorem rgProof_weaken_post {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q Q' : Rel Var} {c : Cmd Var}
    (h : RGProof P R G Q' c) (hQ : ∀ σ₀ σ_f, P σ₀ → Q' σ₀ σ_f → Q σ₀ σ_f) :
    RGProof P R G Q c :=
  .conseq h (fun _ hp => hp) (fun _ _ hr => hr) (fun _ _ hg => hg) hQ

/-- Strengthens only the precondition `P` to `P'`. -/
theorem rgProof_strengthen_pre {Var : Type} [DecidableEq Var]
    {P P' : Pred Var} {R G Q : Rel Var} {c : Cmd Var}
    (h : RGProof P' R G Q c) (hP : SubPred P P') :
    RGProof P R G Q c :=
  .conseq h hP (fun _ _ hr => hr) (fun _ _ hg => hg) (fun _ _ _ hq => hq)

/-- Sequential composition combined with postcondition weakening from `RelComp Q₁ Q₂` to `Q`. -/
theorem rgProof_seq_post {Var : Type} [DecidableEq Var]
    {P M : Pred Var} {R G Q₁ Q₂ Q : Rel Var} {c₁ c₂ : Cmd Var}
    (h₁ : RGProof P R G Q₁ c₁)
    (h₂ : RGProof M R G Q₂ c₂)
    (hMid : ∀ σ₀ σ₁, P σ₀ → Q₁ σ₀ σ₁ → M σ₁)
    (hPost : ∀ σ₀ σ₁ σ₂, P σ₀ → Q₁ σ₀ σ₁ → Q₂ σ₁ σ₂ → Q σ₀ σ₂) :
    RGProof P R G Q (.seq c₁ c₂) :=
  rgProof_weaken_post (.seq h₁ h₂ hMid) (fun σ₀ σ₂ hP ⟨σ₁, hq₁, hq₂⟩ => hPost σ₀ σ₁ σ₂ hP hq₁ hq₂)

/-- Specializes any rely-guarantee derivation with reflexive rely `R` to closed-system rely `Eq`. -/
theorem rgProof_closed {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var} {c : Cmd Var}
    (h : RGProof P R G Q c) (hRefl : ReflRel R) :
    RGProof P Eq G Q c :=
  .conseq h (fun _ hp => hp) (fun σ _ hEq => hEq ▸ hRefl σ) (fun _ _ hg => hg) (fun _ _ _ hq => hq)

/-- Symmetric compositional parallel rule: when both threads share a self-compatible rely/guarantee
pair `(R, G)` (`G ⊆ R`), their parallel composition preserves the exact same `(R, G)` contract
and conjoins their postconditions `Q₁ ∩ Q₂`. -/
theorem rgProof_par_symmetric {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
    (h₁ : RGProof P R G Q₁ c₁)
    (h₂ : RGProof P R G Q₂ c₂)
    (hCompat : SubRel G R) :
    RGProof P R G (RelInter Q₁ Q₂) (.par c₁ c₂) :=
  .conseq (.par h₁ h₂ hCompat hCompat)
    (fun _ hp => hp)
    (fun _ _ hr => ⟨hr, hr⟩)
    (fun _ _ hg => hg.elim id id)
    (fun _ _ _ hq => hq)

/-- Right-associated parallel composition of a list of commands (`[] ↦ skip`, `[c] ↦ c`,
`c :: cs ↦ par c (parList cs)`). -/
def parList {Var : Type} : List (Cmd Var) → Cmd Var
  | [] => .skip
  | [c] => c
  | c :: cs => .par c (parList cs)

/-- Parallel composition of `n` identical copies of command `c`. -/
def parN {Var : Type} (n : ℕ) (c : Cmd Var) : Cmd Var :=
  parList (List.replicate n c)

/-- **Derived `n`-Thread Compositional Parallel Rule (`rgProof_parList`):**
If every thread `c ∈ cs` independently satisfies the same self-compatible `(P, R, G, Q)`
contract (with `G ⊆ R`, `P` stable under `R`, `G` reflexive on `P`, `Q` reflexive on `P` and
right-stable under `R`), then `parList cs` satisfies `RGProof P R G Q (parList cs)` with
`O(|cs|)` independent component proofs and zero cross-thread assertion checks. -/
theorem rgProof_parList_uniform {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var}
    (hP : Stable P R)
    (hG : ∀ σ, P σ → G σ σ)
    (hQRefl : ∀ σ, P σ → Q σ σ)
    (hQR : StableRight Q R)
    (hCompat : SubRel G R)
    (cs : List (Cmd Var))
    (hAll : ∀ c ∈ cs, RGProof P R G Q c) :
    RGProof P R G Q (parList cs) := by
  induction cs with
  | nil =>
    exact .skip hP hG hQRefl hQR
  | cons c rest ih =>
    cases rest with
    | nil =>
      exact hAll c List.mem_cons_self
    | cons c₂ rest₂ =>
      have hc : RGProof P R G Q c := hAll c List.mem_cons_self
      have hrest : RGProof P R G Q (parList (c₂ :: rest₂)) :=
        ih (fun c' hm => hAll c' (List.mem_cons_of_mem c hm))
      exact rgProof_weaken_post (rgProof_par_symmetric hc hrest hCompat)
        (fun _ _ _ hq => hq.1)

/-- **`n`-Thread Uniform Parallel Rule (`rgProof_parN`):**
Any `n ≥ 1` identical threads running `c` in parallel inherit `c`'s self-compatible
`(P, R, G, Q)` contract compositionally without inspecting the peer threads. -/
theorem rgProof_parN_pos {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G Q : Rel Var} {c : Cmd Var}
    (hCompat : SubRel G R)
    (hc : RGProof P R G Q c) :
    ∀ n : ℕ, RGProof P R G Q (parN (n + 1) c) := by
  intro n
  induction n with
  | zero =>
    simpa [parN, parList] using hc
  | succ k ih =>
    have hpar : parN (k + 2) c = .par c (parN (k + 1) c) := by
      simp [parN, List.replicate_succ, parList]
    rw [hpar]
    exact rgProof_weaken_post (rgProof_par_symmetric hc ih hCompat)
      (fun _ _ _ hq => hq.1)

/-- **Heterogeneous `n`-Thread Compositional Parallel Rule (`rgProof_parList_hetero`):**
Given a non-empty list of `(command, postcondition)` pairs all sharing a self-compatible
`(P, R, G)` contract (`G ⊆ R`), their parallel composition guarantees the conjunction of all
component postconditions. -/
theorem rgProof_parList_hetero {Var : Type} [DecidableEq Var]
    {P : Pred Var} {R G : Rel Var}
    (hCompat : SubRel G R)
    (c₀ : Cmd Var) (Q₀ : Rel Var) (rest : List (Cmd Var × Rel Var))
    (h₀ : RGProof P R G Q₀ c₀)
    (hRest : ∀ p ∈ rest, RGProof P R G p.2 p.1) :
    RGProof P R G
      (fun σ₀ σ_f => Q₀ σ₀ σ_f ∧ ∀ p ∈ rest, p.2 σ₀ σ_f)
      (parList (c₀ :: rest.map Prod.fst)) := by
  induction rest generalizing c₀ Q₀ with
  | nil =>
    exact rgProof_weaken_post h₀ (fun _ _ _ hq => ⟨hq, fun _ hm => nomatch hm⟩)
  | cons p ps ih =>
    rcases p with ⟨c₁, Q₁⟩
    have hp : RGProof P R G Q₁ c₁ := hRest (c₁, Q₁) List.mem_cons_self
    have hps : ∀ q ∈ ps, RGProof P R G q.2 q.1 :=
      fun q hm => hRest q (List.mem_cons_of_mem (c₁, Q₁) hm)
    have hTail := ih c₁ Q₁ hp hps
    have hParEq :
        parList (c₀ :: ((c₁, Q₁) :: ps).map Prod.fst) =
        .par c₀ (parList (c₁ :: ps.map Prod.fst)) := by
      simp [parList]
    rw [hParEq]
    refine rgProof_weaken_post (rgProof_par_symmetric h₀ hTail hCompat) ?_
    intro σ₀ σ_f _ ⟨hq₀, hq₁, hqps⟩
    refine ⟨hq₀, ?_⟩
    intro q hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hq₁
    · exact hqps q hm'

/-- Derived assignment rule when `Q` is a state invariant `fun _ σ' => I σ'` combined with a
reflexive-transitive relation `M` (`R ⊆ M`): automatically discharges `StableRel`. -/
theorem rgProof_assign_inv {Var : Type} [DecidableEq Var]
    {P I : Pred Var} {R G M : Rel Var} (x : Var) (e : AExpr Var)
    (hP : Stable P R)
    (hI : Stable I R)
    (hMTrans : TransRel M)
    (hMR : SubRel R M)
    (hG : ∀ σ, P σ → G σ (updateState σ x (e.eval σ)))
    (hM : ∀ σ, P σ → M σ (updateState σ x (e.eval σ)))
    (hIupd : ∀ σ, P σ → I (updateState σ x (e.eval σ))) :
    RGProof P R G (fun σ₀ σ_f => M σ₀ σ_f ∧ I σ_f) (.assign x e) := by
  refine .assign x e hP hG (fun σ hp => ⟨hM σ hp, hIupd σ hp⟩) ⟨?_, ?_⟩
  · intro σ₀ σ₁ σ₂ hR ⟨hM₁₂, hI₂⟩
    exact ⟨hMTrans σ₀ σ₁ σ₂ (hMR σ₀ σ₁ hR) hM₁₂, hI₂⟩
  · intro σ₀ σ₁ σ₂ ⟨hM₀₁, hI₁⟩ hR
    exact ⟨hMTrans σ₀ σ₁ σ₂ hM₀₁ (hMR σ₁ σ₂ hR), hI σ₁ σ₂ hI₁ hR⟩

/-- Derived `cas` rule when `Q` pairs a transitive relation `M ⊇ R` with a stable invariant `I`. -/
theorem rgProof_cas_inv {Var : Type} [DecidableEq Var]
    {P I : Pred Var} {R G M : Rel Var}
    (x : Var) (expected desired : AExpr Var) (res : Option Var)
    (hP : Stable P R)
    (hI : Stable I R)
    (hMTrans : TransRel M)
    (hMR : SubRel R M)
    (hG : ∀ σ, P σ → G σ (casUpdate x expected desired res σ))
    (hM : ∀ σ, P σ → M σ (casUpdate x expected desired res σ))
    (hIupd : ∀ σ, P σ → I (casUpdate x expected desired res σ)) :
    RGProof P R G (fun σ₀ σ_f => M σ₀ σ_f ∧ I σ_f) (.cas x expected desired res) := by
  refine .cas x expected desired res hP hG (fun σ hp => ⟨hM σ hp, hIupd σ hp⟩) ⟨?_, ?_⟩
  · intro σ₀ σ₁ σ₂ hR ⟨hM₁₂, hI₂⟩
    exact ⟨hMTrans σ₀ σ₁ σ₂ (hMR σ₀ σ₁ hR) hM₁₂, hI₂⟩
  · intro σ₀ σ₁ σ₂ ⟨hM₀₁, hI₁⟩ hR
    exact ⟨hMTrans σ₀ σ₁ σ₂ hM₀₁ (hMR σ₁ σ₂ hR), hI σ₁ σ₂ hI₁ hR⟩

/-! ### Section 3: Defective Proof Systems for Compatibility & Stability Sharpness -/

/-- **Defective Proof System (`RGProofNoCompat`):**
Identical to `RGProof` except that `par` omits the left-to-right compatibility obligation
`SubRel G₁ R₂` (even while retaining `SubRel G₂ R₁` and full soundness on sub-derivations). -/
inductive RGProofNoCompat {Var : Type} [DecidableEq Var] :
    Pred Var → Rel Var → Rel Var → Rel Var → Cmd Var → Prop where
  | lift {P : Pred Var} {R G Q : Rel Var} {c : Cmd Var}
      (h : RGProof P R G Q c) :
      RGProofNoCompat P R G Q c
  | parNoCompat₁ {P : Pred Var} {R₁ R₂ G₁ G₂ Q₁ Q₂ : Rel Var} {c₁ c₂ : Cmd Var}
      (h₁ : RGProof P R₁ G₁ Q₁ c₁)
      (h₂ : RGProof P R₂ G₂ Q₂ c₂)
      (hCompat₂ : SubRel G₂ R₁) :
      RGProofNoCompat P (RelInter R₁ R₂) (RelUnion G₁ G₂) (RelInter Q₁ Q₂) (.par c₁ c₂)

/-- **Defective Proof System (`RGProofUnstablePre`):**
Omits precondition stability `Stable P R` from the `assign` rule while retaining single-step
`G`/`Q` checks and full two-sided relational postcondition stability `StableRel Q R`. -/
inductive RGProofUnstablePre {Var : Type} [DecidableEq Var] :
    Pred Var → Rel Var → Rel Var → Rel Var → Cmd Var → Prop where
  | assignNoPreStab {P : Pred Var} {R G Q : Rel Var} (x : Var) (e : AExpr Var)
      (hG : ∀ σ, P σ → G σ (updateState σ x (e.eval σ)))
      (hQ : ∀ σ, P σ → Q σ (updateState σ x (e.eval σ)))
      (hQStab : StableRel Q R) :
      RGProofUnstablePre P R G Q (.assign x e)

/-- **Defective Proof System (`RGProofUnstablePost`):**
Omits postcondition right-stability `StableRight Q R` from the `assign` rule while retaining
precondition stability `Stable P R`, left-stability `StableLeft Q R`, and single-step checks. -/
inductive RGProofUnstablePost {Var : Type} [DecidableEq Var] :
    Pred Var → Rel Var → Rel Var → Rel Var → Cmd Var → Prop where
  | assignNoPostStab {P : Pred Var} {R G Q : Rel Var} (x : Var) (e : AExpr Var)
      (hP : Stable P R)
      (hG : ∀ σ, P σ → G σ (updateState σ x (e.eval σ)))
      (hQ : ∀ σ, P σ → Q σ (updateState σ x (e.eval σ)))
      (hQL : StableLeft Q R) :
      RGProofUnstablePost P R G Q (.assign x e)

end PNP.Jones83CompositionalProofRulesCore
