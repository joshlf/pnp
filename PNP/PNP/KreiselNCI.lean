import PNP.ReifiedPartrec
import PNP.ComputablePeanoProof
import PNP.ConstructivePrenex
import PNP.SATQuestions
import PNP.NegativeCertificates
import PNP.Challenge
import PNP.CounterexampleSearch

/-!
# Computable Kreisel No-Counterexample Interpretation for `Peano` `𝚺ᴬ₂` Theorems

This module constructs an explicit, choice-free interactive oracle controller
(`nciController`, compiled via `ReifiedPartrec.compileAST` to `Nat.Partrec.Code`)
realizing Kreisel's no-counterexample interpretation (NCI) for `Peano` `𝚺ᴬ₂`
theorems, together with its instantiation on ordinary SAT and metatheoretic
boundaries:

1. **Interactive oracle-controller model (§1):** Defines `OracleController`
   backed by a `Nat.Partrec.Code` operating over `listCode`-encoded dialogue
   transcripts (`Transcript`), both fueled (`runFuel` / `runFuelPart`) and
   unbounded (`run` / `runPart` via `PFun.fix`), and proves monotonicity,
   uniqueness, and uniform `Partrec`/`Computable` simulation against computable
   challenger families.
2. **Choice-free `nciController` and Kreisel's `𝚺ᴬ₂` NCI (§2):** Builds a
   pure `PrimrecAST` 2-numeral substitution routine (`subst2NumeralAST`) and
   dialogue step function (`nciStepAST`) that queries a challenger `g` at
   `0, 1, ...` until it discovers the least pair `⟪w, d⟫` where `d` is a `Peano`
   proof of `R/[↑(g w), ↑w]`. Proves termination with an explicit round bound
   (`nciOracleOfCode_terminates_of_proof`), full `𝚺ᴬ₂` / `Bounded` / `𝚷ᴬ₁` NCI
   (`kreisel_nci_sigma2`, `kreisel_nci_bounded`, `kreisel_nci_pi1`), and total
   computable witness extraction against `Computable₂` challenger families
   (`kreisel_nci_computable_extractor`).
3. **Ordinary SAT instantiation and metatheoretic limits (§3):**
   - Applies NCI directly to `Peano ⊢ SATCertificate.satExists` (`sat_kreisel_nci`).
   - Contrasts challenged success with global correctness
     (`challengeOracleController_not_global`), shows `InP satWord` excludes any
     total refuter (`sat_no_total_refuter_of_inP`), and shows `¬InP satWord`
     yields a total computable refuter (`sat_total_computable_refuter_of_not_inP`).
   - Distinguishes semantic finite-range bounds (`nci_semantic_rectangle_of_finite_range`)
     from object-level `Peano` rectangle proofs (`ordinaryQ1_of_pa_certified_nci_rectangle`),
     and proves that a choice-free coded controller (`obstructionOracleController`)
     can have a true semantic range bound `≤ K` for all `K` without `Peano`
     certifying `rangeBound K` (`obstructionOracleController_range_true_but_pa_uncertifiable`).

**Scope boundary.** The termination proof of `kreisel_nci_sigma2` uses classical
soundness of `Peano` in `Nat` and `𝚺ᴬ₁`-completeness to bound the search, while
the controller AST itself (`nciStepAST`, `nciControllerOfCode`) is completely
choice-free.
-/

namespace PNP.KreiselNCI

open PNP.ReifiedPartrec PNP.ComputablePeanoProof PNP.ConstructivePrenex
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-! ### 1. `Nat.Partrec.Code`-Based Interactive Oracle-Controller Model -/

/-- Query-answer dialogue transcript `[(q₀, a₀), ...]` between an
`OracleController` and a challenger. -/
abbrev Transcript := List (Nat × Nat)

/-- Encode a query-answer dialogue transcript `[(q₀, a₀), ...]` via `listCode`. -/
def encodeTranscript (tr : Transcript) : Nat :=
  listCode (tr.map fun p => Nat.pair p.1 p.2)

/-- The empty transcript encodes to `0`. -/
@[simp] theorem encodeTranscript_nil : encodeTranscript [] = 0 := rfl

/-- Decoding `encodeTranscript tr` via `Nat.natToList` recovers the list of
paired `(q, a)` entries. -/
@[simp] theorem natToList_encodeTranscript (tr : Transcript) :
    Nat.natToList (encodeTranscript tr) = tr.map fun p => Nat.pair p.1 p.2 :=
  natToList_listCode _

/-- The decoded list length of `encodeTranscript tr` equals `tr.length`. -/
@[simp] theorem length_natToList_encodeTranscript (tr : Transcript) :
    (Nat.natToList (encodeTranscript tr)).length = tr.length := by
  simp

/-- `listCode` is primitive recursive. -/
theorem listCode_primrec : Primrec listCode := by
  have h : Primrec (fun l : List Nat => l.reverse.foldl (fun acc x => Nat.pair x acc + 1) 0) :=
    Primrec.list_foldl Primrec.list_reverse (Primrec.const 0)
      (Primrec.succ.comp <| Primrec₂.natPair.comp
        (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  exact h.of_eq fun l => by
    rw [List.foldl_reverse]
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [listCode, ← ih]

/-- `encodeTranscript` is primitive recursive. -/
theorem encodeTranscript_primrec : Primrec encodeTranscript :=
  listCode_primrec.comp <| Primrec.list_map Primrec.id
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- An interactive oracle controller backed by an explicit `Nat.Partrec.Code`.
At each dialogue round, `stepCode.eval (encodeTranscript tr)` returns `tagVal`:
- `tagVal.unpair.1 = 0`: query challenger `g` at `q := tagVal.unpair.2`, append
  `(q, g q)` to the transcript, and continue;
- `tagVal.unpair.1 = 1`: halt and output `(w, d) := (tagVal.unpair.2.unpair.1, tagVal.unpair.2.unpair.2)`;
- `tagVal.unpair.1 ≥ 2`: invalid tag (`Part.none`). -/
structure OracleController where
  stepCode : Nat.Partrec.Code

namespace OracleController

/-- Fueled operational semantics against a partial challenger `g : Nat →. Nat`. -/
def runFromPart (c : OracleController) (g : Nat →. Nat) : Nat → Transcript → Part (Nat × Nat)
  | 0, _ => Part.none
  | fuel + 1, tr =>
    (c.stepCode.eval (encodeTranscript tr)).bind fun tagVal =>
      if tagVal.unpair.1 = 0 then
        let q := tagVal.unpair.2
        (g q).bind fun ans => runFromPart c g fuel (tr ++ [(q, ans)])
      else if tagVal.unpair.1 = 1 then
        Part.some (tagVal.unpair.2.unpair.1, tagVal.unpair.2.unpair.2)
      else
        Part.none

/-- Fueled operational semantics against a total challenger `g : Nat → Nat`. -/
def runFrom (c : OracleController) (g : Nat → Nat) : Nat → Transcript → Part (Nat × Nat)
  | 0, _ => Part.none
  | fuel + 1, tr =>
    (c.stepCode.eval (encodeTranscript tr)).bind fun tagVal =>
      if tagVal.unpair.1 = 0 then
        let q := tagVal.unpair.2
        runFrom c g fuel (tr ++ [(q, g q)])
      else if tagVal.unpair.1 = 1 then
        Part.some (tagVal.unpair.2.unpair.1, tagVal.unpair.2.unpair.2)
      else
        Part.none

/-- Fueled execution starting from the empty transcript against a partial challenger `g`. -/
def runFuelPart (c : OracleController) (g : Nat →. Nat) (fuel : Nat) : Part (Nat × Nat) :=
  c.runFromPart g fuel []

/-- Fueled execution starting from the empty transcript against a total challenger `g`. -/
def runFuel (c : OracleController) (g : Nat → Nat) (fuel : Nat) : Part (Nat × Nat) :=
  c.runFrom g fuel []

/-- `runFrom` against a total challenger `g` coincides with `runFromPart` on
`fun q => Part.some (g q)`. -/
theorem runFrom_eq_runFromPart (c : OracleController) (g : Nat → Nat) :
    ∀ (fuel : Nat) (tr : Transcript),
      c.runFrom g fuel tr = c.runFromPart (fun q => Part.some (g q)) fuel tr := by
  intro fuel
  induction fuel with
  | zero => intro _; rfl
  | succ fuel ih =>
    intro tr
    dsimp only [runFrom, runFromPart]
    refine congrArg (Part.bind _) (funext fun tagVal => ?_)
    by_cases h0 : tagVal.unpair.1 = 0
    · simp [h0, ih]
    · simp [h0]

/-- `runFuel` against a total challenger `g` coincides with `runFuelPart` on
`fun q => Part.some (g q)`. -/
theorem runFuel_eq_runFuelPart (c : OracleController) (g : Nat → Nat) (fuel : Nat) :
    c.runFuel g fuel = c.runFuelPart (fun q => Part.some (g q)) fuel :=
  c.runFrom_eq_runFromPart g fuel []

/-- Fuel monotonicity for `runFromPart`: halting with `out` within fuel `f₁`
implies halting with the same `out` at any fuel `f₂ ≥ f₁`. -/
theorem runFromPart_mono {c : OracleController} {g : Nat →. Nat} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) :
    ∀ {tr : Transcript} {out : Nat × Nat},
      out ∈ c.runFromPart g f₁ tr → out ∈ c.runFromPart g f₂ tr := by
  induction f₁ generalizing f₂ with
  | zero => intro _ _ h; cases h with | intro h0 _ => cases h0
  | succ f₁ ih =>
    cases f₂ with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hle)
    | succ f₂ =>
      intro tr out h
      dsimp only [runFromPart] at h ⊢; simp only [Part.mem_bind_iff] at h ⊢
      obtain ⟨tagVal, htag, hrest⟩ := h
      refine ⟨tagVal, htag, ?_⟩
      by_cases h0 : tagVal.unpair.1 = 0
      · simp only [h0, ↓reduceIte, Part.mem_bind_iff] at hrest ⊢
        obtain ⟨ans, hans, hout⟩ := hrest
        exact ⟨ans, hans, ih (Nat.le_of_succ_le_succ hle) hout⟩
      · simpa [h0] using hrest

/-- Fuel monotonicity for `runFuelPart`. -/
theorem runFuelPart_mono {c : OracleController} {g : Nat →. Nat} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) {out : Nat × Nat} (h : out ∈ c.runFuelPart g f₁) :
    out ∈ c.runFuelPart g f₂ :=
  runFromPart_mono hle h

/-- Fuel monotonicity for `runFuel`. -/
theorem runFuel_mono {c : OracleController} {g : Nat → Nat} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) {out : Nat × Nat} (h : out ∈ c.runFuel g f₁) :
    out ∈ c.runFuel g f₂ := by
  rw [runFuel_eq_runFuelPart] at h ⊢
  exact runFuelPart_mono hle h

/-- Output uniqueness for `runFromPart` across arbitrary fuel bounds `f₁`, `f₂`. -/
theorem runFromPart_unique {c : OracleController} {g : Nat →. Nat} {f₁ f₂ : Nat}
    {tr : Transcript} {o₁ o₂ : Nat × Nat}
    (h₁ : o₁ ∈ c.runFromPart g f₁ tr) (h₂ : o₂ ∈ c.runFromPart g f₂ tr) : o₁ = o₂ :=
  Part.mem_unique (runFromPart_mono (Nat.le_max_left f₁ f₂) h₁)
    (runFromPart_mono (Nat.le_max_right f₁ f₂) h₂)

/-- Output uniqueness for `runFuel` across arbitrary fuel bounds `f₁`, `f₂`. -/
theorem runFuel_unique {c : OracleController} {g : Nat → Nat} {f₁ f₂ : Nat}
    {o₁ o₂ : Nat × Nat} (h₁ : o₁ ∈ c.runFuel g f₁) (h₂ : o₂ ∈ c.runFuel g f₂) : o₁ = o₂ := by
  rw [runFuel_eq_runFuelPart] at h₁ h₂
  exact runFromPart_unique h₁ h₂

/-- Append `(q, ans)` directly on `listCode`-encoded transcripts (`#[]` axioms). -/
def snocTranscriptCode (trCode q ans : Nat) : Nat :=
  evalAST listSnocAST (Nat.pair trCode (Nat.pair q ans))

/-- `snocTranscriptCode` agrees with `encodeTranscript (tr ++ [(q, ans)])`. -/
@[simp] theorem snocTranscriptCode_encode (tr : Transcript) (q ans : Nat) :
    snocTranscriptCode (encodeTranscript tr) q ans = encodeTranscript (tr ++ [(q, ans)]) := by
  simp [snocTranscriptCode, encodeTranscript]

/-- `snocTranscriptCode` is primitive recursive in `(trCode, q, ans)`. -/
theorem snocTranscriptCode_primrec :
    Primrec (fun p : Nat × (Nat × Nat) => snocTranscriptCode p.1 p.2.1 p.2.2) :=
  (evalAST_primrec listSnocAST).comp
    (Primrec₂.natPair.comp Primrec.fst
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

/-- Unbounded execution against a partial challenger `g : Nat →. Nat` via `PFun.fix`
over coded transcript states `α × Nat`. -/
def stepFix {α : Type*} (c : OracleController) (G : α → Nat →. Nat)
    (st : α × Nat) : Part ((Nat × Nat) ⊕ (α × Nat)) :=
  (c.stepCode.eval st.2).bind fun tagVal =>
    if tagVal.unpair.1 = 0 then
      let q := tagVal.unpair.2
      (G st.1 q).map fun ans => Sum.inr (st.1, snocTranscriptCode st.2 q ans)
    else if tagVal.unpair.1 = 1 then
      Part.some (Sum.inl (tagVal.unpair.2.unpair.1, tagVal.unpair.2.unpair.2))
    else
      Part.none

/-- Unbounded interactive execution of `c` against a partial challenger `g`. -/
def runPart (c : OracleController) (g : Nat →. Nat) : Part (Nat × Nat) :=
  PFun.fix (stepFix c fun (_ : Unit) => g) ((), 0)

/-- Unbounded interactive execution of `c` against a total challenger `g`. -/
def run (c : OracleController) (g : Nat → Nat) : Part (Nat × Nat) :=
  c.runPart fun q => Part.some (g q)

private theorem mem_fix_iff_exists_runFromPart {α : Type*} (c : OracleController)
    (G : α → Nat →. Nat) (a : α) (tr : Transcript) (out : Nat × Nat) :
    out ∈ PFun.fix (stepFix c G) (a, encodeTranscript tr) ↔
      ∃ fuel, out ∈ c.runFromPart (G a) fuel tr := by
  constructor
  · intro h
    suffices ∀ (st : α × Nat), out ∈ PFun.fix (stepFix c G) st →
        ∀ tr' : Transcript, st = (a, encodeTranscript tr') →
          ∃ fuel, out ∈ c.runFromPart (G a) fuel tr' from
      this (a, encodeTranscript tr) h tr rfl
    intro st hst
    refine PFun.fixInduction
      (C := fun st => ∀ tr' : Transcript, st = (a, encodeTranscript tr') →
        ∃ fuel, out ∈ c.runFromPart (G a) fuel tr') hst ?_
    rintro ⟨a', tc'⟩ hcur ih tr' hst_eq
    rcases hst_eq with ⟨rfl, rfl⟩
    rcases PFun.mem_fix_iff.mp hcur with hinl | ⟨st'', hinr, _⟩
    · obtain ⟨tagVal, htag, hbr⟩ := Part.mem_bind_iff.mp hinl
      refine ⟨1, Part.mem_bind_iff.mpr ⟨tagVal, htag, ?_⟩⟩
      by_cases h0 : tagVal.unpair.1 = 0
      · simp [h0] at hbr
      · simp only [h0, ↓reduceIte] at hbr ⊢
        by_cases h1 : tagVal.unpair.1 = 1
        · simpa only [h1, ↓reduceIte, Part.mem_some_iff, Sum.inl.injEq] using hbr
        · simp [h1] at hbr
    · obtain ⟨tagVal, htag, hbr⟩ := Part.mem_bind_iff.mp hinr
      by_cases h0 : tagVal.unpair.1 = 0
      · simp only [h0, ↓reduceIte, Part.mem_map_iff, Sum.inr.injEq] at hbr
        obtain ⟨ans, hans, rfl⟩ := hbr
        obtain ⟨fuel, hfuel⟩ := ih _ hinr (tr' ++ [(tagVal.unpair.2, ans)]) (by simp)
        exact ⟨fuel + 1, Part.mem_bind_iff.mpr ⟨tagVal, htag, by simp only [h0, ↓reduceIte, Part.mem_bind_iff]; exact ⟨ans, hans, hfuel⟩⟩⟩
      · simp only [h0, ↓reduceIte] at hbr; by_cases h1 : tagVal.unpair.1 = 1 <;> simp [h1] at hbr
  · rintro ⟨fuel, hfuel⟩
    induction fuel generalizing tr with
    | zero => cases hfuel with | intro h0 _ => cases h0
    | succ fuel ih =>
      obtain ⟨tagVal, htag, hbr⟩ := Part.mem_bind_iff.mp hfuel
      apply PFun.mem_fix_iff.mpr
      by_cases h0 : tagVal.unpair.1 = 0
      · simp only [h0, ↓reduceIte, Part.mem_bind_iff] at hbr
        obtain ⟨ans, hans, hout⟩ := hbr
        exact Or.inr ⟨(a, encodeTranscript (tr ++ [(tagVal.unpair.2, ans)])),
          Part.mem_bind_iff.mpr ⟨tagVal, htag, by simp only [h0, ↓reduceIte, Part.mem_map_iff]; exact ⟨ans, hans, by simp⟩⟩, ih _ hout⟩
      · simp only [h0, ↓reduceIte] at hbr
        by_cases h1 : tagVal.unpair.1 = 1
        · simp only [h1, ↓reduceIte, Part.mem_some_iff] at hbr
          exact Or.inl (Part.mem_bind_iff.mpr ⟨tagVal, htag, by simp [h1, hbr]⟩)
        · simp [h1] at hbr

/-- Unbounded partial execution `runPart` halts with `out` iff some finite fuel
succeeds in `runFuelPart`. -/
theorem mem_runPart_iff (c : OracleController) (g : Nat →. Nat) (out : Nat × Nat) :
    out ∈ c.runPart g ↔ ∃ fuel, out ∈ c.runFuelPart g fuel :=
  mem_fix_iff_exists_runFromPart c (fun (_ : Unit) => g) () [] out

/-- Unbounded execution `run` halts with `out` iff some finite fuel succeeds in `runFuel`. -/
theorem mem_run_iff (c : OracleController) (g : Nat → Nat) (out : Nat × Nat) :
    out ∈ c.run g ↔ ∃ fuel, out ∈ c.runFuel g fuel := by
  simpa [run, runFuel_eq_runFuelPart] using c.mem_runPart_iff (fun q => Part.some (g q)) out

/-- Uniqueness of the output of `c.run g`. -/
theorem run_unique {c : OracleController} {g : Nat → Nat} {o₁ o₂ : Nat × Nat}
    (h₁ : o₁ ∈ c.run g) (h₂ : o₂ ∈ c.run g) : o₁ = o₂ :=
  Part.mem_unique h₁ h₂

open Computable in
set_option backward.isDefEq.respectTransparency false in
/-- Uniform `Partrec` simulation of an `OracleController` against any `Partrec₂` challenger family. -/
theorem runPart_family_partrec {α : Type*} [Primcodable α] (c : OracleController)
    {G : α → Nat →. Nat} (hG : Partrec₂ G) :
    Partrec (fun a : α => c.runPart (G a)) := by
  have heval := Nat.Partrec.Code.eval_part.comp (const c.stepCode) (snd (α := α))
  have tag : Computable (fun p : (α × Nat) × Nat => p.2.unpair.1) := fst.comp (unpair.comp snd)
  have cls : Computable (fun p : (α × Nat) × Nat => cond (p.2.unpair.1 == 0) (some 1) (cond (p.2.unpair.1 == 1) (some 0) none)) :=
    cond (Primrec.beq.to_comp.comp tag (const 0)) (const (some 1))
      (cond (Primrec.beq.to_comp.comp tag (const 1)) (const (some 0)) (const none))
  have brHalt : Computable (fun x : ((α × Nat) × Nat) × Nat =>
      (Sum.inl (x.1.2.unpair.2.unpair.1, x.1.2.unpair.2.unpair.2) : (Nat × Nat) ⊕ (α × Nat))) := by
    have qv : Computable (fun x : ((α × Nat) × Nat) × Nat => x.1.2.unpair.2) := snd.comp (unpair.comp (snd.comp fst))
    exact sumInl.comp ((fst.comp (unpair.comp qv)).pair (snd.comp (unpair.comp qv)))
  have brQuery : Partrec₂ (fun (x : ((α × Nat) × Nat) × Nat) (_ : Nat) =>
      (G x.1.1.1 x.1.2.unpair.2).map fun ans => (Sum.inr (x.1.1.1, snocTranscriptCode x.1.1.2 x.1.2.unpair.2 ans) : (Nat × Nat) ⊕ (α × Nat))) := by
    let XDom := (((α × Nat) × Nat) × Nat) × Nat
    have aX : Computable (fun z : XDom => z.1.1.1.1) := fst.comp (fst.comp (fst.comp fst))
    have tcX : Computable (fun z : XDom => z.1.1.1.2) := snd.comp (fst.comp (fst.comp fst))
    have qX : Computable (fun z : XDom => z.1.1.2.unpair.2) := snd.comp (unpair.comp (snd.comp (fst.comp fst)))
    exact ((hG.comp aX qX).map (sumInr.comp ((aX.comp fst).pair
      (snocTranscriptCode_primrec.to_comp.comp ((tcX.comp fst).pair ((qX.comp fst).pair snd))))).to₂).to₂
  have hdisp : Partrec₂ (fun (st : α × Nat) (tagVal : Nat) =>
      if tagVal.unpair.1 = 0 then (G st.1 tagVal.unpair.2).map fun ans => (Sum.inr (st.1, snocTranscriptCode st.2 tagVal.unpair.2 ans) : (Nat × Nat) ⊕ (α × Nat))
      else if tagVal.unpair.1 = 1 then Part.some (Sum.inl (tagVal.unpair.2.unpair.1, tagVal.unpair.2.unpair.2) : (Nat × Nat) ⊕ (α × Nat))
      else Part.none) :=
    ((ofOption cls).bind (Partrec.nat_casesOn_right snd brHalt brQuery).to₂).to₂.of_eq fun ⟨_, tv⟩ => by
      by_cases h0 : tv.unpair.1 = 0 <;> [simp [h0]; (by_cases h1 : tv.unpair.1 = 1 <;> simp [h0, h1])]
  exact ((Partrec.fix (heval.bind hdisp)).comp (Computable.id.pair (const 0))).of_eq fun a => Part.ext fun out =>
    (mem_fix_iff_exists_runFromPart c G a [] out).trans (c.mem_runPart_iff (G a) out).symm

/-- Uniform `Partrec` simulation of `c.run` against any `Computable₂` total
challenger family `g`. -/
theorem run_family_partrec {α : Type*} [Primcodable α] (c : OracleController)
    {g : α → Nat → Nat} (hg : Computable₂ g) :
    Partrec (fun a : α => c.run (g a)) :=
  c.runPart_family_partrec hg.partrec₂

/-- Total `Computable` simulation of `c.run` against a `Computable₂` challenger
family `g` whenever termination `hdom` holds for every parameter `a`. -/
theorem run_family_computable {α : Type*} [Primcodable α] (c : OracleController)
    {g : α → Nat → Nat} (hg : Computable₂ g) (hdom : ∀ a, (c.run (g a)).Dom) :
    Computable (fun a : α => (c.run (g a)).get (hdom a)) :=
  (c.run_family_partrec hg).of_eq_tot fun a => Part.get_mem (hdom a)

end OracleController

/-! ### 2. Two-Numeral Formula Substitution (`subst2NumeralAST`) & Choice-Free `nciController` -/

/-- Fixing candidate `w` in `∀¹ R` (`R : ArithmeticSemisentence 2`), where `#1` is
bound by outer `∃¹` (`w`) and `#0` is bound by inner `∀¹` (`x`). -/
noncomputable def candidateCheck (R : ArithmeticSemisentence 2) (w : Nat) :
    ArithmeticSemisentence 1 :=
  (Rew.subst ![(↑w : ClosedTerm ℒₒᵣ)]).q ▹ R

/-- Quantifying over `candidateCheck R w` is definitionally `(∀¹ R)/[↑w]`. -/
@[simp] theorem forall_candidateCheck (R : ArithmeticSemisentence 2) (w : Nat) :
    (∀¹ (candidateCheck R w)) = (∀¹ R)/[(↑w : ClosedTerm ℒₒᵣ)] := rfl

/-- Exact de Bruijn substitution identity: instantiating `(∀¹ R)/[↑w]` at `↑x`
substitutes `↑x` for `#0` (inner `∀¹`) and `↑w` for `#1` (outer `∃¹`). -/
theorem candidateCheck_subst (R : ArithmeticSemisentence 2) (w x : Nat) :
    ((candidateCheck R w)/[(↑x : ClosedTerm ℒₒᵣ)] : ArithmeticSentence) =
      R/[(↑x : ClosedTerm ℒₒᵣ), (↑w : ClosedTerm ℒₒᵣ)] := by
  dsimp only [candidateCheck, Rewriting.subst]
  rw [← TransitiveRewriting.comp_app]
  refine congrArg (· ▹ R) ?_
  ext i
  · refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Fin.eq_zero j]; simp only [Rew.comp_app, Rew.q_bvar_succ]
      change (Rew.subst ![(↑x : ClosedTerm ℒₒᵣ)] |>.comp Rew.bShift) (↑w : ClosedTerm ℒₒᵣ) = _
      simp
  · exact Empty.elim i

/-- Standard-model evaluation of `(candidateCheck R w)/[↑x]` equals `R.Evalb ![x, w]`. -/
theorem candidateCheck_subst_eval_nat (R : ArithmeticSemisentence 2) (w x : Nat) :
    ((candidateCheck R w)/[(↑x : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] ↔
      R.Evalb (M := Nat) ![x, w] := by
  rw [candidateCheck_subst]
  have hsub : (Semiterm.val (M := Nat) ![] Empty.elim ∘
      ⇑(Rew.subst ![(↑x : ClosedTerm ℒₒᵣ), (↑w : ClosedTerm ℒₒᵣ)]) ∘ Semiterm.bvar) = ![x, w] := by
    funext i; refine Fin.cases (by simp [Function.comp_def]) (fun j => by rw [Fin.eq_zero j]; simp [Function.comp_def]) i
  rw [Semiformula.Evalb, Rewriting.subst, Semiformula.eval_rew, hsub]; simp only [Empty.eq_elim]

/-- Parameterized 2-numeral substitution AST (`O(1)` kernel unfolding). -/
def mkSubst2NumeralAST (subC numC : PrimrecAST) : PrimrecAST :=
  let codeR := PrimrecAST.left
  let w := PrimrecAST.comp .left .right
  let x := PrimrecAST.comp .right .right
  let numX := PrimrecAST.comp numC x
  let numW := PrimrecAST.comp numC w
  let vecXW := PrimrecAST.comp listConsAST (.pair numX (.comp listConsAST (.pair numW .zero)))
  .comp subC (.pair vecXW codeR)

/-- Specification of `mkSubst2NumeralAST` given semantics for `subC` and `numC`. -/
theorem evalAST_mkSubst2NumeralAST (subC numC : PrimrecAST)
    (hsub : ∀ v p, evalAST subC (Nat.pair v p) = (Bootstrapping.subst ℒₒᵣ v p : Nat))
    (hnum : ∀ z, evalAST numC z = (Bootstrapping.Arithmetic.numeral z : Nat))
    (codeR w x : Nat) :
    evalAST (mkSubst2NumeralAST subC numC) (Nat.pair codeR (Nat.pair w x)) =
      Bootstrapping.subst ℒₒᵣ
        ((Bootstrapping.Arithmetic.numeral x : Nat) ∷ (Bootstrapping.Arithmetic.numeral w : Nat) ∷ 0)
        codeR := by
  simp [mkSubst2NumeralAST, hsub, hnum]

/-- Pure `PrimrecAST` (`Lean.collectAxioms = #[]`) mapping `Nat.pair codeR (Nat.pair w x)`
to the Gödel code of `R/[↑x, ↑w]` (`= (candidateCheck R w)/[↑x]`). -/
def subst2NumeralAST : PrimrecAST := mkSubst2NumeralAST substCodeAST numeralCodeAST

/-- Computable Gödel-code substitution `subst2NumeralNat codeR w x` backing `subst2NumeralAST`. -/
def subst2NumeralNat (codeR w x : Nat) : Nat :=
  evalAST subst2NumeralAST (Nat.pair codeR (Nat.pair w x))

/-- `subst2NumeralNat` is primitive recursive in `(codeR, w, x)`. -/
theorem subst2NumeralNat_primrec :
    Primrec (fun p : Nat × (Nat × Nat) => subst2NumeralNat p.1 p.2.1 p.2.2) :=
  (evalAST_primrec subst2NumeralAST).comp
    (Primrec₂.natPair.comp Primrec.fst
      (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

/-- Evaluates `subst2NumeralNat` in terms of `Bootstrapping.subst`. -/
@[simp] theorem subst2NumeralNat_eq (codeR w x : Nat) :
    subst2NumeralNat codeR w x =
      Bootstrapping.subst ℒₒᵣ
        ((Bootstrapping.Arithmetic.numeral x : Nat) ∷ (Bootstrapping.Arithmetic.numeral w : Nat) ∷ 0)
        codeR :=
  evalAST_mkSubst2NumeralAST substCodeAST numeralCodeAST
    evalAST_substCodeAST evalAST_numeralCodeAST codeR w x

attribute [irreducible] mkSubst2NumeralAST subst2NumeralAST

/-- `subst2NumeralNat ⌜R⌝ w x` equals the Gödel quote of `(candidateCheck R w)/[↑x]`. -/
theorem subst2NumeralNat_quote (R : ArithmeticSemisentence 2) (w x : Nat) :
    subst2NumeralNat (⌜R⌝ : Nat) w x =
      (⌜((candidateCheck R w)/[(↑x : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ : Nat) := by
  rw [candidateCheck_subst, subst2NumeralNat_eq]
  have hemb : (Rewriting.emb (R/[(↑x : ClosedTerm ℒₒᵣ), (↑w : ClosedTerm ℒₒᵣ)]) :
      ArithmeticProposition) =
      (Rewriting.emb R : ArithmeticSemiproposition 2)/[(↑x : SyntacticTerm ℒₒᵣ), (↑w : SyntacticTerm ℒₒᵣ)] := by
    dsimp only [Rewriting.emb, Rewriting.subst]
    rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
    refine congrArg (· ▹ R) ?_
    ext i
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [Rew.comp_app]
      · rw [Fin.eq_zero j]; simp [Rew.comp_app]
    · exact Empty.elim i
  rw [Sentence.quote_def R, Sentence.quote_def (R/[(↑x : ClosedTerm ℒₒᵣ), (↑w : ClosedTerm ℒₒᵣ)]), hemb]
  simp only [Semiformula.quote_def, Rewriting.subst, Semiformula.typed_quote_substs,
    Bootstrapping.Semiformula.val_substs]
  refine congrArg (Bootstrapping.subst ℒₒᵣ · _) ?_
  simp [SemitermVec.val_succ, SemitermVec.val_nil, Matrix.vecHead, Matrix.vecTail]

/-- Same as `subst2NumeralNat_quote`, using the computable quoting function
`quoteSemiformulaNat R`. -/
theorem subst2NumeralNat_quoteSemiformulaNat (R : ArithmeticSemisentence 2) (w x : Nat) :
    subst2NumeralNat (quoteSemiformulaNat R) w x =
      (⌜((candidateCheck R w)/[(↑x : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ : Nat) := by
  rw [quoteSemiformulaNat_eq_quote, subst2NumeralNat_quote]

/-- Parameterized recognizer AST testing whether `idx = ⟪w, d⟫` provides a
proof `d` of `R/[↑(tr[w].2), ↑w]` given `proofChk`, `sub2`, and `codeR`. -/
def mkNciHitPredAST (proofChk sub2 : PrimrecAST) (codeR : Nat) : PrimrecAST :=
  let trC := PrimrecAST.left
  let idx := PrimrecAST.right
  let w := PrimrecAST.comp .left idx
  let d := PrimrecAST.comp .right idx
  let ansW := PrimrecAST.comp .right (.comp listGetD0AST (.pair trC w))
  let instCode := PrimrecAST.comp sub2 (.pair (constAST codeR) (.pair w ansW))
  .comp proofChk (.pair d instCode)

open Classical in
private theorem evalAST_mkNciHitPredAST (proofChk sub2 : PrimrecAST)
    (hp : ∀ d φ, evalAST proofChk (Nat.pair d φ) =
      (decide (Bootstrapping.Proof (V := Nat) Peano d φ)).toNat)
    (hs2 : ∀ c w x, evalAST sub2 (Nat.pair c (Nat.pair w x)) = subst2NumeralNat c w x)
    (codeR trCode idx : Nat) :
    evalAST (mkNciHitPredAST proofChk sub2 codeR) (Nat.pair trCode idx) =
      (decide (Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
        (subst2NumeralNat codeR idx.unpair.1
          ((Nat.natToList trCode).getD idx.unpair.1 0).unpair.2))).toNat := by
  simp [mkNciHitPredAST, hp, hs2]

/-- Recognizer AST for `(trCode, idx)` testing whether `idx = ⟪w, d⟫` is a `Peano`
proof code `d` of `R/[↑(tr[w].2), ↑w]` against transcript `trCode`. -/
def nciHitPredAST (codeR : Nat) : PrimrecAST :=
  mkNciHitPredAST checkProofPeanoAST subst2NumeralAST codeR

/-- Parameterized single-round NCI step AST: given transcript length `k`,
searches `idx < k` for a hit of `hitPred`; halts with `Nat.pair 1 bestIdx` on
the least hit, and otherwise queries the challenger at `k` (`Nat.pair 0 k`). -/
def mkNciStepAST (hitPred : PrimrecAST) : PrimrecAST :=
  let k := listLenAST
  let ctxBound := PrimrecAST.pair idAST k
  let hasHit := PrimrecAST.comp (boundedExsAST hitPred) ctxBound
  let bestIdx := PrimrecAST.comp (findLtAST hitPred) ctxBound
  iteAST hasHit (.pair (constAST 1) bestIdx) (.pair .zero k)

private theorem evalAST_mkNciStepAST_none (hitPred : PrimrecAST) {trCode : Nat}
    (hno : ¬ ∃ idx < (Nat.natToList trCode).length,
      evalAST hitPred (Nat.pair trCode idx) ≠ 0) :
    evalAST (mkNciStepAST hitPred) trCode = Nat.pair 0 (Nat.natToList trCode).length := by
  simp only [mkNciStepAST, evalAST_iteAST, evalAST_comp, evalAST_boundedExsAST,
    evalAST_pair, evalAST_idAST, evalAST_listLenAST, evalAST_zero]
  rw [decide_eq_false hno]
  rfl

private theorem evalAST_mkNciStepAST_some (hitPred : PrimrecAST) {trCode k₀ : Nat}
    (hex : ∃ idx < (Nat.natToList trCode).length,
      evalAST hitPred (Nat.pair trCode idx) ≠ 0)
    (hbest : evalAST (findLtAST hitPred) (Nat.pair trCode (Nat.natToList trCode).length) = k₀) :
    evalAST (mkNciStepAST hitPred) trCode = Nat.pair 1 k₀ := by
  simp only [mkNciStepAST, evalAST_iteAST, evalAST_comp, evalAST_boundedExsAST,
    evalAST_pair, evalAST_idAST, evalAST_listLenAST, evalAST_constAST]
  rw [decide_eq_true hex, hbest]
  rfl

/-- Choice-free primitive-recursive single-round step AST (`Lean.collectAxioms = #[]`). -/
def nciStepAST (codeR : Nat) : PrimrecAST :=
  mkNciStepAST (nciHitPredAST codeR)

/-- Choice-free `Nat.Partrec.Code` step program parameterized by Gödel code `codeR` (`#[]` axioms). -/
def nciControllerOfCode (codeR : Nat) : Nat.Partrec.Code :=
  compileAST (nciStepAST codeR)

/-- Choice-free `Nat.Partrec.Code` step program for `R : ArithmeticSemisentence 2`. -/
def nciControllerCode (R : ArithmeticSemisentence 2) : Nat.Partrec.Code :=
  nciControllerOfCode (quoteSemiformulaNat R)

/-- Choice-free `OracleController` parameterized by Gödel code `codeR` (`#[]` axioms). -/
def nciOracleOfCode (codeR : Nat) : OracleController :=
  ⟨nciControllerOfCode codeR⟩

/-- Choice-free `OracleController` for `R : ArithmeticSemisentence 2`. -/
def nciController (R : ArithmeticSemisentence 2) : OracleController :=
  ⟨nciControllerCode R⟩

/-- Operational semantics of `nciControllerOfCode`: always evaluates to
`Part.some (evalAST (nciStepAST codeR) trCode)`. -/
theorem nciControllerOfCode_eval (codeR trCode : Nat) :
    (nciControllerOfCode codeR).eval trCode = Part.some (evalAST (nciStepAST codeR) trCode) :=
  compileAST_sound (nciStepAST codeR) trCode

/-- Every single dialogue round of `nciControllerOfCode` terminates. -/
theorem nciControllerOfCode_total (codeR trCode : Nat) :
    ((nciControllerOfCode codeR).eval trCode).Dom := by
  rw [nciControllerOfCode_eval]; trivial

open Classical in
private theorem evalAST_nciHitPredAST (codeR trCode idx : Nat) :
    evalAST (nciHitPredAST codeR) (Nat.pair trCode idx) =
      (decide (Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
        (subst2NumeralNat codeR idx.unpair.1
          ((Nat.natToList trCode).getD idx.unpair.1 0).unpair.2))).toNat :=
  evalAST_mkNciHitPredAST checkProofPeanoAST subst2NumeralAST
    evalAST_checkProofPeanoAST (fun _ _ _ => rfl) codeR trCode idx

/-- Transcript after querying `g` sequentially at `0, 1, ..., k - 1`. -/
def prefixTranscript (g : Nat → Nat) (k : Nat) : Transcript :=
  (List.range k).map fun q => (q, g q)

/-- The 0-query prefix transcript is empty. -/
@[simp] theorem prefixTranscript_zero (g : Nat → Nat) : prefixTranscript g 0 = [] := rfl

/-- Appending query `k` extends `prefixTranscript g k` to `prefixTranscript g (k + 1)`. -/
theorem prefixTranscript_succ (g : Nat → Nat) (k : Nat) :
    prefixTranscript g (k + 1) = prefixTranscript g k ++ [(k, g k)] := by
  simp [prefixTranscript, List.range_succ]

private theorem getD_encode_prefixTranscript (g : Nat → Nat) {k w : Nat} (hw : w < k) :
    ((Nat.natToList (encodeTranscript (prefixTranscript g k))).getD w 0).unpair.2 = g w := by
  simp [prefixTranscript, List.getD_eq_getElem?_getD, List.getElem?_range hw]

open Classical in
private theorem hitPred_prefixTranscript_iff (codeR : Nat) (g : Nat → Nat) {k idx : Nat}
    (hidx : idx < k) :
    evalAST (nciHitPredAST codeR) (Nat.pair (encodeTranscript (prefixTranscript g k)) idx) ≠ 0 ↔
      Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
        (subst2NumeralNat codeR idx.unpair.1 (g idx.unpair.1)) := by
  have hw : idx.unpair.1 < k := Nat.lt_of_le_of_lt (Nat.unpair_left_le idx) hidx
  rw [evalAST_nciHitPredAST, getD_encode_prefixTranscript g hw]
  simp only [ne_eq, Bool.toNat_eq_zero, decide_eq_false_iff_not, not_not]

private theorem evalAST_nciStepAST_query {codeR : Nat} {g : Nat → Nat} {k : Nat}
    (hno : ∀ idx < k, ¬ Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
      (subst2NumeralNat codeR idx.unpair.1 (g idx.unpair.1))) :
    evalAST (nciStepAST codeR) (encodeTranscript (prefixTranscript g k)) = Nat.pair 0 k := by
  have hlen : (Nat.natToList (encodeTranscript (prefixTranscript g k))).length = k := by
    simp [prefixTranscript]
  have hne : ¬ ∃ idx < (Nat.natToList (encodeTranscript (prefixTranscript g k))).length,
      evalAST (nciHitPredAST codeR)
        (Nat.pair (encodeTranscript (prefixTranscript g k)) idx) ≠ 0 := by
    rintro ⟨idx, hidx, hnz⟩
    rw [hlen] at hidx
    exact hno idx hidx ((hitPred_prefixTranscript_iff codeR g hidx).mp hnz)
  rw [nciStepAST, evalAST_mkNciStepAST_none _ hne, hlen]

private theorem evalAST_nciStepAST_halt {codeR : Nat} {g : Nat → Nat} {k₀ : Nat}
    (hyes : Bootstrapping.Proof (V := Nat) Peano k₀.unpair.2
      (subst2NumeralNat codeR k₀.unpair.1 (g k₀.unpair.1)))
    (hmin : ∀ idx < k₀, ¬ Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
      (subst2NumeralNat codeR idx.unpair.1 (g idx.unpair.1))) :
    evalAST (nciStepAST codeR) (encodeTranscript (prefixTranscript g (k₀ + 1))) =
      Nat.pair 1 k₀ := by
  let trC := encodeTranscript (prefixTranscript g (k₀ + 1))
  have hlen : (Nat.natToList trC).length = k₀ + 1 := by simp [trC, prefixTranscript]
  have hk₀_nz : evalAST (nciHitPredAST codeR) (Nat.pair trC k₀) ≠ 0 :=
    (hitPred_prefixTranscript_iff codeR g (Nat.lt_succ_self k₀)).mpr hyes
  have hex : ∃ idx < (Nat.natToList trC).length, evalAST (nciHitPredAST codeR) (Nat.pair trC idx) ≠ 0 :=
    ⟨k₀, hlen.symm ▸ Nat.lt_succ_self k₀, hk₀_nz⟩
  obtain ⟨hlt, hhit, hleast⟩ := evalAST_findLtAST_lt hex
  have hbest_eq : evalAST (findLtAST (nciHitPredAST codeR)) (Nat.pair trC (Nat.natToList trC).length) = k₀ :=
    Nat.le_antisymm (Nat.le_of_not_lt fun hgt => hk₀_nz (hleast k₀ hgt))
      (Nat.le_of_not_lt fun hlt_b => hmin _ hlt_b ((hitPred_prefixTranscript_iff codeR g (Nat.lt_succ_of_lt hlt_b)).mp hhit))
  exact evalAST_mkNciStepAST_some (nciHitPredAST codeR) hex hbest_eq

attribute [irreducible] mkNciHitPredAST mkNciStepAST nciHitPredAST nciStepAST

/-- Explicit round-count and minimality theorem for `nciOracleOfCode`: given any
proof code `d₀` for candidate `w₀` against challenger `g`, execution halts within
`Nat.pair w₀ d₀ + 2` rounds (after `≤ Nat.pair w₀ d₀ + 1` queries) at the pair
minimizing `Nat.pair w d`. -/
theorem nciOracleOfCode_terminates_of_proof (codeR : Nat) (g : Nat → Nat) {w₀ d₀ : Nat}
    (h₀ : Bootstrapping.Proof (V := Nat) Peano d₀ (subst2NumeralNat codeR w₀ (g w₀))) :
    ∃ w d : Nat,
      (w, d) ∈ (nciOracleOfCode codeR).runFuel g (Nat.pair w₀ d₀ + 2) ∧
      Nat.pair w d ≤ Nat.pair w₀ d₀ ∧
      Bootstrapping.Proof (V := Nat) Peano d (subst2NumeralNat codeR w (g w)) ∧
      ∀ idx < Nat.pair w d,
        ¬ Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
          (subst2NumeralNat codeR idx.unpair.1 (g idx.unpair.1)) := by
  classical
  let P (idx : Nat) : Prop :=
    Bootstrapping.Proof (V := Nat) Peano idx.unpair.2
      (subst2NumeralNat codeR idx.unpair.1 (g idx.unpair.1))
  have hex : ∃ idx, P idx := ⟨Nat.pair w₀ d₀, by simpa [P] using h₀⟩
  let k₀ := Nat.find hex
  have hk₀_spec : P k₀ := Nat.find_spec hex
  have hk₀_min : ∀ idx < k₀, ¬ P idx := fun idx hlt => Nat.find_min hex hlt
  have hk₀_le : k₀ ≤ Nat.pair w₀ d₀ := Nat.find_min' hex (by simpa [P] using h₀)
  have hhalt : (k₀.unpair.1, k₀.unpair.2) ∈
      (nciOracleOfCode codeR).runFrom g 1 (prefixTranscript g (k₀ + 1)) := by
    simp only [OracleController.runFrom, nciOracleOfCode, nciControllerOfCode_eval,
      evalAST_nciStepAST_halt hk₀_spec hk₀_min, Part.bind_some, Nat.unpair_pair]
    simp
  have hwalk : ∀ m ≤ k₀ + 1,
      (k₀.unpair.1, k₀.unpair.2) ∈
        (nciOracleOfCode codeR).runFrom g (m + 1) (prefixTranscript g (k₀ + 1 - m)) := by
    intro m hm
    induction m with
    | zero => simpa using hhalt
    | succ m ih =>
      have ht_eq : k₀ + 1 - (m + 1) = k₀ - m := Nat.succ_sub_succ_eq_sub k₀ m
      have hstep_eq : k₀ + 1 - m = (k₀ - m) + 1 := Nat.succ_sub (Nat.le_of_succ_le_succ hm)
      have hno : ∀ idx < k₀ - m, ¬ P idx := fun idx hlt => hk₀_min idx (Nat.lt_of_lt_of_le hlt (Nat.sub_le k₀ m))
      rw [ht_eq]; dsimp only [OracleController.runFrom, nciOracleOfCode]
      rw [nciControllerOfCode_eval, evalAST_nciStepAST_query hno, Part.bind_some]
      simp only [Nat.unpair_pair, ↓reduceIte, ← prefixTranscript_succ, ← hstep_eq]
      exact ih (Nat.le_of_succ_le hm)
  have hfuel_k₀ : (k₀.unpair.1, k₀.unpair.2) ∈ (nciOracleOfCode codeR).runFuel g (k₀ + 2) := by
    simpa [OracleController.runFuel] using hwalk (k₀ + 1) (Nat.le_refl _)
  exact ⟨k₀.unpair.1, k₀.unpair.2, OracleController.runFuel_mono (Nat.add_le_add_right hk₀_le 2) hfuel_k₀,
    by rwa [Nat.pair_unpair], hk₀_spec, fun idx hlt => hk₀_min idx (by rwa [Nat.pair_unpair] at hlt)⟩

/-- **Kreisel's `𝚺ᴬ₂` No-Counterexample Interpretation**:
From `Peano ⊢ ∃¹ (∀¹ R)` for any `𝚺ᴬ₁` relation `R : ArithmeticSemisentence 2`,
the choice-free `Nat.Partrec.Code` controller `nciController R` terminates against
**every** total challenger `g : Nat → Nat` and returns `(w, d)` where `d` is an
explicit `Bootstrapping.Proof Peano` code of `(candidateCheck R w)/[↑(g w)]`
(`= R/[↑(g w), ↑w]`), establishing both internal `Peano` provability and standard
truth at the challenged point. -/
theorem kreisel_nci_sigma2 (R : ArithmeticSemisentence 2)
    (hR : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 R) (hpa : Peano ⊢ ∃¹ (∀¹ R)) (g : Nat → Nat) :
    ∃ fuel w d : Nat,
      (w, d) ∈ (nciController R).runFuel g fuel ∧
      (w, d) ∈ (nciController R).run g ∧
      Bootstrapping.Proof (V := Nat) Peano d
        (⌜((candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ : Nat) ∧
      (Peano ⊢ (candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]) ∧
      ((candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] := by
  have hsound := Theory.Proof.sound hpa (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)
  have hex_nat : ∃ w₀ : Nat, ∀ x : Nat, R.Evalb (M := Nat) ![x, w₀] := by
    simpa [models_iff, Semiformula.Evalb, Matrix.fun_eq_vec_two] using hsound
  obtain ⟨w₀, hw₀⟩ := hex_nat
  have htrue₀ : ((candidateCheck R w₀)/[(↑(g w₀) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] :=
    (candidateCheck_subst_eval_nat R w₀ (g w₀)).mpr (hw₀ (g w₀))
  have hsigma₀ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ((candidateCheck R w₀)/[(↑(g w₀) : ClosedTerm ℒₒᵣ)]) := by
    rw [candidateCheck_subst]; simp [hR]
  have hprov₀ : Peano ⊢ (candidateCheck R w₀)/[(↑(g w₀) : ClosedTerm ℒₒᵣ)] :=
    sigma_one_completeness hsigma₀ (models_iff.mpr htrue₀)
  obtain ⟨d₀, hd₀⟩ := provable_iff_provable.mpr hprov₀
  rw [← subst2NumeralNat_quoteSemiformulaNat R w₀ (g w₀)] at hd₀
  obtain ⟨w, d, hfuel, _, hd, _⟩ :=
    nciOracleOfCode_terminates_of_proof (quoteSemiformulaNat R) g hd₀
  have hrun : (w, d) ∈ (nciController R).run g :=
    (OracleController.mem_run_iff _ _ _).mpr ⟨Nat.pair w₀ d₀ + 2, hfuel⟩
  rw [subst2NumeralNat_quoteSemiformulaNat R w (g w)] at hd
  have hprov : Peano ⊢ (candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)] :=
    provable_iff_provable.mp ⟨d, hd⟩
  have htrue : ((candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] :=
    models_iff.mp (Theory.Proof.sound hprov (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano))
  exact ⟨Nat.pair w₀ d₀ + 2, w, d, hfuel, hrun, hd, hprov, htrue⟩

/-- `Bounded` (`𝚺ᴬ₀`) matrices are a special case of `kreisel_nci_sigma2`. -/
private theorem closure_of_open :
    ∀ {n : Nat} {A : ArithmeticSemisentence n}, A.Open → ℬ[<, ℒₒᵣ].Closure A := by
  intro n A hqf
  induction A using Semiformula.rec' with
  | hverum => exact .verum _
  | hfalsum => exact .falsum _
  | hrel r v => exact .rel r v
  | hnrel r v => exact .nrel r v
  | hand _ _ ih₁ ih₂ =>
    simp only [Semiformula.open_and] at hqf
    exact .and (ih₁ hqf.1) (ih₂ hqf.2)
  | hor _ _ ih₁ ih₂ =>
    simp only [Semiformula.open_or] at hqf
    exact .or (ih₁ hqf.1) (ih₂ hqf.2)
  | hall | hexs => simp at hqf

private theorem closure_of_bounded {n : Nat} {φ : ArithmeticSemisentence n}
    (h : PNP.BoundedTranslation.Bounded φ) : ℬ[<, ℒₒᵣ].Closure φ := by
  induction h with
  | matrix hqf => exact closure_of_open hqf
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball _ ih => exact .ball rfl (Rew.bShift_positive _) ih
  | bex _ ih => exact .bexs rfl (Rew.bShift_positive _) ih

/-- Every `Bounded` (`Δ₀`) arithmetic semisentence belongs to `𝚺ᴬ₁`. -/
theorem hierarchy_sigma1_of_bounded {n : Nat} {φ : ArithmeticSemisentence n}
    (h : PNP.BoundedTranslation.Bounded φ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ :=
  .bounded _ _ _ (closure_of_bounded h)

/-- Specialization of `kreisel_nci_sigma2` to any `Bounded` (`Δ₀`) matrix `R`. -/
theorem kreisel_nci_bounded (R : ArithmeticSemisentence 2)
    (hR : PNP.BoundedTranslation.Bounded R) (hpa : Peano ⊢ ∃¹ (∀¹ R)) (g : Nat → Nat) :
    ∃ fuel w d : Nat,
      (w, d) ∈ (nciController R).runFuel g fuel ∧
      (w, d) ∈ (nciController R).run g ∧
      Bootstrapping.Proof (V := Nat) Peano d
        (⌜((candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ : Nat) ∧
      (Peano ⊢ (candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]) ∧
      ((candidateCheck R w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] :=
  kreisel_nci_sigma2 R (hierarchy_sigma1_of_bounded hR) hpa g

/-- Constructive `𝚷ᴬ₁` normalization variant via `ConstructivePrenex.collectPi1`. -/
theorem kreisel_nci_pi1 (A : ArithmeticSemisentence 1)
    (hA : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 A) (hpa : Peano ⊢ ∃¹ A) (g : Nat → Nat) :
    ∃ fuel w d : Nat,
      (w, d) ∈ (nciController (collectPi1 A)).runFuel g fuel ∧
      Bootstrapping.Proof (V := Nat) Peano d
        (⌜((candidateCheck (collectPi1 A) w)/[(↑(g w) : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ : Nat) ∧
      (Peano ⊢ (candidateCheck (collectPi1 A) w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]) ∧
      ((candidateCheck (collectPi1 A) w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] := by
  have hpa' : Peano ⊢ ∃¹ (∀¹ (collectPi1 A)) := by
    apply complete.{0} Peano _; intro V _ _
    have hs := Theory.Proof.sound hpa (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
    have hc := Theory.Proof.sound (collectPi1_provable_one hA) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
    simp [models_iff] at hs hc ⊢
    obtain ⟨w, hw⟩ := hs
    exact ⟨w, (hc w).mp hw⟩
  obtain ⟨fuel, w, d, hfuel, _, hd, hprov, htrue⟩ :=
    kreisel_nci_bounded (collectPi1 A) (collectPi1_bounded hA) hpa' g
  exact ⟨fuel, w, d, hfuel, hd, hprov, htrue⟩

/-- Against any `Computable₂` challenger family `G : α → Nat → Nat`, `nciController R`
induces a total `Computable` witness-and-proof extractor under `Peano ⊢ ∃¹ (∀¹ R)`. -/
theorem kreisel_nci_computable_extractor {α : Type*} [Primcodable α]
    (R : ArithmeticSemisentence 2) (hR : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 R) (hpa : Peano ⊢ ∃¹ (∀¹ R))
    {G : α → Nat → Nat} (hG : Computable₂ G) :
    ∃ extract : α → Nat × Nat, Computable extract ∧
      ∀ a : α,
        extract a ∈ (nciController R).run (G a) ∧
        Bootstrapping.Proof (V := Nat) Peano (extract a).2
          (⌜((candidateCheck R (extract a).1)/[(↑(G a (extract a).1) : ClosedTerm ℒₒᵣ)] :
            ArithmeticSentence)⌝ : Nat) := by
  have hdom : ∀ a : α, ((nciController R).run (G a)).Dom := fun a => by
    obtain ⟨_, w, d, _, hrun, _⟩ := kreisel_nci_sigma2 R hR hpa (G a)
    exact Part.dom_iff_mem.mpr ⟨(w, d), hrun⟩
  refine ⟨fun a => ((nciController R).run (G a)).get (hdom a),
    (nciController R).run_family_computable hG hdom, fun a => ?_⟩
  have hmem := Part.get_mem (hdom a)
  obtain ⟨_, w, d, _, hrun, hd, _⟩ := kreisel_nci_sigma2 R hR hpa (G a)
  have heq := OracleController.run_unique hmem hrun
  refine ⟨hmem, ?_⟩
  dsimp only
  rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
  exact hd

/-! ### 3. Ordinary SAT Instantiation & Metatheoretic Boundaries -/

/-- `candidateCheck SATCertificate.satBoundedMatrix w` is definitionally
`SATQuestions.satCandidateCheck w`. -/
@[simp] theorem candidateCheck_satBoundedMatrix (w : Nat) :
    candidateCheck SATCertificate.satBoundedMatrix w = SATQuestions.satCandidateCheck w := rfl

/-- `SATCertificate.satBoundedMatrix` lies in `𝚺ᴬ₁`. -/
theorem satBoundedMatrix_sigma1 :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 SATCertificate.satBoundedMatrix :=
  hierarchy_sigma1_of_bounded SATCertificate.satBoundedMatrix_supported

/-- **Kreisel NCI for Ordinary SAT**: If `Peano ⊢ satExists`, then `nciController satBoundedMatrix`
halts against every total challenger `g : Nat → Nat` and produces a candidate `w` together
with an explicit `Bootstrapping.Proof Peano` code `d` proving `(satCandidateCheck w)/[↑(g w)]`. -/
theorem sat_kreisel_nci (hpa : Peano ⊢ SATCertificate.satExists) (g : Nat → Nat) :
    ∃ fuel w d : Nat,
      (w, d) ∈ (nciController SATCertificate.satBoundedMatrix).runFuel g fuel ∧
      (w, d) ∈ (nciController SATCertificate.satBoundedMatrix).run g ∧
      Bootstrapping.Proof (V := Nat) Peano d
        (⌜((SATQuestions.satCandidateCheck w)/[(↑(g w) : ClosedTerm ℒₒᵣ)] :
          ArithmeticSentence)⌝ : Nat) ∧
      (Peano ⊢ (SATQuestions.satCandidateCheck w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]) ∧
      ((SATQuestions.satCandidateCheck w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] :=
  kreisel_nci_bounded SATCertificate.satBoundedMatrix SATCertificate.satBoundedMatrix_supported hpa g

/-- Global correctness of candidate `w` across all `x : Nat` in `satCandidateCheck w` is
equivalent to deciding `satWord` within the packed polynomial clock on all binary words. -/
theorem satCandidateCheck_forall_nat_iff (w : Nat) :
    (∀ x : Nat, ((SATQuestions.satCandidateCheck w)/[(↑x : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![]) ↔
      ∀ xs : SATCertificate.Word,
        PNP.CodedClockedFamily.run w xs = some (SATCertificate.satWord xs) := by
  have hall : (∀ x : Nat,
      ((SATQuestions.satCandidateCheck w)/[(↑x : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![]) ↔
      SATCertificate.satCert.Evalb (M := Nat) ![w] := by
    simp only [← candidateCheck_satBoundedMatrix, candidateCheck_subst_eval_nat]
    simp only [SATCertificate.satCert, Semiformula.Evalb, Semiformula.eval_all]
  exact hall.trans (SATCertificate.satCert_nat_iff w)

/-! #### Challenged Success vs. Global Correctness & Partiality of Refuters -/

/-- Choice-free `PrimrecAST` implementing `PNP.Challenge.controller` (`#[]` axioms). -/
def challengeStepAST : PrimrecAST :=
  iteAST listLenAST
    (iteAST (.comp .right listHeadAST)
      (constAST (Nat.pair 1 (Nat.pair 1 0)))
      (constAST (Nat.pair 1 (Nat.pair 0 0))))
    (constAST (Nat.pair 0 1))

/-- Coded `OracleController` realizing `PNP.Challenge.controller`. -/
def challengeOracleController : OracleController :=
  ⟨compileAST challengeStepAST⟩

private theorem OracleController.runFuel_two {c : OracleController} {g : Nat → Nat} {q w : Nat}
    (h0 : c.stepCode.eval (encodeTranscript []) = Part.some (Nat.pair 0 q))
    (h1 : c.stepCode.eval (encodeTranscript [(q, g q)]) = Part.some (Nat.pair 1 (Nat.pair w 0))) :
    (w, 0) ∈ c.runFuel g 2 ∧ (w, 0) ∈ c.run g := by
  have hf : (w, 0) ∈ c.runFuel g 2 := by
    dsimp only [OracleController.runFuel, OracleController.runFrom]
    rw [h0, Part.bind_some]; simp only [Nat.unpair_pair, ↓reduceIte, List.nil_append]
    rw [h1, Part.bind_some]; simp
  exact ⟨hf, (OracleController.mem_run_iff _ _ _).mpr ⟨2, hf⟩⟩

/-- `challengeOracleController` halts in 2 rounds with `(PNP.Challenge.controller g, 0)`. -/
theorem challengeOracleController_run (g : Nat → Nat) :
    (PNP.Challenge.controller g, 0) ∈ challengeOracleController.runFuel g 2 ∧
      (PNP.Challenge.controller g, 0) ∈ challengeOracleController.run g := by
  have h0 : challengeOracleController.stepCode.eval (encodeTranscript []) =
      Part.some (Nat.pair 0 1) := by
    rw [challengeOracleController, compileAST_sound]
    simp [challengeStepAST, Nat.natToList]
  have h1 : challengeOracleController.stepCode.eval (encodeTranscript [(1, g 1)]) =
      Part.some (Nat.pair 1 (Nat.pair (PNP.Challenge.controller g) 0)) := by
    rw [challengeOracleController, compileAST_sound]
    by_cases hg : g 1 = 0 <;> simp [challengeStepAST, encodeTranscript, listCode,
      Nat.natToList, PNP.Challenge.controller, hg]
  exact OracleController.runFuel_two h0 h1

/-- **Non-globality of challenged success**: Even in the coded `OracleController`
semantics, defeating every total challenger does not make the selected witness globally valid. -/
theorem challengeOracleController_not_global :
    (∀ g : Nat → Nat, ∃ w d, (w, d) ∈ challengeOracleController.run g ∧
      PNP.Challenge.check w (g w) = true) ∧
    (∃ g : Nat → Nat, ∃ w d, (w, d) ∈ challengeOracleController.run g ∧
      PNP.Challenge.check w (g w) = true ∧ PNP.Challenge.check w 0 = false) := by
  refine ⟨fun g => ⟨PNP.Challenge.controller g, 0, (challengeOracleController_run g).2,
      PNP.Challenge.defeats_every_challenger g⟩, ?_⟩
  obtain ⟨g, hpass, hfail⟩ := PNP.Challenge.challenged_success_is_not_global
  exact ⟨g, PNP.Challenge.controller g, 0, (challengeOracleController_run g).2, hpass, hfail⟩

/-- **Exclusion of total SAT counterexample challengers under `InP satWord`**:
When `satWord ∈ P` (in particular when `Peano ⊢ satExists`), no total challenger
`g : Nat → Nat` can refute every SAT candidate `w`; the least-counterexample challenger
is necessarily partial on globally valid solvers. -/
theorem sat_no_total_refuter_of_inP (hinP : SATCertificate.InP SATCertificate.satWord) :
    ¬ ∃ g : Nat → Nat, ∀ w : Nat,
      ¬ ((SATQuestions.satCandidateCheck w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] := by
  have hex : ∃ w : Nat, ∀ x : Nat,
      ((SATQuestions.satCandidateCheck w)/[(↑x : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] := by
    obtain ⟨p, c, k, hp⟩ := hinP
    refine ⟨PNP.CodedClockedFamily.index (Encodable.encode p) c k, ?_⟩
    exact (satCandidateCheck_forall_nat_iff _).mpr fun xs => by simp [hp xs]
  exact PNP.Challenge.certificate_excludes_total_refuter _ hex

/-- Corollary of `sat_no_total_refuter_of_inP` when `Peano ⊢ SATCertificate.satExists`. -/
theorem sat_no_total_refuter_of_pa_satExists (hpa : Peano ⊢ SATCertificate.satExists) :
    ¬ ∃ g : Nat → Nat, ∀ w : Nat,
      ¬ ((SATQuestions.satCandidateCheck w)/[(↑(g w) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] :=
  sat_no_total_refuter_of_inP (SATQuestions.pa_satExists_imp_inP_satWord hpa)

/-- Computable Boolean SAT candidate test at decoded word code `n`. -/
def satRunBoolCheck (w n : Nat) : Bool :=
  let xs : SATCertificate.Word := (Encodable.decode n).getD []
  PNP.CodedClockedFamily.run w xs == some (SATCertificate.satWord xs)

/-- `satRunBoolCheck` is primitive recursive in `(w, n)`. -/
theorem satRunBoolCheck_primrec : Primrec₂ satRunBoolCheck := by
  have xs : Primrec (fun p : Nat × Nat => (Encodable.decode (α := SATCertificate.Word) p.2).getD []) :=
    Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const [])
  exact ((Primrec.eq.comp (PNP.CodedClockedFamily.run_primrec.comp Primrec.fst xs)
    (Primrec.option_some.comp (SATCertificate.satWord_primrec.comp xs))).decide).of_eq
    fun ⟨w, n⟩ => Bool.eq_iff_iff.mpr (by simp [satRunBoolCheck, beq_iff_eq])

/-- **Converse (`CounterexampleSearch` bridge)**: Conversely, if `¬ InP satWord`,
every candidate fails and a total `Computable` least-counterexample challenger exists. -/
theorem sat_total_computable_refuter_of_not_inP
    (hnot : ¬ SATCertificate.InP SATCertificate.satWord) :
    ∃ g : Nat → Nat, Computable g ∧ ∀ w : Nat, satRunBoolCheck w (g w) = false := by
  have hfail : ∀ w : Nat, ∃ n : Nat, satRunBoolCheck w n = false := fun w => by
    by_contra h
    push Not at h
    have hall : ∀ xs : SATCertificate.Word,
        PNP.CodedClockedFamily.run w xs = some (SATCertificate.satWord xs) := fun xs => by
      have hn := h (Encodable.encode xs)
      have htrue : satRunBoolCheck w (Encodable.encode xs) = true :=
        Bool.eq_true_of_not_eq_false hn
      simpa [satRunBoolCheck, Encodable.encodek] using htrue
    exact hnot (SATCertificate.inP_satWord_iff_satExists.mpr <| by
      rw [SATCertificate.satExists_nat_iff]
      refine ⟨w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2, fun xs => ?_⟩
      rw [← PNP.CodedClockedFamily.run_index, PNP.CodedClockedFamily.index, Nat.pair_unpair, Nat.pair_unpair]
      exact hall xs)
  exact ⟨PNP.CounterexampleSearch.leastFailure satRunBoolCheck hfail,
    PNP.CounterexampleSearch.leastFailure_computable satRunBoolCheck
      satRunBoolCheck_primrec.to_comp hfail,
    PNP.CounterexampleSearch.leastFailure_spec satRunBoolCheck hfail⟩

/-! #### Semantic Range Bounds vs. Object-Level `Peano` Rectangle/Cover Proofs -/

/-- **Semantic finite-range consequence**: A semantic finite range bound on
`nciController R` yields standard-model truth of `FiniteCover.rectangle`, but not by
itself an object-level `Peano` proof of that rectangle. -/
theorem nci_semantic_rectangle_of_finite_range {n : Nat}
    (R : ArithmeticSemisentence 2) (hR : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 R) (hpa : Peano ⊢ ∃¹ (∀¹ R))
    (candidates : Fin n → Nat) (hinj : Function.Injective candidates)
    (hrange : ∀ g : Nat → Nat, ∀ out ∈ (nciController R).run g, ∃ i, out.1 = candidates i) :
    (PNP.FiniteCover.rectangle (fun i => candidateCheck R (candidates i))).Evalb (M := Nat) ![] := by
  classical
  have hdom : ∀ g : Nat → Nat, ((nciController R).run g).Dom := fun g => by
    obtain ⟨_, w, d, _, hrun, _⟩ := kreisel_nci_sigma2 R hR hpa g
    exact Part.dom_iff_mem.mpr ⟨(w, d), hrun⟩
  let F (g : Nat → Nat) : Nat := (((nciController R).run g).get (hdom g)).1
  have hF_range : ∀ g, ∃ i, F g = candidates i :=
    fun g => hrange g _ (Part.get_mem (hdom g))
  have hF_succ : ∀ g, ((candidateCheck R (F g))/[(↑(g (F g)) : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![] :=
    fun g => by
      obtain ⟨_, w, d, _, hrun, _, _, htrue⟩ := kreisel_nci_sigma2 R hR hpa g
      have heq : F g = w :=
        congrArg Prod.fst (OracleController.run_unique (Part.get_mem (hdom g)) hrun)
      rwa [heq]
  have hrect := PNP.FiniteCover.rectangle_of_finite_controller candidates hinj F
    (fun w x => ((candidateCheck R w)/[(↑x : ClosedTerm ℒₒᵣ)]).Evalb (M := Nat) ![])
    hF_range hF_succ
  rw [Semiformula.Evalb, PNP.FiniteCover.rectangle_eval]
  intro x
  obtain ⟨i, hi⟩ := hrect x
  refine ⟨i, ?_⟩
  simpa [candidateCheck_subst_eval_nat, Semiformula.Evalb, candidateCheck] using hi

/-- Specialization of `nci_semantic_rectangle_of_finite_range` to ordinary SAT:
a semantic finite candidate range for `nciController satBoundedMatrix` implies
standard-model truth of `SATQuestions.satCandidateRectangle candidates`. -/
theorem sat_semantic_rectangle_of_finite_nci_range {n : Nat}
    (hpa : Peano ⊢ SATCertificate.satExists)
    (candidates : Fin n → Nat) (hinj : Function.Injective candidates)
    (hrange : ∀ g : Nat → Nat,
      ∀ out ∈ (nciController SATCertificate.satBoundedMatrix).run g, ∃ i, out.1 = candidates i) :
    (SATQuestions.satCandidateRectangle candidates).Evalb (M := Nat) ![] :=
  nci_semantic_rectangle_of_finite_range SATCertificate.satBoundedMatrix satBoundedMatrix_sigma1
    hpa candidates hinj hrange

/-- **Object-level `Peano` rectangle + branch combiners suffice for `OrdinaryQ1`**:
When a finite candidate list comes with an actual `Peano` rectangle proof
`Peano ⊢ satCandidateRectangle candidates` (equivalently `Peano ⊢ satCandidateCover candidates`)
and `Peano` branch implications to a combined solver `wComb`, `OrdinaryQ1` follows. -/
theorem ordinaryQ1_of_pa_certified_nci_rectangle
    (hcert_range : (Peano ⊢ SATCertificate.satExists) →
      ∃ (n : Nat) (candidates : Fin n → Nat) (wComb : Nat),
        (Peano ⊢ SATQuestions.satCandidateRectangle candidates) ∧
        ∀ i : Fin n, Peano ⊢
          (SATCertificate.satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒
            SATCertificate.satCert/[(↑wComb : ClosedTerm ℒₒᵣ)])) :
    SATQuestions.OrdinaryQ1 :=
  SATQuestions.ordinaryQ1_of_pa_rectangle_combiner hcert_range

/-- Parameterized step AST (`O(1)` kernel unfolding) for `FiniteObstruction.controller`. -/
def mkObstructionStepAST (proofChk : PrimrecAST) : PrimrecAST :=
  let m := PrimrecAST.comp .right listHeadAST
  iteAST listLenAST
    (iteAST (.comp proofChk (.pair m (constAST 13)))
      (.pair (constAST 1) (.pair (.comp .succ m) .zero))
      (constAST (Nat.pair 1 (Nat.pair 0 0))))
    (constAST (Nat.pair 0 0))

private theorem evalAST_mkObstructionStepAST_nil (proofChk : PrimrecAST) :
    evalAST (mkObstructionStepAST proofChk) (encodeTranscript []) = Nat.pair 0 0 := by
  simp [mkObstructionStepAST, Nat.natToList]

private theorem evalAST_mkObstructionStepAST_one (proofChk : PrimrecAST) (m : Nat) :
    evalAST (mkObstructionStepAST proofChk) (encodeTranscript [(0, m)]) =
      if evalAST proofChk (Nat.pair m 13) = 0 then Nat.pair 1 (Nat.pair 0 0)
      else Nat.pair 1 (Nat.pair (m + 1) 0) := by
  simp [mkObstructionStepAST, encodeTranscript, listCode, Nat.natToList]

/-- Choice-free `PrimrecAST` (`#[]` axioms) realizing `FiniteObstruction.controller`
(`13 = ⌜(⊥ : ArithmeticSentence)⌝`). -/
def obstructionStepAST : PrimrecAST := mkObstructionStepAST checkProofPeanoAST

/-- Coded `OracleController` realizing `FiniteObstruction.controller`. -/
def obstructionOracleController : OracleController :=
  ⟨compileAST obstructionStepAST⟩

/-- Single-step evaluation law for `obstructionOracleController`. -/
theorem obstructionOracleController_eval (trCode : Nat) :
    obstructionOracleController.stepCode.eval trCode = Part.some (evalAST obstructionStepAST trCode) :=
  compileAST_sound obstructionStepAST trCode

attribute [irreducible] mkObstructionStepAST obstructionStepAST

open Classical in
/-- `obstructionOracleController` halts in 2 rounds with `(PNP.FiniteObstruction.controller g, 0)`. -/
theorem obstructionOracleController_run (g : Nat → Nat) :
    (PNP.FiniteObstruction.controller g, 0) ∈ obstructionOracleController.runFuel g 2 ∧
      (PNP.FiniteObstruction.controller g, 0) ∈ obstructionOracleController.run g := by
  have h0 : obstructionOracleController.stepCode.eval (encodeTranscript []) =
      Part.some (Nat.pair 0 0) := by
    rw [obstructionOracleController_eval, obstructionStepAST, evalAST_mkObstructionStepAST_nil]
  have h1 : obstructionOracleController.stepCode.eval (encodeTranscript [(0, g 0)]) =
      Part.some (Nat.pair 1 (Nat.pair (PNP.FiniteObstruction.controller g) 0)) := by
    rw [obstructionOracleController_eval, obstructionStepAST, evalAST_mkObstructionStepAST_one]
    rw [evalAST_checkProofPeanoAST]
    by_cases hb : PNP.FiniteObstruction.badCode (g 0)
    · rw [decide_eq_true ((checkProofPeanoNat_iff _ _).mp ((checkProofPeanoNat_thirteen_iff (g 0)).mpr hb))]
      simp [PNP.FiniteObstruction.controller, PNP.FiniteObstruction.controllerOutput, hb]
    · have hnb : ¬ Bootstrapping.Proof (V := Nat) Peano (g 0) 13 := by
        rwa [← checkProofPeanoNat_iff, checkProofPeanoNat_thirteen_iff]
      rw [decide_eq_false hnb]
      simp [PNP.FiniteObstruction.controller, PNP.FiniteObstruction.controllerOutput, hb]
  exact OracleController.runFuel_two h0 h1

/-- **Obstruction to inferring `Peano` range bounds from semantic `Nat` bounds**:
`obstructionOracleController` is an explicit choice-free `Nat.Partrec.Code` controller
that defeats every total challenger on `FiniteObstruction.challengeMatrix` and, under
`[Entailment.Consistent Peano]`, outputs `0` on every challenger (`∀ g, w ≤ K`), yet
`Peano` cannot prove its named arithmetic range bound `rangeBound K` for any `K : Nat`. -/
theorem obstructionOracleController_range_true_but_pa_uncertifiable
    [Entailment.Consistent Peano] (K : Nat) :
    (∀ g : Nat → Nat, ∃ w d, (w, d) ∈ obstructionOracleController.run g ∧
      PNP.FiniteObstruction.challengeMatrix w (g w) ∧ w ≤ K) ∧
    (Peano ⊬ PNP.FiniteObstruction.rangeBound K) := by
  obtain ⟨hbound, hunprov⟩ := PNP.FiniteObstruction.controller_range_true_but_uncertifiable K
  refine ⟨fun g => ⟨PNP.FiniteObstruction.controller g, 0,
    (obstructionOracleController_run g).2,
    PNP.FiniteObstruction.controller_defeats_every_challenger g,
    hbound g⟩, hunprov⟩

end PNP.KreiselNCI
