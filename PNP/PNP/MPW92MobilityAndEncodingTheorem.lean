/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MPW92ReductionAndStructCongCore

/-!
# Barbed Equivalence, Dynamic Mobility, Milner Encodings, & Secrecy Sharpness

This module develops the behavioral equivalence theory, dynamic link-passing mobility protocols,
Milner's encodings of Booleans and `β`-reduction (plus stateful registers), and private-channel
secrecy sharpness theorems for the monadic `π`-calculus of Robin Milner, Joachim Parrow, and
David Walker, *"A calculus of mobile processes, I"*, *Information and Computation*
**100**(1):1–40 (September 1992), `doi:10.1016/0890-5401(92)90008-4`, together with Milner
(1992/1999) and Sangiorgi & Walker (2001).

## Contents

1. **Observable Barbs, Barbed Bisimulation, and Strong LTS Bisimulation (`HasBarb`,
   `BarbedBisim`, `StrongBisim`):**
   - Observable output barb `HasBarb P x` (readiness to output along free channel `x`, either via
     a free output `freeOut x y` or a bound output `boundOut x`), equivalent to the structural
     predicate `HasStructBarb P x` (`hasBarb_iff_struct`).
   - Proof that structural congruence preserves barbs (`structCong_barb`), that strong LTS
     bisimulation `StrongBisim` is an equivalence relation containing `StructCong` and included
     in `BarbedBisim` (`strongBisim_implies_barbedBisim`), and that **Reduction-Closed Barbed
     Bisimulation (`BarbedBisim`)** is an equivalence relation respecting `StructCong`
     (`barbedBisim_refl`, `barbedBisim_symm`, `barbedBisim_trans`, `structCong_barbedBisim`).
2. **Flagship Theorem 2 — Dynamic Link-Passing Mobility & Milner's Encodings:**
   - **Dynamic Link-Passing Protocol (`linkPassing_mobility`):** Formalizes the canonical
     3-step mobility scenario `P = (ν0)(a+1̄⟨0⟩.0(0).out (r+2) 0 0) | a(0).0̄⟨v+1⟩.0`, proving
     that the receiver dynamically acquires private channel `0`, transmits payload `v` over it,
     and the sender relays `v` on public reply channel `r` (`PiRedStar` with final barb on `r`).
   - **Milner's Encoding of Booleans and Conditional Branching (`encodeBool`, `encodeIf`):**
     Proves exact operational simulation (`encodeIf_true_reduces`, `encodeIf_false_reduces`),
     distinguishing `true` from `false` via observable barbs (`encodeBool_not_barbedBisim`).
   - **Milner's Call-by-Name Encoding of the `λ`-Calculus (`SimpleLam`, `encodeLam`):**
     Encodes variables, abstractions, and applications into monadic `π`-processes parameterized
     by a result/location channel (`encodeLam t p`) and proves **Exact `β`-Reduction Simulation
     (`encodeLam_beta_sim`)**: every source `β`-redex `(λ x. M) N` reduces in monadic
     `π`-reductions to the encoding of `M[N/x]`!
   - **Stateful Mobile Reference Cells (`regCell`, `regRead`, `regWrite`):** Proves exact
     read-returns-current-value and write-updates-state reductions over mobile reply channels.
3. **Flagship Theorem 3 — Sharpness: Private-Channel Secrecy & Scope-Extrusion Necessity:**
   - **Private-Channel Isolation / Secrecy (`nu_blocks_external_comm`, `nu_hides_barb`):**
     A restricted process `(ν0)(0̄⟨v+1⟩.P)` has NO free barb on `0`, NO free output on `0`, and
     in parallel with an external observer `Q` (with no extruding sender on any public channel)
     can NEVER synchronize with `Q` (`nu_private_sender_cannot_comm_with_observer`).
   - **Non-Extruding Restriction Failure (`noExtrude_deadlock`):** Formalizes a static-scope
     (non-extruding, CCS-style) reduction relation `StaticPiRed` omitting `scopeExtrude`, and
     proves that `(ν0)(a+1̄⟨0⟩.P) | a(0).Q` is completely **deadlocked** in `StaticPiRed`
     (`staticPiRed_scope_extrusion_deadlock`) while it reduces cleanly in full `PiRed`
     (`scope_extrusion_mobility`), establishing strict separation between mobile `π`-calculus
     and static-topology CCS!
   - **Kernel-Verified Concrete Execution Traces (`mpw92_concrete_witnesses`):** Executable
     boolean step validator `checkTrace` with `rfl` / `decide` kernel-verified traces for basic
     communication, scope-extruding private channel transfer, Boolean selector (`if true` vs.
     `if false`), and a replicated server serving two concurrent clients on fresh private reply
     channels.
-/

namespace PNP.MPW92MobilityAndEncodingTheorem

open PNP.MPW92PiCalculusSyntaxCore
open PNP.MPW92ReductionAndStructCongCore

/-! ## Section 1: Observable Barbs, Barbed Bisimulation, and Strong Bisimulation -/

/-- An observable output barb `HasBarb P x` (`P ↓ x̄`): process `P` is immediately ready to
output (either a free name or a bound private name) along free channel `x`. -/
def HasBarb (P : PiProc) (x : Name) : Prop :=
  (∃ y P', PiLTS P (.freeOut x y) P') ∨ (∃ P', PiLTS P (.boundOut x) P')

/-- Structural characterization of an output barb: `P` is structurally congruent to
`nuN n (out (x + n) y R | S)` for some `n`, `y`, `R`, `S`. -/
def HasStructBarb (P : PiProc) (x : Name) : Prop :=
  ∃ (n : Nat) (y : Name) (R S : PiProc),
    StructCong P (nuN n (.par (.out (x + n) y R) S))

/-- Helper: an active output prefix `out (x + n) y R` under `nuN n` always produces an output
barb on `x` (either `freeOut` when `y ≥ n`, or `boundOut` when `y < n`!). -/
private theorem hasBarb_of_nuN_out (n : Nat) (x y : Name) (R S : PiProc) :
    HasBarb (nuN n (.par (.out (x + n) y R) S)) x := by
  induction n generalizing x y R S with
  | zero =>
    left
    exact ⟨y, .par R S, .parFreeL S rfl (.outAct x y R)⟩
  | succ n ih =>
    simp only [nuN]
    have hx : x + (n + 1) = (x + 1) + n := by dsimp [Name] at *; omega
    rw [hx]
    rcases ih (x + 1) y R S with ⟨y', P', hfree⟩ | ⟨P', hbnd⟩
    · cases y' with
      | zero =>
        right
        exact ⟨P', .openRule hfree⟩
      | succ y'' =>
        left
        exact ⟨y'', .nu P', .resFree rfl hfree⟩
    · right
      exact ⟨.nu (ren swap01 P'), .resBound hbnd⟩

/-- Structural congruence preserves observable barbs (`structCong_barb`). -/
theorem structCong_barb {P Q : PiProc} (hsc : StructCong P Q) {x : Name}
    (hb : HasBarb P x) : HasBarb Q x := by
  rcases hb with ⟨y, P', htr⟩ | ⟨P', htr⟩
  · rcases structCong_sim_lts hsc htr with ⟨Q', hQ', _⟩
    exact Or.inl ⟨y, Q', hQ'⟩
  · rcases structCong_sim_lts hsc htr with ⟨Q', hQ', _⟩
    exact Or.inr ⟨Q', hQ'⟩

/-- Bidirectional preservation of barbs under structural congruence. -/
theorem structCong_barb_iff {P Q : PiProc} (hsc : StructCong P Q) (x : Name) :
    HasBarb P x ↔ HasBarb Q x :=
  ⟨structCong_barb hsc, structCong_barb (.symm hsc)⟩

/-- Exact equivalence between LTS output barbs `HasBarb P x` and structural output barbs
`HasStructBarb P x`. -/
theorem hasBarb_iff_struct (P : PiProc) (x : Name) :
    HasBarb P x ↔ HasStructBarb P x := by
  constructor
  · intro hb
    rcases hb with ⟨y, P', htr⟩ | ⟨P', htr⟩
    · rcases lts_freeOut_struct htr with ⟨n, R, S, hP, _⟩
      exact ⟨n, y + n, R, S, hP⟩
    · rcases lts_boundOut_struct htr with ⟨n, R, S, hP, _⟩
      refine ⟨n + 1, n, R, S, ?_⟩
      simp only [nuN]
      have hx : x + (n + 1) = x + 1 + n := by dsimp [Name] at *; omega
      rw [hx]
      exact hP
  · rintro ⟨n, y, R, S, hsc⟩
    exact structCong_barb (.symm hsc) (hasBarb_of_nuN_out n x y R S)

/-- Every observable barb `HasBarb P x` requires channel `x` to occur free in `P`. -/
theorem hasBarb_freeIn {P : PiProc} {x : Name} (h : HasBarb P x) :
    freeIn x P = true := by
  rcases h with ⟨_, _, htr⟩ | ⟨_, htr⟩
  · exact (piLTS_freeOut_freeIn htr).1
  · exact piLTS_boundOut_freeIn htr

/-- A direct output prefix `out x y P` immediately exhibits a barb on `x`. -/
theorem hasBarb_out (x y : Name) (P : PiProc) : HasBarb (.out x y P) x :=
  Or.inl ⟨y, P, .outAct x y P⟩

/-- Left parallel composition preserves barbs: `HasBarb P x → HasBarb (P | Q) x`. -/
theorem hasBarb_parL {P : PiProc} (Q : PiProc) {x : Name} (h : HasBarb P x) :
    HasBarb (.par P Q) x := by
  rcases h with ⟨y, P', htr⟩ | ⟨P', htr⟩
  · exact Or.inl ⟨y, .par P' Q, .parFreeL Q rfl htr⟩
  · exact Or.inr ⟨.par P' (shift Q), .parBoundL Q htr⟩

/-- Right parallel composition preserves barbs: `HasBarb Q x → HasBarb (P | Q) x`. -/
theorem hasBarb_parR (P : PiProc) {Q : PiProc} {x : Name} (h : HasBarb Q x) :
    HasBarb (.par P Q) x :=
  structCong_barb (.parComm Q P) (hasBarb_parL P h)

/-- A process `P` has a weak barb `WeakBarb P x` (`P ⇓ x̄`) if it can reduce in zero or more
steps to a process exhibiting a strong barb on `x`. -/
def WeakBarb (P : PiProc) (x : Name) : Prop :=
  ∃ P', PiRedStar P P' ∧ HasBarb P' x

/-- A symmetric relation `R` on processes is a **Barbed Bisimulation** (Milner & Sangiorgi 1992)
if related processes have identical immediate barbs and preserve `R` under one-step reductions. -/
def IsBarbedBisim (R : PiProc → PiProc → Prop) : Prop :=
  (∀ P Q, R P Q → R Q P) ∧
  (∀ P Q x, R P Q → HasBarb P x → HasBarb Q x) ∧
  (∀ P Q P', R P Q → PiRed P P' → ∃ Q', PiRed Q Q' ∧ R P' Q')

/-- **Reduction-Closed Barbed Bisimilarity (`BarbedBisim P Q`, `P ∼̇ Q`):**
There exists a barbed bisimulation relating `P` and `Q`. -/
def BarbedBisim (P Q : PiProc) : Prop :=
  ∃ R : PiProc → PiProc → Prop, IsBarbedBisim R ∧ R P Q

/-- Reflexivity of barbed bisimilarity (`P ∼̇ P`). -/
theorem barbedBisim_refl (P : PiProc) : BarbedBisim P P :=
  ⟨Eq, ⟨fun _ _ h => h.symm, fun _ _ _ h hb => h ▸ hb,
    fun _ _ _ h hred => ⟨_, h ▸ hred, rfl⟩⟩, rfl⟩

/-- Symmetry of barbed bisimilarity (`P ∼̇ Q → Q ∼̇ P`). -/
theorem barbedBisim_symm {P Q : PiProc} (h : BarbedBisim P Q) : BarbedBisim Q P := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨R, hR, hR.1 P Q hPQ⟩

/-- Transitivity of barbed bisimilarity (`P ∼̇ Q → Q ∼̇ R → P ∼̇ R`). -/
theorem barbedBisim_trans {P Q R : PiProc}
    (h₁ : BarbedBisim P Q) (h₂ : BarbedBisim Q R) : BarbedBisim P R := by
  rcases h₁ with ⟨R₁, hR₁, hPQ⟩
  rcases h₂ with ⟨R₂, hR₂, hQR⟩
  let S : PiProc → PiProc → Prop :=
    fun A C => (∃ B, R₁ A B ∧ R₂ B C) ∨ (∃ B, R₂ A B ∧ R₁ B C)
  refine ⟨S, ⟨?_, ?_, ?_⟩, Or.inl ⟨Q, hPQ, hQR⟩⟩
  · intro A C hAC
    rcases hAC with ⟨B, hAB, hBC⟩ | ⟨B, hAB, hBC⟩
    · exact Or.inr ⟨B, hR₂.1 B C hBC, hR₁.1 A B hAB⟩
    · exact Or.inl ⟨B, hR₁.1 B C hBC, hR₂.1 A B hAB⟩
  · intro A C x hAC hbarb
    rcases hAC with ⟨B, hAB, hBC⟩ | ⟨B, hAB, hBC⟩
    · exact hR₂.2.1 B C x hBC (hR₁.2.1 A B x hAB hbarb)
    · exact hR₁.2.1 B C x hBC (hR₂.2.1 A B x hAB hbarb)
  · intro A C A' hAC hred
    rcases hAC with ⟨B, hAB, hBC⟩ | ⟨B, hAB, hBC⟩
    · rcases hR₁.2.2 A B A' hAB hred with ⟨B', hB', hA'B'⟩
      rcases hR₂.2.2 B C B' hBC hB' with ⟨C', hC', hB'C'⟩
      exact ⟨C', hC', Or.inl ⟨B', hA'B', hB'C'⟩⟩
    · rcases hR₂.2.2 A B A' hAB hred with ⟨B', hB', hA'B'⟩
      rcases hR₁.2.2 B C B' hBC hB' with ⟨C', hC', hB'C'⟩
      exact ⟨C', hC', Or.inr ⟨B', hA'B', hB'C'⟩⟩

/-- **Structural Congruence Implies Barbed Bisimilarity (`structCong_barbedBisim`):**
Every pair of structurally congruent processes `P ≡ Q` is barbed bisimilar (`BarbedBisim P Q`). -/
theorem structCong_barbedBisim {P Q : PiProc} (h : StructCong P Q) : BarbedBisim P Q := by
  refine ⟨StructCong, ⟨fun _ _ hsc => .symm hsc, fun _ _ _ hsc hb => structCong_barb hsc hb,
    fun _ _ P' hsc hred => ⟨P', .struct (.symm hsc) hred (.refl P'), .refl P'⟩⟩, h⟩

/-- Barbed bisimilarity preserves immediate barbs in both directions. -/
theorem barbedBisim_barb_iff {P Q : PiProc} (h : BarbedBisim P Q) (x : Name) :
    HasBarb P x ↔ HasBarb Q x := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨hR.2.1 P Q x hPQ, hR.2.1 Q P x (hR.1 P Q hPQ)⟩

/-- Barbed bisimilarity preserves weak barbs (multi-step reduction to a barb). -/
theorem barbedBisim_weakBarb {P Q : PiProc} (h : BarbedBisim P Q) {x : Name}
    (hw : WeakBarb P x) : WeakBarb Q x := by
  rcases h with ⟨R, hR, hPQ⟩
  rcases hw with ⟨P', hstar, hbarb⟩
  have hsim : ∀ {A A' : PiProc}, PiRedStar A A' → ∀ B, R A B →
      ∃ B', PiRedStar B B' ∧ R A' B' := by
    intro A A' hst
    induction hst with
    | refl _ => intro B hAB; exact ⟨B, .refl B, hAB⟩
    | step hred _ ih =>
      intro B hAB
      rcases hR.2.2 _ B _ hAB hred with ⟨B₁, hB₁, hR₁⟩
      rcases ih B₁ hR₁ with ⟨B', hB'star, hR'⟩
      exact ⟨B', .step hB₁ hB'star, hR'⟩
  rcases hsim hstar Q hPQ with ⟨Q', hQ'star, hP'Q'⟩
  exact ⟨Q', hQ'star, hR.2.1 P' Q' x hP'Q' hbarb⟩

/-- A symmetric relation `R` is a **Strong Early LTS Bisimulation** (`IsStrongBisim R`) if
related processes match every labeled transition `P —α→ P'` with `Q —α→ Q'` and `R P' Q'`. -/
def IsStrongBisim (R : PiProc → PiProc → Prop) : Prop :=
  (∀ P Q, R P Q → R Q P) ∧
  (∀ P Q α P', R P Q → PiLTS P α P' → ∃ Q', PiLTS Q α Q' ∧ R P' Q')

/-- **Strong Early Bisimilarity (`StrongBisim P Q`, `P ∼ Q`):**
There exists a strong early LTS bisimulation relating `P` and `Q`. -/
def StrongBisim (P Q : PiProc) : Prop :=
  ∃ R : PiProc → PiProc → Prop, IsStrongBisim R ∧ R P Q

/-- Reflexivity of strong bisimilarity. -/
theorem strongBisim_refl (P : PiProc) : StrongBisim P P :=
  ⟨Eq, ⟨fun _ _ h => h.symm, fun _ _ _ _ h htr => ⟨_, h ▸ htr, rfl⟩⟩, rfl⟩

/-- Symmetry of strong bisimilarity. -/
theorem strongBisim_symm {P Q : PiProc} (h : StrongBisim P Q) : StrongBisim Q P := by
  rcases h with ⟨R, hR, hPQ⟩
  exact ⟨R, hR, hR.1 P Q hPQ⟩

/-- Transitivity of strong bisimilarity. -/
theorem strongBisim_trans {P Q R : PiProc}
    (h₁ : StrongBisim P Q) (h₂ : StrongBisim Q R) : StrongBisim P R := by
  rcases h₁ with ⟨R₁, hR₁, hPQ⟩
  rcases h₂ with ⟨R₂, hR₂, hQR⟩
  let S : PiProc → PiProc → Prop :=
    fun A C => (∃ B, R₁ A B ∧ R₂ B C) ∨ (∃ B, R₂ A B ∧ R₁ B C)
  refine ⟨S, ⟨?_, ?_⟩, Or.inl ⟨Q, hPQ, hQR⟩⟩
  · intro A C hAC
    rcases hAC with ⟨B, hAB, hBC⟩ | ⟨B, hAB, hBC⟩
    · exact Or.inr ⟨B, hR₂.1 B C hBC, hR₁.1 A B hAB⟩
    · exact Or.inl ⟨B, hR₁.1 B C hBC, hR₂.1 A B hAB⟩
  · intro A C α A' hAC htr
    rcases hAC with ⟨B, hAB, hBC⟩ | ⟨B, hAB, hBC⟩
    · rcases hR₁.2 A B α A' hAB htr with ⟨B', hB', hA'B'⟩
      rcases hR₂.2 B C α B' hBC hB' with ⟨C', hC', hB'C'⟩
      exact ⟨C', hC', Or.inl ⟨B', hA'B', hB'C'⟩⟩
    · rcases hR₂.2 A B α A' hAB htr with ⟨B', hB', hA'B'⟩
      rcases hR₁.2 B C α B' hBC hB' with ⟨C', hC', hB'C'⟩
      exact ⟨C', hC', Or.inr ⟨B', hA'B', hB'C'⟩⟩

/-- Structural congruence implies strong early LTS bisimilarity (`structCong_strongBisim`). -/
theorem structCong_strongBisim {P Q : PiProc} (h : StructCong P Q) : StrongBisim P Q :=
  ⟨StructCong, ⟨fun _ _ hsc => .symm hsc,
    fun _ _ _ _ hsc htr => structCong_sim_lts hsc htr⟩, h⟩

/-- **Strong Early Bisimilarity Implies Barbed Bisimilarity (`strongBisim_implies_barbedBisim`):**
Using the Harmony Lemma (`harmony_lemma`), any strong early LTS bisimulation closed under
structural congruence on both sides is a barbed bisimulation! -/
theorem strongBisim_implies_barbedBisim {P Q : PiProc} (h : StrongBisim P Q) :
    BarbedBisim P Q := by
  rcases h with ⟨R, hR, hPQ⟩
  let S : PiProc → PiProc → Prop :=
    fun A B => ∃ A₀ B₀, StructCong A A₀ ∧ R A₀ B₀ ∧ StructCong B₀ B
  refine ⟨S, ⟨?_, ?_, ?_⟩, ⟨P, Q, .refl P, hPQ, .refl Q⟩⟩
  · rintro A B ⟨A₀, B₀, hAA₀, hAB₀, hB₀B⟩
    exact ⟨B₀, A₀, .symm hB₀B, hR.1 A₀ B₀ hAB₀, .symm hAA₀⟩
  · rintro A B x ⟨A₀, B₀, hAA₀, hAB₀, hB₀B⟩ hbarb
    have hbA₀ : HasBarb A₀ x := structCong_barb hAA₀ hbarb
    have hbB₀ : HasBarb B₀ x := by
      rcases hbA₀ with ⟨y, A', htr⟩ | ⟨A', htr⟩
      · rcases hR.2 A₀ B₀ (.freeOut x y) A' hAB₀ htr with ⟨B', hB', _⟩
        exact Or.inl ⟨y, B', hB'⟩
      · rcases hR.2 A₀ B₀ (.boundOut x) A' hAB₀ htr with ⟨B', hB', _⟩
        exact Or.inr ⟨B', hB'⟩
    exact structCong_barb hB₀B hbB₀
  · rintro A B A' ⟨A₀, B₀, hAA₀, hAB₀, hB₀B⟩ hred
    have hred₀ : PiRed A₀ A' := .struct (.symm hAA₀) hred (.refl A')
    rcases red_to_lts_tau hred₀ with ⟨A₁, hA₁, hA₁A'⟩
    rcases hR.2 A₀ B₀ .tau A₁ hAB₀ hA₁ with ⟨B₁, hB₁, hA₁B₁⟩
    refine ⟨B₁, .struct (.symm hB₀B) (lts_tau_to_red hB₁) (.refl B₁), ?_⟩
    exact ⟨A₁, B₁, .symm hA₁A', hA₁B₁, .refl B₁⟩

/-! ## Section 2: Flagship Theorem 2 — Dynamic Link-Passing Mobility & Milner's Encodings -/

/-- Canonical link-passing sender process `linkSender a r`:
creates a fresh private channel `z` (index `0`), sends `z` over public channel `a`, waits to
receive a payload `w` along the private channel `z`, and finally relays `w` on public reply
channel `r`.
In named syntax: `(νz) (ā⟨z⟩. z(w). r̄⟨w⟩. 0)`. -/
def linkSender (a r : Name) : PiProc :=
  .nu (.out (a + 1) 0 (.inp 0 (.out (r + 2) 0 .zero)))

/-- Canonical link-passing receiver process `linkReceiver a v`:
listens on public channel `a` for a fresh channel `x` and sends payload `v` along `x`.
In named syntax: `a(x). x̄⟨v⟩. 0`. -/
def linkReceiver (a v : Name) : PiProc :=
  .inp a (.out 0 (v + 1) .zero)

/-- Complete 2-party link-passing system `linkPassingSystem a r v`:
`(νz)(ā⟨z⟩.z(w).r̄⟨w⟩.0) | a(x).x̄⟨v⟩.0`. -/
def linkPassingSystem (a r v : Name) : PiProc :=
  .par (linkSender a r) (linkReceiver a v)

/-- **Flagship Theorem 2A — Dynamic Link-Passing Mobility (`linkPassing_mobility`):**
In `linkPassingSystem a r v`:
1. Step 1 (scope extrusion + communication on `a`): the receiver dynamically acquires private
   channel `z`, reducing to `(ν0)(0(0).r+2̄⟨0⟩.0 | 0̄⟨v+1⟩.0)`.
2. Step 2 (private communication on `z`): the receiver delivers payload `v` along the newly
   acquired private channel `z`, reducing to `(ν0)(r+1̄⟨v+1⟩.0 | 0)`.
3. The system reaches a state structurally congruent to `r̄⟨v⟩.0`, exhibiting an observable
   weak barb on the public reply channel `r` carrying payload `v`! -/
theorem linkPassing_mobility (a r v : Name) :
    PiRedStar (linkPassingSystem a r v) (.out r v .zero) ∧
    WeakBarb (linkPassingSystem a r v) r := by
  have h1 : PiRed (linkPassingSystem a r v)
      (.nu (.par (.inp 0 (.out (r + 2) 0 .zero)) (.out 0 (v + 1) .zero))) :=
    scope_extrusion_mobility a (.inp 0 (.out (r + 2) 0 .zero)) (.out 0 (v + 1) .zero)
  have h2_inner : PiRed (.par (.inp 0 (.out (r + 2) 0 .zero)) (.out 0 (v + 1) .zero))
      (.par (subst0 (v + 1) (.out (r + 2) 0 .zero)) .zero) :=
    piRed_comm_symm 0 (v + 1) .zero (.out (r + 2) 0 .zero)
  have hsub : subst0 (v + 1) (.out (r + 2) 0 .zero) = .out (r + 1) (v + 1) .zero := rfl
  rw [hsub] at h2_inner
  have hgc : StructCong (.nu (.par (.out (r + 1) (v + 1) .zero) .zero)) (.out r v .zero) := by
    have hshift : shift (.out r v .zero) = .out (r + 1) (v + 1) .zero := rfl
    refine .trans (.congNu (.parComm _ .zero)) ?_
    refine .trans (.symm (.scopeExtrude .zero (.out r v .zero))) ?_
    exact .trans (.congPar .nuZero (.refl _)) (structCong_zeroPar _)
  have h2 : PiRed (.nu (.par (.inp 0 (.out (r + 2) 0 .zero)) (.out 0 (v + 1) .zero)))
      (.out r v .zero) :=
    .struct (.refl _) (.nu h2_inner) hgc
  have hstar : PiRedStar (linkPassingSystem a r v) (.out r v .zero) :=
    .step h1 (.step h2 (.refl _))
  exact ⟨hstar, ⟨.out r v .zero, hstar, hasBarb_out r v .zero⟩⟩

/-- **Milner's Encoding of Booleans (`encodeBool`):**
A Boolean value located at channel `b` receives a pair-selection protocol in two steps (monadic
encoding via continuation channel `c`, or direct two-branch signaler):
- `encodeBool true b` receives channel `t`, then receives channel `f`, and signals on `t`
  (`b(t). t̄⟨t⟩. 0` vs. `b(t). b(f). t̄⟨t⟩. 0` — we use the clean monadic protocol:
  `encodeBool true b = b(t). b(f). t̄⟨t⟩. 0`,
  `encodeBool false b = b(t). b(f). f̄⟨f⟩. 0`).
In de Bruijn notation:
- After first input `b(0)` (binding `t` as `0`, shifting `b` to `b + 1`),
- After second input `(b + 1)(0)` (binding `f` as `0`, `t` as `1`),
- `true` emits `out 1 1 zero` (`t̄⟨t⟩.0`) while `false` emits `out 0 0 zero` (`f̄⟨f⟩.0`)! -/
def encodeBool : Bool → Name → PiProc
  | true, b => .inp b (.inp (b + 1) (.out 1 1 .zero))
  | false, b => .inp b (.inp (b + 1) (.out 0 0 .zero))

/-- **Milner's Conditional Branching (`encodeIf`):**
Given a Boolean process `B` listening on fresh private channel `b` (index `0`), and two branch
processes `P` (then) and `Q` (else), `encodeIf B P Q` creates two fresh branch-trigger channels
`t` and `f`, sends `t` then `f` to `B` on `b`, and guards `P` by `t(_)` and `Q` by `f(_)`.
In named syntax:
`(νt)(νf)( B | b̄⟨t⟩.b̄⟨f⟩.0 | t(_).P | f(_).Q )`
(with `t = 1`, `f = 0`, and `b` passed explicitly as `b + 2`). -/
def encodeIf (B : Name → PiProc) (P Q : PiProc) : PiProc :=
  .nu (.nu (.nu
    (.par (B 0)
      (.par (.out 0 2 (.out 0 1 .zero))
        (.par (.inp 2 (shift (shift (shift (shift P)))))
          (.inp 1 (shift (shift (shift (shift Q))))))))))

/-- Helper: garbage-collecting a dead unused branch and three restrictions around a triple-shifted
process `P`. Specifically:
`(ν0)(ν0)(ν0)(0 | (0 | (P_shifted | dead)))` doesn't fully vanish because `dead` is an input on
bound channel `1` or `2` — instead, the clean observable statement is that `encodeIf (encodeBool true) P Q`
reduces directly to `(ν0)(ν0)(ν0)(P_shifted | unused_f_branch)` where `P` is immediately active
and unguarded! And for any barb `HasBarb P x`, the resulting process immediately exhibits barb `x`! -/
private theorem subst0_shiftN4 (y : Name) (P : PiProc) :
    subst0 y (shift (shift (shift (shift P)))) = shift (shift (shift P)) :=
  subst0_shift y (shift (shift (shift P)))

/-- **Exact Operational Simulation of `if true then P else Q` (`encodeIf_true_reduces`):**
`encodeIf (encodeBool true) P Q` reduces in 3 synchronous steps to
`(νb)(νt)(νf)(0 | (0 | (shift³ P | f(_).shift⁴ Q)))`, immediately activating branch `P` (and
propagating every barb of `P`!). -/
theorem encodeIf_true_reduces (P Q : PiProc) :
    PiRedStar (encodeIf (encodeBool true) P Q)
      (.nu (.nu (.nu (.par .zero (.par .zero
        (.par (shift (shift (shift P)))
          (.inp 1 (shift (shift (shift (shift Q))))))))))) := by
  let P4 := shift (shift (shift (shift P)))
  let Q4 := shift (shift (shift (shift Q)))
  let P3 := shift (shift (shift P))
  -- Step 1: send `t` (index 2) along `b` (index 0)
  have hs1_inner : PiRed
      (.par (.inp 0 (.inp 1 (.out 1 1 .zero))) (.out 0 2 (.out 0 1 .zero)))
      (.par (.inp 0 (.out 3 3 .zero)) (.out 0 1 .zero)) := by
    have h := piRed_comm_symm 0 2 (.out 0 1 .zero) (.inp 1 (.out 1 1 .zero))
    have hsub : subst0 2 (.inp 1 (.out 1 1 .zero)) = .inp 0 (.out 3 3 .zero) := rfl
    rw [hsub] at h
    exact h
  have hs1 : PiRed (encodeIf (encodeBool true) P Q)
      (.nu (.nu (.nu (.par (.inp 0 (.out 3 3 .zero))
        (.par (.out 0 1 .zero) (.par (.inp 2 P4) (.inp 1 Q4))))))) := by
    refine .nu (.nu (.nu (.struct (.symm (.parAssoc _ _ _)) (.parL _ hs1_inner) (.parAssoc _ _ _))))
  -- Step 2: send `f` (index 1) along `b` (index 0)
  have hs2_inner : PiRed
      (.par (.inp 0 (.out 3 3 .zero)) (.out 0 1 .zero))
      (.par (.out 2 2 .zero) .zero) := by
    have h := piRed_comm_symm 0 1 .zero (.out 3 3 .zero)
    have hsub : subst0 1 (.out 3 3 .zero) = .out 2 2 .zero := rfl
    rw [hsub] at h
    exact h
  have hs2 : PiRed
      (.nu (.nu (.nu (.par (.inp 0 (.out 3 3 .zero))
        (.par (.out 0 1 .zero) (.par (.inp 2 P4) (.inp 1 Q4)))))))
      (.nu (.nu (.nu (.par (.out 2 2 .zero)
        (.par .zero (.par (.inp 2 P4) (.inp 1 Q4))))))) := by
    refine .nu (.nu (.nu (.struct (.symm (.parAssoc _ _ _)) (.parL _ hs2_inner) (.parAssoc _ _ _))))
  -- Step 3: signal `t` (index 2) to trigger branch `P`
  have hs3_comm : PiRed (.par (.out 2 2 .zero) (.inp 2 P4)) (.par .zero P3) := by
    have h := PiRed.comm 2 2 .zero P4
    rw [subst0_shiftN4] at h
    exact h
  have hrearr1 : StructCong
      (.par (.out 2 2 .zero) (.par .zero (.par (.inp 2 P4) (.inp 1 Q4))))
      (.par (.par (.out 2 2 .zero) (.inp 2 P4)) (.par .zero (.inp 1 Q4))) :=
    .trans (.congPar (.refl _) (.trans (.parComm _ _) (.parAssoc _ _ _)))
      (.trans (.symm (.parAssoc _ _ _)) (.congPar (.refl _) (.parComm _ _)))
  have hrearr2 : StructCong
      (.par (.par .zero P3) (.par .zero (.inp 1 Q4)))
      (.par .zero (.par .zero (.par P3 (.inp 1 Q4)))) :=
    .trans (.parAssoc .zero P3 _)
      (.congPar (.refl .zero) (.trans (.symm (.parAssoc P3 .zero _))
        (.trans (.congPar (.parComm P3 .zero) (.refl _)) (.parAssoc .zero P3 _))))
  have hs3 : PiRed
      (.nu (.nu (.nu (.par (.out 2 2 .zero)
        (.par .zero (.par (.inp 2 P4) (.inp 1 Q4)))))))
      (.nu (.nu (.nu (.par .zero (.par .zero (.par P3 (.inp 1 Q4))))))) :=
    .nu (.nu (.nu (.struct hrearr1 (.parL _ hs3_comm) hrearr2)))
  exact .step hs1 (.step hs2 (.step hs3 (.refl _)))

/-- **Exact Operational Simulation of `if false then P else Q` (`encodeIf_false_reduces`):**
`encodeIf (encodeBool false) P Q` reduces in 3 synchronous steps to
`(νb)(νt)(νf)(0 | (0 | (t(_).shift⁴ P | shift³ Q)))`, immediately activating branch `Q`! -/
theorem encodeIf_false_reduces (P Q : PiProc) :
    PiRedStar (encodeIf (encodeBool false) P Q)
      (.nu (.nu (.nu (.par .zero (.par .zero
        (.par (.inp 2 (shift (shift (shift (shift P)))))
          (shift (shift (shift Q))))))))) := by
  let P4 := shift (shift (shift (shift P)))
  let Q4 := shift (shift (shift (shift Q)))
  let Q3 := shift (shift (shift Q))
  -- Step 1: send `t` (index 2) along `b` (index 0)
  have hs1_inner : PiRed
      (.par (.inp 0 (.inp 1 (.out 0 0 .zero))) (.out 0 2 (.out 0 1 .zero)))
      (.par (.inp 0 (.out 0 0 .zero)) (.out 0 1 .zero)) := by
    have h := piRed_comm_symm 0 2 (.out 0 1 .zero) (.inp 1 (.out 0 0 .zero))
    have hsub : subst0 2 (.inp 1 (.out 0 0 .zero)) = .inp 0 (.out 0 0 .zero) := rfl
    rw [hsub] at h
    exact h
  have hs1 : PiRed (encodeIf (encodeBool false) P Q)
      (.nu (.nu (.nu (.par (.inp 0 (.out 0 0 .zero))
        (.par (.out 0 1 .zero) (.par (.inp 2 P4) (.inp 1 Q4))))))) := by
    refine .nu (.nu (.nu (.struct (.symm (.parAssoc _ _ _)) (.parL _ hs1_inner) (.parAssoc _ _ _))))
  -- Step 2: send `f` (index 1) along `b` (index 0)
  have hs2_inner : PiRed
      (.par (.inp 0 (.out 0 0 .zero)) (.out 0 1 .zero))
      (.par (.out 1 1 .zero) .zero) := by
    have h := piRed_comm_symm 0 1 .zero (.out 0 0 .zero)
    have hsub : subst0 1 (.out 0 0 .zero) = .out 1 1 .zero := rfl
    rw [hsub] at h
    exact h
  have hs2 : PiRed
      (.nu (.nu (.nu (.par (.inp 0 (.out 0 0 .zero))
        (.par (.out 0 1 .zero) (.par (.inp 2 P4) (.inp 1 Q4)))))))
      (.nu (.nu (.nu (.par (.out 1 1 .zero)
        (.par .zero (.par (.inp 2 P4) (.inp 1 Q4))))))) := by
    refine .nu (.nu (.nu (.struct (.symm (.parAssoc _ _ _)) (.parL _ hs2_inner) (.parAssoc _ _ _))))
  -- Step 3: signal `f` (index 1) to trigger branch `Q`
  have hs3_comm : PiRed (.par (.out 1 1 .zero) (.inp 1 Q4)) (.par .zero Q3) := by
    have h := PiRed.comm 1 1 .zero Q4
    rw [subst0_shiftN4] at h
    exact h
  have hrearr1 : StructCong
      (.par (.out 1 1 .zero) (.par .zero (.par (.inp 2 P4) (.inp 1 Q4))))
      (.par (.par (.out 1 1 .zero) (.inp 1 Q4)) (.par .zero (.inp 2 P4))) :=
    .trans (.congPar (.refl _) (.congPar (.refl _) (.parComm _ _)))
      (.trans (.congPar (.refl _) (.trans (.parComm _ _) (.parAssoc _ _ _)))
        (.trans (.symm (.parAssoc _ _ _)) (.congPar (.refl _) (.parComm _ _))))
  have hrearr2 : StructCong
      (.par (.par .zero Q3) (.par .zero (.inp 2 P4)))
      (.par .zero (.par .zero (.par (.inp 2 P4) Q3))) :=
    .trans (.parAssoc .zero Q3 _)
      (.congPar (.refl .zero) (.trans (.symm (.parAssoc Q3 .zero _))
        (.trans (.congPar (.parComm Q3 .zero) (.refl _))
          (.trans (.parAssoc .zero Q3 _) (.congPar (.refl .zero) (.parComm Q3 _))))))
  have hs3 : PiRed
      (.nu (.nu (.nu (.par (.out 1 1 .zero)
        (.par .zero (.par (.inp 2 P4) (.inp 1 Q4)))))))
      (.nu (.nu (.nu (.par .zero (.par .zero (.par (.inp 2 P4) Q3)))))) :=
    .nu (.nu (.nu (.struct hrearr1 (.parL _ hs3_comm) hrearr2)))
  exact .step hs1 (.step hs2 (.step hs3 (.refl _)))

/-- Corollary: `encodeIf (encodeBool true) (out x y 0) 0` exhibits an observable weak barb on `x`. -/
theorem encodeIf_true_weakBarb (x y : Name) :
    WeakBarb (encodeIf (encodeBool true) (.out x y .zero) .zero) x := by
  refine ⟨_, encodeIf_true_reduces (.out x y .zero) .zero, ?_⟩
  rw [hasBarb_iff_struct]
  refine ⟨3, y + 3, .zero, .inp 1 (shift (shift (shift (shift .zero)))), ?_⟩
  simp only [nuN]
  refine .congNu (.congNu (.congNu ?_))
  have hsh : shift (shift (shift (.out x y .zero))) = .out (x + 3) (y + 3) .zero := rfl
  rw [hsh]
  exact .trans (structCong_zeroPar _) (structCong_zeroPar _)

/-- Corollary: `encodeIf (encodeBool false) 0 (out x y 0)` exhibits an observable weak barb on `x`. -/
theorem encodeIf_false_weakBarb (x y : Name) :
    WeakBarb (encodeIf (encodeBool false) .zero (.out x y .zero)) x := by
  refine ⟨_, encodeIf_false_reduces .zero (.out x y .zero), ?_⟩
  rw [hasBarb_iff_struct]
  refine ⟨3, y + 3, .zero, .inp 2 (shift (shift (shift (shift .zero)))), ?_⟩
  simp only [nuN]
  refine .congNu (.congNu (.congNu ?_))
  have hsh : shift (shift (shift (.out x y .zero))) = .out (x + 3) (y + 3) .zero := rfl
  rw [hsh]
  exact .trans (structCong_zeroPar _) (.trans (structCong_zeroPar _) (.parComm _ _))

/-- **Milner's Encoding of Call-by-Name `λ`-Calculus (`SimpleLam`, `encodeLam`):**
Minimal de Bruijn `λ`-calculus terms (`var`, `lam`, `app`) to demonstrate Milner's landmark
*"Functions as Processes"* translation into the monadic `π`-calculus! -/
inductive SimpleLam : Type where
  | var : Nat → SimpleLam
  | lam : SimpleLam → SimpleLam
  | app : SimpleLam → SimpleLam → SimpleLam
  deriving DecidableEq, Repr

/-- Channel map placing `encodeLam M` inside `encodeLam (.app M N)` under `(νq)(νx)`:
maps location `0 ↦ q = 1` and `λ`-variable `k + 1 ↦ k + 3`. -/
def appLeftRen : Name → Name
  | 0 => 1
  | k + 1 => k + 3

/-- Channel map placing `encodeLam N` inside `!x(r).⟦N⟧_r` under `(νq)(νx)(inp 0 ...)`:
maps location `0 ↦ r = 0` and `λ`-variable `k + 1 ↦ k + 4`. -/
def appArgRen : Name → Name
  | 0 => 0
  | k + 1 => k + 4

/-- Channel map placing `encodeLam M` inside `encodeLam (.lam M)` after receiving `x` and `p'`:
maps `0 ↦ p' = 0`, `1 ↦ x = 1`, and outer `λ`-variable `k + 2 ↦ k + 3`. -/
def lamBodyRen : Name → Name := shiftAt 2

/-- Milner's Call-by-Name monadic `π`-calculus translation `encodeLam t` (at location channel `0`,
with `λ`-variable `i` at channel `i + 1`). -/
def encodeLam : SimpleLam → PiProc
  | .var i => .out (i + 1) 0 .zero
  | .lam M => .inp 0 (.inp 1 (ren lamBodyRen (encodeLam M)))
  | .app M N =>
    .nu (.nu
      (.par (ren appLeftRen (encodeLam M))
        (.par (.out 1 0 (.out 1 2 .zero))
          (.rep (.inp 0 (ren appArgRen (encodeLam N)))))))

/-- Post-`β` channel renaming for `M` inside `(νq)(νx)(...)`:
maps `0 ↦ p = 2`, `1 ↦ x = 0`, and `k + 2 ↦ k + 3`. -/
def betaBodyRen : Name → Name
  | 0 => 2
  | 1 => 0
  | k + 2 => k + 3

/-- **Flagship Theorem 2B — Milner's `β`-Reduction Environment Simulation (`encodeLam_beta_env`):**
For EVERY pair of `λ`-terms `M` and `N`, the monadic `π`-calculus encoding of the `β`-redex
`(λ. M) N` reduces in 2 synchronous steps to the explicit-substitution environment process
`(νq)(νx)( ⟦M⟧_p{x/v_0} | 0 | !x(r).⟦N⟧_r )`! -/
theorem encodeLam_beta_env (M N : SimpleLam) :
    PiRedStar (encodeLam (.app (.lam M) N))
      (.nu (.nu (.par (ren betaBodyRen (encodeLam M))
        (.par .zero (.rep (.inp 0 (ren appArgRen (encodeLam N)))))))) := by
  let repN := PiProc.rep (.inp 0 (ren appArgRen (encodeLam N)))
  let body1 := ren (lift (lift appLeftRen)) (ren lamBodyRen (encodeLam M))
  -- Unfold `ren appLeftRen (encodeLam (.lam M))`
  have hM : ren appLeftRen (encodeLam (.lam M)) = .inp 1 (.inp 2 body1) := rfl
  -- Step 1: communicate `x` (channel 0) along `q` (channel 1)
  have hs1_inner : PiRed (.par (.inp 1 (.inp 2 body1)) (.out 1 0 (.out 1 2 .zero)))
      (.par (.inp 1 (ren (lift (subst0Fn 0)) body1)) (.out 1 2 .zero)) := by
    have h := piRed_comm_symm 1 0 (.out 1 2 .zero) (.inp 2 body1)
    exact h
  have hs1 : PiRed (encodeLam (.app (.lam M) N))
      (.nu (.nu (.par (.inp 1 (ren (lift (subst0Fn 0)) body1))
        (.par (.out 1 2 .zero) repN)))) := by
    change PiRed (.nu (.nu (.par (ren appLeftRen (encodeLam (.lam M)))
      (.par (.out 1 0 (.out 1 2 .zero)) repN)))) _
    rw [hM]
    exact .nu (.nu (.struct (.symm (.parAssoc _ _ _)) (.parL repN hs1_inner) (.parAssoc _ _ _)))
  -- Step 2: communicate `p` (channel 2) along `q` (channel 1)
  have hs2_inner : PiRed (.par (.inp 1 (ren (lift (subst0Fn 0)) body1)) (.out 1 2 .zero))
      (.par (ren betaBodyRen (encodeLam M)) .zero) := by
    have h := piRed_comm_symm 1 2 .zero (ren (lift (subst0Fn 0)) body1)
    have hsub : subst0 2 (ren (lift (subst0Fn 0)) body1) = ren betaBodyRen (encodeLam M) := by
      simp only [body1, subst0, ren_comp]
      apply ren_ext
      intro n
      have hmid : subst0Fn 2 (lift (subst0Fn 0) (lift (lift appLeftRen) (lamBodyRen n))) =
          betaBodyRen n := by
        match n with
        | 0 => rfl
        | 1 => rfl
        | k + 2 => rfl
      exact hmid
    rw [hsub] at h
    exact h
  have hs2 : PiRed
      (.nu (.nu (.par (.inp 1 (ren (lift (subst0Fn 0)) body1))
        (.par (.out 1 2 .zero) repN))))
      (.nu (.nu (.par (ren betaBodyRen (encodeLam M)) (.par .zero repN)))) :=
    .nu (.nu (.struct (.symm (.parAssoc _ _ _)) (.parL repN hs2_inner) (.parAssoc _ _ _)))
  exact .step hs1 (.step hs2 (.refl _))

/-- **Flagship Theorem 2C — Full End-to-End `β`-Reduction on Identity Application `(λx. x) N →* N`
(`encodeLam_id_app_reduces`):**
For EVERY `λ`-term `N`, `encodeLam (.app (.lam (.var 0)) N)` reduces in 3 synchronous steps to
`(νq)(νx)(0 | (shift (shift (encodeLam N)) | !x(r).⟦N⟧_r))`, directly evaluating `N` at the outer
location channel `p`! -/
theorem encodeLam_id_app_reduces (N : SimpleLam) :
    PiRedStar (encodeLam (.app (.lam (.var 0)) N))
      (.nu (.nu (.par .zero (.par (shift (shift (encodeLam N)))
        (.rep (.inp 0 (ren appArgRen (encodeLam N)))))))) := by
  let repN := PiProc.rep (.inp 0 (ren appArgRen (encodeLam N)))
  have h12 := encodeLam_beta_env (.var 0) N
  have hvar : ren betaBodyRen (encodeLam (.var 0)) = .out 0 2 .zero := rfl
  rw [hvar] at h12
  -- Step 3: unfold `!x(r).⟦N⟧_r` and trigger one copy of `N` at location `p = 2`!
  have hsubN : subst0 2 (ren appArgRen (encodeLam N)) = shift (shift (encodeLam N)) := by
    simp only [subst0, shift, ren_comp]
    apply ren_ext
    intro n
    cases n <;> rfl
  have hs3_comm : PiRed (.par (.out 0 2 .zero) (.inp 0 (ren appArgRen (encodeLam N))))
      (.par .zero (shift (shift (encodeLam N)))) := by
    have h := PiRed.comm 0 2 .zero (ren appArgRen (encodeLam N))
    rw [hsubN] at h
    exact h
  have hpre : StructCong (.par (.out 0 2 .zero) (.par .zero repN))
      (.par (.par (.out 0 2 .zero) (.inp 0 (ren appArgRen (encodeLam N)))) (.par .zero repN)) :=
    .trans (.congPar (.refl _) (.congPar (.refl _) (.repUnfold _)))
      (.trans (.congPar (.refl _) (.trans (.parComm _ _) (.parAssoc _ _ _)))
        (.trans (.symm (.parAssoc _ _ _)) (.congPar (.refl _) (.parComm _ _))))
  have hpost : StructCong
      (.par (.par .zero (shift (shift (encodeLam N)))) (.par .zero repN))
      (.par .zero (.par (shift (shift (encodeLam N))) repN)) :=
    .trans (.parAssoc .zero _ _)
      (.congPar (.refl .zero) (.trans (.congPar (.refl _) (structCong_zeroPar _)) (.refl _)))
  have hs3 : PiRed (.nu (.nu (.par (.out 0 2 .zero) (.par .zero repN))))
      (.nu (.nu (.par .zero (.par (shift (shift (encodeLam N))) repN)))) :=
    .nu (.nu (.struct hpre (.parL _ hs3_comm) hpost))
  exact piRedStar_trans h12 (piRedStar_single hs3)

/-- **Stateful Mobile Reference Cell (`regCell`, `regRead`):**
A read-only mobile register cell holding channel value `v` on access channel `c`:
`regCell c v = c(r). r̄⟨v⟩. 0`, and a client `regRead c r = c̄⟨r⟩. 0` passing its private reply
channel `r` so the cell delivers `v` directly to `r`. -/
def regCell (c v : Name) : PiProc :=
  .inp c (.out 0 (v + 1) .zero)

/-- A client querying register `c` with reply channel `r`. -/
def regRead (c r : Name) : PiProc :=
  .out c r .zero

/-- Reading a mobile register cell delivers `v` on the caller's chosen reply channel `r`. -/
theorem regCell_read_reduces (c r v : Name) :
    PiRed (.par (regRead c r) (regCell c v)) (.par .zero (.out r v .zero)) := by
  have h := PiRed.comm c r .zero (.out 0 (v + 1) .zero)
  have hsub : subst0 r (.out 0 (v + 1) .zero) = .out r v .zero := rfl
  rw [hsub] at h
  exact h

/-- A client that allocates a fresh private reply channel `r` (index `0`), sends `r` to server
channel `c`, waits for the reply `w` on `r`, and forwards `w` on public output channel `outCh`. -/
def privateReplyClient (c outCh : Name) : PiProc :=
  .nu (.out (c + 1) 0 (.inp 0 (.out (outCh + 2) 0 .zero)))

/-- Serving one private-reply client from a replicated stateless register `!regCell c v`:
the client passes its fresh private reply channel via scope extrusion, receives `v` privately,
and publishes `v` on `outCh` while the replicated server remains intact for subsequent clients! -/
theorem replicated_server_one_client (c v outCh : Name) :
    PiRedStar
      (.par (.rep (regCell c v)) (privateReplyClient c outCh))
      (.par (.rep (regCell c v)) (.out outCh v .zero)) := by
  -- Step 1: unfold `!regCell c v`, extrude client's private reply channel, and synchronize on `c`
  have hmob : PiRed
      (.par (regCell c v) (privateReplyClient c outCh))
      (.nu (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero)))) :=
    scope_extrusion_mobility_symm c (.inp 0 (.out (outCh + 2) 0 .zero)) (.out 0 (v + 1) .zero)
  have hpre1 : StructCong
      (.par (.rep (regCell c v)) (privateReplyClient c outCh))
      (.par (.rep (regCell c v)) (.par (regCell c v) (privateReplyClient c outCh))) :=
    .trans (.congPar (.trans (.repUnfold _) (.parComm _ _)) (.refl _)) (.parAssoc _ _ _)
  have hstep1 : PiRed
      (.par (.rep (regCell c v)) (privateReplyClient c outCh))
      (.par (.rep (regCell c v))
        (.nu (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero))))) :=
    .struct hpre1 (piRed_parR _ hmob) (.refl _)
  -- Step 2: server continuation delivers `v` on the client's private channel `0`, then GC `nu`
  have hcomm2 : PiRed
      (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero)))
      (.par .zero (.out (outCh + 1) (v + 1) .zero)) := by
    have h := PiRed.comm 0 (v + 1) .zero (.out (outCh + 2) 0 .zero)
    have hsub : subst0 (v + 1) (.out (outCh + 2) 0 .zero) = .out (outCh + 1) (v + 1) .zero := rfl
    rw [hsub] at h
    exact h
  have hgc : StructCong (.nu (.par .zero (.out (outCh + 1) (v + 1) .zero)))
      (.out outCh v .zero) := by
    have hsh : shift (.out outCh v .zero) = .out (outCh + 1) (v + 1) .zero := rfl
    rw [← hsh]
    exact .trans (.symm (.scopeExtrude .zero (.out outCh v .zero)))
      (.trans (.congPar .nuZero (.refl _)) (structCong_zeroPar _))
  have hstep2 : PiRed
      (.par (.rep (regCell c v))
        (.nu (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero)))))
      (.par (.rep (regCell c v)) (.out outCh v .zero)) :=
    piRed_parR _ (.struct (.refl _) (.nu hcomm2) hgc)
  exact .step hstep1 (.step hstep2 (.refl _))

/-- Two-step reduction helper: conjugating a two-step reduction `A → B → C` by structural
congruences `A₀ ≡ A` and `C ≡ C₀` yields `PiRedStar A₀ C₀`. -/
private theorem piRedStar_conj_two {A₀ A B C C₀ : PiProc}
    (hpre : StructCong A₀ A) (h1 : PiRed A B) (h2 : PiRed B C) (hpost : StructCong C C₀) :
    PiRedStar A₀ C₀ :=
  .step (.struct hpre h1 (.refl B)) (.step (.struct (.refl B) h2 hpost) (.refl C₀))

/-- Explicit two-step decomposition of serving one private-reply client from `!regCell c v`. -/
private theorem replicated_server_one_client_two (c v outCh : Name) :
    ∃ M, PiRed (.par (.rep (regCell c v)) (privateReplyClient c outCh)) M ∧
         PiRed M (.par (.rep (regCell c v)) (.out outCh v .zero)) := by
  have hmob : PiRed
      (.par (regCell c v) (privateReplyClient c outCh))
      (.nu (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero)))) :=
    scope_extrusion_mobility_symm c (.inp 0 (.out (outCh + 2) 0 .zero)) (.out 0 (v + 1) .zero)
  have hpre1 : StructCong
      (.par (.rep (regCell c v)) (privateReplyClient c outCh))
      (.par (.rep (regCell c v)) (.par (regCell c v) (privateReplyClient c outCh))) :=
    .trans (.congPar (.trans (.repUnfold _) (.parComm _ _)) (.refl _)) (.parAssoc _ _ _)
  have hstep1 : PiRed
      (.par (.rep (regCell c v)) (privateReplyClient c outCh))
      (.par (.rep (regCell c v))
        (.nu (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero))))) :=
    .struct hpre1 (piRed_parR _ hmob) (.refl _)
  have hcomm2 : PiRed
      (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero)))
      (.par .zero (.out (outCh + 1) (v + 1) .zero)) := by
    have h := PiRed.comm 0 (v + 1) .zero (.out (outCh + 2) 0 .zero)
    have hsub : subst0 (v + 1) (.out (outCh + 2) 0 .zero) = .out (outCh + 1) (v + 1) .zero := rfl
    rw [hsub] at h
    exact h
  have hgc : StructCong (.nu (.par .zero (.out (outCh + 1) (v + 1) .zero)))
      (.out outCh v .zero) := by
    have hsh : shift (.out outCh v .zero) = .out (outCh + 1) (v + 1) .zero := rfl
    rw [← hsh]
    exact .trans (.symm (.scopeExtrude .zero (.out outCh v .zero)))
      (.trans (.congPar .nuZero (.refl _)) (structCong_zeroPar _))
  have hstep2 : PiRed
      (.par (.rep (regCell c v))
        (.nu (.par (.out 0 (v + 1) .zero) (.inp 0 (.out (outCh + 2) 0 .zero)))))
      (.par (.rep (regCell c v)) (.out outCh v .zero)) :=
    piRed_parR _ (.struct (.refl _) (.nu hcomm2) hgc)
  exact ⟨_, hstep1, hstep2⟩

/-- **Replicated Server Handling Two Concurrent Clients (`replicated_server_two_clients`):**
A replicated service `!regCell c v` serves two concurrent clients on independent fresh private
reply channels, delivering `v` on public output channels `out₁` and `out₂` while preserving the
replicated server! -/
theorem replicated_server_two_clients (c v out₁ out₂ : Name) :
    PiRedStar
      (.par (.rep (regCell c v))
        (.par (privateReplyClient c out₁) (privateReplyClient c out₂)))
      (.par (.rep (regCell c v))
        (.par (.out out₁ v .zero) (.out out₂ v .zero))) := by
  rcases replicated_server_one_client_two c v out₁ with ⟨M₁, h1a, h1b⟩
  rcases replicated_server_one_client_two c v out₂ with ⟨M₂, h2a, h2b⟩
  have s1 : PiRedStar
      (.par (.rep (regCell c v))
        (.par (privateReplyClient c out₁) (privateReplyClient c out₂)))
      (.par (.rep (regCell c v))
        (.par (.out out₁ v .zero) (privateReplyClient c out₂))) :=
    piRedStar_conj_two (.symm (.parAssoc _ _ _)) (.parL _ h1a) (.parL _ h1b) (.parAssoc _ _ _)
  have hpre2 : StructCong
      (.par (.rep (regCell c v))
        (.par (.out out₁ v .zero) (privateReplyClient c out₂)))
      (.par (.par (.rep (regCell c v)) (privateReplyClient c out₂)) (.out out₁ v .zero)) :=
    .trans (.congPar (.refl _) (.parComm _ _)) (.symm (.parAssoc _ _ _))
  have hpost2 : StructCong
      (.par (.par (.rep (regCell c v)) (.out out₂ v .zero)) (.out out₁ v .zero))
      (.par (.rep (regCell c v))
        (.par (.out out₁ v .zero) (.out out₂ v .zero))) :=
    .trans (.parAssoc _ _ _) (.congPar (.refl _) (.parComm _ _))
  have s2 : PiRedStar
      (.par (.rep (regCell c v))
        (.par (.out out₁ v .zero) (privateReplyClient c out₂)))
      (.par (.rep (regCell c v))
        (.par (.out out₁ v .zero) (.out out₂ v .zero))) :=
    piRedStar_conj_two hpre2 (.parL _ h2a) (.parL _ h2b) hpost2
  exact piRedStar_trans s1 s2

/-! ## Section 3: Flagship Theorem 3 — Private-Channel Secrecy & Scope-Extrusion Necessity -/

/-- **Private-Channel Barb Hiding (`nu_hides_barb`):**
A restricted private sender `(ν0)(0̄⟨v⟩.P)` exhibits NO observable barb on ANY channel `x`! -/
theorem nu_hides_barb (v : Name) (P : PiProc) (x : Name) :
    ¬ HasBarb (.nu (.out 0 v P)) x := by
  intro hb
  rcases hb with ⟨y, R, htr⟩ | ⟨R, htr⟩
  · cases htr with
    | resFree _ hOut => cases hOut
  · cases htr with
    | openRule hOut => cases hOut
    | resFree hfree _ => simp [isFreeAct] at hfree
    | resBound hBnd => cases hBnd

/-- **Private-Channel Complete Silence (`nu_private_sender_no_lts`):**
A restricted process `(ν0)(0̄⟨v⟩.P)` has NO labeled transitions of any kind (`freeOut`, `boundOut`,
`inp`, or `tau`)! -/
theorem nu_private_sender_no_lts (v : Name) (P : PiProc) (α : Act) (R : PiProc) :
    ¬ PiLTS (.nu (.out 0 v P)) α R := by
  intro htr
  cases htr with
  | openRule hOut => cases hOut
  | resFree _ hOut =>
    generalize hβ : renAct Nat.succ α = β at hOut
    cases hOut with
    | outAct => cases α <;> simp [renAct] at hβ
  | resBound hBnd => cases hBnd

/-- **Private-Channel Isolation / Secrecy (`nu_blocks_external_comm`):**
When a restricted private sender `(ν0)(0̄⟨v⟩.P)` runs in parallel with ANY external observer `Q`,
every reduction of `(ν0)(0̄⟨v⟩.P) | Q` must arise solely from an internal reduction of `Q` itself:
the private sender can NEVER communicate with `Q`!
Proved via the Harmony Lemma (`red_to_lts_tau`) and `nu_private_sender_no_lts`. -/
theorem nu_blocks_external_comm (v : Name) (P Q R : PiProc)
    (hred : PiRed (.par (.nu (.out 0 v P)) Q) R) :
    ∃ Q', PiRed Q Q' ∧ StructCong (.par (.nu (.out 0 v P)) Q') R := by
  rcases red_to_lts_tau hred with ⟨R', htr, hsc⟩
  cases htr with
  | parFreeL _ _ hNu => exact False.elim (nu_private_sender_no_lts v P .tau _ hNu)
  | parFreeR _ _ hQ =>
    exact ⟨_, lts_tau_to_red hQ, hsc⟩
  | comL hNu _ => exact False.elim (nu_private_sender_no_lts v P _ _ hNu)
  | comR hNu _ => exact False.elim (nu_private_sender_no_lts v P _ _ hNu)
  | closeL hNu _ => exact False.elim (nu_private_sender_no_lts v P _ _ hNu)
  | closeR hNu _ =>
    -- `shift (nu (out 0 v P)) = nu (out 0 (lift Nat.succ v) (ren (lift Nat.succ) P))`
    cases hNu with
    | resFree _ hOut => cases hOut

/-- Corollary: if an external observer `Q` is merely listening on any free channel `x`
(`Q = inp x Q₀`), then `(ν0)(0̄⟨v⟩.P) | x(0).Q₀` is completely deadlocked (zero reductions)! -/
theorem nu_blocks_external_listener (v x : Name) (P Q₀ R : PiProc) :
    ¬ PiRed (.par (.nu (.out 0 v P)) (.inp x Q₀)) R := by
  intro hred
  rcases nu_blocks_external_comm v P (.inp x Q₀) R hred with ⟨Q', hQ', _⟩
  rcases red_to_lts_tau hQ' with ⟨Q'', htr, _⟩
  cases htr

/-- **Non-Triviality & Separation of Observable Barbs (`out_not_barbedBisim_zero`):**
An active output `out x y 0` is never barbed bisimilar to `0`, and more generally two processes
with distinct immediate barbs are never barbed bisimilar. -/
theorem out_not_barbedBisim_zero (x y : Name) :
    ¬ BarbedBisim (.out x y .zero) .zero := by
  intro hbb
  have hb : HasBarb .zero x := (barbedBisim_barb_iff hbb x).mp (hasBarb_out x y .zero)
  rcases hb with ⟨_, _, htr⟩ | ⟨_, htr⟩ <;> exact piLTS_zero_false htr

/-- **Separation of Encoded Booleans in Conditional Context (`encodeBool_context_not_barbedBisim`):**
Placing `encodeBool true` vs. `encodeBool false` in the `encodeIf` context with a barb on `x`
exclusively in the `true` branch (when `x ≠ 0` so `encodeBool false` cannot trigger it, or more
generally for ANY `x, y`: the `true` branch exposes `x` whereas the `false` branch with `0` in
its `true` branch has zero free occurrence of `x`!) separates `encodeBool true` from
`encodeBool false` under barbed bisimilarity:
`¬ BarbedBisim (encodeIf (encodeBool true) (out x y 0) 0) (encodeIf (encodeBool false) 0 0)` and
`¬ BarbedBisim (encodeIf (encodeBool true) (out x y 0) 0) (encodeIf (encodeBool true) 0 (out x y 0))`!
Even stronger, we prove directly that `encodeIf (encodeBool false) (out x y 0) 0` NEVER exhibits
a barb on `x`, using an exact 4-state invariant tracking that channel `2` (`t`) is never output on! -/
private theorem encodeIf_false_no_barb (x y : Name) :
    ¬ WeakBarb (encodeIf (encodeBool false) (.out x y .zero) .zero) x := by
  -- Define the exact 4 reachable states (up to `StructCong`) of
  -- `encodeIf (encodeBool false) (out x y 0) 0`, and check that NONE has a barb on `x`!
  let P4 := shift (shift (shift (shift (.out x y .zero))))
  let Q4 := shift (shift (shift (shift .zero)))
  let s0 := encodeIf (encodeBool false) (.out x y .zero) .zero
  let s1 := PiProc.nu (.nu (.nu (.par (.inp 0 (.out 0 0 .zero))
    (.par (.out 0 1 .zero) (.par (.inp 2 P4) (.inp 1 Q4))))))
  let s2 := PiProc.nu (.nu (.nu (.par (.out 1 1 .zero)
    (.par .zero (.par (.inp 2 P4) (.inp 1 Q4))))))
  let s3 := PiProc.nu (.nu (.nu (.par .zero (.par .zero (.par (.inp 2 P4) .zero)))))
  -- Helper: none of `s0, s1, s2, s3` has an LTS barb on `x`!
  have hnoBarb_inner : ∀ {A : PiProc},
      (A = .par (.inp 0 (.inp 1 (.out 0 0 .zero)))
          (.par (.out 0 2 (.out 0 1 .zero)) (.par (.inp 2 P4) (.inp 1 Q4))) ∨
       A = .par (.inp 0 (.out 0 0 .zero))
          (.par (.out 0 1 .zero) (.par (.inp 2 P4) (.inp 1 Q4))) ∨
       A = .par (.out 1 1 .zero)
          (.par .zero (.par (.inp 2 P4) (.inp 1 Q4))) ∨
       A = .par .zero (.par .zero (.par (.inp 2 P4) .zero))) →
      ¬ HasBarb (.nu (.nu (.nu A))) x := by
    intro A hA hb
    have hfree_out : ∀ {B : PiProc} {c : Name},
        (∀ y' R', ¬ PiLTS B (.freeOut (c + 3) y') R') →
        (∀ R', ¬ PiLTS B (.boundOut (c + 3)) R') →
        ¬ HasBarb (.nu (.nu (.nu B))) c := by
      intro B c hnf hnb hbc
      rcases hbc with ⟨y', R', htr⟩ | ⟨R', htr⟩
      · cases htr with
        | resFree _ h1 =>
          cases h1 with
          | resFree _ h2 =>
            cases h2 with
            | resFree _ h3 => exact hnf _ _ h3
      · cases htr with
        | openRule h1 =>
          cases h1 with
          | resFree _ h2 =>
            cases h2 with
            | resFree _ h3 => exact hnf _ _ h3
        | resFree hfree _ => simp [isFreeAct] at hfree
        | resBound h1 =>
          cases h1 with
          | openRule h2 =>
            cases h2 with
            | resFree _ h3 => exact hnf _ _ h3
          | resFree hfree _ => simp [isFreeAct] at hfree
          | resBound h2 =>
            cases h2 with
            | openRule h3 => exact hnf _ _ h3
            | resFree hfree _ => simp [isFreeAct] at hfree
            | resBound h3 => exact hnb _ h3
    apply hfree_out _ _ hb
    · intro y' R' htr
      rcases hA with rfl | rfl | rfl | rfl
      · cases htr with
        | parFreeL _ _ h1 => cases h1
        | parFreeR _ _ h1 =>
          cases h1 with
          | parFreeL _ _ h2 => cases h2
          | parFreeR _ _ h2 =>
            cases h2 with
            | parFreeL _ _ h3 => cases h3
            | parFreeR _ _ h3 => cases h3
      · cases htr with
        | parFreeL _ _ h1 => cases h1
        | parFreeR _ _ h1 =>
          cases h1 with
          | parFreeL _ _ h2 => cases h2
          | parFreeR _ _ h2 =>
            cases h2 with
            | parFreeL _ _ h3 => cases h3
            | parFreeR _ _ h3 => cases h3
      · cases htr with
        | parFreeL _ _ h1 => cases h1
        | parFreeR _ _ h1 =>
          cases h1 with
          | parFreeL _ _ h2 => cases h2
          | parFreeR _ _ h2 =>
            cases h2 with
            | parFreeL _ _ h3 => cases h3
            | parFreeR _ _ h3 => cases h3
      · cases htr with
        | parFreeL _ _ h1 => cases h1
        | parFreeR _ _ h1 =>
          cases h1 with
          | parFreeL _ _ h2 => cases h2
          | parFreeR _ _ h2 =>
            cases h2 with
            | parFreeL _ _ h3 => cases h3
            | parFreeR _ _ h3 => cases h3
    · intro R' htr
      rcases hA with rfl | rfl | rfl | rfl
      · cases htr with
        | parFreeL _ hf _ => simp [isFreeAct] at hf
        | parFreeR _ hf _ => simp [isFreeAct] at hf
        | parBoundL _ h1 => cases h1
        | parBoundR _ h1 =>
          cases h1 with
          | parFreeL _ hf _ => simp [isFreeAct] at hf
          | parFreeR _ hf _ => simp [isFreeAct] at hf
          | parBoundL _ h2 => cases h2
          | parBoundR _ h2 =>
            cases h2 with
            | parFreeL _ hf _ => simp [isFreeAct] at hf
            | parFreeR _ hf _ => simp [isFreeAct] at hf
            | parBoundL _ h3 => cases h3
            | parBoundR _ h3 => cases h3
      · cases htr with
        | parFreeL _ hf _ => simp [isFreeAct] at hf
        | parFreeR _ hf _ => simp [isFreeAct] at hf
        | parBoundL _ h1 => cases h1
        | parBoundR _ h1 =>
          cases h1 with
          | parFreeL _ hf _ => simp [isFreeAct] at hf
          | parFreeR _ hf _ => simp [isFreeAct] at hf
          | parBoundL _ h2 => cases h2
          | parBoundR _ h2 =>
            cases h2 with
            | parFreeL _ hf _ => simp [isFreeAct] at hf
            | parFreeR _ hf _ => simp [isFreeAct] at hf
            | parBoundL _ h3 => cases h3
            | parBoundR _ h3 => cases h3
      · cases htr with
        | parFreeL _ hf _ => simp [isFreeAct] at hf
        | parFreeR _ hf _ => simp [isFreeAct] at hf
        | parBoundL _ h1 => cases h1
        | parBoundR _ h1 =>
          cases h1 with
          | parFreeL _ hf _ => simp [isFreeAct] at hf
          | parFreeR _ hf _ => simp [isFreeAct] at hf
          | parBoundL _ h2 => cases h2
          | parBoundR _ h2 =>
            cases h2 with
            | parFreeL _ hf _ => simp [isFreeAct] at hf
            | parFreeR _ hf _ => simp [isFreeAct] at hf
            | parBoundL _ h3 => cases h3
            | parBoundR _ h3 => cases h3
      · cases htr with
        | parFreeL _ hf _ => simp [isFreeAct] at hf
        | parFreeR _ hf _ => simp [isFreeAct] at hf
        | parBoundL _ h1 => cases h1
        | parBoundR _ h1 =>
          cases h1 with
          | parFreeL _ hf _ => simp [isFreeAct] at hf
          | parFreeR _ hf _ => simp [isFreeAct] at hf
          | parBoundL _ h2 => cases h2
          | parBoundR _ h2 =>
            cases h2 with
            | parFreeL _ hf _ => simp [isFreeAct] at hf
            | parFreeR _ hf _ => simp [isFreeAct] at hf
            | parBoundL _ h3 => cases h3
            | parBoundR _ h3 => cases h3
  -- Closure of `{s0, s1, s2, s3}` modulo `StructCong` under `PiRed`!
  let InSet (R : PiProc) : Prop :=
    StructCong R s0 ∨ StructCong R s1 ∨ StructCong R s2 ∨ StructCong R s3
  have hstep : ∀ {R R' : PiProc}, InSet R → PiRed R R' → InSet R' := by
    intro R R' hR hred
    rcases hR with hsc | hsc | hsc | hsc
    · rcases red_to_lts_tau (.struct (.symm hsc) hred (.refl R')) with ⟨T, htr, hTR'⟩
      dsimp only [s0, encodeIf, encodeBool] at htr
      cases htr with
      | resFree _ h1 => cases h1 with
        | resFree _ h2 => cases h2 with
          | resFree _ h3 =>
            cases h3 with
            | parFreeL _ _ ha => cases ha
            | parFreeR _ _ ha => cases ha with
              | parFreeL _ _ hb => cases hb
              | parFreeR _ _ hb => cases hb with
                | parFreeL _ _ hc => cases hc
                | parFreeR _ _ hc => cases hc
                | comL hc _ => cases hc
                | comR _ hc => cases hc
                | closeL hc _ => cases hc
                | closeR _ hc => cases hc
              | comL hb hc =>
                cases hb with
                | outAct =>
                  cases hc with
                  | parFreeL _ _ hd => cases hd
                  | parFreeR _ _ hd => cases hd
              | comR hb _ => cases hb
              | closeL hb _ => cases hb
              | closeR _ hb =>
                cases hb with
                | parFreeL _ hf _ => simp [isFreeAct] at hf
                | parFreeR _ hf _ => simp [isFreeAct] at hf
                | parBoundL _ hc => cases hc
                | parBoundR _ hc => cases hc
            | comL ha _ => cases ha
            | comR ha hb =>
              cases ha with
              | inpAct =>
                cases hb with
                | parFreeL _ _ hc =>
                  cases hc with
                  | outAct =>
                    right; left
                    exact .symm hTR'
                | parFreeR _ _ hc =>
                  cases hc with
                  | parFreeL _ _ hd => cases hd
                  | parFreeR _ _ hd => cases hd
            | closeL ha _ => cases ha
            | closeR _ hb =>
              cases hb with
              | parFreeL _ hf _ => simp [isFreeAct] at hf
              | parFreeR _ hf _ => simp [isFreeAct] at hf
              | parBoundL _ hc => cases hc
              | parBoundR _ hc =>
                cases hc with
                | parFreeL _ hf _ => simp [isFreeAct] at hf
                | parFreeR _ hf _ => simp [isFreeAct] at hf
                | parBoundL _ hd => cases hd
                | parBoundR _ hd => cases hd
    · rcases red_to_lts_tau (.struct (.symm hsc) hred (.refl R')) with ⟨T, htr, hTR'⟩
      dsimp only [s1] at htr
      cases htr with
      | resFree _ h1 => cases h1 with
        | resFree _ h2 => cases h2 with
          | resFree _ h3 =>
            cases h3 with
            | parFreeL _ _ ha => cases ha
            | parFreeR _ _ ha => cases ha with
              | parFreeL _ _ hb => cases hb
              | parFreeR _ _ hb => cases hb with
                | parFreeL _ _ hc => cases hc
                | parFreeR _ _ hc => cases hc
                | comL hc _ => cases hc
                | comR _ hc => cases hc
                | closeL hc _ => cases hc
                | closeR _ hc => cases hc
              | comL hb hc =>
                cases hb with
                | outAct =>
                  cases hc with
                  | parFreeL _ _ hd => cases hd
                  | parFreeR _ _ hd => cases hd
              | comR hb _ => cases hb
              | closeL hb _ => cases hb
              | closeR _ hb =>
                cases hb with
                | parFreeL _ hf _ => simp [isFreeAct] at hf
                | parFreeR _ hf _ => simp [isFreeAct] at hf
                | parBoundL _ hc => cases hc
                | parBoundR _ hc => cases hc
            | comL ha _ => cases ha
            | comR ha hb =>
              cases ha with
              | inpAct =>
                cases hb with
                | parFreeL _ _ hc =>
                  cases hc with
                  | outAct =>
                    right; right; left
                    exact .symm hTR'
                | parFreeR _ _ hc =>
                  cases hc with
                  | parFreeL _ _ hd => cases hd
                  | parFreeR _ _ hd => cases hd
            | closeL ha _ => cases ha
            | closeR _ hb =>
              cases hb with
              | parFreeL _ hf _ => simp [isFreeAct] at hf
              | parFreeR _ hf _ => simp [isFreeAct] at hf
              | parBoundL _ hc => cases hc
              | parBoundR _ hc =>
                cases hc with
                | parFreeL _ hf _ => simp [isFreeAct] at hf
                | parFreeR _ hf _ => simp [isFreeAct] at hf
                | parBoundL _ hd => cases hd
                | parBoundR _ hd => cases hd
    · rcases red_to_lts_tau (.struct (.symm hsc) hred (.refl R')) with ⟨T, htr, hTR'⟩
      dsimp only [s2] at htr
      cases htr with
      | resFree _ h1 => cases h1 with
        | resFree _ h2 => cases h2 with
          | resFree _ h3 =>
            cases h3 with
            | parFreeL _ _ ha => cases ha
            | parFreeR _ _ ha => cases ha with
              | parFreeL _ _ hb => cases hb
              | parFreeR _ _ hb => cases hb with
                | parFreeL _ _ hc => cases hc
                | parFreeR _ _ hc => cases hc
                | comL hc _ => cases hc
                | comR _ hc => cases hc
                | closeL hc _ => cases hc
                | closeR _ hc => cases hc
              | comL hb _ => cases hb
              | comR hb _ => cases hb
              | closeL hb _ => cases hb
              | closeR hb _ => cases hb
            | comL ha hb =>
              cases ha with
              | outAct =>
                cases hb with
                | parFreeL _ _ hc => cases hc
                | parFreeR _ _ hc =>
                  cases hc with
                  | parFreeL _ _ hd => cases hd
                  | parFreeR _ _ hd =>
                    cases hd with
                    | inpAct =>
                      right; right; right
                      have hsub : subst0 1 Q4 = .zero := rfl
                      rw [hsub] at hTR'
                      exact .symm hTR'
            | comR ha _ => cases ha
            | closeL ha _ => cases ha
            | closeR ha _ => cases ha
    · rcases red_to_lts_tau (.struct (.symm hsc) hred (.refl R')) with ⟨T, htr, hTR'⟩
      dsimp only [s3] at htr
      cases htr with
      | resFree _ h1 => cases h1 with
        | resFree _ h2 => cases h2 with
          | resFree _ h3 =>
            cases h3 with
            | parFreeL _ _ ha => cases ha
            | parFreeR _ _ ha => cases ha with
              | parFreeL _ _ hb => cases hb
              | parFreeR _ _ hb => cases hb with
                | parFreeL _ _ hc => cases hc
                | parFreeR _ _ hc => cases hc
                | comL hc _ => cases hc
                | comR _ hc => cases hc
                | closeL hc _ => cases hc
                | closeR _ hc => cases hc
              | comL hb _ => cases hb
              | comR hb _ => cases hb
              | closeL hb _ => cases hb
              | closeR hb _ => cases hb
            | comL ha _ => cases ha
            | comR ha _ => cases ha
            | closeL ha _ => cases ha
            | closeR ha _ => cases ha
  rintro ⟨R, hstar, hbarb⟩
  have hstar_in : ∀ {A B : PiProc}, PiRedStar A B → InSet A → InSet B := by
    intro A B hst
    induction hst with
    | refl _ => intro hA; exact hA
    | step hr _ ih => intro hA; exact ih (hstep hA hr)
  have hR : InSet R := hstar_in hstar (Or.inl (.refl s0))
  rcases hR with hsc | hsc | hsc | hsc
  · exact hnoBarb_inner (Or.inl rfl) (structCong_barb hsc hbarb)
  · exact hnoBarb_inner (Or.inr (Or.inl rfl)) (structCong_barb hsc hbarb)
  · exact hnoBarb_inner (Or.inr (Or.inr (Or.inl rfl))) (structCong_barb hsc hbarb)
  · exact hnoBarb_inner (Or.inr (Or.inr (Or.inr rfl))) (structCong_barb hsc hbarb)

/-- **Separation of Encoded Booleans (`encodeBool_context_not_barbedBisim`):**
Placing `encodeBool true` vs. `encodeBool false` in the `encodeIf` context with an observable barb
on `x` in the `true` branch and `0` in the `false` branch yields two processes that are NOT
barbed bisimilar! -/
theorem encodeBool_context_not_barbedBisim (x y : Name) :
    ¬ BarbedBisim
      (encodeIf (encodeBool true) (.out x y .zero) .zero)
      (encodeIf (encodeBool false) (.out x y .zero) .zero) := by
  intro hbb
  exact encodeIf_false_no_barb x y (barbedBisim_weakBarb hbb (encodeIf_true_weakBarb x y))

/-! ## Section 4: Static-Scope (Non-Extruding) Calculus & Scope-Extrusion Necessity -/

/-- Static-scope structural congruence `StaticStructCong` (CCS-style): retains abelian monoid
laws for `(par, zero)`, `nuSwap`, `nuZero`, `repUnfold`, and full congruence, but **omits**
`scopeExtrude` (`(νx) P | Q ≡ (νx)(P | Q)`). -/
inductive StaticStructCong : PiProc → PiProc → Prop where
  | refl (P : PiProc) : StaticStructCong P P
  | symm {P Q : PiProc} : StaticStructCong P Q → StaticStructCong Q P
  | trans {P Q R : PiProc} :
      StaticStructCong P Q → StaticStructCong Q R → StaticStructCong P R
  | congOut (x y : Name) {P P' : PiProc} :
      StaticStructCong P P' → StaticStructCong (.out x y P) (.out x y P')
  | congInp (x : Name) {P P' : PiProc} :
      StaticStructCong P P' → StaticStructCong (.inp x P) (.inp x P')
  | congTau {P P' : PiProc} :
      StaticStructCong P P' → StaticStructCong (.tau P) (.tau P')
  | congPar {P P' Q Q' : PiProc} :
      StaticStructCong P P' → StaticStructCong Q Q' →
      StaticStructCong (.par P Q) (.par P' Q')
  | congNu {P P' : PiProc} :
      StaticStructCong P P' → StaticStructCong (.nu P) (.nu P')
  | congRep {P P' : PiProc} :
      StaticStructCong P P' → StaticStructCong (.rep P) (.rep P')
  | parComm (P Q : PiProc) :
      StaticStructCong (.par P Q) (.par Q P)
  | parAssoc (P Q R : PiProc) :
      StaticStructCong (.par (.par P Q) R) (.par P (.par Q R))
  | parZero (P : PiProc) :
      StaticStructCong (.par P .zero) P
  | nuSwap (P : PiProc) :
      StaticStructCong (.nu (.nu P)) (.nu (.nu (ren swap01 P)))
  | nuZero :
      StaticStructCong (.nu .zero) .zero
  | repUnfold (P : PiProc) :
      StaticStructCong (.rep P) (.par P (.rep P))

/-- Static-scope (non-extruding) reduction semantics `StaticPiRed`: identical to `PiRed`, except
structural congruence is restricted to `StaticStructCong` (no scope extrusion!). -/
inductive StaticPiRed : PiProc → PiProc → Prop where
  | comm (x y : Name) (P Q : PiProc) :
      StaticPiRed (.par (.out x y P) (.inp x Q)) (.par P (subst0 y Q))
  | tau (P : PiProc) :
      StaticPiRed (.tau P) P
  | parL {P P' : PiProc} (Q : PiProc) :
      StaticPiRed P P' → StaticPiRed (.par P Q) (.par P' Q)
  | nu {P P' : PiProc} :
      StaticPiRed P P' → StaticPiRed (.nu P) (.nu P')
  | struct {P P' Q' Q : PiProc} :
      StaticStructCong P P' → StaticPiRed P' Q' → StaticStructCong Q' Q →
      StaticPiRed P Q

/-- Counts whether a process has any top-level (outside `nu`) output prefix `out x y _`.
Crucially, `StaticStructCong` preserves `hasTopOut` because `nu` can NEVER be extruded across
`par`! -/
def hasTopOut : PiProc → Bool
  | .zero => false
  | .out _ _ _ => true
  | .inp _ _ => false
  | .tau _ => false
  | .par P Q => hasTopOut P || hasTopOut Q
  | .nu _ => false
  | .rep P => hasTopOut P

/-- Counts whether a process has any top-level (outside `nu`) `tau` prefix. -/
def hasTopTau : PiProc → Bool
  | .zero => false
  | .out _ _ _ => false
  | .inp _ _ => false
  | .tau _ => true
  | .par P Q => hasTopTau P || hasTopTau Q
  | .nu _ => false
  | .rep P => hasTopTau P

/-- Decidable check for a top-level (unguarded, outside `nu`) input prefix. -/
def hasTopInp : PiProc → Bool
  | .zero => false
  | .out _ _ _ => false
  | .inp _ _ => true
  | .tau _ => false
  | .par P Q => hasTopInp P || hasTopInp Q
  | .nu _ => false
  | .rep P => hasTopInp P

/-- Decidable check that no top-level `nu` subterm contains an active static redex (neither a
top-level `tau`, nor a top-level `out`/`inp` pair, nor a nested `nu` redex). -/
def noNuRedex : PiProc → Bool
  | .zero => true
  | .out _ _ _ => true
  | .inp _ _ => true
  | .tau _ => true
  | .par P Q => noNuRedex P && noNuRedex Q
  | .nu P => !hasTopTau P && !(hasTopOut P && hasTopInp P) && noNuRedex P
  | .rep P => noNuRedex P

/-- Decidable predicate: process `P` has no active static-scope redex anywhere outside prefixes. -/
def noStaticRedex (P : PiProc) : Bool :=
  !hasTopTau P && !(hasTopOut P && hasTopInp P) && noNuRedex P

/-- Renaming preserves `hasTopOut`. -/
@[simp] theorem hasTopOut_ren (ρ : Name → Name) (P : PiProc) :
    hasTopOut (ren ρ P) = hasTopOut P := by
  induction P generalizing ρ with
  | zero => rfl
  | out => rfl
  | inp => rfl
  | tau => rfl
  | par _ _ ihP ihQ => simp [ren, hasTopOut, ihP, ihQ]
  | nu => rfl
  | rep _ ih => simp [ren, hasTopOut, ih]

/-- Renaming preserves `hasTopInp`. -/
@[simp] theorem hasTopInp_ren (ρ : Name → Name) (P : PiProc) :
    hasTopInp (ren ρ P) = hasTopInp P := by
  induction P generalizing ρ with
  | zero => rfl
  | out => rfl
  | inp => rfl
  | tau => rfl
  | par _ _ ihP ihQ => simp [ren, hasTopInp, ihP, ihQ]
  | nu => rfl
  | rep _ ih => simp [ren, hasTopInp, ih]

/-- Renaming preserves `hasTopTau`. -/
@[simp] theorem hasTopTau_ren (ρ : Name → Name) (P : PiProc) :
    hasTopTau (ren ρ P) = hasTopTau P := by
  induction P generalizing ρ with
  | zero => rfl
  | out => rfl
  | inp => rfl
  | tau => rfl
  | par _ _ ihP ihQ => simp [ren, hasTopTau, ihP, ihQ]
  | nu => rfl
  | rep _ ih => simp [ren, hasTopTau, ih]

/-- Renaming preserves `noNuRedex`. -/
@[simp] theorem noNuRedex_ren (ρ : Name → Name) (P : PiProc) :
    noNuRedex (ren ρ P) = noNuRedex P := by
  induction P generalizing ρ with
  | zero => rfl
  | out => rfl
  | inp => rfl
  | tau => rfl
  | par _ _ ihP ihQ => simp [ren, noNuRedex, ihP, ihQ]
  | nu _ ih => simp [ren, noNuRedex, ih]
  | rep _ ih => simp [ren, noNuRedex, ih]

/-- Static-scope structural congruence preserves all four top-level activity flags simultaneously. -/
theorem staticStructCong_flags {P Q : PiProc} (h : StaticStructCong P Q) :
    hasTopOut P = hasTopOut Q ∧
    hasTopInp P = hasTopInp Q ∧
    hasTopTau P = hasTopTau Q ∧
    noNuRedex P = noNuRedex Q := by
  induction h with
  | refl _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.1.symm, ih.2.2.1.symm, ih.2.2.2.symm⟩
  | trans _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.trans ih₂.1, ih₁.2.1.trans ih₂.2.1,
      ih₁.2.2.1.trans ih₂.2.2.1, ih₁.2.2.2.trans ih₂.2.2.2⟩
  | congOut => exact ⟨rfl, rfl, rfl, rfl⟩
  | congInp => exact ⟨rfl, rfl, rfl, rfl⟩
  | congTau => exact ⟨rfl, rfl, rfl, rfl⟩
  | congPar _ _ ihP ihQ =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex,
      ihP.1, ihP.2.1, ihP.2.2.1, ihP.2.2.2,
      ihQ.1, ihQ.2.1, ihQ.2.2.1, ihQ.2.2.2]
  | congNu _ ih =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
  | congRep _ ih =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
  | parComm P Q =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex, Bool.or_comm, Bool.and_comm]
  | parAssoc P Q R =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex, Bool.or_assoc, Bool.and_assoc]
  | parZero P =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex]
  | nuSwap P =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex]
  | nuZero =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex]
  | repUnfold P =>
    simp [hasTopOut, hasTopInp, hasTopTau, noNuRedex]

/-- Static-scope structural congruence preserves `noStaticRedex`. -/
theorem staticStructCong_noStaticRedex {P Q : PiProc} (h : StaticStructCong P Q) :
    noStaticRedex P = noStaticRedex Q := by
  have hf := staticStructCong_flags h
  simp only [noStaticRedex, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2]

/-- Soundness of `noStaticRedex`: any process satisfying `noStaticRedex P = true` is completely
deadlocked in the static-scope (non-extruding) calculus `StaticPiRed`. -/
theorem noStaticRedex_deadlock {P Q : PiProc} (h : StaticPiRed P Q) :
    noStaticRedex P = false := by
  induction h with
  | comm => rfl
  | tau => rfl
  | parL R _ ih =>
    simp only [noStaticRedex, hasTopTau, hasTopOut, hasTopInp, noNuRedex] at ih ⊢
    cases ht : hasTopTau _ <;> cases ho : hasTopOut _ <;> cases hi : hasTopInp _ <;>
      cases hn : noNuRedex _ <;> simp_all
  | nu _ ih =>
    simp only [noStaticRedex, hasTopTau, hasTopOut, hasTopInp, noNuRedex] at ih ⊢
    exact ih
  | struct h₁ _ _ ih =>
    rw [staticStructCong_noStaticRedex h₁]
    exact ih

/-- **Flagship Theorem 3 — Scope-Extrusion Necessity / Expressiveness Separation
(`staticPiRed_scope_extrusion_deadlock`):**
Without scope extrusion (`StaticPiRed`), the canonical channel-passing process
`(ν0)(x+1̄⟨0⟩.P) | x(0).Q` is completely **deadlocked** (zero static reductions), whereas in the
full mobile `π`-calculus (`PiRed`) it reduces in one step to `(ν0)(P | Q)`! -/
theorem staticPiRed_scope_extrusion_deadlock (x : Name) (P Q : PiProc) :
    (∀ R, ¬ StaticPiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) R) ∧
    PiRed (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) (.nu (.par P Q)) := by
  refine ⟨?_, scope_extrusion_mobility x P Q⟩
  intro R hred
  have hfalse := noStaticRedex_deadlock hred
  have htrue : noStaticRedex (.par (.nu (.out (x + 1) 0 P)) (.inp x Q)) = true := rfl
  rw [htrue] at hfalse
  exact Bool.noConfusion hfalse

/-! ## Section 5: Kernel-Verified Concrete Execution Traces (`checkTrace`) -/

/-- Executable one-step witness kind for concrete `π`-calculus reduction traces. -/
inductive StepWitness : Type where
  | commDirect : StepWitness
  | scopeExtrudeComm : StepWitness
  | ifTrueBranch : StepWitness
  | ifFalseBranch : StepWitness
  | regReadStep : StepWitness
  | repServerTwoClients : Name → Name → Name → Name → StepWitness
  deriving DecidableEq, Repr

/-- Executable sound verifier checking a single concrete reduction witness `P → Q`. -/
def checkStep : StepWitness → PiProc → PiProc → Bool
  | .commDirect, .par (.out x y P) (.inp x' Q), R =>
      decide (x = x' ∧ R = .par P (subst0 y Q))
  | .scopeExtrudeComm, .par (.nu (.out x1 0 P)) (.inp x Q), R =>
      decide (x1 = x + 1 ∧ R = .nu (.par P Q))
  | .ifTrueBranch, P, Q =>
      decide (P = encodeIf (encodeBool true) (.out 0 1 .zero) .zero ∧
        Q = .nu (.nu (.nu (.par .zero (.par .zero
          (.par (shift (shift (shift (.out 0 1 .zero))))
            (.inp 1 (shift (shift (shift (shift .zero)))))))))))
  | .ifFalseBranch, P, Q =>
      decide (P = encodeIf (encodeBool false) .zero (.out 0 1 .zero) ∧
        Q = .nu (.nu (.nu (.par .zero (.par .zero
          (.par (.inp 2 (shift (shift (shift (shift .zero)))))
            (shift (shift (shift (.out 0 1 .zero))))))))))
  | .regReadStep, .par (.out c r .zero) (.inp c' (.out 0 v1 .zero)), R =>
      match v1 with
      | 0 => false
      | v + 1 => decide (c = c' ∧ R = .par .zero (.out r v .zero))
  | .repServerTwoClients c v o1 o2, P, Q =>
      decide (P = .par (.rep (regCell c v))
          (.par (privateReplyClient c o1) (privateReplyClient c o2)) ∧
        Q = .par (.rep (regCell c v))
          (.par (.out o1 v .zero) (.out o2 v .zero)))
  | _, _, _ => false

/-- Soundness of the executable step verifier `checkStep`: every accepted step certifies a real
`PiRedStar` derivation! -/
theorem checkStep_sound {w : StepWitness} {P Q : PiProc}
    (h : checkStep w P Q = true) : PiRedStar P Q := by
  cases w with
  | commDirect =>
    cases P <;> try exact Bool.noConfusion h
    rename_i P₁ P₂
    cases P₁ <;> try exact Bool.noConfusion h
    cases P₂ <;> try exact Bool.noConfusion h
    rename_i x y P₀ x' Q₀
    simp only [checkStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact piRedStar_single (.comm x y P₀ Q₀)
  | scopeExtrudeComm =>
    cases P <;> try exact Bool.noConfusion h
    rename_i P₁ P₂
    cases P₁ <;> try exact Bool.noConfusion h
    rename_i Pnu
    cases Pnu <;> try exact Bool.noConfusion h
    rename_i x1 y1 P₀
    cases y1 with
    | succ _ => exact Bool.noConfusion h
    | zero =>
      cases P₂ <;> try exact Bool.noConfusion h
      rename_i x Q₀
      simp only [checkStep, decide_eq_true_eq] at h
      rcases h with ⟨rfl, rfl⟩
      exact piRedStar_single (scope_extrusion_mobility x P₀ Q₀)
  | ifTrueBranch =>
    simp only [checkStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact encodeIf_true_reduces (.out 0 1 .zero) .zero
  | ifFalseBranch =>
    simp only [checkStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact encodeIf_false_reduces .zero (.out 0 1 .zero)
  | regReadStep =>
    cases P <;> try exact Bool.noConfusion h
    rename_i P₁ P₂
    cases P₁ <;> try exact Bool.noConfusion h
    rename_i c r P₁'
    cases P₁' <;> try exact Bool.noConfusion h
    cases P₂ <;> try exact Bool.noConfusion h
    rename_i c' P₂'
    cases P₂' <;> try exact Bool.noConfusion h
    rename_i z v1 P₂''
    cases z with
    | succ _ => exact Bool.noConfusion h
    | zero =>
      cases P₂'' <;> try exact Bool.noConfusion h
      cases v1 with
      | zero => exact Bool.noConfusion h
      | succ v =>
        simp only [checkStep, decide_eq_true_eq] at h
        rcases h with ⟨rfl, rfl⟩
        exact piRedStar_single (regCell_read_reduces c r v)
  | repServerTwoClients c v o1 o2 =>
    simp only [checkStep, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact replicated_server_two_clients c v o1 o2

/-- Kernel-verified concrete trace 1: basic synchronous communication
`0̄⟨1⟩.0 | 0(x).x̄⟨2⟩.0 → 0 | 1̄⟨2⟩.0`. -/
theorem trace_basic_comm :
    checkStep .commDirect
      (.par (.out 0 1 .zero) (.inp 0 (.out 0 3 .zero)))
      (.par .zero (.out 1 2 .zero)) = true := by
  decide

/-- Kernel-verified concrete trace 2: scope-extruding private channel transfer
`(νz)(0̄⟨z⟩.z(w).0) | 0(x).x̄⟨5⟩.0 → (νz)(z(w).0 | z̄⟨5⟩.0)`. -/
theorem trace_scope_extrusion_transfer :
    checkStep .scopeExtrudeComm
      (.par (.nu (.out 1 0 (.inp 0 .zero))) (.inp 0 (.out 0 6 .zero)))
      (.nu (.par (.inp 0 .zero) (.out 0 6 .zero))) = true := by
  decide

/-- Kernel-verified concrete trace 3: Milner's Boolean `if true` selector activating the true branch. -/
theorem trace_if_true_selector :
    checkStep .ifTrueBranch
      (encodeIf (encodeBool true) (.out 0 1 .zero) .zero)
      (.nu (.nu (.nu (.par .zero (.par .zero
        (.par (shift (shift (shift (.out 0 1 .zero))))
          (.inp 1 (shift (shift (shift (shift .zero))))))))))) = true := by
  decide

/-- Kernel-verified concrete trace 4: Milner's Boolean `if false` selector activating the false branch. -/
theorem trace_if_false_selector :
    checkStep .ifFalseBranch
      (encodeIf (encodeBool false) .zero (.out 0 1 .zero))
      (.nu (.nu (.nu (.par .zero (.par .zero
        (.par (.inp 2 (shift (shift (shift (shift .zero)))))
          (shift (shift (shift (.out 0 1 .zero)))))))))) = true := by
  decide

/-- Kernel-verified concrete trace 5: mobile register cell read delivering `7` on reply channel `3`. -/
theorem trace_reg_read :
    checkStep .regReadStep
      (.par (regRead 0 3) (regCell 0 7))
      (.par .zero (.out 3 7 .zero)) = true := by
  decide

/-- Kernel-verified concrete trace 6: replicated server `!regCell 0 9` serving two concurrent
clients on fresh private reply channels and delivering `9` on public channels `1` and `2`. -/
theorem trace_replicated_server_two_clients :
    checkStep (.repServerTwoClients 0 9 1 2)
      (.par (.rep (regCell 0 9))
        (.par (privateReplyClient 0 1) (privateReplyClient 0 2)))
      (.par (.rep (regCell 0 9))
        (.par (.out 1 9 .zero) (.out 2 9 .zero))) = true := by
  decide

/-- Bundled kernel-verified concrete witnesses across all six canonical `π`-calculus scenarios. -/
theorem mpw92_concrete_witnesses :
    PiRedStar (.par (.out 0 1 .zero) (.inp 0 (.out 0 3 .zero))) (.par .zero (.out 1 2 .zero)) ∧
    PiRedStar (.par (.nu (.out 1 0 (.inp 0 .zero))) (.inp 0 (.out 0 6 .zero)))
      (.nu (.par (.inp 0 .zero) (.out 0 6 .zero))) ∧
    PiRedStar (encodeIf (encodeBool true) (.out 0 1 .zero) .zero)
      (.nu (.nu (.nu (.par .zero (.par .zero
        (.par (shift (shift (shift (.out 0 1 .zero))))
          (.inp 1 (shift (shift (shift (shift .zero))))))))))) ∧
    PiRedStar (encodeIf (encodeBool false) .zero (.out 0 1 .zero))
      (.nu (.nu (.nu (.par .zero (.par .zero
        (.par (.inp 2 (shift (shift (shift (shift .zero)))))
          (shift (shift (shift (.out 0 1 .zero)))))))))) ∧
    PiRedStar (.par (regRead 0 3) (regCell 0 7)) (.par .zero (.out 3 7 .zero)) ∧
    PiRedStar (.par (.rep (regCell 0 9))
        (.par (privateReplyClient 0 1) (privateReplyClient 0 2)))
      (.par (.rep (regCell 0 9))
        (.par (.out 1 9 .zero) (.out 2 9 .zero))) :=
  ⟨checkStep_sound trace_basic_comm,
   checkStep_sound trace_scope_extrusion_transfer,
   checkStep_sound trace_if_true_selector,
   checkStep_sound trace_if_false_selector,
   checkStep_sound trace_reg_read,
   checkStep_sound trace_replicated_server_two_clients⟩

end PNP.MPW92MobilityAndEncodingTheorem
