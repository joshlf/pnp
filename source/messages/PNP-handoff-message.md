# Codex formalization handoff

Sent to this conversation at the user’s request.

I have attempted a Lean 4 formalization of every proof sketch in this conversation. The inline files below contain a checked partial formalization: one full arithmetic result, substantive logical/computational components, and explicit remaining obligations. It does not resolve ordinary P versus NP or Q1–Q4, and the proof-sensitive oracle counterexample is not yet proved.

The files are provided inline because authenticated attachment upload was unavailable. The summary distinguishes whole arithmetic theorems from checked components.

WHAT IS FULLY PROVED

The strongest result is I.6’s PA counterexample. In Foundation’s actual first-order arithmetic syntax and PA provability relation, PNP.Incompleteness.classical_existence_without_certified_instance proves, assuming PA is consistent:

  (PA ⊢ ∃x A(x)) ∧ ∀n ∈ ℕ, PA ⊬ A(n̄).

A is an actual Π₁ formula, and its existential closure has Σ₂ complexity. A(0) expresses PA’s consistency; A(n+1) expresses that n codes a PA proof of contradiction. PA proves the existential by classical reasoning, formalized via completeness. Gödel’s second incompleteness theorem excludes the zero instance. For each positive instance, the actual Δ₁ proof predicate and Σ₁ completeness give a finite PA refutation, so consistency excludes its provability. The construction is not a SAT counterexample. The additional HA nonprovability conclusion still needs HA’s numerical existence property and its embedding into PA.

OTHER CHECKED COMPONENTS

1. Negative translation and object logic: translateTheory transforms actual classical first-order proofs into proofs over the negatively translated theory. translateExistential produces an actual derivation of ¬¬∃x Aᴺ from a classical existential proof. The relevant quantifier equivalences, stability consequences, and finite disjunction case analysis are genuine object-calculus derivations. Identifying the translated PA theory with HA remains separate work.

2. I.7: concrete Boolean formulas, SAT evaluation, restriction, search-to-decision extraction, and finite candidate combination are implemented. Verification prevents false positives; one correct candidate makes the combination correct. Extraction makes exactly n queries, with no increase in the chosen formula-size measure. Polynomial query-charge bounds and finite polynomial closure are proved. PA-internal machine correctness/runtime theorems remain open.

3. I.8–I.9: bounded proof-code enumeration has soundness, completeness, minimality, and eventual-success proofs for any Boolean checker. Verified witness search rejects invalid outputs. Finite dovetailing eventually visits every supplied program/time pair. A timeout decides concrete SAT when supplied a bound covering successful searches on satisfiable inputs. That timeout, a concrete proof checker, and a universal machine remain to be supplied.

4. I.10: the numerical slowdown mechanism is verified. If p is the least accepted code, the delay eventually becomes (n+2)^(p+1); without any accepted code it remains 1. Classically, this function always has some polynomial bound. Any particular bound with exponent k forces p<k; combining that bound with failed checks below k excludes every accepted code. The complete machine/unprovable-runtime theorem remains open.

5. Oracle and extraction cores: finite oracle query trees are executable. Altering unqueried bits preserves the transcript, and counting yields a finite adversarial oracle modification. The bounded least-trigger construction has proved no-trigger and least-trigger cases, including short-input prefix agreement. Separately, a one-query controller demonstrates that success on the chosen challenge need not imply global correctness of the returned candidate. This example does not rule out all stronger extraction methods.

CHANGES AND CLARIFICATIONS REQUIRED

I replaced general “Provable” interfaces with actual encoded arithmetic formulas/derivations wherever a full arithmetic claim was completed. Conditional lemmas explicitly retain their unproved extraction, conservation, inclusion, and certification premises.

The computational development uses a small concrete Boolean formula language. Candidates, simulators, and query charges have explicit interfaces. Computability and machine-semantics correspondence remain obligations. slowTime measures intentional delay, not total execution cost. A primitive-recursive proof checker alone does not justify polynomial checking overhead; I.10 needs a suitable encoding and cost theorem.

The most consequential oracle correction is uniformity. Separate PA proofs for every standard numeral e,N are insufficient when the contradiction argument reasons inside PA about a variable least proof p and its decoded program. The diagonal family needs uniform PA derivations with parameters, or universal closures. The displayed equation (4) alone does not provide these. Extensional oracle equality in ℕ also cannot substitute for PA-provable equality.

For stability, the negative/Harrop-premise extraction rule must be proved for the chosen HA presentation. Ordinary intuitionistic reasoning or Lean’s own existential elimination does not provide it. An arithmetization of a primitive-recursive predicate may hide quantifiers, so claims about literal existential-free syntax need care; the outer-negation Harrop formulation is the more robust target.

WHAT REMAINS OPEN IN THIS PROJECT

The principal missing bridges are HA numerical existence and the restricted negative-premise rule; PA/HA embeddings and arithmetic negative translation; effective coded proof conversion; arithmetic machine/SAT encoding and internal correctness; machine simulation and polynomial overhead; and the relation between SAT’s encoding and the intended P=NP sentence.

Consequently, I.1–I.5 are incomplete as arithmetic claims, the HA extension of I.6 is incomplete, and I.7–I.10 retain machine/proof-theoretic obligations. R01–R04 are not all instantiated for the intended arithmetic presentation. N01’s no-counterexample interpretation is not formalized. N03’s extraction of a global certificate and ordinary-SAT Q1–Q4 remain unresolved.

For O01–O09, the major missing pieces are the uniform arithmetic diagonal family, baseline collapse, syntactic self-reference with primitive-recursive membership, PA-provable fixed-point equation, and internal certification transport under oracle equality. The least-proof contradiction currently exposes its substantial refutation-construction hypothesis rather than proving it.

HYPOTHESES ABOUT THE NEXT WORK

My working hypothesis is that much of the remaining gap is a substantial formalization task, but I have not established that every proposed sketch can be completed. A productive order would be:

• Fix one machine/proof/SAT encoding and prove bounded execution, substitution, numeralwise correctness, and cost correspondence internally in PA/HA.
• Define HA precisely; prove numerical existence, negative-premise extraction, and arithmetic negative translation. This should unlock the certificate and stability equivalences and I.6’s HA corollary, if their stated hypotheses survive formalization.
• Connect the checked SAT constructions and slowdown to actual machines, including verification, interpretation, and proof-checking overhead.
• Attempt the oracle construction only after securing uniform parameterized PA theorems. Syntactic diagonalization in a conservative language naming primitive-recursive functions, followed by proof-preserving elimination, seems a more controlled route than assuming a general recursion theorem preserves primitive-recursive membership. Then prove equality transport by induction on encoded computations.

These routes do not guarantee that the oracle theorem or ordinary-SAT questions will close.

VERIFICATION

The project builds with Lean 4.34.0, Foundation commit 1fb01b72de546e1b50821fd05b1314a8d958583f, and pinned Mathlib/transitive dependencies. The recorded check succeeded on 8 October 2026. The 124 named declarations use only propext, Classical.choice, and Quot.sound transitively: no added axioms, sorry/admit, or native-computation proof shortcuts. These metatheoretic axioms are not object-language HA reasoning. Run ./scripts/check.sh to reproduce the build and audit.


INLINE PROJECT FILES

The following are the exact checked sources and build files. File headings give paths relative to the PNP project root. PNP/AxiomAudit.lean is generated by scripts/generate_audit.py, so its repetitive contents are omitted; scripts/check.sh regenerates it before building. The detailed proof-status ledger and verification hashes follow the executable sources. No local filesystem access from this chat is assumed.


## File: lean-toolchain

```text
leanprover/lean4:v4.34.0
```


## File: lakefile.toml

```toml
name = "PNP"
version = "0.1.0"
defaultTargets = ["PNP"]

[leanOptions]
autoImplicit = false

[[lean_lib]]
name = "PNP"
globs = ["PNP", "PNP.+"]

[[require]]
name = "Foundation"
git = "https://github.com/FormalizedFormalLogic/Foundation.git"
rev = "1fb01b72de546e1b50821fd05b1314a8d958583f"
```


## File: lake-manifest.json

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages":
 [{"url": "https://github.com/FormalizedFormalLogic/Foundation.git",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "1fb01b72de546e1b50821fd05b1314a8d958583f",
   "name": "Foundation",
   "manifestFile": "lake-manifest.json",
   "inputRev": "1fb01b72de546e1b50821fd05b1314a8d958583f",
   "inherited": false,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/FormalizedFormalLogic/forgive",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "727e3a364c4228cf493761b64fcefc81e9933601",
   "name": "Forgive",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.34.0",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover/doc-gen4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover",
   "rev": "a6521b2d0c93dcdf2d640089f95548df5dd8bf46",
   "name": "«doc-gen4»",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.34.0",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/mathlib4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "5ed2965256430c3649e86755f9576b54eca72435",
   "name": "mathlib",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.34.0",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover/lean4-cli",
   "type": "git",
   "subDir": null,
   "scope": "leanprover",
   "rev": "e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204",
   "name": "Cli",
   "manifestFile": "lake-manifest.json",
   "inputRev": "v4.34.0",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover/leansqlite",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "f9cdb9eacb5c8b8ecc02ee9fd9e568d7d28c1416",
   "name": "leansqlite",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/fgdorais/lean4-unicode-basic",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "0e569d08b6443ce0908d356884c765397253e2f0",
   "name": "UnicodeBasic",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/dupuisf/BibtexQuery",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "4d8616fd4870d0a3453d845770833eac7951fe1c",
   "name": "BibtexQuery",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/acmepjz/md4lean",
   "type": "git",
   "subDir": null,
   "scope": "",
   "rev": "31907cc18f48a95384f99cee5582c00fb39e0f67",
   "name": "MD4Lean",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/plausible",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "118aa17ee84656b8bd727fef7c458ee8c833385c",
   "name": "plausible",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/LeanSearchClient",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "ddf04cf3949fa556442341e87d47f9f6e6074707",
   "name": "LeanSearchClient",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/import-graph",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "e928b72544873815af278d38681b31c0293588e3",
   "name": "importGraph",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/ProofWidgets4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "106ff4fafc74ef4ac99d81dbf3ab399118f497a5",
   "name": "proofwidgets",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.lean"},
  {"url": "https://github.com/leanprover-community/aesop",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "355695d523e41d0554926416cba2a2b3544fbbc9",
   "name": "aesop",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/quote4",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259",
   "name": "Qq",
   "manifestFile": "lake-manifest.json",
   "inputRev": "master",
   "inherited": true,
   "configFile": "lakefile.toml"},
  {"url": "https://github.com/leanprover-community/batteries",
   "type": "git",
   "subDir": null,
   "scope": "leanprover-community",
   "rev": "f2effa3d803fda822b1f97b806c47cf2adfbcbc2",
   "name": "batteries",
   "manifestFile": "lake-manifest.json",
   "inputRev": "main",
   "inherited": true,
   "configFile": "lakefile.toml"}],
 "name": "PNP",
 "lakeDir": ".lake",
 "fixedToolchain": false}
```


## File: PNP.lean

```lean
import PNP.ObjectLogic
import PNP.NegativeTranslation
import PNP.Certificates
import PNP.Incompleteness
import PNP.FiniteSearch
import PNP.OracleTrigger
import PNP.Challenge
```


## File: PNP/Certificates.lean

```lean
import PNP.ObjectLogic

/-!
# Dependency-explicit certificate consequences

The statements here operate on Foundation's object-level intuitionistic
sentences and proof objects. The numerical existence and PA/HA conservation
hypotheses are deliberately explicit: this file does not prove them, and
must never be counted as completing I.2, I.3, I.4, or R01 for arithmetic.
-/
namespace PNP.Certificates
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open PNP.ObjectLogic

variable {L : Language}

/-- Provability in a fixed actual intuitionistic first-order theory. -/
def Prov (T : Theoryᵢ L) (p : Sentenceᵢ L) : Prop := Nonempty (T.Proof p)

/-- The dependency graph of I.4: extraction, inclusion in the classical
system, fixed-certificate conservation, and existential introduction. The
parameter `P` is an arbitrary predicate on encoded sentences, not a PA
proof predicate until explicitly instantiated. Its arguments are never Lean `Prop`.
For PA/HA these four premises require separate arithmetic proofs. -/
theorem certificate_iff
    (H : Theoryᵢ L) (P : Sentenceᵢ L → Prop)
    (E : Sentenceᵢ L) (C : Nat → Sentenceᵢ L)
    (existence : Prov H E → ∃ w, Prov H (C w))
    (inclusion : ∀ w, Prov H (C w) → P (C w))
    (conservation : ∀ w, P (C w) → Prov H (C w))
    (introduction : ∀ w, Prov H (C w) → Prov H E) :
    Prov H E ↔ ∃ w, P (C w) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := existence h
    exact ⟨w, inclusion w hw⟩
  · rintro ⟨w, hw⟩
    exact introduction w (conservation w hw)

/-- The weaker dichotomy is classical META-level reasoning. -/
theorem certificate_dichotomy
    (H : Theoryᵢ L) (P : Sentenceᵢ L → Prop)
    (E : Sentenceᵢ L) (C : Nat → Sentenceᵢ L)
    (introCertificate : (∃ w, P (C w)) → Prov H E) :
    Prov H E ∨ ∀ w, ¬ P (C w) := by
  classical
  by_cases h : ∃ w, P (C w)
  · exact Or.inl (introCertificate h)
  · exact Or.inr (fun w hw => h ⟨w, hw⟩)

/-- Given a numerical extraction rule and inclusion into PA, lack of every
named certificate rules out a constructive existential proof. -/
theorem no_existential_proof
    (H : Theoryᵢ L) (P : Sentenceᵢ L → Prop)
    (E : Sentenceᵢ L) (C : Nat → Sentenceᵢ L)
    (existence : Prov H E → ∃ w, Prov H (C w))
    (inclusion : ∀ w, Prov H (C w) → P (C w))
    (none : ∀ w, ¬ P (C w)) : ¬ Prov H E := by
  intro h
  obtain ⟨w, hw⟩ := existence h
  exact none w (inclusion w hw)

/-- A negative answer to Q1 also yields a negative answer to Q2 once the
negative-translation conclusion has been provided. -/
theorem no_stability_from_no_certificate [L.DecidableEq]
    (H : Theoryᵢ L) (E : Sentenceᵢ L)
    (negativeTranslation : Prov H (∼∼E))
    (noProof : ¬ Prov H E) : ¬ Prov H (∼∼E 🡒 E) :=
  PNP.ObjectLogic.not_stable negativeTranslation noProof

end PNP.Certificates
```


## File: PNP/Challenge.lean

```lean
import Std

/-!
# What a no-counterexample guarantee does and does not assert

A concrete one-query controller verifies the distinction following equation
(5) in the source thread. This is NOT a formalization of Kreisel's theorem:
no PA proof transformer or System T interpretation is claimed here.
-/
namespace PNP.Challenge

/-- Zero is globally correct. Candidate one fails exactly at input zero. -/
def check (w x : Nat) : Bool := (w == 0) || (x != 0)

/-- An executable controller making one query, at candidate one. -/
def controller (g : Nat → Nat) : Nat := if g 1 = 0 then 0 else 1

/-- Every total challenger loses its selected test. -/
theorem defeats_every_challenger (g : Nat → Nat) :
    check (controller g) (g (controller g)) = true := by
  by_cases h : g 1 = 0
  · simp [controller, h, check]
  · simp [controller, h, check]

/-- The output against a challenger need not be globally correct. -/
theorem challenged_success_is_not_global :
    ∃ g : Nat → Nat,
      check (controller g) (g (controller g)) = true ∧
      check (controller g) 0 = false := by
  refine ⟨fun _ => 1, defeats_every_challenger _, ?_⟩
  decide

/-- A globally correct candidate prevents a total counterexample selector
from satisfying its specification. Totality alone is insufficient: the
selector must actually provide a failed check for EVERY candidate. -/
theorem no_total_counterexample_selector :
    ¬ ∃ g : Nat → Nat, ∀ w, check w (g w) = false := by
  rintro ⟨g, h⟩
  have hz := h 0
  simp [check] at hz

/-- The same obstruction for an arbitrary specification. -/
theorem certificate_excludes_total_refuter (R : Nat → Nat → Prop)
    (certificate : ∃ w, ∀ x, R w x) :
    ¬ ∃ g : Nat → Nat, ∀ w, ¬ R w (g w) := by
  rintro ⟨g, hg⟩
  obtain ⟨w, hw⟩ := certificate
  exact hg w (hw (g w))

end PNP.Challenge
```


## File: PNP/FiniteSearch.lean

```lean
import Std

/-!
# Concrete finite SAT search

This file proves the algorithmic core of I.7 and the timeout corollary of I.9.
The syntax and assignments are concrete and the search functions are executable.
It does not identify Lean proofs with PA proofs, nor claim a machine cost bound.
-/

namespace PNP.FiniteSearch

variable {n : Nat}

/-- Formulas with exactly `n` available variable names. -/
inductive Formula (n : Nat) where
  | var : Fin n → Formula n
  | falsum : Formula n
  | conj : Formula n → Formula n → Formula n
  | neg : Formula n → Formula n
  deriving DecidableEq, Repr

abbrev Assignment (n : Nat) := Fin n → Bool

def extend (b : Bool) (a : Assignment n) : Assignment (n + 1) :=
  Fin.cases b a

def Formula.eval : Formula n → Assignment n → Bool
  | .var i, a => a i
  | .falsum, _ => false
  | .conj f g, a => f.eval a && g.eval a
  | .neg f, a => !f.eval a

/-- Substitute for variable zero and shift the other variable names down. -/
def Formula.restrict (f : Formula (n + 1)) (b : Bool) : Formula n :=
  match f with
  | .var i => Fin.cases (if b then .neg .falsum else .falsum) .var i
  | .falsum => .falsum
  | .conj f g => .conj (f.restrict b) (g.restrict b)
  | .neg f => .neg (f.restrict b)

@[simp] theorem Formula.eval_restrict (f : Formula (n + 1))
    (b : Bool) (a : Assignment n) :
    (f.restrict b).eval a = f.eval (extend b a) := by
  induction f with
  | var i =>
      refine Fin.cases ?_ (fun i => ?_) i
      · cases b <;> rfl
      · rfl
  | falsum => rfl
  | conj f g ihf ihg => simp [restrict, eval, ihf, ihg]
  | neg f ih => simp [restrict, eval, ih]

def Satisfiable (f : Formula n) : Prop := ∃ a, f.eval a = true

theorem satisfiable_restrict_iff (f : Formula (n + 1)) :
    Satisfiable f ↔ Satisfiable (f.restrict false) ∨
      Satisfiable (f.restrict true) := by
  constructor
  · rintro ⟨a, ha⟩
    have hext : extend (a 0) (fun i => a i.succ) = a := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    have heval : (f.restrict (a 0)).eval (fun i => a i.succ) = true := by
      rw [Formula.eval_restrict, hext]
      exact ha
    cases h : a 0 with
    | false =>
        left
        refine ⟨fun i => a i.succ, ?_⟩
        simpa only [h] using heval
    | true =>
        right
        refine ⟨fun i => a i.succ, ?_⟩
        simpa only [h] using heval
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨extend false a, by simpa using ha⟩
    · exact ⟨extend true a, by simpa using ha⟩

/-- An executable exhaustive decision procedure, used for the specification. -/
def sat : {n : Nat} → Formula n → Bool
  | 0, f => f.eval Fin.elim0
  | _n + 1, f => sat (f.restrict false) || sat (f.restrict true)

theorem sat_iff_satisfiable (f : Formula n) :
    sat f = true ↔ Satisfiable f := by
  induction n with
  | zero =>
      constructor
      · exact fun h => ⟨Fin.elim0, h⟩
      · rintro ⟨a, ha⟩
        have h : a = Fin.elim0 := by
          funext i
          exact Fin.elim0 i
        simpa [sat, h] using ha
  | succ n ih =>
      simp only [sat, Bool.or_eq_true, ih, satisfiable_restrict_iff]

/-- A candidate decision oracle. No correctness is built into this type. -/
abbrev Candidate := (n : Nat) → Formula n → Bool

def Correct (d : Candidate) : Prop := ∀ n (f : Formula n), d n f = sat f

/-- Search-to-decision reduction. The zero variable is tested with `false`;
if that branch is rejected, the algorithm follows the `true` branch. -/
def extract (d : Candidate) : {n : Nat} → Formula n → Assignment n
  | 0, _ => Fin.elim0
  | n + 1, f =>
      if d n (f.restrict false) then
        extend false (extract d (f.restrict false))
      else
        extend true (extract d (f.restrict true))

theorem extract_complete (d : Candidate) (hd : Correct d)
    (f : Formula n) (hf : sat f = true) :
    f.eval (extract d f) = true := by
  induction n with
  | zero => exact hf
  | succ n ih =>
      by_cases h : d n (f.restrict false) = true
      · simp only [extract, h, ↓reduceIte]
        rw [← Formula.eval_restrict]
        exact ih _ (by rwa [← hd n _])
      · have hfalse : sat (f.restrict false) = false := by
          cases hb : sat (f.restrict false) with
          | false => rfl
          | true => exact False.elim (h (by rw [hd, hb]))
        have htrue : sat (f.restrict true) = true := by
          simpa [sat, hfalse] using hf
        simp only [extract, h, Bool.false_eq_true, ite_false]
        rw [← Formula.eval_restrict]
        exact ih _ htrue

/-- Every proposal is checked against the original formula. -/
def combine (ds : List Candidate) (f : Formula n) : Bool :=
  ds.any (fun d => f.eval (extract d f))

theorem combine_sound (ds : List Candidate) (f : Formula n)
    (h : combine ds f = true) : Satisfiable f := by
  simp only [combine, List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  exact ⟨extract d f, hd⟩

theorem combine_complete (ds : List Candidate)
    (hgood : ∃ d ∈ ds, Correct d) (f : Formula n)
    (hf : sat f = true) : combine ds f = true := by
  obtain ⟨d, hmem, hd⟩ := hgood
  exact List.any_eq_true.mpr ⟨d, hmem, extract_complete d hd f hf⟩

/-- The finite list need only contain a correct member. Verification prevents
arbitrarily bad members from causing false positives. -/
theorem combine_correct (ds : List Candidate)
    (hgood : ∃ d ∈ ds, Correct d) (f : Formula n) :
    combine ds f = sat f := by
  cases h : sat f with
  | false =>
      cases hc : combine ds f with
      | false => rfl
      | true =>
          have ht := (sat_iff_satisfiable f).mpr (combine_sound ds f hc)
          simp [h] at ht
  | true => exact combine_complete ds hgood f h

/-- A fixed finite list may be combined into one named candidate. -/
def combinedCandidate (ds : List Candidate) : Candidate := fun _ f => combine ds f

theorem combinedCandidate_correct (ds : List Candidate)
    (hgood : ∃ d ∈ ds, Correct d) : Correct (combinedCandidate ds) :=
  fun _ f => combine_correct ds hgood f

/-! ## Structural query costs for finite candidate combination

Variables have weight two, so replacing a variable by `neg falsum` never
increases the measure. These costs count abstract operations/query charges;
they are not a theorem about a particular Turing-machine implementation.
-/

def Formula.mass : Formula n → Nat
  | .var _ => 2
  | .falsum => 1
  | .conj f g => 1 + f.mass + g.mass
  | .neg f => 1 + f.mass

theorem Formula.restrict_mass_le (f : Formula (n + 1)) (b : Bool) :
    (f.restrict b).mass ≤ f.mass := by
  induction f with
  | var i =>
      refine Fin.cases ?_ (fun i => ?_) i
      · cases b <;> simp [restrict, mass]
      · exact Nat.le_refl 2
  | falsum => exact Nat.le_refl 1
  | conj f g ihf ihg => simp only [restrict, mass]; omega
  | neg f ih => simp only [restrict, mass]; omega

abbrev Query := Sigma Formula

/-- Exactly the oracle queries made by `extract`, in execution order. -/
def queryTrace (d : Candidate) : {n : Nat} → Formula n → List Query
  | 0, _ => []
  | n + 1, f =>
      ⟨n, f.restrict false⟩ ::
        (if d n (f.restrict false) then queryTrace d (f.restrict false)
         else queryTrace d (f.restrict true))

theorem queryTrace_length (d : Candidate) (f : Formula n) :
    (queryTrace d f).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [queryTrace, List.length_cons]
      split <;> simp only [ih]

theorem queryTrace_mass_le (d : Candidate) (f : Formula n) :
    ∀ q ∈ queryTrace d f, q.2.mass ≤ f.mass := by
  induction n with
  | zero => simp [queryTrace]
  | succ n ih =>
      intro q hq
      simp only [queryTrace, List.mem_cons] at hq
      rcases hq with heq | htail
      · subst q
        exact Formula.restrict_mass_le f false
      · split at htail
        · exact Nat.le_trans (ih _ q htail) (Formula.restrict_mass_le f false)
        · exact Nat.le_trans (ih _ q htail) (Formula.restrict_mass_le f true)

theorem sum_cost_le_length_mul {α : Type} (xs : List α) (cost : α → Nat)
    (bound : Nat) (h : ∀ x ∈ xs, cost x ≤ bound) :
    (xs.map cost).sum ≤ xs.length * bound := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      omega

/-- A polynomial bound on individual query charges gives an explicit bound
on the sum of the actual query charges made by the self-reduction. -/
theorem queryTrace_cost_bound (d : Candidate) (cost : Query → Nat)
    (c k : Nat) (hcost : ∀ q, cost q ≤ c * (q.2.mass + 1) ^ k)
    (f : Formula n) :
    ((queryTrace d f).map cost).sum ≤ n * (c * (f.mass + 1) ^ k) := by
  calc
    _ ≤ (queryTrace d f).length * (c * (f.mass + 1) ^ k) := by
      apply sum_cost_le_length_mul
      intro q hq
      exact Nat.le_trans (hcost q) (Nat.mul_le_mul_left c
        (Nat.pow_le_pow_left (by have := queryTrace_mass_le d f q hq; omega) k))
    _ = _ := by rw [queryTrace_length]

/-- Coefficient and exponent of an explicit polynomial bound. -/
abbrev Budget := Nat × Nat

def budgetSum : List Budget → Nat → Nat
  | [], _ => 0
  | (c, k) :: bs, s => c * (s + 1) ^ k + budgetSum bs s

def budgetCoefficient : List Budget → Nat
  | [] => 0
  | (c, _) :: bs => c + budgetCoefficient bs

def budgetExponent : List Budget → Nat
  | [] => 0
  | (_, k) :: bs => max k (budgetExponent bs)

/-- Finite sums of explicit polynomial clocks have an explicit polynomial
clock: sum the coefficients and take the maximum of the exponents. -/
theorem budgetSum_bound (bs : List Budget) (s : Nat) :
    budgetSum bs s ≤ budgetCoefficient bs * (s + 1) ^ budgetExponent bs := by
  induction bs with
  | nil => simp [budgetSum, budgetCoefficient]
  | cons b bs ih =>
      obtain ⟨c, k⟩ := b
      simp only [budgetSum, budgetCoefficient, budgetExponent]
      have hhead : c * (s + 1) ^ k ≤ c * (s + 1) ^ max k (budgetExponent bs) :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_right (by omega) (Nat.le_max_left ..))
      have htail : budgetSum bs s ≤
          budgetCoefficient bs * (s + 1) ^ max k (budgetExponent bs) :=
        Nat.le_trans ih (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (Nat.le_max_right ..)))
      rw [Nat.add_mul]
      exact Nat.add_le_add hhead htail

/-- Incorporating the at-most-`n` calls per candidate costs one further
polynomial degree when the input size parameter `s` includes those variables. -/
theorem finite_query_budget_bound (bs : List Budget) (n s : Nat) (hn : n ≤ s + 1) :
    n * budgetSum bs s ≤
      budgetCoefficient bs * (s + 1) ^ (budgetExponent bs + 1) := by
  calc
    n * budgetSum bs s ≤ (s + 1) *
        (budgetCoefficient bs * (s + 1) ^ budgetExponent bs) :=
      Nat.mul_le_mul hn (budgetSum_bound bs s)
    _ = _ := by simp only [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

/-- An explicit interface for polynomial query charges. `charge` is not
identified with machine execution time by this structure. -/
structure ChargedCandidate where
  decide : Candidate
  charge : Query → Nat
  coefficient : Nat
  exponent : Nat
  charge_bound : ∀ q, charge q ≤ coefficient * (q.2.mass + 1) ^ exponent

def ChargedCandidate.budget (c : ChargedCandidate) : Budget :=
  (c.coefficient, c.exponent)

def totalQueryCharge (cs : List ChargedCandidate) (f : Formula n) : Nat :=
  (cs.map (fun c => ((queryTrace c.decide f).map c.charge).sum)).sum

theorem totalQueryCharge_bound (cs : List ChargedCandidate) (f : Formula n) :
    totalQueryCharge cs f ≤ n * budgetSum (cs.map ChargedCandidate.budget) f.mass := by
  induction cs with
  | nil => simp [totalQueryCharge, budgetSum]
  | cons c cs ih =>
      have hc := queryTrace_cost_bound c.decide c.charge c.coefficient c.exponent
        c.charge_bound f
      simp only [totalQueryCharge, List.map_cons, List.sum_cons] at ih ⊢
      simp only [ChargedCandidate.budget, budgetSum, Nat.mul_add]
      exact Nat.add_le_add hc ih

/-- All query charges for a fixed finite list are polynomial in the concrete
structural input measure `n + f.mass`; the coefficient and exponent are given.
Formula manipulation and machine interpreter costs remain separate. -/
theorem totalQueryCharge_polynomial (cs : List ChargedCandidate) (f : Formula n) :
    totalQueryCharge cs f ≤
      budgetCoefficient (cs.map ChargedCandidate.budget) *
        (n + f.mass + 1) ^ (budgetExponent (cs.map ChargedCandidate.budget) + 1) := by
  let bs := cs.map ChargedCandidate.budget
  have hpow : (f.mass + 1) ^ budgetExponent bs ≤
      (n + f.mass + 1) ^ budgetExponent bs := Nat.pow_le_pow_left (by omega) _
  calc
    _ ≤ n * budgetSum bs f.mass := totalQueryCharge_bound cs f
    _ ≤ n * (budgetCoefficient bs * (f.mass + 1) ^ budgetExponent bs) :=
      Nat.mul_le_mul_left n (budgetSum_bound bs f.mass)
    _ ≤ (n + f.mass + 1) *
        (budgetCoefficient bs * (n + f.mass + 1) ^ budgetExponent bs) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hpow)
    _ = _ := by simp only [bs, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm]

/-! ## Bounded search and timeout correctness -/

/-- Search the explicit list of codes 0, ..., `fuel - 1` and retain the first
successful one. The result is executable for every Boolean checker. -/
def firstCode (check : Nat → Bool) (fuel : Nat) : Option Nat :=
  (List.range fuel).find? check

theorem firstCode_sound {check : Nat → Bool} {fuel p : Nat}
    (h : firstCode check fuel = some p) : p < fuel ∧ check p = true := by
  have hm := List.mem_of_find?_eq_some h
  have hc := List.find?_some h
  exact ⟨List.mem_range.mp hm, hc⟩

theorem firstCode_complete {check : Nat → Bool} {fuel p : Nat}
    (hp : p < fuel) (hc : check p = true) :
    ∃ q, firstCode check fuel = some q := by
  cases h : firstCode check fuel with
  | some q => exact ⟨q, rfl⟩
  | none =>
      have hnone := List.find?_eq_none.mp h
      have := hnone p (List.mem_range.mpr hp)
      simp [hc] at this

/-- If the checker recognizes a certificate code, bounded search will find a
certificate with sufficient fuel; the checker need not be SAT-specific. -/
theorem certificate_search_terminates (check : Nat → Bool)
    (h : ∃ p, check p = true) :
    ∃ fuel q, firstCode check fuel = some q ∧ check q = true := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := firstCode_complete (fuel := p + 1) (by omega) hp
  exact ⟨p + 1, q, hq, (firstCode_sound hq).2⟩

theorem firstCode_eq_some_iff (check : Nat → Bool) (fuel p : Nat) :
    firstCode check fuel = some p ↔
      p < fuel ∧ check p = true ∧ ∀ q < p, check q = false := by
  rw [firstCode, List.find?_eq_some_iff_getElem]
  simp only [List.length_range, List.getElem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · rintro ⟨hp, i, hi, heq, hmin⟩
    subst i
    exact ⟨hi, hp, hmin⟩
  · rintro ⟨hlt, hp, hmin⟩
    exact ⟨hp, p, hlt, rfl, hmin⟩

/-- A candidate stream can contain arbitrary wrong proposals, `none`, or a
genuine satisfying assignment at each observed time. -/
abbrev SearchStream := (n : Nat) → Formula n → Nat → Option (Assignment n)

def verifiedAt (s : SearchStream) (f : Formula n) (t : Nat) : Bool :=
  match s n f t with
  | none => false
  | some a => f.eval a

theorem verifiedAt_sound (s : SearchStream) (f : Formula n) (t : Nat)
    (h : verifiedAt s f t = true) : Satisfiable f := by
  unfold verifiedAt at h
  cases hs : s n f t with
  | none => simp [hs] at h
  | some a => exact ⟨a, by simpa [hs] using h⟩

/-- Look at times `0,...,limit-1`; rejecting at the limit is now explicit. -/
def timeout (s : SearchStream) (limit : Nat) (f : Formula n) : Bool :=
  (List.range limit).any (verifiedAt s f)

theorem timeout_sound (s : SearchStream) (limit : Nat) (f : Formula n)
    (h : timeout s limit f = true) : Satisfiable f := by
  obtain ⟨t, _, ht⟩ := List.any_eq_true.mp h
  exact verifiedAt_sound s f t ht

theorem timeout_correct (s : SearchStream) (limit : Nat) (f : Formula n)
    (hlimit : Satisfiable f → ∃ t < limit, verifiedAt s f t = true) :
    timeout s limit f = sat f := by
  cases h : sat f with
  | false =>
      cases ht : timeout s limit f with
      | false => rfl
      | true =>
          have := (sat_iff_satisfiable f).mpr (timeout_sound s limit f ht)
          simp [h] at this
  | true =>
      obtain ⟨t, hlt, ht⟩ := hlimit ((sat_iff_satisfiable f).mp h)
      exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr hlt, ht⟩

/-- On an unsatisfiable input, verification cannot succeed at any time. -/
theorem no_verified_time_of_unsatisfiable (s : SearchStream) (f : Formula n)
    (h : ¬ Satisfiable f) : ∀ t, verifiedAt s f t = false := by
  intro t
  cases ht : verifiedAt s f t with
  | false => rfl
  | true => exact False.elim (h (verifiedAt_sound s f t ht))

/-! ## An explicit finite dovetail schedule

The family parameter is a bounded simulator interface, not an assertion that
an arbitrary Lean function is a computable universal machine. Instantiating it
with an encoded machine interpreter remains a separate obligation.
-/

def dovetail (family : Nat → SearchStream) (stage : Nat) (f : Formula n) : Bool :=
  (List.range stage).any (fun p => timeout (family p) stage f)

theorem dovetail_sound (family : Nat → SearchStream) (stage : Nat)
    (f : Formula n) (h : dovetail family stage f = true) : Satisfiable f := by
  obtain ⟨p, _, hp⟩ := List.any_eq_true.mp h
  exact timeout_sound (family p) stage f hp

theorem dovetail_complete (family : Nat → SearchStream)
    (p t stage : Nat) (f : Formula n) (hp : p < stage) (ht : t < stage)
    (h : verifiedAt (family p) f t = true) : dovetail family stage f = true := by
  apply List.any_eq_true.mpr
  refine ⟨p, List.mem_range.mpr hp, ?_⟩
  exact List.any_eq_true.mpr ⟨t, List.mem_range.mpr ht, h⟩

theorem dovetail_eventually_finds (family : Nat → SearchStream)
    (f : Formula n) (h : ∃ p t, verifiedAt (family p) f t = true) :
    ∃ stage, dovetail family stage f = true := by
  obtain ⟨p, t, h⟩ := h
  exact ⟨p + t + 1, dovetail_complete family p t (p + t + 1) f
    (by omega) (by omega) h⟩

/-! ## The numerical slowdown underlying I.10

`slowTime` is a numerical running-time *model*: it includes the deliberate delay
but does not yet include the cost of checking proofs or a concrete machine.
The proofs below isolate exactly the growth argument required by I.10, without
assuming PA syntax, soundness, or incompleteness as axioms.
-/

def slowTime (check : Nat → Bool) (n : Nat) : Nat :=
  match firstCode check (n + 1) with
  | none => 1
  | some p => (n + 2) ^ (p + 1)

def LeastHit (check : Nat → Bool) (p : Nat) : Prop :=
  check p = true ∧ ∀ q < p, check q = false

theorem exists_least_hit (check : Nat → Bool) (h : ∃ p, check p = true) :
    ∃ p, LeastHit check p := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, hp⟩ := firstCode_complete (fuel := q + 1) (by omega) hq
  exact ⟨p, ((firstCode_eq_some_iff check (q + 1) p).mp hp).2⟩

theorem slowTime_after_hit (check : Nat → Bool) (p n : Nat)
    (h : LeastHit check p) (hp : p ≤ n) :
    slowTime check n = (n + 2) ^ (p + 1) := by
  have hfind := (firstCode_eq_some_iff check (n + 1) p).mpr ⟨by omega, h⟩
  simp [slowTime, hfind]

theorem slowTime_before_hit (check : Nat → Bool) (p n : Nat)
    (h : LeastHit check p) (hp : n < p) : slowTime check n = 1 := by
  have hfind : firstCode check (n + 1) = none := by
    apply List.find?_eq_none.mpr
    intro q hq
    have hlt : q < p := by have := List.mem_range.mp hq; omega
    simp [h.2 q hlt]
  simp [slowTime, hfind]

theorem slowTime_without_hit (check : Nat → Bool)
    (h : ∀ p, check p = false) (n : Nat) : slowTime check n = 1 := by
  have hfind : firstCode check (n + 1) = none := by
    apply List.find?_eq_none.mpr
    intro q _
    simp [h q]
  simp [slowTime, hfind]

/-- Classical cases give some polynomial for each checker, even though the
proof need not select which case holds or expose a least hit. -/
theorem slowTime_has_polynomial (check : Nat → Bool) :
    ∃ c k : Nat, ∀ n, slowTime check n ≤ c * (n + 1) ^ k := by
  classical
  by_cases h : ∃ p, check p = true
  · obtain ⟨p, hp⟩ := exists_least_hit check h
    refine ⟨2 ^ (p + 1), p + 1, ?_⟩
    intro n
    have hpos : 0 < 2 ^ (p + 1) * (n + 1) ^ (p + 1) :=
      Nat.mul_pos (Nat.pow_pos_iff.mpr (Or.inl (by omega)))
        (Nat.pow_pos_iff.mpr (Or.inl (by omega)))
    by_cases hn : p ≤ n
    · rw [slowTime_after_hit check p n hp hn]
      calc
        (n + 2) ^ (p + 1) ≤ (2 * (n + 1)) ^ (p + 1) :=
          Nat.pow_le_pow_left (by omega) _
        _ = _ := Nat.mul_pow _ _ _
    · rw [slowTime_before_hit check p n hp (by omega)]
      omega
  · refine ⟨1, 0, ?_⟩
    intro n
    have hfalse : ∀ p, check p = false := by
      intro p
      cases hp : check p with
      | false => rfl
      | true => exact False.elim (h ⟨p, hp⟩)
    simp [slowTime_without_hit check hfalse n]

/-- A fixed exponent rules out every least hit at or above that exponent.
The coefficient cannot absorb a strictly greater exponent. -/
theorem polynomial_bound_forces_small_hit (check : Nat → Bool) (c k p : Nat)
    (hbound : ∀ n, slowTime check n ≤ c * (n + 1) ^ k)
    (hp : LeastHit check p) : p < k := by
  by_cases hnot : p < k
  · exact hnot
  have hkp : k ≤ p := by omega
  let n := c + p + 1
  have hpn : p ≤ n := by dsimp [n]; omega
  have hcn : c < n + 1 := by dsimp [n]; omega
  have hpos : 0 < (n + 1) ^ k := Nat.pow_pos_iff.mpr (Or.inl (by omega))
  have hstrict : c * (n + 1) ^ k < (n + 2) ^ (p + 1) := by
    calc
      c * (n + 1) ^ k < (n + 1) * (n + 1) ^ k :=
        Nat.mul_lt_mul_of_pos_right hcn hpos
      _ = (n + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n + 2) ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb := hbound n
  rw [slowTime_after_hit check p n hp hpn] at hb
  omega

/-- The exact finite-check consequence used to derive consistency from a
particular polynomial certificate in the informal argument. -/
theorem polynomial_bound_and_finite_checks_exclude_all_hits
    (check : Nat → Bool) (c k : Nat)
    (hbound : ∀ n, slowTime check n ≤ c * (n + 1) ^ k)
    (hsmall : ∀ p < k, check p = false) : ∀ p, check p = false := by
  intro p
  cases hp : check p with
  | false => rfl
  | true =>
      obtain ⟨q, hq⟩ := exists_least_hit check ⟨p, hp⟩
      have hlt := polynomial_bound_forces_small_hit check c k q hbound hq
      have := hsmall q hlt
      rw [hq.1] at this
      contradiction

/-! Executable smoke examples: combine a wrong oracle with exhaustive SAT. -/

def goodCandidate : Candidate := fun _ f => sat f
def badCandidate : Candidate := fun _ _ => false

theorem goodCandidate_correct : Correct goodCandidate := fun _ _ => rfl

def exampleSAT : Formula 2 := .conj (.var 0) (.neg (.var 1))
def exampleUNSAT : Formula 1 := .conj (.var 0) (.neg (.var 0))

example : combine [badCandidate, goodCandidate] exampleSAT = true := by decide
example : combine [badCandidate, goodCandidate] exampleUNSAT = false := by decide
example : firstCode (fun p => p == 7) 8 = some 7 := by decide

end PNP.FiniteSearch
```


## File: PNP/Incompleteness.lean

```lean
import Foundation.FirstOrder.Incompleteness.Second

/-!
The thread's consistency-based counterexample (I.6), in Foundation's actual
arithmetic syntax.  Zero asks for consistency; a successor asks for a proof of
contradiction with that predecessor code.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace PNP.Incompleteness

noncomputable def counterexample : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “x. (x = 0 → !Peano.consistent) ∧
    ∀ p, x = p + 1 → !(proof Peano).pi p !!(⌜(⊥ : ArithmeticSentence)⌝)”

noncomputable def instanceAt (n : ℕ) : ArithmeticSentence :=
  counterexample.val/[n]

noncomputable def existential : ArithmeticSentence := ∃¹ counterexample.val

lemma counterexample_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    counterexample.val.Evalb ![x] ↔
      (x = 0 → Peano.Consistent V) ∧
      ∀ p : V, x = p + 1 → Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [counterexample]

lemma counterexample_pi_one :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 counterexample.val := by simp

lemma existential_sigma_two :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 2 existential := by
  simpa [existential] using counterexample_pi_one.strict_mono 𝚺 (by decide : 1 < 2)

/-- PA classically proves that a witness exists. -/
theorem existential_provable : Peano ⊢ existential := by
  apply complete.{0} Peano _
  intro V _ _
  have h : ∃ x : V, (x = 0 → Peano.Consistent V) ∧
      ∀ p : V, x = p + 1 → Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
    classical
    by_cases hc : Peano.Consistent V
    · refine ⟨0, fun _ => hc, ?_⟩
      intro p hp
      have hp' : 0 < p + 1 := lt_of_le_of_lt (Arithmetic.zero_le p) (lt_add_one p)
      exact False.elim ((ne_of_gt hp') hp.symm)
    · change ¬ ¬ ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) at hc
      obtain ⟨p, hp⟩ := Classical.not_not.mp hc
      refine ⟨p + 1, ?_, ?_⟩
      · intro hz
        have hp' : 0 < p + 1 := lt_of_le_of_lt (Arithmetic.zero_le p) (lt_add_one p)
        exact False.elim ((ne_of_gt hp') hz)
      · intro q heq
        have hpq : p = q := add_right_cancel heq
        simpa [← hpq] using hp
  simpa [existential, models_iff, counterexample_eval] using h

/-- The zero instance entails PA's own arithmetized consistency sentence. -/
theorem zero_implies_consistency : Peano ⊢ instanceAt 0 🡒 Peano.consistent.val := by
  apply complete.{0} Peano _
  intro V _ _
  simp [instanceAt, counterexample, models_iff, Semiformula.eval_substs]
  tauto

/-- The arithmetical statement that a particular code proves contradiction. -/
noncomputable def badProof (n : ℕ) : ArithmeticSentence :=
  (proof Peano).pi.val/[n, ⌜(⊥ : ArithmeticSentence)⌝]

lemma badProof_sigma_neg (n : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∼badProof n) := by
  simp [badProof]

/-- Under consistency, PA can refute every individual false proof-code claim. -/
theorem finite_proof_refutation [Entailment.Consistent Peano] (n : ℕ) :
    Peano ⊢ ∼badProof n := by
  apply sigma_one_completeness (badProof_sigma_neg n)
  have hc : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  have hn : ¬Proof Peano n (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) :=
    fun hn => hc ⟨n, hn⟩
  simpa [badProof, models_iff] using hn

lemma instanceAt_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : ℕ) :
    (instanceAt n).Evalb (M := V) ![] ↔
      (ORingStructure.numeral n = (0 : V) → Peano.Consistent V) ∧
      ∀ p : V, ORingStructure.numeral n = p + 1 →
        Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simpa [instanceAt, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
    Matrix.constant_eq_singleton] using
    counterexample_eval (ORingStructure.numeral n : V)

/-- In the standard model, the zero instance says exactly that PA is consistent. -/
lemma zero_instance_meaning :
    (instanceAt 0).Evalb (M := ℕ) ![] ↔ Peano.Consistent ℕ := by
  rw [instanceAt_eval]
  simp

/-- A successor instance names one concrete PA proof code for contradiction. -/
lemma successor_instance_meaning (n : ℕ) :
    (instanceAt (n + 1)).Evalb (M := ℕ) ![] ↔
      Proof Peano n (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) := by
  rw [instanceAt_eval]
  simp

lemma successor_implies_badProof (n : ℕ) :
    Peano ⊢ instanceAt (n + 1) 🡒 badProof n := by
  apply complete.{0} Peano _
  intro V _ _
  have himp : (instanceAt (n + 1)).Evalb (M := V) ![] →
      (badProof n).Evalb (M := V) ![] := by
    rw [instanceAt_eval]
    intro h
    have hp := h.2 (ORingStructure.numeral n) (by simp [numeral_eq_natCast])
    simpa [badProof] using hp
  simpa [models_iff] using himp

/-- No numeral instance has a PA proof, assuming consistency of PA. -/
theorem no_provable_instance [Entailment.Consistent Peano] (n : ℕ) :
    Peano ⊬ instanceAt n := by
  intro hn
  cases n with
  | zero =>
    exact consistent_unprovable Peano (Entailment.mdp zero_implies_consistency hn)
  | succ n =>
    have hb := Entailment.mdp (successor_implies_badProof n) hn
    exact Entailment.Consistent.not_bot (Entailment.neg_mdp (finite_proof_refutation n) hb)

/-- A PA-provable existential sentence with no PA-provable numeral instance. -/
theorem classical_existence_without_certified_instance [Entailment.Consistent Peano] :
    (Peano ⊢ existential) ∧ ∀ n : ℕ, Peano ⊬ instanceAt n :=
  ⟨existential_provable, no_provable_instance⟩

end PNP.Incompleteness
```


## File: PNP/NegativeTranslation.lean

```lean
import Foundation.FirstOrder.LJ.GoedelGentzen

/-!
# Object-language quantifiers and negative translation

These elementary bridges are constructed as actual Foundation LJ derivations.
They supply logical ingredients of the thread's negative-translation arguments;
they do not assert the missing PA-to-HA arithmetic interpretation.
-/

namespace PNP.NegativeTranslation

open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.DecidableEq]

/-- Universal negation and negated existence are intuitionistically equivalent. -/
def forallNegIffNegExists (A : Semipropositionᵢ L 1) :
    InterDerivation L (∀¹ ∼A) (∼(∃¹ A)) := by
  constructor
  · apply positiveNeg
    apply negativeExists
    have d : ⦃Rewriting.free A⦄ + ⦃∼Rewriting.free A⦄ ⊢ᴸᴶ¹
        (⊥ : Propositionᵢ L) :=
      (eta (Rewriting.free A)).negativeNeg.weakeningRight
    have d' : ⦃Rewriting.free A⦄ + ⦃∀¹ Rewriting.shift (∼A)⦄ ⊢ᴸᴶ¹
        (⊥ : Propositionᵢ L) :=
      negativeForall (φ := Rewriting.shift (∼A)) (t := &0)
        (d.cast (by simp) (heq := rfl))
    exact d'.cast (by simp [add_comm]) (by simp)
  · apply positiveForall
    have d : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ (∃¹ Rewriting.shift A : Propositionᵢ L) :=
      positiveExists (φ := Rewriting.shift A) (t := &0)
        ((eta (Rewriting.free A)).cast (heq := by simp))
    exact d.contrapose.cast (by simp) (by simp)

/-- The existential negative translation is exactly double negation of
existence, in intuitionistic first-order logic. -/
def negForallNegIffDoubleNegExists (A : Semipropositionᵢ L 1) :
    InterDerivation L (∼(∀¹ ∼A)) (∼∼(∃¹ A)) :=
  (forallNegIffNegExists A).neg

/-- Gödel--Gentzen translation carries the finite used axiom list along with
the proof. The target theory consists of the translated source axioms. -/
def translateTheory {T : Theory L} {σ : Sentence L}
    (d : T.Proof σ) : T.doubleNegation.Proof σᴺ := by
  refine ⟨d.axioms.map Semiformula.doubleNegation, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hψ
    exact ⟨φ, d.axioms_mem φ hφ, rfl⟩
  · have db : ⊢ᴸᴷ¹ (∼LK.Sequent.embed d.axioms) + ⦃Rewriting.emb σ⦄ :=
      LK.Derivation.cast d.derivation
        (by simp [LK.Sequent.embed, add_comm, Multiset.map_tilde_comm])
    have dg : (∼(∼LK.Sequent.embed d.axioms))ᴺ ⊢ᴸᴶ¹
        (Rewriting.emb σ : Proposition L)ᴺ :=
      cutOne (LK.Derivation.deductNeg (LK.Derivation.gödelGentzen db))
        (negDoubleNegation' (Rewriting.emb σ)).1
    exact dg.cast
      (by simp [LK.Sequent.embed, LK.Sequent.doubleNegation, Multiset.map_map,
        Semiformula.emb_doubleNegation])
      (by simp [Semiformula.emb_doubleNegation])

/-- Mutual derivability is usable inside any intuitionistic first-order theory. -/
def transport {T : Theoryᵢ L} {p q : Sentenceᵢ L}
    (e : InterDerivation L (p : Propositionᵢ L) (q : Propositionᵢ L))
    (d : T.Proof p) : T.Proof q :=
  ⟨d.axioms, d.axioms_mem, cutOne d.derivation e.1⟩

/-- Translate a classical existential proof, displaying the remaining double
negation and retaining the translated matrix. Removing that matrix's negative
translation still requires its own arithmetic proof. -/
def translateExistential {T : Theory L} {A : Semisentence L 1}
    (d : T.Proof (∃¹ A)) : T.doubleNegation.Proof (∼∼(∃¹ Aᴺ)) := by
  have e : InterDerivation L
      (((∃¹ A)ᴺ : Sentenceᵢ L) : Propositionᵢ L)
      ((∼∼(∃¹ Aᴺ) : Sentenceᵢ L) : Propositionᵢ L) := by
    simpa [Semiformula.emb_doubleNegation] using
      negForallNegIffDoubleNegExists ((Rewriting.emb A : Semiproposition L 1)ᴺ)
  exact transport e (translateTheory d)

end PNP.NegativeTranslation
```


## File: PNP/ObjectLogic.lean

```lean
import Foundation.FirstOrder.LJ.GoedelGentzen

/-!
Object-language proof operations used by the thread's stability arguments.
All conclusions below are statements about Foundation's actual finite LJ
proof objects. `Theoryᵢ L` is NOT a predicate on Lean propositions. This
module does not identify an arbitrary theory with Heyting arithmetic.
-/

namespace PNP.ObjectLogic
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ

variable {L : Language} [L.DecidableEq]

/-- Modus ponens, retaining the actual finite lists of used axioms. -/
def mp {T : Theoryᵢ L} {p q : Sentenceᵢ L}
    (di : T.Proof (p 🡒 q)) (dp : T.Proof p) : T.Proof q := by
  refine ⟨di.axioms + dp.axioms, ?_, ?_⟩
  · intro r hr
    rcases Multiset.mem_add.mp hr with hr | hr
    · exact di.axioms_mem r hr
    · exact dp.axioms_mem r hr
  · let Γ : LJ.Sequent L := (di.axioms + dp.axioms).map Rewriting.emb
    have tΓ : Γ.Traversal := by
      exact (di.derivation.traversal.add dp.derivation.traversal).cast (by simp [Γ])
    have hi : Γ ⊢ᴸᴶ¹ ((p 🡒 q : Sentenceᵢ L) : Propositionᵢ L) :=
      di.derivation.contra tΓ (by intro r hr; simp [Γ, hr])
    have hp : Γ ⊢ᴸᴶ¹ (p : Propositionᵢ L) :=
      dp.derivation.contra tΓ (by intro r hr; simp [Γ, hr])
    exact LJ.Derivation.modusPonens (hi.cast (heq := rfl)) hp

/-- A theorem remains derivable under an extra object-language antecedent. -/
def implyOfProof {T : Theoryᵢ L} {p q : Sentenceᵢ L}
    (dq : T.Proof q) : T.Proof (p 🡒 q) :=
  ⟨dq.axioms, dq.axioms_mem,
    LJ.Derivation.positiveImply (dq.derivation.weakening (φ := (p : Propositionᵢ L)))⟩

/-- Double-negation introduction is a transformation of LJ derivations. -/
def doubleNegationIntro {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (d : T.Proof p) : T.Proof (∼∼p) :=
  ⟨d.axioms, d.axioms_mem, LJ.Derivation.dni d.derivation⟩

/-- A refutation yields stability by intuitionistic explosion. -/
def stabilityOfRefutation {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (d : T.Proof (∼p)) : T.Proof (∼∼p 🡒 p) := by
  refine ⟨d.axioms, d.axioms_mem, ?_⟩
  apply LJ.Derivation.positiveImply
  exact (LJ.Derivation.negativeNeg d.derivation).weakeningRight.cast
    (heq := rfl)

/-- R03's logical core: once double-negation is proved, stability is
    equivalent to a proof of the original sentence. -/
theorem stability_iff_provable {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (hnn : Nonempty (T.Proof (∼∼p))) :
    Nonempty (T.Proof (∼∼p 🡒 p)) ↔ Nonempty (T.Proof p) := by
  constructor
  · rintro ⟨hs⟩
    rcases hnn with ⟨hd⟩
    exact ⟨mp hs hd⟩
  · rintro ⟨hp⟩
    exact ⟨implyOfProof hp⟩

/-- No object proof of stability exists if double negation is provable
    but the original sentence is not. Applies to O07 once its arithmetic
    hypotheses have actually been constructed. -/
theorem not_stable {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (hnn : Nonempty (T.Proof (∼∼p)))
    (hn : ¬ Nonempty (T.Proof p)) :
    ¬ Nonempty (T.Proof (∼∼p 🡒 p)) :=
  fun hs => hn ((stability_iff_provable hnn).mp hs)

/-- Pure first-order negative translation with an explicit sequent of
    hypotheses. The translated target is syntax, never Lean's `¬¬`. -/
def translateSequent {Γ : LK.Sequent L} {p : Proposition L}
    (d : ⊢ᴸᴷ¹ Γ + ⦃p⦄) : (∼Γ)ᴺ ⊢ᴸᴶ¹ pᴺ :=
  LJ.Derivation.cutOne (LK.Derivation.deductNeg (LK.Derivation.gödelGentzen d))
    (LJ.Derivation.negDoubleNegation' p).1

/-- Negative formulas are stable inside LJ, as proof objects. -/
def negativeStable (p : Propositionᵢ L) (h : p.IsNegative) :
    (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (∼∼p 🡒 p : Propositionᵢ L) :=
  LJ.Derivation.positiveImply
    ((LJ.Derivation.dneOfNegative h).cast (by simp))

end PNP.ObjectLogic

namespace PNP.ObjectLogic
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

/-- An actual object-language finite disjunction (empty case is false). -/
def disjunction : List (Propositionᵢ L) → Propositionᵢ L
  | [] => ⊥
  | p :: ps => p ⋎ disjunction ps

/-- Case analysis consumes ONE proof of an object-language disjunction.
It does not assume a meta-level disjunction of individual proofs. This is the
logical half of I.7; constructing the branch derivations with verified
polynomial machine costs is a separate obligation. -/
def finiteCases {Γ : LJ.Sequent L} (tΓ : Γ.Traversal) (r : Propositionᵢ L)
    (ps : List (Propositionᵢ L))
    (branches : ∀ p, p ∈ ps → Γ + ⦃p⦄ ⊢ᴸᴶ¹ r) :
    Γ + ⦃disjunction ps⦄ ⊢ᴸᴶ¹ r := by
  induction ps with
  | nil =>
      exact LJ.Derivation.contra LJ.Derivation.falsum.weakeningRight
        (tΓ.succ ⊥) (by simp [disjunction])
  | cons p ps ih =>
      exact LJ.Derivation.negativeOr
        (branches p (by simp))
        (ih (fun q hq => branches q (by simp [hq])))

/-- A single disjunction proof and valid per-branch derivations yield the
combined conclusion, with no witness-selection principle. -/
def eliminateFiniteDisjunction {Γ : LJ.Sequent L} (r : Propositionᵢ L)
    (ps : List (Propositionᵢ L))
    (d : Γ ⊢ᴸᴶ¹ disjunction ps)
    (branches : ∀ p, p ∈ ps → Γ + ⦃p⦄ ⊢ᴸᴶ¹ r) : Γ ⊢ᴸᴶ¹ r := by
  have dc : Γ + Γ ⊢ᴸᴶ¹ r :=
    LJ.Derivation.cut d (finiteCases d.traversal r ps branches)
  exact dc.contra d.traversal (by intro p hp; simpa using hp)

end PNP.ObjectLogic

namespace PNP.ObjectLogic
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder

/-- Classical counterpart of finite case analysis. The premise is one
object-language disjunction, with a proof of the combined target under each
disjunct. Thus no classical disjunction property is smuggled into I.7. -/
theorem classicalFiniteImplication {L : Language} (T : Theory L)
    (ps : List (Sentence L)) (r : Sentence L)
    (branches : ∀ p, p ∈ ps → T ⊢ p 🡒 r) : T ⊢ ps.disj 🡒 r := by
  induction ps with
  | nil => exact Entailment.efq
  | cons p ps ih =>
    exact Entailment.CA_of_C_of_C (branches p (by simp))
      (ih (fun q hq => branches q (by simp [hq])))

/-- This works in PA when T is PA. The still-missing algorithmic bridge is
the construction of the arithmetic branch proofs for the combined solver. -/
theorem classicalFiniteCases {L : Language} (T : Theory L)
    (ps : List (Sentence L)) (r : Sentence L)
    (d : T ⊢ ps.disj)
    (branches : ∀ p, p ∈ ps → T ⊢ p 🡒 r) : T ⊢ r :=
  Entailment.mdp (classicalFiniteImplication T ps r branches) d

end PNP.ObjectLogic
```


## File: PNP/OracleTrigger.lean

```lean
import Std

/-!
# The bounded proof-trigger construction

This file proves the ordinary, extensional part of the oracle sketch.  The
search is actual executable bounded search.  No theorem here asserts a PA
fixed-point theorem, PA representability, or any complexity-class collapse.
-/

namespace PNP.OracleTrigger

/-- Search all codes from zero through `bound`, returning the least match. -/
def firstTrigger (test : Nat → Bool) : Nat → Option Nat
  | 0 => if test 0 then some 0 else none
  | n + 1 =>
      match firstTrigger test n with
      | some p => some p
      | none => if test (n + 1) then some (n + 1) else none

/-- The empty result certifies that every code inside the bound failed. -/
theorem firstTrigger_none_iff (test : Nat → Bool) (bound : Nat) :
    firstTrigger test bound = none ↔ ∀ p, p ≤ bound → test p = false := by
  induction bound with
  | zero =>
      cases h : test 0 <;> simp [firstTrigger, h]
  | succ n ih =>
      cases hs : firstTrigger test n with
      | none =>
          have hn := ih.mp hs
          cases ht : test (n + 1)
          · constructor
            · intro _ p hp
              by_cases hp' : p ≤ n
              · exact hn p hp'
              · have : p = n + 1 := by omega
                simpa [this] using ht
            · intro _
              simp [firstTrigger, hs, ht]
          · constructor
            · simp [firstTrigger, hs, ht]
            · intro hall
              have := hall (n + 1) (Nat.le_refl _)
              simp [ht] at this
      | some p =>
          constructor
          · simp [firstTrigger, hs]
          · intro hall
            have hn : firstTrigger test n = none :=
              ih.mpr (fun q hq => hall q (by omega))
            simp [hs] at hn

/-- A successful bounded search records a match and all earlier failures. -/
theorem firstTrigger_some_spec (test : Nat → Bool) (bound p : Nat)
    (h : firstTrigger test bound = some p) :
    p ≤ bound ∧ test p = true ∧ ∀ q, q < p → test q = false := by
  induction bound with
  | zero =>
      cases ht : test 0
      · simp [firstTrigger, ht] at h
      · have hp : p = 0 := by simpa [firstTrigger, ht] using h.symm
        subst p
        exact ⟨Nat.le_refl _, ht, by intro q hq; omega⟩
  | succ n ih =>
      cases hs : firstTrigger test n with
      | some q =>
          have hp : q = p := by simpa [firstTrigger, hs] using h
          subst q
          obtain ⟨hle, htrue, hbefore⟩ := ih hs
          exact ⟨by omega, htrue, hbefore⟩
      | none =>
          cases ht : test (n + 1)
          · simp [firstTrigger, hs, ht] at h
          · have hp : p = n + 1 := by simpa [firstTrigger, hs, ht] using h.symm
            subst p
            exact ⟨Nat.le_refl _, ht, fun q hq =>
              (firstTrigger_none_iff test n).mp hs q (by omega)⟩

/-- A least match is found by every sufficiently large bound. -/
theorem firstTrigger_eq_some (test : Nat → Bool) (bound p : Nat)
    (hle : p ≤ bound) (htrue : test p = true)
    (hbefore : ∀ q, q < p → test q = false) :
    firstTrigger test bound = some p := by
  cases hs : firstTrigger test bound with
  | none =>
      have := (firstTrigger_none_iff test bound).mp hs p hle
      simp [htrue] at this
  | some q =>
      obtain ⟨_, hq, hqbefore⟩ := firstTrigger_some_spec test bound q hs
      have hpq : p = q := by
        by_cases hpq : p < q
        · have := hqbefore p hpq
          simp [htrue] at this
        · by_cases hqp : q < p
          · have := hbefore q hqp
            simp [hq] at this
          · omega
      simp [hpq]

/-- The membership algorithm from the sketch, parameterized by its finite test. -/
def triggeredOracle {α : Type} (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool) (y : α) : Bool :=
  match firstTrigger test (length y) with
  | none => baseline y
  | some p => family p y

theorem no_trigger_eq_baseline {α : Type}
    (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool)
    (h : ∀ p, test p = false) :
    triggeredOracle length baseline family test = baseline := by
  funext y
  have hs : firstTrigger test (length y) = none :=
    (firstTrigger_none_iff test (length y)).mpr (fun p _ => h p)
  simp [triggeredOracle, hs]

/-- The key prefix argument: a global first trigger determines the whole oracle,
including inputs too short for the bounded search to see that trigger. -/
theorem least_trigger_eq_family {α : Type}
    (length : α → Nat) (baseline : α → Bool)
    (family : Nat → α → Bool) (test : Nat → Bool)
    (prefixAgreement : ∀ p y, length y < p → family p y = baseline y)
    (p : Nat) (htrue : test p = true)
    (hbefore : ∀ q, q < p → test q = false) :
    triggeredOracle length baseline family test = family p := by
  funext y
  by_cases hle : p ≤ length y
  · have hs := firstTrigger_eq_some test (length y) p hle htrue hbefore
    simp [triggeredOracle, hs]
  · have hshort : length y < p := by omega
    have hs : firstTrigger test (length y) = none :=
      (firstTrigger_none_iff test (length y)).mpr
        (fun q hq => hbefore q (by omega))
    simp [triggeredOracle, hs, prefixAgreement p y hshort]

/-- Minimal-counterexample reasoning requires no unbounded search program. -/
theorem no_trigger_of_first_impossible (test : Nat → Bool)
    (impossible : ∀ p, test p = true →
      (∀ q, q < p → test q = false) → False) :
    ∀ p, test p = false := by
  intro p
  cases ht : test p
  · rfl
  · cases hs : firstTrigger test p with
    | none =>
        have := (firstTrigger_none_iff test p).mp hs p (Nat.le_refl _)
        simp [ht] at this
    | some q =>
        obtain ⟨_, hq, hbefore⟩ := firstTrigger_some_spec test p q hs
        exact False.elim (impossible q hq hbefore)

/-- The metatheoretic consistency step, isolated from its missing PA-specific
implementation. `accepted` must say a successful syntactic proof check proves
the decoded claim. `defeated` is the substantial first-proof diagonalization
obligation; it is deliberately a visible hypothesis, not an asserted theorem.

No inference from standard truth to formal provability is used here. -/
theorem no_certificate_of_first_refutation
    {Sentence : Type} (Provable : Sentence → Prop) (neg : Sentence → Sentence)
    (test : Nat → Bool) (claim : Nat → Sentence)
    (consistent : ∀ s, Provable s → Provable (neg s) → False)
    (accepted : ∀ p, test p = true → Provable (claim p))
    (defeated : ∀ p, test p = true →
      (∀ q, q < p → test q = false) → Provable (neg (claim p))) :
    ∀ p, test p = false := by
  apply no_trigger_of_first_impossible test
  intro p hp hbefore
  exact consistent (claim p) (accepted p hp) (defeated p hp hbefore)

end PNP.OracleTrigger

namespace PNP.OracleQueries

/-- A finite deterministic oracle interaction. A machine's bounded run can be
unrolled into such a tree; that machine-to-tree compilation is not supplied here. -/
inductive QueryTree (α : Type) where
  | halt : Bool → QueryTree α
  | query : α → (Bool → QueryTree α) → QueryTree α

def answer {α : Type} : QueryTree α → (α → Bool) → Bool
  | .halt b, _ => b
  | .query q next, oracle => answer (next (oracle q)) oracle

def queries {α : Type} : QueryTree α → (α → Bool) → List α
  | .halt _, _ => []
  | .query q next, oracle => q :: queries (next (oracle q)) oracle

/-- Agreement on the queries actually asked suffices for identical answers. -/
theorem answer_eq_of_agree {α : Type} (tree : QueryTree α) (A B : α → Bool)
    (agree : ∀ q, q ∈ queries tree A → B q = A q) :
    answer tree B = answer tree A := by
  induction tree with
  | halt b => rfl
  | query q next ih =>
      have hq : B q = A q := agree q (by simp [queries])
      simp only [answer, hq]
      apply ih (A q)
      intro r hr
      exact agree r (by simp [queries, hr])

def insertBit {α : Type} [DecidableEq α] (A : α → Bool) (x : α) : α → Bool :=
  fun y => if y = x then true else A y

theorem unqueried_insert_preserves_answer {α : Type} [DecidableEq α]
    (tree : QueryTree α) (A : α → Bool) (x : α)
    (unqueried : x ∉ queries tree A) :
    answer tree (insertBit A x) = answer tree A := by
  apply answer_eq_of_agree tree A (insertBit A x)
  intro q hq
  have hne : q ≠ x := by
    intro heq
    subst q
    exact unqueried hq
  simp [insertBit, hne]

/-- Fewer queries than distinct candidate strings leaves an unqueried string. -/
theorem exists_unqueried {α : Type} (candidates asked : List α)
    (distinct : candidates.Nodup) (few : asked.length < candidates.length) :
    ∃ x, x ∈ candidates ∧ x ∉ asked := by
  classical
  apply Classical.byContradiction
  intro h
  have hsub : candidates ⊆ asked := by
    intro x hx
    apply Classical.byContradiction
    intro hn
    exact h ⟨x, hx, hn⟩
  have := distinct.length_le_of_subset hsub
  omega

/-- The finite adversary at the center of the oracle construction. If all
candidate bits start false and fewer than all candidates are queried, either
the baseline oracle already causes an incorrect answer about existence of a
true candidate bit, or inserting one candidate bit does.

This is a real oracle-interaction theorem, but it does not assert the uniform
primitive-recursive family, exponential runtime bound, or PA-internal proof
needed by the full source claim. -/
theorem finite_oracle_adversary {α : Type} [DecidableEq α]
    (tree : QueryTree α) (A : α → Bool) (candidates : List α)
    (distinct : candidates.Nodup)
    (empty : ∀ x, x ∈ candidates → A x = false)
    (few : (queries tree A).length < candidates.length) :
    ∃ B : α → Bool,
      (B = A ∨ ∃ x, x ∈ candidates ∧ B = insertBit A x) ∧
      answer tree B ≠ candidates.any B := by
  cases ha : answer tree A with
  | false =>
      obtain ⟨x, hx, hnot⟩ := exists_unqueried candidates (queries tree A) distinct few
      refine ⟨insertBit A x, Or.inr ⟨x, hx, rfl⟩, ?_⟩
      have hanswer := unqueried_insert_preserves_answer tree A x hnot
      have hany : candidates.any (insertBit A x) = true :=
        List.any_eq_true.mpr ⟨x, hx, by simp [insertBit]⟩
      simp [hanswer, ha, hany]
  | true =>
      refine ⟨A, Or.inl rfl, ?_⟩
      have hany : candidates.any A = false := by
        apply List.any_eq_false.mpr
        intro x hx
        simp [empty x hx]
      simp [ha, hany]

end PNP.OracleQueries
```


## File: scripts/check.sh

```bash
#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p work
python3 scripts/generate_audit.py
lake build 2>&1 | tee work/build.log
lake env lean PNP/AxiomAudit.lean 2>&1 | tee work/axioms.log
if rg -n 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' work/axioms.log; then
  echo 'Unexpected trusted proof shortcut detected.' >&2
  exit 1
fi
if rg -n '^[[:space:]]*(axiom |opaque |sorry$|admit$)' PNP; then
  echo 'Unproved declaration detected.' >&2
  exit 1
fi
```


## File: scripts/generate_audit.py

```python
#!/usr/bin/env python3
"""Generate axiom inspection commands for explicitly named project declarations."""
from pathlib import Path
import re
root = Path(__file__).resolve().parent.parent
names = []
for source in sorted((root / 'PNP').glob('*.lean')):
    if source.name == 'AxiomAudit.lean':
        continue
    scopes = []
    for line in source.read_text().splitlines():
        if match := re.match(r'^namespace (\S+)', line):
            scopes.append(match.group(1))
        elif re.match(r'^section(?:\s|$)', line):
            scopes.append(None)
        elif re.match(r'^end(?:\s|$)', line) and scopes:
            scopes.pop()
        if match := re.match(r'^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|lemma|def)\s+(\S+)', line):
            names.append('.'.join([s for s in scopes if s] + [match.group(1)]))
(root / 'PNP' / 'AxiomAudit.lean').write_text(
    'import PNP\n\n-- Generated by scripts/generate_audit.py.\n'
    + '\n'.join('#print axioms ' + name for name in names) + '\n')
(root / 'work').mkdir(exist_ok=True)
(root / 'work' / 'declarations.txt').write_text('\n'.join(names) + '\n')
print(f'Auditing {len(names)} explicitly named project declarations.')
```


## File: docs/STATUS.md

````markdown
# Proof status — 8 October 2026

The full thread was read, including the ten original sketches, Q1–Q4, the
stability arguments, the oracle proposal, and the final statement inventory.
The project checks substantive pieces of those sketches. It does **not** check
all of them end to end. In particular, HA's numerical existence property and
the self-referential oracle are not proved here.

## Strongest completed arithmetic result

`PNP.Incompleteness.classical_existence_without_certified_instance` proves:

```lean
theorem classical_existence_without_certified_instance
    [Entailment.Consistent Peano] :
    (Peano ⊢ existential) ∧ ∀ n : ℕ, Peano ⊬ instanceAt n
```

Here `⊢` is Foundation's actual first-order PA provability relation. The
statement is not an arbitrary predicate on Lean propositions. `counterexample`
is a Π₁ arithmetic formula, `existential` has Σ₂ complexity, and `instanceAt n`
substitutes the numeral for n. Its standard meaning is consistency at zero
and a contradiction-proof claim at a successor.

The existential proof uses classical completeness. The zero-instance exclusion
uses the formal second incompleteness theorem. Positive instances are refuted
using the real Δ₁ proof predicate and Σ₁ completeness for each finite code.
This establishes the PA portion of I.6. The additional conclusion about HA
still needs HA's existence property and embedding into PA.

## Original statements

| Claim | Checked contribution | Remaining obligation for the full source claim |
|---|---|---|
| I.1: primitive-recursive SAT matrix, Σ₂ existence, Π₁ certificate | Concrete executable SAT and `sat_iff_satisfiable`; real Π₁/Σ₂ hierarchy membership for the I.6 example | Code a machine, its polynomial clock, bounded evaluator and SAT into arithmetic; prove primitive recursiveness and internal equivalences; connect SAT to P=NP via NP-completeness |
| I.2: HA numerical existence | Examined Foundation's intuitionistic proof calculus; no existing HA numerical-existence theorem found in the pinned source | Implement the intended HA presentation and its normalization/realizability or other extraction proof. Lean's own existential elimination is not a substitute |
| I.3: fixed PA/HA certificate equivalence | `translateTheory` maps real classical proofs to translated-theory proofs; `negativeStable` constructs LJ stability proofs | Prove translated PA axioms in HA, HA embedding into PA, and HA equivalence of each concrete certificate with its translation |
| I.3: effective certificate conversion | A typed first-order proof transformation is implemented | Encode proofs and verify a partial-recursive/primitive-recursive transformation; complete the arithmetic bridges |
| I.4: HA E iff some PA certificate; weaker dichotomy | `Certificates.certificate_iff` and `certificate_dichotomy` check the dependencies and classical metalevel case split | Their extraction, inclusion, conservation and introduction hypotheses are explicit and not instantiated for PA/HA. This is a conditional theorem only |
| I.5: PA E iff HA ¬¬E | `translateExistential` produces an actual proof of ¬¬∃x Aᴺ from a classical proof of ∃x A; quantifier equivalences are actual LJ derivations | Identify the target theory with HA and remove the matrix translation for the fixed arithmetic certificate; reverse arithmetic embedding |
| I.6: existential theorem without a provable numeral instance | **PA theorem completed**, with actual Π₁/Σ₂ syntax, proof coding, finite refutations, and Gödel II | HA nonprovability corollary depends on I.2 and its PA embedding; this is not a SAT counterexample |
| I.7: finite candidate combination | Concrete SAT restriction and extraction; `combinedCandidate_correct`; verification prevents every false positive; query trace has exactly n calls and no size growth; finite polynomial charge bound; actual classical and LJ object-disjunction case analysis | Encode the combined machine and prove its branch correctness and execution cost inside PA. A semantic existential over list members is not a PA proof of their disjunction. The modules have not yet been connected through that arithmetic encoding |
| I.8: effective certificate search | Executable bounded proof-code search for any Boolean checker; soundness, completeness, minimality, eventual success | Instantiate a correct PA/HA proof checker, recognition of the intended conclusion, and coded proof conversion. No efficiency is asserted |
| I.8: proof transformation by enumeration | The same search lemma gives termination once an accepted target proof code exists | Formalize the source/target proof encodings and implication guaranteeing a target code |
| I.9: universal positive search | Verified assignments only; finite dovetail visits every supplied program/time pair; eventual success when one supplies a witness; no acceptance on unsatisfiable formulas | A coded universal interpreter, machine simulation cost, polynomial overhead, and the conditional P=NP search bound |
| I.9: explicit timeout yields a decider | `timeout_correct` is proved for concrete SAT, with a supplied bound covering all successful searches on satisfiable inputs | Derive the desired polynomial timeout from an actual certificate. The theorem does not invent a timeout from bare classical existence |
| I.10: named program with no provable numerical polynomial bound | `slowTime_has_polynomial`; a fixed bound forces the least accepted proof code below its exponent; finite failed-code checks then exclude all accepted codes | `slowTime` models intentional delay, not total machine cost. Implement a suitable polynomial-cost proof checker and delay machine; formalize runtime/totality in PA and connect each bound proof to PA consistency |

## Stability and conditional-disproof statements

| Claim | Checked contribution | Remaining obligation |
|---|---|---|
| R01: stability iff conditional certification | Real negative translation and object-level proof operations | HA's restricted numerical extraction rule for a negative/Harrop premise, certificate-translation equivalence, and arithmetic embeddings |
| R01 negative-premise rule | Audited the intended restricted rule; no counterexample found | A formal admissibility/extraction proof for the exact HA presentation; this is not valid by ordinary object-logic reasoning alone |
| R02: if E is false, stability iff PA refutes E | `stabilityOfRefutation` proves the intuitionistic logical direction from a refutation | R01, numeralwise PA verification of the failed bounded computation, and the PA-to-HA arithmetic translation |
| R02: true but PA-independent separation obstructs stability | Dependency identified exactly; no unconditional separation asserted | All R02 premises and bridges. This project does not show E false or PA-independent |
| R03: under PA E, HA E iff stability | `stability_iff_provable` is an actual object-calculus theorem once H proves ¬¬E | Supply the PA-to-HA double-negation proof for the fixed E |
| R04: finite failure implies PA refutation of a candidate | Actual finite PA-proof-code refutation in I.6; concrete SAT evaluation elsewhere | The SAT bounded computation encoding and its numeralwise PA correctness theorem |

## Oracle proposal

| Claim | Checked contribution | Remaining obligation |
|---|---|---|
| O01: uniform primitive-recursive diagonal family | Actual finite query trees; unqueried-bit changes preserve answers; counting yields an unqueried candidate; `finite_oracle_adversary` | Compile clocked oracle machines to query trees, build the TQBF baseline, bound formula sizes and runtimes, implement uniformly primitive-recursive membership, prove collapse and defeat **uniformly inside PA** |
| O02: extensional bounded fixed point | Executable bounded trigger; no-trigger baseline equality and least-trigger family equality, including short inputs | The test's syntactic self-reference has not been constructed. The prefix argument is complete only after that test/family are supplied |
| O03: PA-provable fixed point | Audited coding requirements | Concrete syntactic diagonalization, coding the oracle-dependent certification formula, primitive-recursive membership presentation, and the defining equivalence proved in PA |
| O04: certification transport under provable oracle equality | Ordinary finite transcript agreement is checked | Internal PA induction on encoded computations/circuits and transport for the particular certification formulas |
| O05: proof-sensitive counterexample | Least-trigger consistency contradiction, with its first-proof refutation construction an explicit hypothesis | O01/O03/O04, uniform PA proofs, and concrete proof-checker correctness; the main oracle theorem remains unproved |
| O06: extension equals the baseline | `no_trigger_eq_baseline` | Instantiate no successful certification code using the unproved O05 construction |
| O07: the same oracle defeats Q1–Q4 | Some logical implications are checked in ObjectLogic/Certificates | The actual oracle, its collapse, no named PA certificate, HA extraction and translation, and correctness/runtime conjunction encoded in PA |
| O08: extensional equality without PA-provable equality | Dependency analysis | O05/O06, PA equality transport and a PA-certified baseline solver |
| O09: no uniform oracle solver | Finite adversarial query-tree mechanism | Full oracle-machine runtime asymptotics and collapse of the baseline and finite modifications |

A significant missing uniformity condition was exposed: separate PA theorems
for each standard numeral e,N do not supply the theorem needed when PA reasons
about a variable least proof p and its decoded program. The construction needs
uniform PA derivations with parameters or their universal closures. The
thread's displayed equation (4) alone does not provide that condition.

## Effective extraction and open questions

| Claim | Result of this attempt |
|---|---|
| N01: computable no-counterexample interpretation of a PA proof | Not formalized. Requires a functional interpretation or other extraction theorem and a coded oracle controller, not merely an arbitrary Lean function |
| Challenged success need not be global correctness | `Challenge.defeats_every_challenger` and `challenged_success_is_not_global` prove this using an explicit one-query controller |
| Least-counterexample search cannot be a total refuter if a correct candidate exists | `certificate_excludes_total_refuter` and a concrete instance are checked |
| N03: extract a global PA certificate from PA E | Still the central unresolved ordinary-SAT question; not assumed as a theorem |
| N04/N05: universal witness search and timeout | Covered by I.9 above, with the interpreter/cost obligations still explicit |
| Q1–Q4 for ordinary SAT | **Not resolved.** The earlier thread also did not establish them. The proposed oracle-relative failures are not a resolution of the ordinary questions |

The one-query example does not prove that every no-counterexample functional
has infinite range, or that no other extraction method can succeed. It only
refutes the inference from success at the selected challenge to that output's
global correctness.

## Verification and trust

`./scripts/check.sh` completed successfully on 8 October 2026. The full Lake
build succeeded (1,256 jobs, including cached dependencies). The axiom audit
covered 124 explicitly named project definitions and theorems and found only
`propext`, `Classical.choice`, and `Quot.sound`. The project contains no added
axioms or proof holes.
`PNP/AxiomAudit.lean` prints the transitive axioms of all explicitly named
project definitions and theorems. Standard metatheoretic axioms are visible;
proofs in HA are not inferred merely because Lean uses classical logic.

The imported formalization is pinned to Foundation commit
`1fb01b72de546e1b50821fd05b1314a8d958583f`, using Lean and Mathlib 4.34.0.
The original generated archive was not available through the retrieved thread;
this is a fresh implementation of checked components from the full transcript.

Detailed correspondence audits are preserved as `oracle-audit.txt` and
`computational-notes.txt` beside this file.
````


## File: docs/verification.json

```json
{
  "verified_on": "2026-10-08",
  "lean": "4.34.0",
  "foundation_revision": "1fb01b72de546e1b50821fd05b1314a8d958583f",
  "build_exit_code": 0,
  "axiom_audit_exit_code": 0,
  "named_declarations_audited": 124,
  "named_theorem_or_lemma_declarations": 72,
  "allowed_axioms_found": [
    "Classical.choice",
    "Quot.sound",
    "propext"
  ],
  "source_conversation_sha256": "16c7471501a2462386086b7c9b40b98ed301d3d9a080c96f2a53b6b79cfab357",
  "files_sha256": {
    "PNP.lean": "900419ad5b834cb860de83b70572b1785b64a1ca08daa7397972eb84c686375e",
    "lakefile.toml": "19eeef038a33362e18974f287e9f4e3d487f91a09c6876aa0ca425aa6dfaaf33",
    "lake-manifest.json": "5d9b65d4e2f5e29c9f6df6575c3bd6931554d26ad6359141848357cdf8e1af82",
    "lean-toolchain": "8733782dc070a99b312039cda424f601b80f3be6f6f512627da5ba25adc27632",
    "PNP/AxiomAudit.lean": "a813392a6febfb6b7c10337320d28450043e20a8f98a1c54e98ee10be1590bb6",
    "PNP/Certificates.lean": "d9cc6da7a2f2f5e7ca84339cc1541f6dcd02eaae5e6ae41d7de81b6b9358415f",
    "PNP/Challenge.lean": "091a4127ab7fa7033305fae022b63e4a0e5736a8d4c044c98fba4a6b38481872",
    "PNP/FiniteSearch.lean": "9af1646f60082fa7d41eb35e80ca05c8b71b46a13463fe2bd91eed0a3fa79415",
    "PNP/Incompleteness.lean": "6930c0ba0cf39d7eda20c9d4080c408601471dcbb08090da349e70103393c797",
    "PNP/NegativeTranslation.lean": "2de34893813b014b1202ac88d371a10b25e8412485ce99b090c2a9604dc3dabf",
    "PNP/ObjectLogic.lean": "a2a4921fc40151c58248500e8ee0e6bf7cc2db9ac93d9dc9409f6e8e49f0f926",
    "PNP/OracleTrigger.lean": "b42416a36e790b49399cf7ef9e07f0ddef76224c04422061aa6ddc40dc064f2b"
  }
}
```

End of inline project. This report records checked results and unresolved obligations; it does not claim that all sketches or Q1–Q4 have been proved.
