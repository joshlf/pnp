/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20ParamOCNCore
import PNP.RS59FiniteAutomataCore

/-!
# Linear Forms, Polynomial-Time Executability Checking, and Unary Lasso DFAs

This module formalizes the linear-form and unary-automaton foundations of Section 4 of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **Singleton-Alphabet Semantics and Pump States (`Definition 6`):**
   - Unary words `unaryWord n`, languages `UnaryLangFrom`, `UnaryLangVia`, `PumpLangFrom`,
     underlying NFA counterparts `UnaryNFALang`, `UnaryNFALangVia`, `PumpNFALang`, and the
     non-pump finite length bound `noPumpLenBound`.
2. **Linear Forms and Path Reshaping (`Definition 4`, `Lemma 5`):**
   - `LinearForm` with exact two-phase mark-skeleton cycle relocation and length-grouped max-effect
     compression (`lem5_linear_form_of_path`), proving the repaired underlying-path edge bound
     `|Q|^3 + 3 * |Q|^2` alongside the explicit `|Q| = 3` (`36 > 18`) refutation of the published
     `2 * |Q|^2` edge-length claim.
3. **Linear-Form Executability and Validity Verification (`Lemma 11`):**
   - Single-pass path summary `pathSummary`, closed-form repeated-cycle depth
     `repeatMinPrefixFromSummary`, linear-pass executability checker `checkLinearFormExec`
     (`lem11_checkLinearFormExec_iff`, `lem11_checkLinearFormEdgeVisits_eq`), and underlying-path
     transition verifier `checkLinearFormPathValid` whose edge-visit count equals
     `lf.underlyingLength` independently of binary cycle exponents.
4. **Unary Lasso DFAs and Finite Indexed Products (`RS59DFA`):**
   - Explicit eventually periodic unary `RS59DFA` builder (`lassoDFA`, `lassoDFA_eval_unary`,
     `lassoDFA_eventually_periodic`, `lassoDFA_accepts_unary_iff`, `lassoDFA_card`) and finite
     indexed product `piInterDFA` with exact `B^k` state-count bound (`piInterDFA_accepts`,
     `piInterDFA_card_le`).
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20UnaryLinearFormsCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Singleton-Alphabet Languages, Pump States, and Non-Pump Bound -/

/-- Unary word of length `n` over the singleton alphabet `Unit`. -/
def unaryWord (n : Nat) : List Unit :=
  List.replicate n ()

/-- Every path over `Unit` spells `unaryWord pi.length`. -/
theorem pathWord_unary {Q : Type} (pi : List (OCNEdge Unit Q)) :
    pathWord pi = unaryWord pi.length := by
  induction pi with
  | nil => rfl
  | cons e rest ih =>
    simp only [pathWord, List.map_cons, unaryWord, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons ()) ih

/-- Length of `unaryWord n` is `n`. -/
theorem unaryWord_length (n : Nat) : (unaryWord n).length = n :=
  List.length_replicate

/-- Unary language `L(s0, c0)` of lengths `n` accepted from `(s0, c0)`. -/
def UnaryLangFrom {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 n : Nat) : Prop :=
  LangFrom A s0 c0 (unaryWord n)

/-- Unary language `L_r(s0, c0)` of lengths `n` accepted from `(s0, c0)` via a run visiting `r`. -/
def UnaryLangVia {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) (r : Q) (n : Nat) : Prop :=
  Exists fun qf => Exists fun pi1 => Exists fun pi2 =>
    ValidPath A s0 pi1 r /\ ValidPath A r pi2 qf /\
    Membership.mem A.final qf /\
    ExecutableFrom c0 (pi1 ++ pi2) /\
    pi1.length + pi2.length = n

/-- Underlying NFA unary language `L_N(s0)` ignoring counter values. -/
def UnaryNFALang {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (n : Nat) : Prop :=
  UnderlyingNFALang A s0 (unaryWord n)

/-- Underlying NFA unary language `L_N^r(s0)` of runs visiting `r` ignoring counters. -/
def UnaryNFALangVia {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 r : Q) (n : Nat) : Prop :=
  Exists fun qf => Exists fun pi1 => Exists fun pi2 =>
    ValidPath A s0 pi1 r /\ ValidPath A r pi2 qf /\
    Membership.mem A.final qf /\
    pi1.length + pi2.length = n

/-- Pump state predicate (Definition 6): `r` admits a good cycle (simple, non-negative, depth 0). -/
def IsPumpState {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (r : Q) : Prop :=
  Exists fun gamma => IsGoodCycle A r gamma

/-- Language `P(s0, c0)` of unary words accepted via some pump state. -/
def PumpLangFrom {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 n : Nat) : Prop :=
  Exists fun r => IsPumpState A r /\ UnaryLangVia A s0 c0 r n

/-- Underlying NFA language `P_N(s0)` of unary words accepted via some pump state. -/
def PumpNFALang {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (n : Nat) : Prop :=
  Exists fun r => IsPumpState A r /\ UnaryNFALangVia A s0 r n

/-- Path characterization of `UnaryLangFrom`. -/
theorem unaryLangFrom_iff {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 n : Nat) :
    UnaryLangFrom A s0 c0 n <->
      Exists fun qf => Exists fun pi =>
        ValidPath A s0 pi qf /\ Membership.mem A.final qf /\
        ExecutableFrom c0 pi /\ pi.length = n := by
  simp only [UnaryLangFrom, langFrom_iff_path]
  constructor
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hlen : pi.length = n := by
        have h1 := congrArg List.length hpi.2.2.1
        rw [pathWord_length, unaryWord_length] at h1
        exact h1
      exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.2 hlen))))
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      refine Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 (And.intro ?_ hpi.2.2.1))))
      rw [pathWord_unary, hpi.2.2.2]

/-- Path characterization of `UnaryNFALang`. -/
theorem unaryNFALang_iff {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (n : Nat) :
    UnaryNFALang A s0 n <->
      Exists fun qf => Exists fun pi =>
        ValidPath A s0 pi qf /\ Membership.mem A.final qf /\ pi.length = n := by
  simp only [UnaryNFALang, UnderlyingNFALang]
  constructor
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hlen : pi.length = n := by
        have h1 := congrArg List.length hpi.2.2
        rw [pathWord_length, unaryWord_length] at h1
        exact h1
      exact Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 hlen)))
  . intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      refine Exists.intro qf (Exists.intro pi (And.intro hpi.1 (And.intro hpi.2.1 ?_)))
      rw [pathWord_unary, hpi.2.2]

/-- Every word accepted via `r` is accepted by the OCN. -/
theorem unaryLangVia_sub_unaryLangFrom {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 r : Q} {c0 n : Nat}
    (h : UnaryLangVia A s0 c0 r n) : UnaryLangFrom A s0 c0 n := by
  rw [unaryLangFrom_iff]
  cases h with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
    exact Exists.intro qf (Exists.intro (pi1 ++ pi2)
      (And.intro (validPath_append h3.1 h3.2.1)
        (And.intro h3.2.2.1 (And.intro h3.2.2.2.1 (by rw [List.length_append, h3.2.2.2.2])))))

/-- `PumpLangFrom` is a subset of `UnaryLangFrom`. -/
theorem pumpLangFrom_sub_unaryLangFrom {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 n : Nat}
    (h : PumpLangFrom A s0 c0 n) : UnaryLangFrom A s0 c0 n := by
  cases h with | intro _ hr => exact unaryLangVia_sub_unaryLangFrom hr.2

/-- Every word accepted by the OCN is accepted by its underlying NFA. -/
theorem unaryLangFrom_sub_unaryNFALang {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 n : Nat}
    (h : UnaryLangFrom A s0 c0 n) : UnaryNFALang A s0 n := by
  rw [unaryLangFrom_iff] at h
  rw [unaryNFALang_iff]
  cases h with | intro qf h1 => cases h1 with | intro pi h2 =>
    exact Exists.intro qf (Exists.intro pi (And.intro h2.1 (And.intro h2.2.1 h2.2.2.2)))

/-- Every word in `UnaryLangVia` is in `UnaryNFALangVia`. -/
theorem unaryLangVia_sub_unaryNFALangVia {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 r : Q} {c0 n : Nat}
    (h : UnaryLangVia A s0 c0 r n) : UnaryNFALangVia A s0 r n := by
  cases h with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
    exact Exists.intro qf (Exists.intro pi1 (Exists.intro pi2
      (And.intro h3.1 (And.intro h3.2.1 (And.intro h3.2.2.1 h3.2.2.2.2)))))

/-- Every word in `UnaryNFALangVia` is in `UnaryNFALang`. -/
theorem unaryNFALangVia_sub_unaryNFALang {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 r : Q} {n : Nat}
    (h : UnaryNFALangVia A s0 r n) : UnaryNFALang A s0 n := by
  rw [unaryNFALang_iff]
  cases h with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
    exact Exists.intro qf (Exists.intro (pi1 ++ pi2)
      (And.intro (validPath_append h3.1 h3.2.1)
        (And.intro h3.2.2.1 (by rw [List.length_append, h3.2.2.2]))))

/-- Unary universality from `(s0, c0)` coincides with `forall n, UnaryLangFrom A s0 c0 n`. -/
theorem isUniversalFrom_unary_iff {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) :
    IsUniversalFrom A s0 c0 <-> forall n, UnaryLangFrom A s0 c0 n := by
  constructor
  . intro h n; exact h (unaryWord n)
  . intro h w
    have hw : w = unaryWord w.length := by
      induction w with
      | nil => rfl
      | cons u rest ih =>
        cases u
        simp only [unaryWord, List.length_cons, List.replicate_succ]
        exact congrArg (List.cons ()) ih
    rw [hw]; exact h w.length

/-- Unary initial-value universality coincides with `Exists c0, forall n, UnaryLangFrom A s0 c0 n`. -/
theorem isInitialValUniversal_unary_iff {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) :
    IsInitialValUniversal A s0 <-> Exists fun c0 => forall n, UnaryLangFrom A s0 c0 n := by
  simp only [IsInitialValUniversal, isUniversalFrom_unary_iff]

/-- Any vertex appearing in `pathVerts p pi` splits `pi` into two valid subpaths meeting at `r`. -/
theorem validPath_split_of_mem_pathVerts {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q r : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (hmem : Membership.mem (pathVerts p pi) r) :
    Exists fun pi1 => Exists fun pi2 =>
      pi = pi1 ++ pi2 /\ ValidPath A p pi1 r /\ ValidPath A r pi2 q := by
  induction hv with
  | nil p0 =>
    simp only [pathVerts, List.mem_singleton] at hmem
    subst hmem
    exact Exists.intro [] (Exists.intro [] (And.intro rfl (And.intro (ValidPath.nil _) (ValidPath.nil _))))
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    simp only [pathVerts, List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      subst heq
      exact Exists.intro [] (Exists.intro (e :: rest)
        (And.intro rfl (And.intro (ValidPath.nil _) (ValidPath.cons hs hd he hrest))))
    | inr htail =>
      rw [hd] at htail
      cases ih htail with | intro pi1 h1 => cases h1 with | intro pi2 h2 =>
        exact Exists.intro (e :: pi1) (Exists.intro pi2
          (And.intro (by rw [h2.1]; rfl) (And.intro (ValidPath.cons hs hd he h2.2.1) h2.2.2)))

private theorem pathVerts_eq_dropLast_append {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r : Q} {pi : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi r) :
    pathVerts p pi = (pathVerts p pi).dropLast ++ [r] := by
  induction h1 with
  | nil _ => rfl
  | @cons p0 r0 q0 e rest _ hd _ _ ih =>
    simp only [pathVerts]
    subst hd
    have hne : Not (pathVerts e.dst rest = []) := by
      intro hnil; have := pathVerts_length e.dst rest; rw [hnil] at this; simp at this
    rw [List.dropLast_cons_of_ne_nil hne, List.cons_append]
    exact congrArg (List.cons p0) ih

private theorem mem_pathVerts_append_left {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r : Q} {pi1 pi2 : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi1 r) {v : Q} (hv : Membership.mem (pathVerts p pi1) v) :
    Membership.mem (pathVerts p (pi1 ++ pi2)) v := by
  rw [pathVerts_append h1]
  have hsp := pathVerts_eq_dropLast_append h1
  rw [hsp, List.mem_append, List.mem_singleton] at hv
  rw [List.mem_append]
  cases hv with
  | inl hl => exact Or.inl hl
  | inr hr =>
    subst hr
    right
    cases pi2 with
    | nil => simp [pathVerts]
    | cons _ _ => simp [pathVerts]

private theorem mem_pathVerts_append_right {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r : Q} {pi1 pi2 : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi1 r) {v : Q} (hv : Membership.mem (pathVerts r pi2) v) :
    Membership.mem (pathVerts p (pi1 ++ pi2)) v := by
  rw [pathVerts_append h1, List.mem_append]
  exact Or.inr hv

/-- Explicit length ceiling for any executable run that never visits a pump state. -/
def noPumpLenBound {alpha Q : Type} [Finite alpha] [Fintype Q]
    (A : CounterNet alpha Q 1) (c0 : Nat) : Nat :=
  Fintype.card Q * (c0 + Fintype.card Q * maxAbsEffect A + 1)

/-- Removing a negative simple cycle from a valid path strictly increases total path effect
while preserving validity and keeping the visited vertex set a subset. -/
private theorem strip_neg_cycle_effect {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {p q : Q} :
    forall (n : Nat) (pi : List (OCNEdge alpha Q)),
      pi.length = n ->
      ValidPath A p pi q ->
      (forall v, Membership.mem (pathVerts p pi) v -> Not (IsPumpState A v)) ->
      Exists fun k =>
        pi.length < (k + 1) * Fintype.card Q /\
        pathEffect pi <= (Fintype.card Q * maxAbsEffect A : Int) - (k : Int) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro pi hlen hv hnopump
    by_cases hshort : pi.length < Fintype.card Q
    . refine Exists.intro 0 (And.intro (by omega) ?_)
      have hbd := validPath_effect_bounds hv
      have h1 : pathEffect pi <= (pi.length : Int) * (maxAbsEffect A : Int) := by
        have := hbd.1; omega
      have h2 : (pi.length : Int) * (maxAbsEffect A : Int) <= (Fintype.card Q : Int) * (maxAbsEffect A : Int) := by
        have hM : (0 : Int) <= (maxAbsEffect A : Int) := Int.natCast_nonneg _
        have hL : (pi.length : Int) <= (Fintype.card Q : Int) := by omega
        exact Int.mul_le_mul_of_nonneg_right hL hM
      simp only [Nat.cast_zero, Int.sub_zero]
      omega
    . have hge : Fintype.card Q <= pi.length := by omega
      cases exists_simple_cycle_of_len_ge hv hge with
      | intro x h1 => cases h1 with | intro pre h2 => cases h2 with | intro gamma h3 =>
        cases h3 with | intro suf h4 =>
          have hpiEq := h4.1
          have hvPre := h4.2.1
          have hcyc := h4.2.2.1
          have hvSuf := h4.2.2.2
          have hcycPos : 0 < gamma.length := hcyc.2.1
          have hcycLe : gamma.length <= Fintype.card Q := isSimpleCycle_length_le hcyc
          have hneg : pathEffect gamma < 0 := by
            by_cases hnn : 0 <= pathEffect gamma
            . exfalso
              cases obs3_shiftedCycle_good hcyc hnn with
              | intro r hr => cases hr with | intro g' hg' =>
                have hrInPi : Membership.mem (pathVerts p pi) r := by
                  rw [hpiEq]
                  exact mem_pathVerts_append_left (validPath_append hvPre hcyc.1)
                    (mem_pathVerts_append_right hvPre hg'.2.2.2)
                exact hnopump r hrInPi (Exists.intro g' hg'.1)
            . omega
          let pi' := pre ++ suf
          have hv' : ValidPath A p pi' q := validPath_append hvPre hvSuf
          have hlen' : pi'.length < n := by
            simp only [pi', List.length_append]
            have hpl : pi.length = pre.length + gamma.length + suf.length := by
              rw [hpiEq, List.length_append, List.length_append]
            omega
          have hnopump' : forall v, Membership.mem (pathVerts p pi') v -> Not (IsPumpState A v) := by
            intro v hv'm
            apply hnopump v
            rw [hpiEq]
            rw [pathVerts_append hvPre, List.mem_append] at hv'm
            cases hv'm with
            | inl hl =>
              have hpreV : Membership.mem (pathVerts p pre) v := by
                cases hpl : pathVerts p pre with
                | nil => rw [hpl] at hl; cases hl
                | cons a as =>
                  rw [hpl] at hl
                  exact List.mem_of_mem_dropLast hl
              exact mem_pathVerts_append_left (validPath_append hvPre hcyc.1)
                (mem_pathVerts_append_left hvPre hpreV)
            | inr hr =>
              exact mem_pathVerts_append_right (validPath_append hvPre hcyc.1) hr
          cases ih pi'.length hlen' pi' rfl hv' hnopump' with | intro k hk =>
            refine Exists.intro (k + 1) (And.intro ?_ ?_)
            . have hpl : pi.length = pi'.length + gamma.length := by
                simp only [pi', List.length_append]
                rw [hpiEq, List.length_append, List.length_append]; omega
              have hk1 : pi'.length < (k + 1) * Fintype.card Q := hk.1
              have hmul : (k + 1 + 1) * Fintype.card Q = (k + 1) * Fintype.card Q + Fintype.card Q := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
            . have heff : pathEffect pi = pathEffect pi' + pathEffect gamma := by
                simp only [pi', pathEffect_append]
                rw [hpiEq, pathEffect_append, pathEffect_append]; omega
              have hk2 := hk.2
              omega

/-- Any executable run of length `>= noPumpLenBound A c0` must visit some pump state. -/
theorem exists_pump_state_of_len_ge {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {p q : Q} {c0 : Nat} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (hex : ExecutableFrom c0 pi)
    (hlen : noPumpLenBound A c0 <= pi.length) :
    Exists fun r => Membership.mem (pathVerts p pi) r /\ IsPumpState A r := by
  by_cases hEx : Exists fun r => Membership.mem (pathVerts p pi) r /\ IsPumpState A r
  . exact hEx
  . exfalso
    have hnopump : forall v, Membership.mem (pathVerts p pi) v -> Not (IsPumpState A v) :=
      fun v hmem hp => hEx (Exists.intro v (And.intro hmem hp))
    cases strip_neg_cycle_effect pi.length pi rfl hv hnopump with | intro k hk =>
      have hminLe : minPrefixEffect pi <= pathEffect pi := minPrefixEffect_le_pathEffect pi
      have hge0 : 0 <= (c0 : Int) + pathEffect pi := by simp only [ExecutableFrom] at hex; omega
      have hkLe : k <= c0 + Fintype.card Q * maxAbsEffect A := by
        have hk2 := hk.2
        have hcast : ((Fintype.card Q * maxAbsEffect A : Nat) : Int) =
            (Fintype.card Q : Int) * (maxAbsEffect A : Int) := Nat.cast_mul _ _
        omega
      have hmul : (k + 1) * Fintype.card Q <= (c0 + Fintype.card Q * maxAbsEffect A + 1) * Fintype.card Q :=
        Nat.mul_le_mul_right (Fintype.card Q) (by omega)
      have hcomm : (k + 1) * Fintype.card Q = Fintype.card Q * (k + 1) := Nat.mul_comm _ _
      have hcomm2 : (c0 + Fintype.card Q * maxAbsEffect A + 1) * Fintype.card Q = noPumpLenBound A c0 :=
        Nat.mul_comm _ _
      have hk1 := hk.1
      omega

/-- Every unary word of length `>= noPumpLenBound A c0` accepted by `A` belongs to `PumpLangFrom`. -/
theorem unaryLangFrom_imp_pumpLangFrom_of_ge {Q : Type} [Fintype Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 n : Nat}
    (hacc : UnaryLangFrom A s0 c0 n) (hge : noPumpLenBound A c0 <= n) :
    PumpLangFrom A s0 c0 n := by
  rw [unaryLangFrom_iff] at hacc
  cases hacc with | intro qf h1 => cases h1 with | intro pi h2 =>
    cases exists_pump_state_of_len_ge h2.1 h2.2.2.1 (by omega) with | intro r hr =>
      cases validPath_split_of_mem_pathVerts h2.1 hr.1 with
      | intro pi1 hsp1 => cases hsp1 with | intro pi2 hsp2 =>
        refine Exists.intro r (And.intro hr.2
          (Exists.intro qf (Exists.intro pi1 (Exists.intro pi2
            (And.intro hsp2.2.1 (And.intro hsp2.2.2 (And.intro h2.2.1 (And.intro ?_ ?_))))))))
        . rw [<- hsp2.1]; exact h2.2.2.1
        . rw [<- List.length_append, <- hsp2.1]; exact h2.2.2.2

/-! ## Section 2: Linear Forms (Definition 4) and Lemma 5 (`|Q|^3 + 3*|Q|^2` Bound) -/

/-- A single cycle-and-connector segment `gamma^exp ++ tau` inside a linear form. -/
structure LinearCycleSeg (alpha Q : Type) where
  -- Base state where the simple cycle `cycle` starts and ends.
  pivot : Q
  -- Simple cycle attached at `pivot`.
  cycle : List (OCNEdge alpha Q)
  -- Non-negative repetition exponent of `cycle`.
  exp : Nat
  -- Connector path leaving `pivot` to the next segment or target state.
  tail : List (OCNEdge alpha Q)

/-- A linear form `tau_0 ++ gamma_1^{e_1} ++ tau_1 ++ ... ++ gamma_k^{e_k} ++ tau_k`
(Definition 4 of Almagor, Boker, Hofman, and Totzke, CONCUR 2020). -/
structure LinearForm (alpha Q : Type) where
  -- Initial prefix path `tau_0`.
  prefixPath : List (OCNEdge alpha Q)
  -- Sequence of cycle-and-connector segments.
  blocks : List (LinearCycleSeg alpha Q)

/-- Expands a list of linear-form blocks into a concrete edge path. -/
def LinearCycleSeg.expandList {alpha Q : Type} : List (LinearCycleSeg alpha Q) -> List (OCNEdge alpha Q)
  | [] => []
  | b :: rest => repeatPath b.exp b.cycle ++ b.tail ++ LinearCycleSeg.expandList rest

/-- Underlying (exponent-1) path of a list of linear-form blocks. -/
def LinearCycleSeg.underlyingList {alpha Q : Type} : List (LinearCycleSeg alpha Q) -> List (OCNEdge alpha Q)
  | [] => []
  | b :: rest => b.cycle ++ b.tail ++ LinearCycleSeg.underlyingList rest

/-- Expanded edge path represented by a linear form `lf`. -/
def LinearForm.expand {alpha Q : Type} (lf : LinearForm alpha Q) : List (OCNEdge alpha Q) :=
  lf.prefixPath ++ LinearCycleSeg.expandList lf.blocks

/-- Underlying (exponent-1) path of `lf`, whose length is the description length of `lf`. -/
def LinearForm.underlying {alpha Q : Type} (lf : LinearForm alpha Q) : List (OCNEdge alpha Q) :=
  lf.prefixPath ++ LinearCycleSeg.underlyingList lf.blocks

/-- Length of the underlying path `tau_0 gamma_1 tau_1 ... gamma_k tau_k`. -/
def LinearForm.underlyingLength {alpha Q : Type} (lf : LinearForm alpha Q) : Nat :=
  lf.underlying.length

/-- Structural validity of a list of linear-form blocks from current state `cur` to `target`,
requiring every cycle to be simple and every non-negative cycle to start at a nadir (good). -/
def LinearCycleSeg.IsValidList {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) : Q -> List (LinearCycleSeg alpha Q) -> Q -> Prop
  | cur, [], target => cur = target
  | cur, b :: rest, target =>
    cur = b.pivot /\
    IsSimpleCycle A b.pivot b.cycle /\
    (0 <= pathEffect b.cycle -> IsGoodCycle A b.pivot b.cycle) /\
    Exists fun next => ValidPath A b.pivot b.tail next /\ LinearCycleSeg.IsValidList A next rest target

/-- Structural validity of a linear form from `p` to `q` (Definition 4). -/
def LinearForm.IsValid {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (p q : Q) (lf : LinearForm alpha Q) : Prop :=
  Exists fun mid =>
    ValidPath A p lf.prefixPath mid /\ LinearCycleSeg.IsValidList A mid lf.blocks q

/-- Stronger nadir condition: every cycle in `lf` (positive, zero, or negative) starts at a nadir. -/
def LinearForm.AllNadir {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (lf : LinearForm alpha Q) : Prop :=
  forall b, Membership.mem lf.blocks b -> IsNadirCycle A b.pivot b.cycle

/-- Valid linear-form blocks expand to a valid path in `A`. -/
theorem LinearCycleSeg.validPath_expandList {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {cur target : Q} {bs : List (LinearCycleSeg alpha Q)}
    (h : LinearCycleSeg.IsValidList A cur bs target) :
    ValidPath A cur (LinearCycleSeg.expandList bs) target := by
  induction bs generalizing cur with
  | nil =>
    simp only [IsValidList] at h
    subst h
    exact ValidPath.nil _
  | cons b rest ih =>
    simp only [IsValidList] at h
    have hcur := h.1
    subst hcur
    cases h.2.2.2 with | intro next hnext =>
      simp only [expandList]
      exact validPath_append
        (validPath_append (validPath_repeatPath h.2.1.1 b.exp) hnext.1)
        (ih hnext.2)

/-- A valid linear form expands to a valid path from `p` to `q`. -/
theorem LinearForm.validPath_expand {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {lf : LinearForm alpha Q}
    (h : lf.IsValid A p q) : ValidPath A p lf.expand q := by
  cases h with | intro mid hm =>
    exact validPath_append hm.1 (LinearCycleSeg.validPath_expandList hm.2)

/-- Underlying length decomposition of `LinearCycleSeg.underlyingList`. -/
theorem LinearCycleSeg.underlyingList_length {alpha Q : Type} (bs : List (LinearCycleSeg alpha Q)) :
    (LinearCycleSeg.underlyingList bs).length =
      (bs.map (fun b => b.cycle.length + b.tail.length)).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [underlyingList, List.length_append, List.map_cons, List.sum_cons, ih]

/-- Expanded length decomposition of `LinearCycleSeg.expandList`. -/
theorem LinearCycleSeg.expandList_length {alpha Q : Type} (bs : List (LinearCycleSeg alpha Q)) :
    (LinearCycleSeg.expandList bs).length =
      (bs.map (fun b => b.exp * b.cycle.length + b.tail.length)).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [expandList, List.length_append, repeatPath_length, List.map_cons, List.sum_cons, ih]

/-! ### Helper Infrastructure for Lemma 5 (Two-Phase Mark Skeleton & Cycle Compression) -/

private def firstPos {Q : Type} [DecidableEq Q] (v : Q) : List Q -> Nat
  | [] => 0
  | x :: xs => if x = v then 0 else firstPos v xs + 1

private def lastPos {Q : Type} [DecidableEq Q] (v : Q) : List Q -> Nat
  | [] => 0
  | _ :: xs => if Membership.mem xs v then lastPos v xs + 1 else 0

private theorem firstPos_lt {Q : Type} [DecidableEq Q] {v : Q} {xs : List Q}
    (hm : Membership.mem xs v) : firstPos v xs < xs.length := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    simp only [firstPos, List.length_cons]
    by_cases h : x = v
    . rw [ite_eq_left h]; omega
    . rw [ite_eq_right h]
      cases List.mem_cons.mp hm with
      | inl hEq => exact absurd hEq.symm h
      | inr hR => have := ih hR; omega

private theorem firstPos_getElem {Q : Type} [DecidableEq Q] {v : Q} {xs : List Q}
    (hm : Membership.mem xs v) : xs[firstPos v xs]'(firstPos_lt hm) = v := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    by_cases h : x = v
    . simp only [firstPos, h, ite_true, List.getElem_cons_zero]
    . have hR : Membership.mem rest v := by
        cases List.mem_cons.mp hm with
        | inl hEq => exact absurd hEq.symm h
        | inr hT => exact hT
      have hfp : firstPos v (x :: rest) = firstPos v rest + 1 := by simp [firstPos, h]
      simp only [hfp, List.getElem_cons_succ]
      exact ih hR

private theorem firstPos_le {Q : Type} [DecidableEq Q] {v : Q} {xs : List Q}
    {k : Nat} (hk : k < xs.length) (hget : xs[k]'hk = v) : firstPos v xs <= k := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x rest ih =>
    simp only [firstPos]
    by_cases h : x = v
    . rw [ite_eq_left h]; omega
    . rw [ite_eq_right h]
      cases k with
      | zero => simp only [List.getElem_cons_zero] at hget; exact absurd hget h
      | succ k' =>
        simp only [List.getElem_cons_succ] at hget
        have := ih (by simp only [List.length_cons] at hk; omega) hget
        omega

private theorem lastPos_lt {Q : Type} [DecidableEq Q] {v : Q} {xs : List Q}
    (hm : Membership.mem xs v) : lastPos v xs < xs.length := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    simp only [lastPos, List.length_cons]
    by_cases h : Membership.mem rest v
    . rw [ite_eq_left h]; have := ih h; omega
    . rw [ite_eq_right h]; omega

private theorem lastPos_getElem {Q : Type} [DecidableEq Q] {v : Q} {xs : List Q}
    (hm : Membership.mem xs v) : xs[lastPos v xs]'(lastPos_lt hm) = v := by
  induction xs with
  | nil => cases hm
  | cons x rest ih =>
    by_cases h : Membership.mem rest v
    . have hlp : lastPos v (x :: rest) = lastPos v rest + 1 := by simp [lastPos, h]
      simp only [hlp, List.getElem_cons_succ]
      exact ih h
    . have hx : x = v := by
        cases List.mem_cons.mp hm with
        | inl hEq => exact hEq.symm
        | inr hT => exact absurd hT h
      have hlp : lastPos v (x :: rest) = 0 := by simp [lastPos, h]
      simp only [hlp, List.getElem_cons_zero]
      exact hx

private theorem le_lastPos {Q : Type} [DecidableEq Q] {v : Q} {xs : List Q}
    {k : Nat} (hk : k < xs.length) (hget : xs[k]'hk = v) : k <= lastPos v xs := by
  induction xs generalizing k with
  | nil => cases hk
  | cons x rest ih =>
    simp only [lastPos]
    cases k with
    | zero => omega
    | succ k' =>
      simp only [List.getElem_cons_succ] at hget
      have hmem : Membership.mem rest v := by
        rw [<- hget]
        exact List.getElem_mem _
      rw [ite_eq_left hmem]
      have := ih (by simp only [List.length_cons] at hk; omega) hget
      omega

private theorem pathVerts_getElem_zero {alpha Q : Type} (p : Q) (pi : List (OCNEdge alpha Q)) :
    (pathVerts p pi)[0]'(by rw [pathVerts_length]; omega) = p := by
  cases pi <;> rfl

private theorem pathVerts_getElem_last {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) :
    (pathVerts p pi)[pi.length]'(by rw [pathVerts_length]; omega) = q := by
  induction hv with
  | nil _ => rfl
  | @cons p0 r0 q0 e rest _ hd _ _ ih =>
    subst hd
    simp only [pathVerts, List.length_cons, List.getElem_cons_succ]
    exact ih

private theorem pathVerts_getElem_edge {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (k : Nat) (hk : k < pi.length) :
    (pathVerts p pi)[k]'(by rw [pathVerts_length]; omega) = (pi[k]'hk).src /\
    (pathVerts p pi)[k + 1]'(by rw [pathVerts_length]; omega) = (pi[k]'hk).dst := by
  induction hv generalizing k with
  | nil _ => cases hk
  | @cons p0 r0 q0 e rest hs hd _ _ ih =>
    subst hd
    cases k with
    | zero =>
      simp only [pathVerts, List.getElem_cons_zero, List.getElem_cons_succ]
      exact And.intro hs.symm (pathVerts_getElem_zero e.dst rest)
    | succ k' =>
      simp only [pathVerts, List.getElem_cons_succ]
      exact ih k' (by simp only [List.length_cons] at hk; omega)

private theorem validPath_slice {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (i j : Nat) (hij : i <= j) (hj : j <= pi.length) :
    ValidPath A ((pathVerts p pi)[i]'(by rw [pathVerts_length]; omega))
      ((pi.drop i).take (j - i))
      ((pathVerts p pi)[j]'(by rw [pathVerts_length]; omega)) := by
  induction hv generalizing i j with
  | nil p0 =>
    simp only [List.length_nil] at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    exact ValidPath.nil _
  | @cons p0 r0 q0 e rest hs hd he hrest ih =>
    subst hd
    simp only [List.length_cons] at hj
    cases i with
    | zero =>
      cases j with
      | zero => exact ValidPath.nil _
      | succ j' =>
        simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, pathVerts,
          List.getElem_cons_zero, List.getElem_cons_succ]
        have hsub := ih 0 j' (Nat.zero_le _) (by omega)
        simp only [List.drop_zero, Nat.sub_zero] at hsub
        rw [pathVerts_getElem_zero] at hsub
        exact ValidPath.cons hs rfl he hsub
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.drop_succ_cons, Nat.succ_sub_succ_eq_sub, pathVerts, List.getElem_cons_succ]
        exact ih i' j' (by omega) (by omega)

private theorem mem_pathVerts_cycle_src_dst {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {x y : Q} {gamma : List (OCNEdge alpha Q)}
    (hv : ValidPath A x gamma x) (hne : Not (gamma = []))
    (hm : Membership.mem (pathVerts x gamma) y) :
    (Exists fun e => Membership.mem gamma e /\ e.src = y) /\
    (Exists fun e => Membership.mem gamma e /\ e.dst = y) := by
  have hlen : 0 < gamma.length := by cases gamma with | nil => exact absurd rfl hne | cons _ _ => simp
  have hget : Exists fun k => Exists fun (hk : k < (pathVerts x gamma).length) => (pathVerts x gamma)[k]'hk = y := by
    rw [List.mem_iff_getElem] at hm
    cases hm with | intro k hk => cases hk with | intro hlt heq => exact Exists.intro k (Exists.intro hlt heq)
  cases hget with | intro k hk => cases hk with | intro hlt heq =>
    have hvl : (pathVerts x gamma).length = gamma.length + 1 := pathVerts_length x gamma
    constructor
    . by_cases hltG : k < gamma.length
      . refine Exists.intro (gamma[k]'hltG) (And.intro (List.getElem_mem hltG) ?_)
        rw [<- (pathVerts_getElem_edge hv k hltG).1]; exact heq
      . have hkEq : k = gamma.length := by omega
        have hyx : y = x := by
          rw [<- heq]
          have hlast := pathVerts_getElem_last hv
          have h0 : (pathVerts x gamma)[k]'hlt = (pathVerts x gamma)[gamma.length]'(by omega) := by
            subst hkEq; rfl
          rw [h0, hlast]
        refine Exists.intro (gamma[0]'hlen) (And.intro (List.getElem_mem hlen) ?_)
        rw [<- (pathVerts_getElem_edge hv 0 hlen).1, pathVerts_getElem_zero, hyx]
    . by_cases hk0 : k = 0
      . have hyx : y = x := by
          rw [<- heq]
          have h0 : (pathVerts x gamma)[k]'hlt = (pathVerts x gamma)[0]'(by omega) := by
            subst hk0; rfl
          rw [h0, pathVerts_getElem_zero]
        have hlastIdx : gamma.length - 1 < gamma.length := by omega
        refine Exists.intro (gamma[gamma.length - 1]'hlastIdx) (And.intro (List.getElem_mem hlastIdx) ?_)
        have hed := (pathVerts_getElem_edge hv (gamma.length - 1) hlastIdx).2
        have hidx : gamma.length - 1 + 1 = gamma.length := by omega
        have hlast := pathVerts_getElem_last hv
        have hgetEq : (pathVerts x gamma)[gamma.length - 1 + 1]'(by omega) =
            (pathVerts x gamma)[gamma.length]'(by omega) := by
          simp only [hidx]
        rw [<- hed, hgetEq, hlast, hyx]
      . have hkm1 : k - 1 < gamma.length := by omega
        refine Exists.intro (gamma[k - 1]'hkm1) (And.intro (List.getElem_mem hkm1) ?_)
        have hed := (pathVerts_getElem_edge hv (k - 1) hkm1).2
        have hidx : k - 1 + 1 = k := by omega
        have hgetEq : (pathVerts x gamma)[k - 1 + 1]'(by omega) = (pathVerts x gamma)[k]'hlt := by
          simp only [hidx]
        rw [<- hed, hgetEq, heq]

/-- Moving a good cycle `gamma'` (`minPrefixEffect = 0`, same effect as `gamma`) earlier in a path
preserves executability, total length, and total effect. -/
private theorem move_good_cycle_earlier {alpha Q : Type} {c : Nat}
    {p1 p2 p3 gamma gamma' : List (OCNEdge alpha Q)}
    (hex : ExecutableFrom c (p1 ++ p2 ++ gamma ++ p3))
    (heff : pathEffect gamma' = pathEffect gamma)
    (hnn : 0 <= pathEffect gamma')
    (hmin : minPrefixEffect gamma' = 0) :
    ExecutableFrom c (p1 ++ gamma' ++ p2 ++ p3) /\
    pathEffect (p1 ++ gamma' ++ p2 ++ p3) = pathEffect (p1 ++ p2 ++ gamma ++ p3) := by
  have heffEq : pathEffect (p1 ++ gamma' ++ p2 ++ p3) = pathEffect (p1 ++ p2 ++ gamma ++ p3) := by
    simp only [pathEffect_append, heff]; omega
  refine And.intro ?_ heffEq
  have hleG : minPrefixEffect gamma <= 0 := minPrefixEffect_nonpos gamma
  have hle2 : minPrefixEffect p2 <= 0 := minPrefixEffect_nonpos p2
  simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append] at hex
  simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append]
  rw [hmin, heff]
  omega

/-- Moving a negative nadir cycle `gamma'` (`minPrefixEffect = pathEffect < 0`, same effect as `gamma`)
later in a path preserves executability, total length, and total effect. -/
private theorem move_neg_nadir_cycle_later {alpha Q : Type} {c : Nat}
    {p1 p2 p3 gamma gamma' : List (OCNEdge alpha Q)}
    (hex : ExecutableFrom c (p1 ++ gamma ++ p2 ++ p3))
    (heff : pathEffect gamma' = pathEffect gamma)
    (hneg : pathEffect gamma' < 0)
    (hmin : minPrefixEffect gamma' = pathEffect gamma') :
    ExecutableFrom c (p1 ++ p2 ++ gamma' ++ p3) /\
    pathEffect (p1 ++ p2 ++ gamma' ++ p3) = pathEffect (p1 ++ gamma ++ p2 ++ p3) := by
  have heffEq : pathEffect (p1 ++ p2 ++ gamma' ++ p3) = pathEffect (p1 ++ gamma ++ p2 ++ p3) := by
    simp only [pathEffect_append, heff]; omega
  refine And.intro ?_ heffEq
  have hleG : minPrefixEffect gamma <= pathEffect gamma := minPrefixEffect_le_pathEffect gamma
  have hle2 : minPrefixEffect p2 <= pathEffect p2 := minPrefixEffect_le_pathEffect p2
  simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append] at hex
  simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append]
  rw [hmin, heff]
  omega

/-- One mark station used during Phase 1 and Phase 2 of Lemma 5. -/
private structure MarkedSlot (alpha Q : Type) where
  -- State at this mark position.
  node : Q
  -- Good (non-negative nadir) simple cycles attached at `node`.
  posCyc : List (List (OCNEdge alpha Q))
  -- Negative nadir simple cycles attached at `node`.
  negCyc : List (List (OCNEdge alpha Q))
  -- Outgoing skeleton segment to the next mark station (empty on the last station).
  seg : List (OCNEdge alpha Q)

private def slotPath {alpha Q : Type} (s : MarkedSlot alpha Q) : List (OCNEdge alpha Q) :=
  s.posCyc.flatten ++ s.negCyc.flatten ++ s.seg

private def slotsFlatten {alpha Q : Type} (slots : List (MarkedSlot alpha Q)) : List (OCNEdge alpha Q) :=
  (slots.map slotPath).flatten

private theorem slotsFlatten_append {alpha Q : Type} (s1 s2 : List (MarkedSlot alpha Q)) :
    slotsFlatten (s1 ++ s2) = slotsFlatten s1 ++ slotsFlatten s2 := by
  simp [slotsFlatten]

private theorem slotsFlatten_singleton {alpha Q : Type} (s : MarkedSlot alpha Q) :
    slotsFlatten [s] = slotPath s := by
  simp [slotsFlatten]

private def segEdges {alpha Q : Type} (slots : List (MarkedSlot alpha Q)) : Nat :=
  (slots.map (fun s => s.seg.length)).sum

private def MarkedValid {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (p q : Q) (slots : List (MarkedSlot alpha Q)) : Prop :=
  (0 < slots.length) /\
  (forall (h0 : 0 < slots.length), (slots[0]'h0).node = p) /\
  (forall (hl : slots.length - 1 < slots.length),
    (slots[slots.length - 1]'hl).node = q /\ (slots[slots.length - 1]'hl).seg = []) /\
  (forall i (hi : i < slots.length),
    (forall g, Membership.mem (slots[i]'hi).posCyc g -> IsGoodCycle A (slots[i]'hi).node g) /\
    (forall g, Membership.mem (slots[i]'hi).negCyc g ->
      IsNadirCycle A (slots[i]'hi).node g /\ pathEffect g < 0) /\
    (forall (hi1 : i + 1 < slots.length),
      ValidPath A (slots[i]'hi).node (slots[i]'hi).seg (slots[i + 1]'hi1).node) /\
    (Not ((slots[i]'hi).posCyc = []) ->
      forall j (hj : j < i), Not ((slots[j]'(by omega)).node = (slots[i]'hi).node)) /\
    (Not ((slots[i]'hi).negCyc = []) ->
      forall j (hj : j < slots.length), i < j -> Not ((slots[j]'hj).node = (slots[i]'hi).node)) /\
    (forall e, Membership.mem (slots[i]'hi).seg e ->
      (Exists fun a => Exists fun (ha : a < slots.length) => a <= i /\ (slots[a]'ha).node = e.src) /\
      (Exists fun b => Exists fun (hb : b < slots.length) => i < b /\ (slots[b]'hb).node = e.dst)))

private def markIndexSet {Q : Type} [DecidableEq Q] (vs : List Q) : Finset Nat :=
  Union.union (vs.toFinset.image (fun v => firstPos v vs)) (vs.toFinset.image (fun v => lastPos v vs))

private theorem markIndexSet_card_le {Q : Type} [Fintype Q] [DecidableEq Q] (vs : List Q) :
    (markIndexSet vs).card <= 2 * Fintype.card Q := by
  have h1 : (markIndexSet vs).card <=
      (vs.toFinset.image (fun v => firstPos v vs)).card +
      (vs.toFinset.image (fun v => lastPos v vs)).card := Finset.card_union_le _ _
  have h2 : (vs.toFinset.image (fun v => firstPos v vs)).card <= vs.toFinset.card := Finset.card_image_le
  have h3 : (vs.toFinset.image (fun v => lastPos v vs)).card <= vs.toFinset.card := Finset.card_image_le
  have h4 : vs.toFinset.card <= Fintype.card Q := Finset.card_le_univ _
  omega

private def markIndices {Q : Type} [DecidableEq Q] (vs : List Q) : List Nat :=
  (List.range vs.length).filter (fun k => decide (Membership.mem (markIndexSet vs) k))

private theorem mem_markIndices_iff {Q : Type} [DecidableEq Q] (vs : List Q) (k : Nat) :
    Membership.mem (markIndices vs) k <-> k < vs.length /\ Membership.mem (markIndexSet vs) k := by
  simp [markIndices, List.mem_filter, List.mem_range]

private theorem markIndices_pairwise_lt {Q : Type} [DecidableEq Q] (vs : List Q) :
    List.Pairwise (fun a b => a < b) (markIndices vs) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private theorem markIndices_length_le {Q : Type} [Fintype Q] [DecidableEq Q] (vs : List Q) :
    (markIndices vs).length <= 2 * Fintype.card Q := by
  have hnd : (markIndices vs).Nodup :=
    List.Pairwise.imp (fun {a b} (h : a < b) => Nat.ne_of_lt h) (markIndices_pairwise_lt vs)
  have hsub : (markIndices vs).toFinset <= markIndexSet vs := by
    intro k hk
    rw [List.mem_toFinset, mem_markIndices_iff] at hk
    exact hk.2
  have hc1 : (markIndices vs).length = (markIndices vs).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have hc2 : (markIndices vs).toFinset.card <= (markIndexSet vs).card := Finset.card_le_card hsub
  have hc3 := markIndexSet_card_le vs
  omega

private theorem pairwise_lt_getElem {l : List Nat} (hp : List.Pairwise (fun a b => a < b) l) :
    forall {i j : Nat} (hi : i < l.length) (hj : j < l.length), i < j -> l[i]'hi < l[j]'hj := by
  induction hp with
  | nil => intro i _ hi; cases hi
  | @cons a rest ha _ ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ha _ (List.getElem_mem _)
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih (by simp only [List.length_cons] at hi; omega)
          (by simp only [List.length_cons] at hj; omega) (by omega)

private theorem pairwise_lt_le_getElem {l : List Nat} (hp : List.Pairwise (fun a b => a < b) l)
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i <= j) : l[i]'hi <= l[j]'hj := by
  by_cases hEq : i = j
  . subst hEq; exact Nat.le_refl _
  . exact Nat.le_of_lt (pairwise_lt_getElem hp hi hj (by omega))

private theorem list_slice_concat {alpha : Type} (pi : List alpha) :
    forall (ts : List Nat),
      List.Pairwise (fun a b => a < b) ts ->
      (forall t, Membership.mem ts t -> t <= pi.length) ->
      forall (hpos : 0 < ts.length),
        ((List.range ts.length).map fun i =>
          if hi1 : i + 1 < ts.length then
            (pi.drop (ts[i]'(by omega))).take (ts[i + 1]'hi1 - ts[i]'(by omega))
          else []).flatten =
        (pi.drop (ts[0]'hpos)).take (ts[ts.length - 1]'(by omega) - ts[0]'hpos) := by
  intro ts
  induction ts with
  | nil => intro _ _ hpos; cases hpos
  | cons t0 rest ih =>
    intro hp hbd _
    cases rest with
    | nil =>
      simp only [List.length_singleton, List.range_one, List.map_singleton, Nat.sub_self,
        List.take_zero, List.flatten_cons, List.flatten_nil, List.append_nil]
      rfl
    | cons t1 rest2 =>
      have hpR : List.Pairwise (fun a b => a < b) (t1 :: rest2) := (List.pairwise_cons.mp hp).2
      have ht01 : t0 < t1 := (List.pairwise_cons.mp hp).1 t1 List.mem_cons_self
      have hbdR : forall t, Membership.mem (t1 :: rest2) t -> t <= pi.length :=
        fun t ht => hbd t (List.mem_cons_of_mem t0 ht)
      have hih := ih hpR hbdR (by simp)
      have hrg : List.range (t0 :: t1 :: rest2).length =
          0 :: (List.range (t1 :: rest2).length).map (fun k => k + 1) := by
        simp only [List.length_cons, List.range_succ_eq_map]
      rw [hrg, List.map_cons, List.map_map, List.flatten_cons]
      have hmapEq : (List.map (Function.comp (fun i =>
            if hi1 : i + 1 < (t0 :: t1 :: rest2).length then
              (pi.drop ((t0 :: t1 :: rest2)[i]'(by omega))).take
                ((t0 :: t1 :: rest2)[i + 1]'hi1 - (t0 :: t1 :: rest2)[i]'(by omega))
            else []) (fun k => k + 1)) (List.range (t1 :: rest2).length)) =
          (List.range (t1 :: rest2).length).map (fun i =>
            if hi1 : i + 1 < (t1 :: rest2).length then
              (pi.drop ((t1 :: rest2)[i]'(by omega))).take
                ((t1 :: rest2)[i + 1]'hi1 - (t1 :: rest2)[i]'(by omega))
            else []) := by
        apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        simp only [List.length_cons] at hi
        dsimp only [Function.comp]
        by_cases h1 : i + 1 < (t1 :: rest2).length
        . have h2 : i + 1 + 1 < (t0 :: t1 :: rest2).length := by
            simp only [List.length_cons] at h1; simp only [List.length_cons]; omega
          simp only [h1, h2, dite_true, List.getElem_cons_succ]
        . have h2 : Not (i + 1 + 1 < (t0 :: t1 :: rest2).length) := by
            simp only [List.length_cons] at h1; simp only [List.length_cons]; omega
          simp only [h1, h2, dite_false]
      rw [hmapEq, hih]
      have hhead : (if hi1 : 0 + 1 < (t0 :: t1 :: rest2).length then
          (pi.drop ((t0 :: t1 :: rest2)[0]'(by simp))).take
            ((t0 :: t1 :: rest2)[0 + 1]'hi1 - (t0 :: t1 :: rest2)[0]'(by simp))
          else []) = (pi.drop t0).take (t1 - t0) := by
        have hlt : 0 + 1 < (t0 :: t1 :: rest2).length := by simp
        simp only [hlt, dite_true, List.getElem_cons_zero, List.getElem_cons_succ]
      rw [hhead]
      have hlastGe : t1 <= (t1 :: rest2)[(t1 :: rest2).length - 1]'(by simp) :=
        pairwise_lt_le_getElem hpR (i := 0) (j := (t1 :: rest2).length - 1) (by simp) (by simp) (Nat.zero_le _)
      have hlastEq : (t0 :: t1 :: rest2)[(t0 :: t1 :: rest2).length - 1]'(by simp) =
          (t1 :: rest2)[(t1 :: rest2).length - 1]'(by simp) := by
        simp only [List.length_cons, Nat.add_sub_cancel]
        rfl
      simp only [List.getElem_cons_zero]
      rw [hlastEq]
      let tEnd := (t1 :: rest2)[(t1 :: rest2).length - 1]'(by simp)
      have hsub1 : tEnd - t0 = (t1 - t0) + (tEnd - t1) := by omega
      have hdrop : (pi.drop t0).drop (t1 - t0) = pi.drop t1 := by
        rw [List.drop_drop, show t0 + (t1 - t0) = t1 by omega]
      rw [hsub1, List.take_add, hdrop]

/-- Initial mark-skeleton decomposition of any valid path `pi`. -/
private theorem init_marked_decomp {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) :
    Exists fun slots : List (MarkedSlot alpha Q) =>
      MarkedValid A p q slots /\
      slots.length <= 2 * Fintype.card Q /\
      slotsFlatten slots = pi := by
  let vs := pathVerts p pi
  let ts := markIndices vs
  have hvsLen : vs.length = pi.length + 1 := pathVerts_length p pi
  have hpMem : Membership.mem vs p := by
    have h0 : 0 < vs.length := by omega
    rw [<- pathVerts_getElem_zero p pi]
    exact List.getElem_mem h0
  have hqMem : Membership.mem vs q := by
    have hl : pi.length < vs.length := by omega
    rw [<- pathVerts_getElem_last hv]
    exact List.getElem_mem hl
  have h0InSet : Membership.mem (markIndexSet vs) 0 := by
    simp only [markIndexSet, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    left
    refine Exists.intro p (And.intro hpMem ?_)
    have hle := firstPos_le (v := p) (xs := vs) (k := 0) (by omega) (pathVerts_getElem_zero p pi)
    omega
  have hlInSet : Membership.mem (markIndexSet vs) pi.length := by
    simp only [markIndexSet, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    right
    refine Exists.intro q (And.intro hqMem ?_)
    have hge := le_lastPos (v := q) (xs := vs) (k := pi.length) (by omega) (pathVerts_getElem_last hv)
    have hlt := lastPos_lt hqMem
    omega
  have h0InTs : Membership.mem ts 0 := (mem_markIndices_iff vs 0).mpr (And.intro (by omega) h0InSet)
  have hlInTs : Membership.mem ts pi.length := (mem_markIndices_iff vs pi.length).mpr (And.intro (by omega) hlInSet)
  have htsPos : 0 < ts.length := by
    cases h : ts with
    | nil => rw [h] at h0InTs; cases h0InTs
    | cons _ _ => simp
  have htsPW : List.Pairwise (fun a b => a < b) ts := markIndices_pairwise_lt vs
  have htsBd : forall t, Membership.mem ts t -> t <= pi.length := by
    intro t ht; have := ((mem_markIndices_iff vs t).mp ht).1; omega
  have htsFirst : ts[0]'htsPos = 0 := by
    cases List.mem_iff_getElem.mp h0InTs with | intro idx hidx => cases hidx with | intro hlt heq =>
      have hle := pairwise_lt_le_getElem htsPW htsPos hlt (Nat.zero_le idx)
      omega
  have htsLast : ts[ts.length - 1]'(by omega) = pi.length := by
    cases List.mem_iff_getElem.mp hlInTs with | intro idx hidx => cases hidx with | intro hlt heq =>
      have hle1 := pairwise_lt_le_getElem htsPW hlt (by omega : ts.length - 1 < ts.length) (by omega)
      have hle2 := htsBd (ts[ts.length - 1]'(by omega)) (List.getElem_mem (by omega : ts.length - 1 < ts.length))
      rw [heq] at hle1; omega
  let slots : List (MarkedSlot alpha Q) :=
    (List.range ts.length).map fun i =>
      if hi : i < ts.length then
        let ti := ts[i]'hi
        let hti : ti < vs.length := by have := htsBd ti (List.getElem_mem hi); omega
        { node := vs[ti]'hti
          posCyc := []
          negCyc := []
          seg :=
            if hi1 : i + 1 < ts.length then
              (pi.drop ti).take (ts[i + 1]'hi1 - ti)
            else [] }
      else { node := p, posCyc := [], negCyc := [], seg := [] }
  have hslLen : slots.length = ts.length := by simp [slots]
  refine Exists.intro slots (And.intro ?_ (And.intro (by rw [hslLen]; exact markIndices_length_le vs) ?_))
  . refine And.intro (by omega) (And.intro ?_ (And.intro ?_ ?_))
    . intro h0
      simp only [slots, List.getElem_map, List.getElem_range, htsPos, dite_true]
      simp only [htsFirst, vs, pathVerts_getElem_zero]
    . intro hl
      have hl' : ts.length - 1 < ts.length := by omega
      have hnot : Not (ts.length - 1 + 1 < ts.length) := by omega
      have hgetLast : slots[slots.length - 1]'hl = slots[ts.length - 1]'(by omega) := by
        simp only [hslLen]
      rw [hgetLast]
      simp only [slots, List.getElem_map, List.getElem_range, hl', dite_true, hnot, dite_false]
      exact And.intro (by simp only [htsLast, vs, pathVerts_getElem_last hv]) trivial
    . intro i hi
      have hi' : i < ts.length := by omega
      have hsi : (slots[i]'hi).node = vs[ts[i]'hi']'(by have := htsBd _ (List.getElem_mem hi'); omega) := by
        simp only [slots, List.getElem_map, List.getElem_range, hi', dite_true]
      have hposEmpty : (slots[i]'hi).posCyc = [] := by
        simp only [slots, List.getElem_map, List.getElem_range, hi', dite_true]
      have hnegEmpty : (slots[i]'hi).negCyc = [] := by
        simp only [slots, List.getElem_map, List.getElem_range, hi', dite_true]
      refine And.intro (fun _ h => by rw [hposEmpty] at h; cases h)
        (And.intro (fun _ h => by rw [hnegEmpty] at h; cases h)
          (And.intro ?_ (And.intro (fun h => absurd hposEmpty h)
            (And.intro (fun h => absurd hnegEmpty h) ?_))))
      . intro hi1
        have hi1' : i + 1 < ts.length := by omega
        have hsegEq : (slots[i]'hi).seg = (pi.drop (ts[i]'hi')).take (ts[i + 1]'hi1' - ts[i]'hi') := by
          simp only [slots, List.getElem_map, List.getElem_range, hi', hi1', dite_true]
        have hnextNode : (slots[i + 1]'hi1).node =
            vs[ts[i + 1]'hi1']'(by have := htsBd _ (List.getElem_mem hi1'); omega) := by
          simp only [slots, List.getElem_map, List.getElem_range, hi1', dite_true]
        rw [hsi, hsegEq, hnextNode]
        exact validPath_slice hv (ts[i]'hi') (ts[i + 1]'hi1')
          (Nat.le_of_lt (pairwise_lt_getElem htsPW hi' hi1' (Nat.lt_succ_self i)))
          (htsBd _ (List.getElem_mem hi1'))
      . intro e he
        by_cases hi1' : i + 1 < ts.length
        . have hsegEq : (slots[i]'hi).seg = (pi.drop (ts[i]'hi')).take (ts[i + 1]'hi1' - ts[i]'hi') := by
            simp only [slots, List.getElem_map, List.getElem_range, hi', hi1', dite_true]
          rw [hsegEq, List.mem_iff_getElem] at he
          cases he with | intro d hd => cases hd with | intro hdlt hdeq =>
            have hltTi : ts[i]'hi' < ts[i + 1]'hi1' :=
              pairwise_lt_getElem htsPW hi' hi1' (Nat.lt_succ_self i)
            have hlePi : ts[i + 1]'hi1' <= pi.length := htsBd _ (List.getElem_mem hi1')
            have hdBd : d < ts[i + 1]'hi1' - ts[i]'hi' := by
              simp only [List.length_take, List.length_drop] at hdlt; omega
            have hkLt : ts[i]'hi' + d < pi.length := by omega
            have heEq : pi[ts[i]'hi' + d]'hkLt = e := by
              rw [<- hdeq, List.getElem_take, List.getElem_drop]
            have hsrcVs : vs[ts[i]'hi' + d]'(by omega) = e.src := by
              rw [<- heEq]; exact (pathVerts_getElem_edge hv (ts[i]'hi' + d) hkLt).1
            have hdstVs : vs[ts[i]'hi' + d + 1]'(by omega) = e.dst := by
              rw [<- heEq]; exact (pathVerts_getElem_edge hv (ts[i]'hi' + d) hkLt).2
            have hsrcMem : Membership.mem vs e.src := by rw [<- hsrcVs]; exact List.getElem_mem _
            have hdstMem : Membership.mem vs e.dst := by rw [<- hdstVs]; exact List.getElem_mem _
            constructor
            . have hfpIn : Membership.mem ts (firstPos e.src vs) := by
                rw [mem_markIndices_iff]
                refine And.intro (firstPos_lt hsrcMem) ?_
                simp only [markIndexSet, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
                exact Or.inl (Exists.intro e.src (And.intro hsrcMem rfl))
              cases List.mem_iff_getElem.mp hfpIn with | intro a ha => cases ha with | intro halt haeq =>
                have haSl : a < slots.length := by omega
                have hfpLe : firstPos e.src vs <= ts[i]'hi' + d := firstPos_le (by omega) hsrcVs
                have hfpLt : ts[a]'halt < ts[i + 1]'hi1' := by omega
                have haLe : a <= i := by
                  by_cases hgt : i < a
                  . have h1 := pairwise_lt_le_getElem htsPW hi1' halt (by omega); omega
                  . omega
                refine Exists.intro a (Exists.intro haSl (And.intro haLe ?_))
                simp only [slots, List.getElem_map, List.getElem_range, halt, dite_true, haeq]
                exact firstPos_getElem hsrcMem
            . have hlpIn : Membership.mem ts (lastPos e.dst vs) := by
                rw [mem_markIndices_iff]
                refine And.intro (lastPos_lt hdstMem) ?_
                simp only [markIndexSet, Finset.mem_union, Finset.mem_image, List.mem_toFinset]
                exact Or.inr (Exists.intro e.dst (And.intro hdstMem rfl))
              cases List.mem_iff_getElem.mp hlpIn with | intro b hb => cases hb with | intro hblt hbeq =>
                have hbSl : b < slots.length := by omega
                have hlpGe : ts[i]'hi' + d + 1 <= lastPos e.dst vs := le_lastPos (by omega) hdstVs
                have hlpGt : ts[i]'hi' < ts[b]'hblt := by omega
                have hbGt : i < b := by
                  by_cases hle : b <= i
                  . have h1 := pairwise_lt_le_getElem htsPW hblt hi' hle; omega
                  . omega
                refine Exists.intro b (Exists.intro hbSl (And.intro hbGt ?_))
                simp only [slots, List.getElem_map, List.getElem_range, hblt, dite_true, hbeq]
                exact lastPos_getElem hdstMem
        . have hsegNil : (slots[i]'hi).seg = [] := by
            simp only [slots, List.getElem_map, List.getElem_range, hi', hi1', dite_true, dite_false]
          rw [hsegNil] at he; cases he
  . simp only [slotsFlatten, slots, List.map_map]
    have hmap : List.map (Function.comp slotPath fun i =>
        if hi : i < ts.length then
          { node := vs[ts[i]'hi]'(by have := htsBd _ (List.getElem_mem hi); omega),
            posCyc := [], negCyc := [],
            seg := if hi1 : i + 1 < ts.length then (pi.drop (ts[i]'hi)).take (ts[i + 1]'hi1 - ts[i]'hi) else [] }
        else { node := p, posCyc := [], negCyc := [], seg := [] }) (List.range ts.length) =
        (List.range ts.length).map (fun i =>
          if hi1 : i + 1 < ts.length then
            (pi.drop (ts[i]'(by omega))).take (ts[i + 1]'hi1 - ts[i]'(by omega))
          else []) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      dsimp only [Function.comp]
      simp only [hi, dite_true, slotPath, List.flatten_nil, List.nil_append]
    rw [hmap, list_slice_concat pi ts htsPW htsBd htsPos, htsFirst, htsLast]
    simp only [List.drop_zero, Nat.sub_zero, List.take_length]

/-- Phase 1 of Lemma 5: iteratively relocates every simple cycle out of skeleton segments onto
the first/last mark of its nadir vertex while keeping executability, length, and effect exact. -/
private theorem phase1_elim_seg_cycles {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {p q : Q} {c : Nat} :
    forall (budget : Nat) (slots : List (MarkedSlot alpha Q)),
      segEdges slots = budget ->
      MarkedValid A p q slots ->
      ExecutableFrom c (slotsFlatten slots) ->
      Exists fun slots' : List (MarkedSlot alpha Q) =>
        MarkedValid A p q slots' /\
        slots'.length = slots.length /\
        (forall i (hi : i < slots'.length), (slots'[i]'hi).seg.length < Fintype.card Q) /\
        ExecutableFrom c (slotsFlatten slots') /\
        (slotsFlatten slots').length = (slotsFlatten slots).length /\
        pathEffect (slotsFlatten slots') = pathEffect (slotsFlatten slots) := by
  intro budget
  induction budget using Nat.strong_induction_on with
  | h budget ih =>
    intro slots hbud hmv hex
    by_cases hall : forall i (hi : i < slots.length), (slots[i]'hi).seg.length < Fintype.card Q
    . exact Exists.intro slots (And.intro hmv (And.intro rfl (And.intro hall (And.intro hex (And.intro rfl rfl)))))
    . have hexLong : Exists fun i => Exists fun (hi : i < slots.length) =>
          Fintype.card Q <= (slots[i]'hi).seg.length := by
        by_cases hE : Exists fun i => Exists fun (hi : i < slots.length) =>
            Fintype.card Q <= (slots[i]'hi).seg.length
        . exact hE
        . exfalso; apply hall; intro i hi
          by_cases hlt : (slots[i]'hi).seg.length < Fintype.card Q
          . exact hlt
          . exact absurd (Exists.intro i (Exists.intro hi (by omega))) hE
      cases hexLong with | intro i h1 => cases h1 with | intro hi hlenI =>
        have hcardPos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr (Nonempty.intro p)
        have hi1 : i + 1 < slots.length := by
          by_cases hlt : i + 1 < slots.length
          . exact hlt
          . exfalso
            have hiEq : i = slots.length - 1 := by omega
            have hsegNil := (hmv.2.2.1 (by omega)).2
            have h0 : (slots[i]'hi).seg = [] := by
              have hEq : slots[i]'hi = slots[slots.length - 1]'(by omega) := by congr 1
              rw [hEq, hsegNil]
            rw [h0] at hlenI; simp at hlenI; omega
        have hvSeg := (hmv.2.2.2 i hi).2.2.1 hi1
        cases exists_simple_cycle_of_len_ge hvSeg hlenI with
        | intro x hx => cases hx with | intro pre hpre => cases hpre with | intro gamma hgam =>
          cases hgam with | intro suf hsuf =>
            have hsegEq := hsuf.1
            have hvPre := hsuf.2.1
            have hcyc := hsuf.2.2.1
            have hvSuf := hsuf.2.2.2
            have hcycPos : 0 < gamma.length := hcyc.2.1
            have hcycNe : Not (gamma = []) := by intro h; rw [h] at hcycPos; simp at hcycPos
            cases obs3_shiftedCycle_nadir hcyc with
            | intro y hy => cases hy with | intro g1 hg1 => cases hg1 with | intro g2 hg2 =>
              let gamma' := g2 ++ g1
              have hgam'Nadir : IsNadirCycle A y gamma' := hg2.2.2.2.1
              have hgam'Eff : pathEffect gamma' = pathEffect gamma := hg2.2.2.2.2.2
              have hgam'Len : gamma'.length = gamma.length := hg2.2.2.2.2.1
              have hyInG : Membership.mem (pathVerts x gamma) y := by
                rw [hg2.1]
                exact mem_pathVerts_append_right hg2.2.1 (by cases g2 <;> simp [pathVerts])
              have hsrcdst := mem_pathVerts_cycle_src_dst hcyc.1 hcycNe hyInG
              cases hsrcdst.1 with | intro e1 he1 =>
                cases hsrcdst.2 with | intro e2 he2 =>
                  have he1Seg : Membership.mem (slots[i]'hi).seg e1 := by
                    rw [hsegEq, List.mem_append, List.mem_append]; exact Or.inl (Or.inr he1.1)
                  have he2Seg : Membership.mem (slots[i]'hi).seg e2 := by
                    rw [hsegEq, List.mem_append, List.mem_append]; exact Or.inl (Or.inr he2.1)
                  have hcov1 := ((hmv.2.2.2 i hi).2.2.2.2.2 e1 he1Seg).1
                  have hcov2 := ((hmv.2.2.2 i hi).2.2.2.2.2 e2 he2Seg).2
                  let nodes := slots.map MarkedSlot.node
                  have hnodesLen : nodes.length = slots.length := by simp [nodes]
                  have hyMemNodes : Membership.mem nodes y := by
                    cases hcov1 with | intro a ha => cases ha with | intro haLt haEq =>
                      rw [<- he1.2, <- haEq.2]
                      have : (slots[a]'haLt).node = nodes[a]'(by omega) := by simp [nodes]
                      rw [this]; exact List.getElem_mem _
                  have hsegSub : forall e, Membership.mem (pre ++ suf) e -> Membership.mem (slots[i]'hi).seg e := by
                    intro e hm
                    rw [hsegEq, List.mem_append, List.mem_append]
                    rw [List.mem_append] at hm
                    cases hm with
                    | inl hl => exact Or.inl (Or.inl hl)
                    | inr hr => exact Or.inr hr
                  by_cases hnn : 0 <= pathEffect gamma
                  . let a0 := firstPos y nodes
                    have ha0Lt : a0 < slots.length := by have := firstPos_lt hyMemNodes; omega
                    have ha0Node : (slots[a0]'ha0Lt).node = y := by
                      have h1 := firstPos_getElem hyMemNodes
                      simp only [nodes, List.getElem_map] at h1; exact h1
                    have ha0Le : a0 <= i := by
                      cases hcov1 with | intro a ha => cases ha with | intro haLt haEq =>
                        have hget : nodes[a]'(by omega) = y := by
                          simp only [nodes, List.getElem_map]; rw [haEq.2, he1.2]
                        have hle := firstPos_le (by omega) hget
                        omega
                    have ha0First : forall j (hj : j < a0), Not ((slots[j]'(by omega)).node = y) := by
                      intro j hj hEq
                      have hget : nodes[j]'(by omega) = y := by simp only [nodes, List.getElem_map]; exact hEq
                      have hle := firstPos_le (by omega) hget
                      omega
                    have hgam'Good : IsGoodCycle A y gamma' := by
                      refine And.intro hgam'Nadir.1 (And.intro (by omega) ?_)
                      have h1 := hgam'Nadir.2
                      have h2 := minPrefixEffect_nonpos gamma'
                      omega
                    let slots1 : List (MarkedSlot alpha Q) :=
                      (List.range slots.length).map fun idx =>
                        if hidx : idx < slots.length then
                          let s := slots[idx]'hidx
                          { node := s.node
                            posCyc := if idx = a0 then gamma' :: s.posCyc else s.posCyc
                            negCyc := s.negCyc
                            seg := if idx = i then pre ++ suf else s.seg }
                        else { node := p, posCyc := [], negCyc := [], seg := [] }
                    have hsl1Len : slots1.length = slots.length := by simp [slots1]
                    have hsl1Get : forall idx (hidx : idx < slots.length),
                        slots1[idx]'(by omega) =
                          { node := (slots[idx]'hidx).node
                            posCyc := if idx = a0 then gamma' :: (slots[idx]'hidx).posCyc else (slots[idx]'hidx).posCyc
                            negCyc := (slots[idx]'hidx).negCyc
                            seg := if idx = i then pre ++ suf else (slots[idx]'hidx).seg } := by
                      intro idx hidx
                      simp only [slots1, List.getElem_map, List.getElem_range, hidx, dite_true]
                    have hsl1Node : forall idx (hidx : idx < slots.length),
                        (slots1[idx]'(by omega)).node = (slots[idx]'hidx).node := by
                      intro idx hidx; rw [hsl1Get idx hidx]
                    have hmv1 : MarkedValid A p q slots1 := by
                      refine And.intro (by rw [hsl1Len]; exact hmv.1)
                        (And.intro (fun h0 => by rw [hsl1Node 0 (by omega)]; exact hmv.2.1 (by omega))
                          (And.intro ?_ ?_))
                      . intro hl
                        have hlt : slots.length - 1 < slots.length := by omega
                        have hne : Not (slots.length - 1 = i) := by omega
                        have hlast := hmv.2.2.1 hlt
                        have hget : slots1[slots1.length - 1]'hl = slots1[slots.length - 1]'(by omega) := by
                          simp only [hsl1Len]
                        rw [hget, hsl1Get (slots.length - 1) hlt]
                        exact And.intro hlast.1 (by rw [ite_eq_right hne]; exact hlast.2)
                      . intro idx hidx
                        have hidx' : idx < slots.length := by omega
                        have hinv := hmv.2.2.2 idx hidx'
                        rw [hsl1Get idx hidx']
                        refine And.intro ?_ (And.intro hinv.2.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
                        . intro g hg
                          by_cases heq : idx = a0
                          . rw [ite_eq_left heq] at hg
                            cases List.mem_cons.mp hg with
                            | inl hg0 => subst hg0; subst heq; rw [ha0Node]; exact hgam'Good
                            | inr hgR => exact hinv.1 g hgR
                          . rw [ite_eq_right heq] at hg; exact hinv.1 g hg
                        . intro hidx1
                          have hidx1' : idx + 1 < slots.length := by omega
                          rw [hsl1Node (idx + 1) hidx1']
                          by_cases heq : idx = i
                          . rw [ite_eq_left heq]; subst heq; exact validPath_append hvPre hvSuf
                          . rw [ite_eq_right heq]; exact hinv.2.2.1 hidx1'
                        . intro hne j hj
                          rw [hsl1Node j (by omega)]
                          by_cases heq : idx = a0
                          . subst heq; rw [ha0Node]; exact ha0First j hj
                          . rw [ite_eq_right heq] at hne; exact hinv.2.2.2.1 hne j hj
                        . intro hne j hj hlt
                          rw [hsl1Node j (by omega)]
                          exact hinv.2.2.2.2.1 hne j (by omega) hlt
                        . intro e he
                          have heOrig : Membership.mem (slots[idx]'hidx').seg e := by
                            by_cases heq : idx = i
                            . rw [ite_eq_left heq] at he; subst heq; exact hsegSub e he
                            . rw [ite_eq_right heq] at he; exact he
                          have hcov := hinv.2.2.2.2.2 e heOrig
                          constructor
                          . cases hcov.1 with | intro a ha => cases ha with | intro haLt haEq =>
                              exact Exists.intro a (Exists.intro (by omega)
                                (And.intro haEq.1 (by rw [hsl1Node a haLt]; exact haEq.2)))
                          . cases hcov.2 with | intro b hb => cases hb with | intro hbLt hbEq =>
                              exact Exists.intro b (Exists.intro (by omega)
                                (And.intro hbEq.1 (by rw [hsl1Node b hbLt]; exact hbEq.2)))
                    have hbud1 : segEdges slots1 < budget := by
                      have hsum : forall (k : Nat), k <= slots.length ->
                          ((List.range k).map (fun idx =>
                            if hidx : idx < slots.length then
                              (if idx = i then (pre ++ suf).length else (slots[idx]'hidx).seg.length)
                            else 0)).sum + (if i < k then gamma.length else 0) =
                          ((List.range k).map (fun idx =>
                            if hidx : idx < slots.length then (slots[idx]'hidx).seg.length else 0)).sum := by
                        intro k
                        induction k with
                        | zero => intro _; simp
                        | succ k ihk =>
                          intro hkle
                          have h1 := ihk (by omega)
                          simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                            List.sum_singleton, show k < slots.length by omega, dite_true]
                          by_cases hki : k = i
                          . subst hki
                            have hlt1 : Not (k < k) := Nat.lt_irrefl k
                            have hlt2 : k < k + 1 := Nat.lt_succ_self k
                            rw [ite_eq_left rfl, ite_eq_left hlt2]
                            rw [ite_eq_right hlt1] at h1
                            have hglen : (slots[k]'hi).seg.length = (pre ++ suf).length + gamma.length := by
                              rw [hsegEq, List.length_append, List.length_append, List.length_append]; omega
                            omega
                          . rw [ite_eq_right hki]
                            by_cases hlt1 : i < k
                            . have hlt2 : i < k + 1 := by omega
                              rw [ite_eq_left hlt1] at h1; rw [ite_eq_left hlt2]; omega
                            . have hlt2 : Not (i < k + 1) := by omega
                              rw [ite_eq_right hlt1] at h1; rw [ite_eq_right hlt2]; omega
                      have hs1 : segEdges slots1 =
                          ((List.range slots.length).map (fun idx =>
                            if hidx : idx < slots.length then
                              (if idx = i then (pre ++ suf).length else (slots[idx]'hidx).seg.length)
                            else 0)).sum := by
                        simp only [segEdges, slots1, List.map_map]
                        congr 1; apply List.map_congr_left; intro idx hidx
                        rw [List.mem_range] at hidx
                        dsimp only [Function.comp]; simp only [hidx, dite_true]
                        by_cases heq : idx = i <;> simp [heq]
                      have hs0 : segEdges slots =
                          ((List.range slots.length).map (fun idx =>
                            if hidx : idx < slots.length then (slots[idx]'hidx).seg.length else 0)).sum := by
                        simp only [segEdges]
                        have hmap : slots.map (fun s => s.seg.length) =
                            (List.range slots.length).map (fun idx =>
                              if hidx : idx < slots.length then (slots[idx]'hidx).seg.length else 0) := by
                          apply List.ext_getElem
                          . simp
                          . intro idx h1 _; simp only [List.length_map] at h1
                            simp [h1]
                        rw [hmap]
                      have htot := hsum slots.length (Nat.le_refl _)
                      rw [ite_eq_left hi, <- hs1, <- hs0] at htot
                      omega
                    have hflatSplit : Exists fun p1 => Exists fun p2 => Exists fun p3 =>
                        slotsFlatten slots = p1 ++ p2 ++ gamma ++ p3 /\
                        slotsFlatten slots1 = p1 ++ gamma' ++ p2 ++ p3 := by
                      have hpreEq : slots1.take a0 = slots.take a0 := by
                        apply List.ext_getElem
                        . simp [hsl1Len]
                        . intro idx h1 h2
                          simp only [List.length_take, hsl1Len] at h1
                          rw [List.getElem_take, List.getElem_take, hsl1Get idx (by omega)]
                          rw [ite_eq_right (by omega : Not (idx = a0)), ite_eq_right (by omega : Not (idx = i))]
                      have hpostEq : slots1.drop (i + 1) = slots.drop (i + 1) := by
                        apply List.ext_getElem
                        . simp [hsl1Len]
                        . intro idx h1 h2
                          simp only [List.length_drop, hsl1Len] at h1
                          rw [List.getElem_drop, List.getElem_drop, hsl1Get (i + 1 + idx) (by omega)]
                          rw [ite_eq_right (by omega : Not (i + 1 + idx = a0)),
                            ite_eq_right (by omega : Not (i + 1 + idx = i))]
                      by_cases haEq : a0 = i
                      . subst haEq
                        have hsp0 : slots = slots.take a0 ++ [slots[a0]'hi] ++ slots.drop (a0 + 1) := by
                          have h1 := (List.take_append_drop a0 slots).symm
                          have h2 : slots.drop a0 = slots[a0]'hi :: slots.drop (a0 + 1) :=
                            List.drop_eq_getElem_cons hi
                          rw [h2] at h1
                          rw [List.append_assoc, List.singleton_append]; exact h1
                        have hsp1 : slots1 = slots1.take a0 ++ [slots1[a0]'(by omega)] ++ slots1.drop (a0 + 1) := by
                          have h1 := (List.take_append_drop a0 slots1).symm
                          have h2 : slots1.drop a0 = slots1[a0]'(by omega) :: slots1.drop (a0 + 1) :=
                            List.drop_eq_getElem_cons (by omega)
                          rw [h2] at h1
                          rw [List.append_assoc, List.singleton_append]; exact h1
                        let s0 := slots[a0]'hi
                        refine Exists.intro (slotsFlatten (slots.take a0))
                          (Exists.intro (s0.posCyc.flatten ++ s0.negCyc.flatten ++ pre)
                            (Exists.intro (suf ++ slotsFlatten (slots.drop (a0 + 1))) (And.intro ?_ ?_)))
                        . conv => lhs; rw [hsp0]
                          simp only [slotsFlatten_append, slotsFlatten_singleton, slotPath, s0, hsegEq,
                            List.append_assoc]
                        . conv => lhs; rw [hsp1]
                          rw [hpreEq, hpostEq, hsl1Get a0 hi]
                          simp only [slotsFlatten_append, slotsFlatten_singleton, ite_true, slotPath, s0,
                            List.flatten_cons, List.append_assoc]
                      . have haLtI : a0 < i := by omega
                        let mid := (slots.drop (a0 + 1)).take (i - (a0 + 1))
                        have hmidEq : (slots1.drop (a0 + 1)).take (i - (a0 + 1)) = mid := by
                          apply List.ext_getElem
                          . simp [mid, hsl1Len]
                          . intro idx h1 h2
                            simp only [List.length_take, List.length_drop, hsl1Len] at h1
                            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
                              hsl1Get (a0 + 1 + idx) (by omega)]
                            rw [ite_eq_right (by omega : Not (a0 + 1 + idx = a0)),
                              ite_eq_right (by omega : Not (a0 + 1 + idx = i))]
                        have hsp : forall (sl : List (MarkedSlot alpha Q)) (hlen : sl.length = slots.length),
                            sl = sl.take a0 ++ [sl[a0]'(by omega)] ++
                              (sl.drop (a0 + 1)).take (i - (a0 + 1)) ++
                              [sl[i]'(by omega)] ++ sl.drop (i + 1) := by
                          intro sl hlen
                          have h1 := (List.take_append_drop a0 sl).symm
                          have h2 : sl.drop a0 = sl[a0]'(by omega) :: sl.drop (a0 + 1) :=
                            List.drop_eq_getElem_cons (by omega)
                          have h3 := (List.take_append_drop (i - (a0 + 1)) (sl.drop (a0 + 1))).symm
                          have h4 : (sl.drop (a0 + 1)).drop (i - (a0 + 1)) = sl.drop i := by
                            rw [List.drop_drop, show a0 + 1 + (i - (a0 + 1)) = i by omega]
                          have h5 : sl.drop i = sl[i]'(by omega) :: sl.drop (i + 1) :=
                            List.drop_eq_getElem_cons (by omega)
                          rw [h4, h5] at h3
                          rw [h2, h3] at h1
                          simp only [List.append_assoc, List.singleton_append]
                          exact h1
                        let sa := slots[a0]'ha0Lt
                        let si := slots[i]'hi
                        refine Exists.intro (slotsFlatten (slots.take a0))
                          (Exists.intro
                            (slotPath sa ++ slotsFlatten mid ++ si.posCyc.flatten ++
                              si.negCyc.flatten ++ pre)
                            (Exists.intro (suf ++ slotsFlatten (slots.drop (i + 1))) (And.intro ?_ ?_)))
                        . conv => lhs; rw [hsp slots rfl]
                          simp only [slotsFlatten_append, slotsFlatten_singleton, slotPath, sa, si, mid,
                            hsegEq, List.append_assoc]
                        . conv => lhs; rw [hsp slots1 hsl1Len]
                          rw [hpreEq, hmidEq, hpostEq, hsl1Get a0 ha0Lt, hsl1Get i hi,
                            ite_eq_left rfl, ite_eq_right haEq, ite_eq_right (Ne.symm haEq), ite_eq_left rfl]
                          simp only [slotsFlatten_append, slotsFlatten_singleton, slotPath, sa, si, mid,
                            List.flatten_cons, List.append_assoc]
                    cases hflatSplit with | intro p1 hp1 => cases hp1 with | intro p2 hp2 =>
                      cases hp2 with | intro p3 hp3 =>
                        rw [hp3.1] at hex
                        have hmvStep := move_good_cycle_earlier hex hgam'Eff (by omega) hgam'Good.2.2
                        have hex1 : ExecutableFrom c (slotsFlatten slots1) := by rw [hp3.2]; exact hmvStep.1
                        have heff1 : pathEffect (slotsFlatten slots1) = pathEffect (slotsFlatten slots) := by
                          rw [hp3.2, hp3.1]; exact hmvStep.2
                        have hlen1 : (slotsFlatten slots1).length = (slotsFlatten slots).length := by
                          rw [hp3.2, hp3.1]; simp only [List.length_append, hgam'Len]; omega
                        cases ih (segEdges slots1) hbud1 slots1 rfl hmv1 hex1 with | intro sf hsf =>
                          exact Exists.intro sf (And.intro hsf.1 (And.intro (by rw [hsf.2.1, hsl1Len])
                            (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1
                              (And.intro (by rw [hsf.2.2.2.2.1, hlen1]) (by rw [hsf.2.2.2.2.2, heff1]))))))
                  . let b0 := lastPos y nodes
                    have hb0Lt : b0 < slots.length := by have := lastPos_lt hyMemNodes; omega
                    have hb0Node : (slots[b0]'hb0Lt).node = y := by
                      have h1 := lastPos_getElem hyMemNodes
                      simp only [nodes, List.getElem_map] at h1; exact h1
                    have hiLtB0 : i < b0 := by
                      cases hcov2 with | intro b hb => cases hb with | intro hbLt hbEq =>
                        have hget : nodes[b]'(by omega) = y := by
                          simp only [nodes, List.getElem_map]; rw [hbEq.2, he2.2]
                        have hge := le_lastPos (by omega) hget
                        omega
                    have hb0Last : forall j (hj : j < slots.length), b0 < j -> Not ((slots[j]'hj).node = y) := by
                      intro j hj hgt hEq
                      have hget : nodes[j]'(by omega) = y := by simp only [nodes, List.getElem_map]; exact hEq
                      have hle := le_lastPos (by omega) hget
                      omega
                    have hgam'Neg : pathEffect gamma' < 0 := by omega
                    have hgam'Min : minPrefixEffect gamma' = pathEffect gamma' := by
                      have h1 := hgam'Nadir.2
                      simp only [Int.min_def] at h1
                      rw [ite_eq_right (by omega : Not (0 <= pathEffect gamma'))] at h1; exact h1
                    let slots1 : List (MarkedSlot alpha Q) :=
                      (List.range slots.length).map fun idx =>
                        if hidx : idx < slots.length then
                          let s := slots[idx]'hidx
                          { node := s.node
                            posCyc := s.posCyc
                            negCyc := if idx = b0 then gamma' :: s.negCyc else s.negCyc
                            seg := if idx = i then pre ++ suf else s.seg }
                        else { node := p, posCyc := [], negCyc := [], seg := [] }
                    have hsl1Len : slots1.length = slots.length := by simp [slots1]
                    have hsl1Get : forall idx (hidx : idx < slots.length),
                        slots1[idx]'(by omega) =
                          { node := (slots[idx]'hidx).node
                            posCyc := (slots[idx]'hidx).posCyc
                            negCyc := if idx = b0 then gamma' :: (slots[idx]'hidx).negCyc else (slots[idx]'hidx).negCyc
                            seg := if idx = i then pre ++ suf else (slots[idx]'hidx).seg } := by
                      intro idx hidx
                      simp only [slots1, List.getElem_map, List.getElem_range, hidx, dite_true]
                    have hsl1Node : forall idx (hidx : idx < slots.length),
                        (slots1[idx]'(by omega)).node = (slots[idx]'hidx).node := by
                      intro idx hidx; rw [hsl1Get idx hidx]
                    have hmv1 : MarkedValid A p q slots1 := by
                      refine And.intro (by rw [hsl1Len]; exact hmv.1)
                        (And.intro (fun h0 => by rw [hsl1Node 0 (by omega)]; exact hmv.2.1 (by omega))
                          (And.intro ?_ ?_))
                      . intro hl
                        have hlt : slots.length - 1 < slots.length := by omega
                        have hne : Not (slots.length - 1 = i) := by omega
                        have hlast := hmv.2.2.1 hlt
                        have hget : slots1[slots1.length - 1]'hl = slots1[slots.length - 1]'(by omega) := by
                          simp only [hsl1Len]
                        rw [hget, hsl1Get (slots.length - 1) hlt]
                        exact And.intro hlast.1 (by rw [ite_eq_right hne]; exact hlast.2)
                      . intro idx hidx
                        have hidx' : idx < slots.length := by omega
                        have hinv := hmv.2.2.2 idx hidx'
                        rw [hsl1Get idx hidx']
                        refine And.intro hinv.1 (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
                        . intro g hg
                          by_cases heq : idx = b0
                          . rw [ite_eq_left heq] at hg
                            cases List.mem_cons.mp hg with
                            | inl hg0 => subst hg0; subst heq; rw [hb0Node]; exact And.intro hgam'Nadir hgam'Neg
                            | inr hgR => exact hinv.2.1 g hgR
                          . rw [ite_eq_right heq] at hg; exact hinv.2.1 g hg
                        . intro hidx1
                          have hidx1' : idx + 1 < slots.length := by omega
                          rw [hsl1Node (idx + 1) hidx1']
                          by_cases heq : idx = i
                          . rw [ite_eq_left heq]; subst heq; exact validPath_append hvPre hvSuf
                          . rw [ite_eq_right heq]; exact hinv.2.2.1 hidx1'
                        . intro hne j hj
                          rw [hsl1Node j (by omega)]
                          exact hinv.2.2.2.1 hne j hj
                        . intro hne j hj hlt
                          rw [hsl1Node j (by omega)]
                          by_cases heq : idx = b0
                          . subst heq; rw [hb0Node]; exact hb0Last j (by omega) hlt
                          . rw [ite_eq_right heq] at hne; exact hinv.2.2.2.2.1 hne j (by omega) hlt
                        . intro e he
                          have heOrig : Membership.mem (slots[idx]'hidx').seg e := by
                            by_cases heq : idx = i
                            . rw [ite_eq_left heq] at he; subst heq; exact hsegSub e he
                            . rw [ite_eq_right heq] at he; exact he
                          have hcov := hinv.2.2.2.2.2 e heOrig
                          constructor
                          . cases hcov.1 with | intro a ha => cases ha with | intro haLt haEq =>
                              exact Exists.intro a (Exists.intro (by omega)
                                (And.intro haEq.1 (by rw [hsl1Node a haLt]; exact haEq.2)))
                          . cases hcov.2 with | intro b hb => cases hb with | intro hbLt hbEq =>
                              exact Exists.intro b (Exists.intro (by omega)
                                (And.intro hbEq.1 (by rw [hsl1Node b hbLt]; exact hbEq.2)))
                    have hbud1 : segEdges slots1 < budget := by
                      have hsum : forall (k : Nat), k <= slots.length ->
                          ((List.range k).map (fun idx =>
                            if hidx : idx < slots.length then
                              (if idx = i then (pre ++ suf).length else (slots[idx]'hidx).seg.length)
                            else 0)).sum + (if i < k then gamma.length else 0) =
                          ((List.range k).map (fun idx =>
                            if hidx : idx < slots.length then (slots[idx]'hidx).seg.length else 0)).sum := by
                        intro k
                        induction k with
                        | zero => intro _; simp
                        | succ k ihk =>
                          intro hkle
                          have h1 := ihk (by omega)
                          simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
                            List.sum_singleton, show k < slots.length by omega, dite_true]
                          by_cases hki : k = i
                          . subst hki
                            have hlt1 : Not (k < k) := Nat.lt_irrefl k
                            have hlt2 : k < k + 1 := Nat.lt_succ_self k
                            rw [ite_eq_left rfl, ite_eq_left hlt2]
                            rw [ite_eq_right hlt1] at h1
                            have hglen : (slots[k]'hi).seg.length = (pre ++ suf).length + gamma.length := by
                              rw [hsegEq, List.length_append, List.length_append, List.length_append]; omega
                            omega
                          . rw [ite_eq_right hki]
                            by_cases hlt1 : i < k
                            . have hlt2 : i < k + 1 := by omega
                              rw [ite_eq_left hlt1] at h1; rw [ite_eq_left hlt2]; omega
                            . have hlt2 : Not (i < k + 1) := by omega
                              rw [ite_eq_right hlt1] at h1; rw [ite_eq_right hlt2]; omega
                      have hs1 : segEdges slots1 =
                          ((List.range slots.length).map (fun idx =>
                            if hidx : idx < slots.length then
                              (if idx = i then (pre ++ suf).length else (slots[idx]'hidx).seg.length)
                            else 0)).sum := by
                        simp only [segEdges, slots1, List.map_map]
                        congr 1; apply List.map_congr_left; intro idx hidx
                        rw [List.mem_range] at hidx
                        dsimp only [Function.comp]; simp only [hidx, dite_true]
                        by_cases heq : idx = i <;> simp [heq]
                      have hs0 : segEdges slots =
                          ((List.range slots.length).map (fun idx =>
                            if hidx : idx < slots.length then (slots[idx]'hidx).seg.length else 0)).sum := by
                        simp only [segEdges]
                        have hmap : slots.map (fun s => s.seg.length) =
                            (List.range slots.length).map (fun idx =>
                              if hidx : idx < slots.length then (slots[idx]'hidx).seg.length else 0) := by
                          apply List.ext_getElem
                          . simp
                          . intro idx h1 _; simp only [List.length_map] at h1
                            simp [h1]
                        rw [hmap]
                      have htot := hsum slots.length (Nat.le_refl _)
                      rw [ite_eq_left hi, <- hs1, <- hs0] at htot
                      omega
                    have hflatSplit : Exists fun p1 => Exists fun p2 => Exists fun p3 =>
                        slotsFlatten slots = p1 ++ gamma ++ p2 ++ p3 /\
                        slotsFlatten slots1 = p1 ++ p2 ++ gamma' ++ p3 := by
                      have hpreEq : slots1.take i = slots.take i := by
                        apply List.ext_getElem
                        . simp [hsl1Len]
                        . intro idx h1 h2
                          simp only [List.length_take, hsl1Len] at h1
                          rw [List.getElem_take, List.getElem_take, hsl1Get idx (by omega)]
                          rw [ite_eq_right (by omega : Not (idx = b0)), ite_eq_right (by omega : Not (idx = i))]
                      have hpostEq : slots1.drop (b0 + 1) = slots.drop (b0 + 1) := by
                        apply List.ext_getElem
                        . simp [hsl1Len]
                        . intro idx h1 h2
                          simp only [List.length_drop, hsl1Len] at h1
                          rw [List.getElem_drop, List.getElem_drop, hsl1Get (b0 + 1 + idx) (by omega)]
                          rw [ite_eq_right (by omega : Not (b0 + 1 + idx = b0)),
                            ite_eq_right (by omega : Not (b0 + 1 + idx = i))]
                      let mid := (slots.drop (i + 1)).take (b0 - (i + 1))
                      have hmidEq : (slots1.drop (i + 1)).take (b0 - (i + 1)) = mid := by
                        apply List.ext_getElem
                        . simp [mid, hsl1Len]
                        . intro idx h1 h2
                          simp only [List.length_take, List.length_drop, hsl1Len] at h1
                          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop,
                            hsl1Get (i + 1 + idx) (by omega)]
                          rw [ite_eq_right (by omega : Not (i + 1 + idx = b0)),
                            ite_eq_right (by omega : Not (i + 1 + idx = i))]
                      have hsp : forall (sl : List (MarkedSlot alpha Q)) (hlen : sl.length = slots.length),
                          sl = sl.take i ++ [sl[i]'(by omega)] ++
                            (sl.drop (i + 1)).take (b0 - (i + 1)) ++
                            [sl[b0]'(by omega)] ++ sl.drop (b0 + 1) := by
                        intro sl hlen
                        have h1 := (List.take_append_drop i sl).symm
                        have h2 : sl.drop i = sl[i]'(by omega) :: sl.drop (i + 1) :=
                          List.drop_eq_getElem_cons (by omega)
                        have h3 := (List.take_append_drop (b0 - (i + 1)) (sl.drop (i + 1))).symm
                        have h4 : (sl.drop (i + 1)).drop (b0 - (i + 1)) = sl.drop b0 := by
                          rw [List.drop_drop, show i + 1 + (b0 - (i + 1)) = b0 by omega]
                        have h5 : sl.drop b0 = sl[b0]'(by omega) :: sl.drop (b0 + 1) :=
                          List.drop_eq_getElem_cons (by omega)
                        rw [h4, h5] at h3
                        rw [h2, h3] at h1
                        simp only [List.append_assoc, List.singleton_append]
                        exact h1
                      let si := slots[i]'hi
                      let sb := slots[b0]'hb0Lt
                      refine Exists.intro (slotsFlatten (slots.take i) ++ si.posCyc.flatten ++ si.negCyc.flatten ++ pre)
                        (Exists.intro (suf ++ slotsFlatten mid ++ sb.posCyc.flatten)
                          (Exists.intro (sb.negCyc.flatten ++ sb.seg ++ slotsFlatten (slots.drop (b0 + 1)))
                            (And.intro ?_ ?_)))
                      . conv => lhs; rw [hsp slots rfl]
                        simp only [slotsFlatten_append, slotsFlatten_singleton, slotPath, si, sb, mid,
                          hsegEq, List.append_assoc]
                      . conv => lhs; rw [hsp slots1 hsl1Len]
                        rw [hpreEq, hmidEq, hpostEq, hsl1Get i hi, hsl1Get b0 hb0Lt,
                          ite_eq_right (by omega : Not (i = b0)), ite_eq_left rfl,
                          ite_eq_left rfl, ite_eq_right (by omega : Not (b0 = i))]
                        simp only [slotsFlatten_append, slotsFlatten_singleton, slotPath, si, sb, mid,
                          List.flatten_cons, List.append_assoc]
                    cases hflatSplit with | intro p1 hp1 => cases hp1 with | intro p2 hp2 =>
                      cases hp2 with | intro p3 hp3 =>
                        rw [hp3.1] at hex
                        have hmvStep := move_neg_nadir_cycle_later hex hgam'Eff hgam'Neg hgam'Min
                        have hex1 : ExecutableFrom c (slotsFlatten slots1) := by rw [hp3.2]; exact hmvStep.1
                        have heff1 : pathEffect (slotsFlatten slots1) = pathEffect (slotsFlatten slots) := by
                          rw [hp3.2, hp3.1]; exact hmvStep.2
                        have hlen1 : (slotsFlatten slots1).length = (slotsFlatten slots).length := by
                          rw [hp3.2, hp3.1]; simp only [List.length_append, hgam'Len]; omega
                        cases ih (segEdges slots1) hbud1 slots1 rfl hmv1 hex1 with | intro sf hsf =>
                          exact Exists.intro sf (And.intro hsf.1 (And.intro (by rw [hsf.2.1, hsl1Len])
                            (And.intro hsf.2.2.1 (And.intro hsf.2.2.2.1
                              (And.intro (by rw [hsf.2.2.2.2.1, hlen1]) (by rw [hsf.2.2.2.2.2, heff1]))))))

/-! ### Phase 2 of Lemma 5: Max-Effect Compression by Cycle Length -/

private def maxEffInList {alpha Q : Type} : List (List (OCNEdge alpha Q)) -> Option (List (OCNEdge alpha Q))
  | [] => none
  | g :: rest =>
    match maxEffInList rest with
    | none => some g
    | some best => if pathEffect best <= pathEffect g then some g else some best

private theorem maxEffInList_spec {alpha Q : Type} (gs : List (List (OCNEdge alpha Q))) :
    match maxEffInList gs with
    | none => gs = []
    | some best =>
      Membership.mem gs best /\ forall g, Membership.mem gs g -> pathEffect g <= pathEffect best := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    simp only [maxEffInList]
    cases hm : maxEffInList rest with
    | none =>
      rw [hm] at ih; subst ih
      refine And.intro List.mem_cons_self (fun x hx => ?_)
      simp only [List.mem_singleton] at hx; subst hx; exact Int.le_refl _
    | some best =>
      rw [hm] at ih
      dsimp only
      by_cases hle : pathEffect best <= pathEffect g
      . rw [ite_eq_left hle]
        refine And.intro List.mem_cons_self (fun x hx => ?_)
        cases List.mem_cons.mp hx with
        | inl hEq => subst hEq; exact Int.le_refl _
        | inr hR => have := ih.2 x hR; omega
      . rw [ite_eq_right hle]
        refine And.intro (List.mem_cons_of_mem g ih.1) (fun x hx => ?_)
        cases List.mem_cons.mp hx with
        | inl hEq => subst hEq; omega
        | inr hR => exact ih.2 x hR

private def compressBag {alpha Q : Type} (maxLen : Nat)
    (bag : List (List (OCNEdge alpha Q))) : List (Prod (List (OCNEdge alpha Q)) Nat) :=
  (List.range (maxLen + 1)).filterMap fun t =>
    let sub := bag.filter (fun g => decide (g.length = t))
    match maxEffInList sub with
    | none => none
    | some best => some (best, sub.length)

private def expandPairs {alpha Q : Type} : List (Prod (List (OCNEdge alpha Q)) Nat) -> List (OCNEdge alpha Q)
  | [] => []
  | (g, e) :: rest => repeatPath e g ++ expandPairs rest

private theorem expandPairs_append {alpha Q : Type}
    (p1 p2 : List (Prod (List (OCNEdge alpha Q)) Nat)) :
    expandPairs (p1 ++ p2) = expandPairs p1 ++ expandPairs p2 := by
  induction p1 with
  | nil => rfl
  | cons x rest ih =>
    cases x with | mk g e => simp only [List.cons_append, expandPairs, ih, List.append_assoc]

private theorem compressBag_mem {alpha Q : Type} {maxLen : Nat}
    {bag : List (List (OCNEdge alpha Q))} {g : List (OCNEdge alpha Q)} {e : Nat}
    (hm : Membership.mem (compressBag maxLen bag) (g, e)) :
    Membership.mem bag g /\ 0 < e := by
  simp only [compressBag, List.mem_filterMap] at hm
  cases hm with | intro t ht =>
    have hsp := maxEffInList_spec (bag.filter (fun x => decide (x.length = t)))
    cases hm2 : maxEffInList (bag.filter (fun x => decide (x.length = t))) with
    | none => rw [hm2] at ht; cases ht.2
    | some best =>
      rw [hm2] at ht hsp
      simp only [Option.some.injEq, Prod.mk.injEq] at ht
      have hbest : best = g := ht.2.1
      have he : (bag.filter (fun x => decide (x.length = t))).length = e := ht.2.2
      subst hbest
      have hmem := List.mem_filter.mp hsp.1
      have hpos : 0 < (bag.filter (fun x => decide (x.length = t))).length := by
        cases hf : bag.filter (fun x => decide (x.length = t)) with
        | nil => rw [hf] at hsp; cases hsp.1
        | cons _ _ => simp
      exact And.intro hmem.1 (by omega)

private theorem range_sum_formula (n : Nat) : 2 * (List.range (n + 1)).sum = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ (n := n + 1), List.sum_append, List.sum_singleton, Nat.mul_add]
    have h1 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]; omega
    omega

private theorem compressBag_bounds {alpha Q : Type} (maxLen : Nat)
    (bag : List (List (OCNEdge alpha Q)))
    (hall : forall g, Membership.mem bag g -> 1 <= g.length /\ g.length <= maxLen) :
    (compressBag maxLen bag).length <= (if bag = [] then 0 else maxLen) /\
    ((compressBag maxLen bag).map (fun p => p.1.length)).sum <=
      (if bag = [] then 0 else (List.range (maxLen + 1)).sum) /\
    (expandPairs (compressBag maxLen bag)).length = bag.flatten.length /\
    pathEffect bag.flatten <= pathEffect (expandPairs (compressBag maxLen bag)) := by
  have haux : forall (k : Nat),
      let cp := (List.range k).filterMap (fun t =>
        let sub := bag.filter (fun g => decide (g.length = t))
        match maxEffInList sub with
        | none => none
        | some best => some (best, sub.length))
      cp.length <= (if bag = [] then 0 else (if k = 0 then 0 else k - 1)) +
        (if bag.filter (fun g => decide (g.length = 0)) = [] then 0 else 1) /\
      (cp.map (fun p => p.1.length)).sum <= (if bag = [] then 0 else (List.range k).sum) /\
      (expandPairs cp).length = (bag.filter (fun g => decide (g.length < k))).flatten.length /\
      pathEffect (bag.filter (fun g => decide (g.length < k))).flatten <= pathEffect (expandPairs cp) := by
    intro k
    induction k with
    | zero =>
      simp only [List.range_zero, List.filterMap_nil, List.length_nil, List.map_nil, List.sum_nil,
        expandPairs]
      have hfil : bag.filter (fun g => decide (g.length < 0)) = [] := by
        have hauxF : forall (l : List (List (OCNEdge alpha Q))),
            l.filter (fun g => decide (g.length < 0)) = [] := by
          intro l
          induction l with
          | nil => rfl
          | cons g rest ihr =>
            have hf : decide (g.length < 0) = false := decide_eq_false (Nat.not_lt_zero _)
            rw [List.filter_cons, hf]
            exact ihr
        exact hauxF bag
      rw [hfil]
      exact And.intro (by omega) (And.intro (by omega) (And.intro rfl (Int.le_refl _)))
    | succ k ih =>
      dsimp only at ih
      simp only [List.range_succ, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      let cpPrev := (List.range k).filterMap (fun t =>
        let sub := bag.filter (fun g => decide (g.length = t))
        match maxEffInList sub with
        | none => none
        | some best => some (best, sub.length))
      let subK := bag.filter (fun g => decide (g.length = k))
      have hsplit : forall (l : List (List (OCNEdge alpha Q))),
          (l.filter (fun g => decide (g.length < k + 1))).flatten.length =
            (l.filter (fun g => decide (g.length < k))).flatten.length +
            (l.filter (fun g => decide (g.length = k))).flatten.length /\
          pathEffect (l.filter (fun g => decide (g.length < k + 1))).flatten =
            pathEffect (l.filter (fun g => decide (g.length < k))).flatten +
            pathEffect (l.filter (fun g => decide (g.length = k))).flatten := by
        intro l
        induction l with
        | nil => exact And.intro rfl rfl
        | cons g rest ihl =>
          simp only [List.filter_cons]
          by_cases hlt : g.length < k
          . have h1 : decide (g.length < k + 1) = true := decide_eq_true (by omega)
            have h2 : decide (g.length < k) = true := decide_eq_true hlt
            have h3 : decide (g.length = k) = false := decide_eq_false (by omega)
            rw [h1, h2, h3]
            simp only [ite_true, ite_false, Bool.false_eq_true, List.flatten_cons,
              List.length_append, pathEffect_append]
            exact And.intro (by omega) (by omega)
          . by_cases heq : g.length = k
            . have h1 : decide (g.length < k + 1) = true := decide_eq_true (by omega)
              have h2 : decide (g.length < k) = false := decide_eq_false hlt
              have h3 : decide (g.length = k) = true := decide_eq_true heq
              rw [h1, h2, h3]
              simp only [ite_true, ite_false, Bool.false_eq_true, List.flatten_cons,
                List.length_append, pathEffect_append]
              exact And.intro (by omega) (by omega)
            . have h1 : decide (g.length < k + 1) = false := decide_eq_false (by omega)
              have h2 : decide (g.length < k) = false := decide_eq_false hlt
              have h3 : decide (g.length = k) = false := decide_eq_false heq
              rw [h1, h2, h3]
              simp only [ite_false, Bool.false_eq_true]
              exact ihl
      have hsubLen : forall (l : List (List (OCNEdge alpha Q))),
          (forall g, Membership.mem l g -> g.length = k) -> l.flatten.length = l.length * k := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons g rest ihl =>
          intro h
          have hg := h g List.mem_cons_self
          have hr := ihl (fun x hx => h x (List.mem_cons_of_mem g hx))
          simp only [List.flatten_cons, List.length_append, List.length_cons, hg, hr, Nat.add_mul, Nat.one_mul]
          omega
      have hsubEff : forall (l : List (List (OCNEdge alpha Q))) (M0 : Int),
          (forall g, Membership.mem l g -> pathEffect g <= M0) ->
          pathEffect l.flatten <= (l.length : Int) * M0 := by
        intro l M0
        induction l with
        | nil => intro _; simp [pathEffect]
        | cons g rest ihl =>
          intro h
          have hg := h g List.mem_cons_self
          have hr := ihl (fun x hx => h x (List.mem_cons_of_mem g hx))
          simp only [List.flatten_cons, pathEffect_append, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hmul : ((rest.length : Int) + 1) * M0 = (rest.length : Int) * M0 + M0 := by
            rw [Int.add_mul, Int.one_mul]
          omega
      have hsp := maxEffInList_spec subK
      cases hm : maxEffInList (bag.filter (fun g => decide (g.length = k))) with
      | none =>
        have hm' : maxEffInList subK = none := hm
        rw [hm'] at hsp; dsimp only [subK] at hsp
        simp only [List.append_nil]
        have hlenEq : (bag.filter (fun g => decide (g.length < k + 1))).flatten.length =
            (bag.filter (fun g => decide (g.length < k))).flatten.length := by
          have h1 := (hsplit bag).1
          rw [hsp] at h1; simpa using h1
        have heffEq : pathEffect (bag.filter (fun g => decide (g.length < k + 1))).flatten =
            pathEffect (bag.filter (fun g => decide (g.length < k))).flatten := by
          have h1 := (hsplit bag).2
          rw [hsp] at h1; simpa [pathEffect] using h1
        refine And.intro ?_ (And.intro ?_ (And.intro (by rw [hlenEq]; exact ih.2.2.1)
          (by rw [heffEq]; exact ih.2.2.2)))
        . have h1 := ih.1
          by_cases hb : bag = []
          . rw [ite_eq_left hb] at h1; rw [ite_eq_left hb]; exact h1
          . rw [ite_eq_right hb] at h1; rw [ite_eq_right hb]
            by_cases hk0 : k = 0
            . subst hk0
              rw [ite_eq_left rfl] at h1; rw [ite_eq_right (Nat.succ_ne_zero 0)]; omega
            . rw [ite_eq_right hk0] at h1; rw [ite_eq_right (Nat.succ_ne_zero k)]; omega
        . have h1 := ih.2.1
          by_cases hb : bag = []
          . rw [ite_eq_left hb] at h1; rw [ite_eq_left hb]; exact h1
          . rw [ite_eq_right hb] at h1; rw [ite_eq_right hb]
            simp only [List.sum_append, List.sum_singleton]; omega
      | some best =>
        have hm' : maxEffInList subK = some best := hm
        rw [hm'] at hsp; dsimp only [subK] at hsp
        have hbagNe : Not (bag = []) := by
          intro hnil; rw [hnil] at hsp; simp at hsp
        have hbestLen : best.length = k := by
          have h1 := (List.mem_filter.mp hsp.1).2; simpa using h1
        have hsubKLen : subK.flatten.length = subK.length * k :=
          hsubLen subK (fun g hg => by simpa using (List.mem_filter.mp hg).2)
        have hsubKEff : pathEffect subK.flatten <= (subK.length : Int) * pathEffect best :=
          hsubEff subK (pathEffect best) hsp.2
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          List.sum_append, List.sum_singleton, expandPairs_append, expandPairs, List.append_nil,
          repeatPath_length, pathEffect_append, repeatPath_effect, hbestLen]
        refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
        . have h1 := ih.1
          rw [ite_eq_right hbagNe] at h1; rw [ite_eq_right hbagNe]
          by_cases hk0 : k = 0
          . subst hk0
            have hne0 : Not (bag.filter (fun g => decide (g.length = 0)) = []) := by
              intro hnil; rw [hnil] at hsp; exact absurd hsp.1 (by simp)
            rw [ite_eq_right hne0] at h1; rw [ite_eq_right hne0]
            simp only [List.range_zero, List.filterMap_nil, List.length_nil]; omega
          . rw [ite_eq_right hk0] at h1
            rw [ite_eq_right (Nat.succ_ne_zero k)]
            omega
        . have h1 := ih.2.1
          rw [ite_eq_right hbagNe] at h1; rw [ite_eq_right hbagNe]
          omega
        . have h1 := (hsplit bag).1
          have h2 := ih.2.2.1
          dsimp only [subK] at hsubKLen
          omega
        . have h1 := (hsplit bag).2
          have h2 := ih.2.2.2
          dsimp only [subK] at hsubKEff
          omega
  have htop := haux (maxLen + 1)
  have hzeroEmpty : bag.filter (fun g => decide (g.length = 0)) = [] :=
    List.filter_eq_nil_iff.mpr (fun g hg h => by have := hall g hg; have := of_decide_eq_true h; omega)
  have hallLt : bag.filter (fun g => decide (g.length < maxLen + 1)) = bag :=
    List.filter_eq_self.mpr (fun g hg => by have := hall g hg; exact decide_eq_true (by omega))
  have hlen1 : (compressBag maxLen bag).length <= (if bag = [] then 0 else maxLen) := by
    have h1 := htop.1
    dsimp only [compressBag]
    dsimp only at h1
    rw [ite_eq_left hzeroEmpty, Nat.add_zero] at h1
    by_cases hb : bag = []
    . rw [ite_eq_left hb] at h1; rw [ite_eq_left hb]; exact h1
    . rw [ite_eq_right hb] at h1; rw [ite_eq_right hb]
      have hne : Not (maxLen + 1 = 0) := Nat.succ_ne_zero maxLen
      rw [ite_eq_right hne] at h1; omega
  refine And.intro hlen1 (And.intro htop.2.1 (And.intro ?_ ?_))
  . conv => rhs; rw [<- hallLt]
    exact htop.2.2.1
  . conv => lhs; rw [<- hallLt]
    exact htop.2.2.2

private theorem minPrefixEffect_good_flatten {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {v : Q} {gs : List (List (OCNEdge alpha Q))}
    (hgood : forall g, Membership.mem gs g -> IsGoodCycle A v g) :
    minPrefixEffect gs.flatten = 0 /\ 0 <= pathEffect gs.flatten := by
  induction gs with
  | nil => exact And.intro rfl (Int.le_refl 0)
  | cons g rest ih =>
    have hg := hgood g List.mem_cons_self
    have hih := ih (fun x hx => hgood x (List.mem_cons_of_mem g hx))
    simp only [List.flatten_cons, minPrefixEffect_append, pathEffect_append, hg.2.2, hih.1]
    exact And.intro (by have := hg.2.1; omega) (by have := hg.2.1; omega)

private theorem minPrefixEffect_good_expandPairs {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {v : Q} {ps : List (Prod (List (OCNEdge alpha Q)) Nat)}
    (hgood : forall g e, Membership.mem ps (g, e) -> IsGoodCycle A v g) :
    minPrefixEffect (expandPairs ps) = 0 /\ 0 <= pathEffect (expandPairs ps) := by
  induction ps with
  | nil => exact And.intro rfl (Int.le_refl 0)
  | cons p rest ih =>
    cases p with | mk g e =>
      have hg := hgood g e List.mem_cons_self
      have hih := ih (fun x k hx => hgood x k (List.mem_cons_of_mem (g, e) hx))
      simp only [expandPairs, minPrefixEffect_append, pathEffect_append, repeatPath_effect,
        repeatPath_minPrefixEffect_good hg.2.1 hg.2.2 e, hih.1]
      have hmul : 0 <= (e : Int) * pathEffect g := Int.mul_nonneg (Int.natCast_nonneg e) hg.2.1
      exact And.intro (by omega) (by omega)

private theorem minPrefixEffect_negNadir_flatten {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {v : Q} {gs : List (List (OCNEdge alpha Q))}
    (hneg : forall g, Membership.mem gs g -> IsNadirCycle A v g /\ pathEffect g < 0) :
    minPrefixEffect gs.flatten = pathEffect gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg := hneg g List.mem_cons_self
    have hih := ih (fun x hx => hneg x (List.mem_cons_of_mem g hx))
    have hminG : minPrefixEffect g = pathEffect g := by
      have h1 := hg.1.2
      simp only [Int.min_def] at h1
      rw [ite_eq_right (by omega : Not (0 <= pathEffect g))] at h1; exact h1
    have hleR : minPrefixEffect rest.flatten <= 0 := minPrefixEffect_nonpos _
    simp only [List.flatten_cons, minPrefixEffect_append, pathEffect_append, hminG, hih]
    omega

private theorem minPrefixEffect_negNadir_expandPairs {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {v : Q} {ps : List (Prod (List (OCNEdge alpha Q)) Nat)}
    (hneg : forall g e, Membership.mem ps (g, e) -> IsNadirCycle A v g /\ pathEffect g < 0) :
    minPrefixEffect (expandPairs ps) = pathEffect (expandPairs ps) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases p with | mk g e =>
      have hg := hneg g e List.mem_cons_self
      have hih := ih (fun x k hx => hneg x k (List.mem_cons_of_mem (g, e) hx))
      have hminRep : minPrefixEffect (repeatPath e g) = pathEffect (repeatPath e g) := by
        cases e with
        | zero => rfl
        | succ e' =>
          have h1 := repeatPath_minPrefixEffect_neg hg.2 (e' + 1) (Nat.succ_pos e')
          have hminG : minPrefixEffect g = pathEffect g := by
            have h2 := hg.1.2
            simp only [Int.min_def] at h2
            rw [ite_eq_right (by omega : Not (0 <= pathEffect g))] at h2; exact h2
          rw [h1, hminG, repeatPath_effect]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          rw [Int.add_mul, Int.one_mul]
      have hleR : minPrefixEffect (expandPairs rest) <= 0 := minPrefixEffect_nonpos _
      simp only [expandPairs, minPrefixEffect_append, pathEffect_append, hminRep, hih]
      omega

private def compressedSlotPath {alpha Q : Type} (maxLen : Nat) (s : MarkedSlot alpha Q) :
    List (OCNEdge alpha Q) :=
  expandPairs (compressBag maxLen s.posCyc) ++ expandPairs (compressBag maxLen s.negCyc) ++ s.seg

private def compressedSlotsFlatten {alpha Q : Type} (maxLen : Nat)
    (slots : List (MarkedSlot alpha Q)) : List (OCNEdge alpha Q) :=
  (slots.map (compressedSlotPath maxLen)).flatten

private def pairsToBlocks {alpha Q : Type} (v : Q) :
    List (Prod (List (OCNEdge alpha Q)) Nat) -> List (OCNEdge alpha Q) -> List (LinearCycleSeg alpha Q)
  | [], _ => []
  | [(g, e)], seg => [{ pivot := v, cycle := g, exp := e, tail := seg }]
  | (g, e) :: rest, seg => { pivot := v, cycle := g, exp := e, tail := [] } :: pairsToBlocks v rest seg

private def prependSegToLF {alpha Q : Type} (seg : List (OCNEdge alpha Q)) (lf : LinearForm alpha Q) :
    LinearForm alpha Q :=
  { prefixPath := seg ++ lf.prefixPath, blocks := lf.blocks }

private def slotsToLinearForm {alpha Q : Type} (maxLen : Nat) :
    List (MarkedSlot alpha Q) -> LinearForm alpha Q
  | [] => { prefixPath := [], blocks := [] }
  | s :: rest =>
    let ps := compressBag maxLen s.posCyc ++ compressBag maxLen s.negCyc
    let lfRest := slotsToLinearForm maxLen rest
    match ps with
    | [] => prependSegToLF s.seg lfRest
    | _ :: _ =>
      let bs := pairsToBlocks s.node ps (s.seg ++ lfRest.prefixPath)
      { prefixPath := [], blocks := bs ++ lfRest.blocks }

private theorem slotsToLinearForm_cons {alpha Q : Type} (maxLen : Nat)
    (s : MarkedSlot alpha Q) (rest : List (MarkedSlot alpha Q)) :
    slotsToLinearForm maxLen (s :: rest) =
      let ps := compressBag maxLen s.posCyc ++ compressBag maxLen s.negCyc
      let lfRest := slotsToLinearForm maxLen rest
      match ps with
      | [] => prependSegToLF s.seg lfRest
      | _ :: _ =>
        let bs := pairsToBlocks s.node ps (s.seg ++ lfRest.prefixPath)
        { prefixPath := [], blocks := bs ++ lfRest.blocks } := rfl

private theorem pairsToBlocks_spec {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (v next target : Q)
    (ps : List (Prod (List (OCNEdge alpha Q)) Nat)) (seg : List (OCNEdge alpha Q))
    (bsTail : List (LinearCycleSeg alpha Q))
    (hne : Not (ps = []))
    (hnadir : forall g e, Membership.mem ps (g, e) -> IsNadirCycle A v g)
    (hseg : ValidPath A v seg next)
    (hrest : LinearCycleSeg.IsValidList A next bsTail target) :
    LinearCycleSeg.IsValidList A v (pairsToBlocks v ps seg ++ bsTail) target /\
    (forall b, Membership.mem (pairsToBlocks v ps seg) b -> IsNadirCycle A b.pivot b.cycle) /\
    LinearCycleSeg.expandList (pairsToBlocks v ps seg ++ bsTail) =
      expandPairs ps ++ seg ++ LinearCycleSeg.expandList bsTail /\
    (pairsToBlocks v ps seg).length = ps.length /\
    ((pairsToBlocks v ps seg).map (fun b => b.cycle.length + b.tail.length)).sum =
      (ps.map (fun p => p.1.length)).sum + seg.length := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons p rest ih =>
    cases p with | mk g e =>
      have hgNadir : IsNadirCycle A v g := hnadir g e List.mem_cons_self
      have hgGood : 0 <= pathEffect g -> IsGoodCycle A v g := fun hnn =>
        And.intro hgNadir.1 (And.intro hnn (by have := hgNadir.2; have := minPrefixEffect_nonpos g; omega))
      cases rest with
      | nil =>
        dsimp only [pairsToBlocks]
        refine And.intro (And.intro rfl (And.intro hgNadir.1 (And.intro hgGood
          (Exists.intro next (And.intro hseg hrest)))))
          (And.intro (fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hgNadir)
            (And.intro (by simp [LinearCycleSeg.expandList, expandPairs])
              (And.intro rfl (by simp))))
      | cons p2 rest2 =>
        have hih := ih (by intro h; cases h) (fun x k hx => hnadir x k (List.mem_cons_of_mem (g, e) hx))
        dsimp only [pairsToBlocks]
        refine And.intro (And.intro rfl (And.intro hgNadir.1 (And.intro hgGood
          (Exists.intro v (And.intro (ValidPath.nil v) hih.1)))))
          (And.intro (fun b hb => by
            cases List.mem_cons.mp hb with
            | inl hEq => subst hEq; exact hgNadir
            | inr hR => exact hih.2.1 b hR)
            (And.intro ?_ (And.intro ?_ ?_)))
        . simp only [List.cons_append, LinearCycleSeg.expandList, List.append_nil]
          rw [hih.2.2.1]
          cases p2 with | mk g2 e2 => simp only [expandPairs, List.append_assoc]
        . simp only [List.length_cons, hih.2.2.2.1]
        . simp only [List.map_cons, List.sum_cons, List.length_nil, Nat.add_zero]
          have hsum := hih.2.2.2.2; simp only [List.map_cons, List.sum_cons] at hsum; omega

private theorem slotsToLinearForm_spec {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq Q]
    (A : CounterNet alpha Q 1) (q : Q) :
    forall (slots : List (MarkedSlot alpha Q)) (p : Q),
      (0 < slots.length) ->
      (forall (h0 : 0 < slots.length), (slots[0]'h0).node = p) ->
      (forall (hl : slots.length - 1 < slots.length),
        (slots[slots.length - 1]'hl).node = q /\ (slots[slots.length - 1]'hl).seg = []) ->
      (forall i (hi : i < slots.length),
        (forall g, Membership.mem (slots[i]'hi).posCyc g -> IsGoodCycle A (slots[i]'hi).node g) /\
        (forall g, Membership.mem (slots[i]'hi).negCyc g ->
          IsNadirCycle A (slots[i]'hi).node g /\ pathEffect g < 0) /\
        (forall (hi1 : i + 1 < slots.length),
          ValidPath A (slots[i]'hi).node (slots[i]'hi).seg (slots[i + 1]'hi1).node)) ->
      let lf := slotsToLinearForm (Fintype.card Q) slots
      lf.IsValid A p q /\
      lf.AllNadir A /\
      lf.expand = compressedSlotsFlatten (Fintype.card Q) slots /\
      lf.blocks.length =
        (slots.map (fun s => (compressBag (Fintype.card Q) s.posCyc).length +
          (compressBag (Fintype.card Q) s.negCyc).length)).sum /\
      lf.underlyingLength =
        (slots.map (fun s =>
          ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum +
          ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum +
          s.seg.length)).sum := by
  intro slots
  induction slots with
  | nil => intro p h0; cases h0
  | cons s rest ih =>
    intro p _ hfirst hlast hall
    have hsp : s.node = p := hfirst (by simp)
    subst hsp
    have hposG := (hall 0 (by simp)).1
    have hnegN := (hall 0 (by simp)).2.1
    have hpsNadir : forall g e, Membership.mem (compressBag (Fintype.card Q) s.posCyc ++
        compressBag (Fintype.card Q) s.negCyc) (g, e) -> IsNadirCycle A s.node g := by
      intro g e hm
      cases List.mem_append.mp hm with
      | inl hl => exact isGoodCycle_isNadirCycle (hposG g (compressBag_mem hl).1)
      | inr hr => exact (hnegN g (compressBag_mem hr).1).1
    cases rest with
    | nil =>
      have hl0 := hlast (by simp)
      simp only [List.length_singleton, Nat.sub_self, List.getElem_cons_zero] at hl0
      have hsq : s.node = q := hl0.1
      have hsnil : s.seg = [] := hl0.2
      let ps := compressBag (Fintype.card Q) s.posCyc ++ compressBag (Fintype.card Q) s.negCyc
      cases hps : ps with
      | nil =>
        have hps' : compressBag (Fintype.card Q) s.posCyc ++ compressBag (Fintype.card Q) s.negCyc = [] := hps
        have hlf : slotsToLinearForm (Fintype.card Q) [s] =
            prependSegToLF s.seg { prefixPath := [], blocks := [] } := by
          rw [slotsToLinearForm_cons]; dsimp only; rw [hps']; rfl
        dsimp only
        rw [hlf]
        have h1 : compressBag (Fintype.card Q) s.posCyc = [] := (List.append_eq_nil_iff.mp hps).1
        have h2 : compressBag (Fintype.card Q) s.negCyc = [] := (List.append_eq_nil_iff.mp hps).2
        simp only [prependSegToLF, compressedSlotsFlatten, compressedSlotPath, List.map_singleton,
          List.flatten_cons, List.flatten_nil, List.append_nil, List.sum_singleton, h1, h2, hsnil,
          expandPairs, List.length_nil, List.map_nil, List.sum_nil]
        refine And.intro (Exists.intro s.node (And.intro (ValidPath.nil _) hsq))
          (And.intro (fun _ hm => by cases hm) (And.intro rfl (And.intro trivial rfl)))
      | cons hd tl =>
        have hps' : compressBag (Fintype.card Q) s.posCyc ++ compressBag (Fintype.card Q) s.negCyc = hd :: tl := hps
        have hlf : slotsToLinearForm (Fintype.card Q) [s] =
            { prefixPath := [], blocks := pairsToBlocks s.node (hd :: tl) s.seg } := by
          rw [slotsToLinearForm_cons]; dsimp only; rw [hps']; simp only [slotsToLinearForm, List.append_nil]
        dsimp only
        rw [hlf]
        have hne : Not (ps = []) := by rw [hps]; intro h; cases h
        have hpb := pairsToBlocks_spec A s.node q q ps s.seg [] hne hpsNadir
          (by rw [hsnil, hsq]; exact ValidPath.nil q) rfl
        have hlenPs : ps.length = (compressBag (Fintype.card Q) s.posCyc).length +
            (compressBag (Fintype.card Q) s.negCyc).length := List.length_append
        have hsumPs : (ps.map (fun x => x.1.length)).sum =
            ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum +
            ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum := by
          simp [ps]
        have hpb1 : LinearCycleSeg.IsValidList A s.node (pairsToBlocks s.node (hd :: tl) s.seg) q := by
          have h1 := hpb.1; rw [List.append_nil] at h1; rw [<- hps]; exact h1
        have hpb2 : forall b, Membership.mem (pairsToBlocks s.node (hd :: tl) s.seg) b ->
            IsNadirCycle A b.pivot b.cycle := by
          intro b hb; rw [<- hps] at hb; exact hpb.2.1 b hb
        refine And.intro (Exists.intro s.node (And.intro (ValidPath.nil _) hpb1))
          (And.intro hpb2 (And.intro ?_ (And.intro ?_ ?_)))
        . simp only [LinearForm.expand, List.nil_append, compressedSlotsFlatten, compressedSlotPath,
            List.map_singleton, List.flatten_cons, List.flatten_nil, List.append_nil]
          have h3 := hpb.2.2.1
          simp only [LinearCycleSeg.expandList, List.append_nil] at h3
          rw [<- hps, h3]
          simp only [ps, expandPairs_append, List.append_assoc]
        . simp only [List.map_singleton, List.sum_singleton]
          rw [<- hps, hpb.2.2.2.1, hlenPs]
        . simp only [LinearForm.underlyingLength, LinearForm.underlying, List.nil_append,
            LinearCycleSeg.underlyingList_length, List.map_singleton, List.sum_singleton]
          rw [<- hps, hpb.2.2.2.2, hsumPs]
    | cons s2 rest2 =>
      have hsegV : ValidPath A s.node s.seg s2.node := (hall 0 (by simp)).2.2 (by simp)
      have hrestLast : forall (hl : (s2 :: rest2).length - 1 < (s2 :: rest2).length),
          ((s2 :: rest2)[(s2 :: rest2).length - 1]'hl).node = q /\
          ((s2 :: rest2)[(s2 :: rest2).length - 1]'hl).seg = [] := by
        intro hl
        have h1 := hlast (by simp)
        have hidx : (s :: s2 :: rest2)[(s :: s2 :: rest2).length - 1]'(by simp) =
            (s2 :: rest2)[(s2 :: rest2).length - 1]'hl := by
          simp only [List.length_cons, Nat.add_sub_cancel]
          rfl
        rw [<- hidx]; exact h1
      have hih := ih s2.node (by simp) (fun _ => rfl) hrestLast (fun i hi => by
        simp only [List.length_cons] at hi
        have h0 := hall (i + 1) (by simp only [List.length_cons]; omega)
        simp only [List.getElem_cons_succ] at h0
        exact And.intro h0.1 (And.intro h0.2.1 (fun hi1 =>
          h0.2.2 (by simp only [List.length_cons] at hi1; simp only [List.length_cons]; omega))))
      let lfR := slotsToLinearForm (Fintype.card Q) (s2 :: rest2)
      let ps := compressBag (Fintype.card Q) s.posCyc ++ compressBag (Fintype.card Q) s.negCyc
      cases hps : ps with
      | nil =>
        have hps' : compressBag (Fintype.card Q) s.posCyc ++ compressBag (Fintype.card Q) s.negCyc = [] := hps
        have hlf : slotsToLinearForm (Fintype.card Q) (s :: s2 :: rest2) =
            prependSegToLF s.seg lfR := by
          rw [slotsToLinearForm_cons]; dsimp only; rw [hps']
        dsimp only
        rw [hlf]
        have h1 : compressBag (Fintype.card Q) s.posCyc = [] := (List.append_eq_nil_iff.mp hps).1
        have h2 : compressBag (Fintype.card Q) s.negCyc = [] := (List.append_eq_nil_iff.mp hps).2
        simp only [prependSegToLF, compressedSlotsFlatten, List.map_cons,
          List.flatten_cons, compressedSlotPath, h1, h2, expandPairs, List.nil_append, List.sum_cons,
          List.length_nil, List.map_nil, List.sum_nil, Nat.zero_add]
        refine And.intro ?_ (And.intro hih.2.1 (And.intro ?_ (And.intro hih.2.2.2.1 ?_)))
        . cases hih.1 with | intro mid hm =>
            exact Exists.intro mid (And.intro (validPath_append hsegV hm.1) hm.2)
        . simp only [LinearForm.expand, List.append_assoc]
          have h3 : lfR.expand = compressedSlotsFlatten (Fintype.card Q) (s2 :: rest2) := hih.2.2.1
          simp only [LinearForm.expand, compressedSlotsFlatten, List.map_cons, List.flatten_cons,
            compressedSlotPath, List.append_assoc] at h3
          exact congrArg (fun x => s.seg ++ x) h3
        . simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append]
          have hu : lfR.underlyingLength =
              ((s2 :: rest2).map (fun s =>
                ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum +
                ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum +
                s.seg.length)).sum := hih.2.2.2.2
          simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append,
            List.map_cons, List.sum_cons] at hu
          omega
      | cons hd tl =>
        have hps' : compressBag (Fintype.card Q) s.posCyc ++ compressBag (Fintype.card Q) s.negCyc = hd :: tl := hps
        have hlf : slotsToLinearForm (Fintype.card Q) (s :: s2 :: rest2) =
            { prefixPath := []
              blocks := pairsToBlocks s.node (hd :: tl) (s.seg ++ lfR.prefixPath) ++ lfR.blocks } := by
          rw [slotsToLinearForm_cons]; dsimp only; rw [hps']
        dsimp only
        rw [hlf]
        have hne : Not (ps = []) := by rw [hps]; intro h; cases h
        cases hih.1 with | intro mid hm =>
          have hpb := pairsToBlocks_spec A s.node mid q ps (s.seg ++ lfR.prefixPath) lfR.blocks hne
            hpsNadir (validPath_append hsegV hm.1) hm.2
          have hlenPs : ps.length = (compressBag (Fintype.card Q) s.posCyc).length +
              (compressBag (Fintype.card Q) s.negCyc).length := List.length_append
          have hsumPs : (ps.map (fun x => x.1.length)).sum =
              ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum +
              ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum := by
            simp [ps]
          have hpb1 : LinearCycleSeg.IsValidList A s.node
              (pairsToBlocks s.node (hd :: tl) (s.seg ++ lfR.prefixPath) ++ lfR.blocks) q := by
            rw [<- hps]; exact hpb.1
          refine And.intro (Exists.intro s.node (And.intro (ValidPath.nil _) hpb1))
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
          . intro b hb
            simp only [List.mem_append] at hb
            cases hb with
            | inl hl => rw [<- hps] at hl; exact hpb.2.1 b hl
            | inr hr => exact hih.2.1 b hr
          . simp only [LinearForm.expand, List.nil_append]
            rw [<- hps, hpb.2.2.1]
            have h3 : lfR.prefixPath ++ LinearCycleSeg.expandList lfR.blocks =
                compressedSlotsFlatten (Fintype.card Q) (s2 :: rest2) := hih.2.2.1
            simp only [List.append_assoc]
            rw [h3]
            simp only [ps, expandPairs_append, compressedSlotsFlatten, List.map_cons,
              List.flatten_cons, compressedSlotPath, List.append_assoc]
          . simp only [List.length_append]
            have h4 : lfR.blocks.length =
                ((s2 :: rest2).map (fun s => (compressBag (Fintype.card Q) s.posCyc).length +
                  (compressBag (Fintype.card Q) s.negCyc).length)).sum := hih.2.2.2.1
            rw [<- hps, hpb.2.2.2.1, hlenPs, h4]
            rfl
          . simp only [LinearForm.underlyingLength, LinearForm.underlying, List.nil_append,
              LinearCycleSeg.underlyingList_length, List.map_append, List.sum_append,
              List.map_cons, List.sum_cons]
            rw [<- hps, hpb.2.2.2.2, hsumPs, List.length_append]
            have hu : lfR.underlyingLength =
                ((s2 :: rest2).map (fun s =>
                  ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum +
                  ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum +
                  s.seg.length)).sum := hih.2.2.2.2
            simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append,
              LinearCycleSeg.underlyingList_length, List.map_cons, List.sum_cons] at hu
            omega

private theorem count_distinct_inj_le {Q : Type} [Fintype Q] [DecidableEq Q]
    (dflt : Q) (nodes : List Q) (P : Nat -> Prop) [DecidablePred P]
    (hinj : forall i (hi : i < nodes.length) j (hj : j < nodes.length),
      P i -> P j -> nodes[i]'hi = nodes[j]'hj -> i = j) :
    ((List.range nodes.length).filter (fun i => decide (P i))).length <= Fintype.card Q := by
  let idxs := (List.range nodes.length).filter (fun i => decide (P i))
  let f : Nat -> Q := fun i => if hi : i < nodes.length then nodes[i]'hi else dflt
  have hnd : idxs.Nodup := List.Nodup.filter _ List.nodup_range
  have hlenCard : idxs.length = idxs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have hinjOn : Set.InjOn f (idxs.toFinset : Set Nat) := by
    intro a ha b hb hEq
    have haM := List.mem_filter.mp (List.mem_toFinset.mp ha)
    have hbM := List.mem_filter.mp (List.mem_toFinset.mp hb)
    have haLt : a < nodes.length := List.mem_range.mp haM.1
    have hbLt : b < nodes.length := List.mem_range.mp hbM.1
    have haP : P a := by simpa using haM.2
    have hbP : P b := by simpa using hbM.2
    simp only [f, haLt, hbLt, dite_true] at hEq
    exact hinj a haLt b hbLt haP hbP hEq
  have hcardImg : (idxs.toFinset.image f).card = idxs.toFinset.card := Finset.card_image_of_injOn hinjOn
  have hle : (idxs.toFinset.image f).card <= Fintype.card Q := Finset.card_le_univ _
  rw [<- hcardImg] at hlenCard
  exact Nat.le_trans (Nat.le_of_eq hlenCard) hle

private theorem sum_bound_of_filter_count {alpha : Type} (xs : List alpha)
    (P : Nat -> Prop) [DecidablePred P] (val : alpha -> Nat) (M : Nat)
    (hval : forall i (hi : i < xs.length), val (xs[i]'hi) <= if P i then M else 0) :
    (xs.map val).sum <= ((List.range xs.length).filter (fun i => decide (P i))).length * M := by
  have haux : forall k, k <= xs.length ->
      ((List.range k).map (fun i => if hi : i < xs.length then val (xs[i]'hi) else 0)).sum <=
      ((List.range k).filter (fun i => decide (P i))).length * M := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hkLt : k < xs.length := by omega
      simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, List.filter_append, List.filter_cons, List.filter_nil,
        List.length_append, hkLt, dite_true]
      have hv := hval k hkLt
      by_cases hp : P k
      . rw [ite_eq_left hp] at hv
        simp only [hp, decide_true, ite_true, List.length_singleton, Nat.add_mul, Nat.one_mul]; omega
      . rw [ite_eq_right hp] at hv
        simp only [hp, decide_false, Bool.false_eq_true, ite_false, List.length_nil, Nat.add_zero]; omega
  have hmap : xs.map val =
      (List.range xs.length).map (fun i => if hi : i < xs.length then val (xs[i]'hi) else 0) := by
    apply List.ext_getElem
    . simp
    . intro i h1 _; simp only [List.length_map] at h1; simp [h1]
  rw [hmap]
  exact haux xs.length (Nat.le_refl _)

private theorem compressed_slots_exec_and_eff {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} :
    forall (slots : List (MarkedSlot alpha Q)) (c1 c2 : Int),
      c1 <= c2 ->
      (forall s, Membership.mem slots s ->
        (forall g, Membership.mem s.posCyc g -> IsGoodCycle A s.node g) /\
        (forall g, Membership.mem s.negCyc g -> IsNadirCycle A s.node g /\ pathEffect g < 0)) ->
      0 <= c1 + minPrefixEffect (slotsFlatten slots) ->
      0 <= c2 + minPrefixEffect (compressedSlotsFlatten (Fintype.card Q) slots) /\
      (compressedSlotsFlatten (Fintype.card Q) slots).length = (slotsFlatten slots).length /\
      pathEffect (slotsFlatten slots) <= pathEffect (compressedSlotsFlatten (Fintype.card Q) slots) := by
  intro slots
  induction slots with
  | nil =>
    intro c1 c2 hle _ h0
    simp only [slotsFlatten, List.map_nil, List.flatten_nil, minPrefixEffect] at h0
    simp only [slotsFlatten, compressedSlotsFlatten, List.map_nil, List.flatten_nil,
      minPrefixEffect, pathEffect]
    exact And.intro (by omega) (And.intro trivial (Int.le_refl _))
  | cons s rest ih =>
    intro c1 c2 hle hall h0
    have hsInv := hall s List.mem_cons_self
    have hposAll : forall g, Membership.mem s.posCyc g -> 1 <= g.length /\ g.length <= Fintype.card Q :=
      fun g hg => And.intro (hsInv.1 g hg).1.2.1 (isSimpleCycle_length_le (hsInv.1 g hg).1)
    have hnegAll : forall g, Membership.mem s.negCyc g -> 1 <= g.length /\ g.length <= Fintype.card Q :=
      fun g hg => And.intro (hsInv.2 g hg).1.1.2.1 (isSimpleCycle_length_le (hsInv.2 g hg).1.1)
    have hposBd := compressBag_bounds (Fintype.card Q) s.posCyc hposAll
    have hnegBd := compressBag_bounds (Fintype.card Q) s.negCyc hnegAll
    have hposFlatMin := minPrefixEffect_good_flatten hsInv.1
    have hposExpMin := minPrefixEffect_good_expandPairs (A := A) (v := s.node)
      (ps := compressBag (Fintype.card Q) s.posCyc)
      (fun g e hm => hsInv.1 g (compressBag_mem hm).1)
    have hnegFlatMin := minPrefixEffect_negNadir_flatten hsInv.2
    have hnegExpMin := minPrefixEffect_negNadir_expandPairs (A := A) (v := s.node)
      (ps := compressBag (Fintype.card Q) s.negCyc)
      (fun g e hm => hsInv.2 g (compressBag_mem hm).1)
    simp only [slotsFlatten, List.map_cons, List.flatten_cons] at h0
    simp only [slotsFlatten, compressedSlotsFlatten, List.map_cons, List.flatten_cons]
    simp only [slotPath, minPrefixEffect_append, pathEffect_append,
      hposFlatMin.1, hnegFlatMin] at h0
    simp only [slotPath, compressedSlotPath, minPrefixEffect_append, pathEffect_append,
      List.length_append, hposExpMin.1, hnegExpMin]
    have hih := ih (c1 + pathEffect s.posCyc.flatten + pathEffect s.negCyc.flatten + pathEffect s.seg)
      (c2 + pathEffect (expandPairs (compressBag (Fintype.card Q) s.posCyc)) +
        pathEffect (expandPairs (compressBag (Fintype.card Q) s.negCyc)) + pathEffect s.seg)
      (by omega) (fun x hx => hall x (List.mem_cons_of_mem s hx)) (by dsimp only [slotsFlatten]; omega)
    have h1 := hih.1
    have h2 := hih.2.1
    have h3 := hih.2.2
    dsimp only [slotsFlatten, compressedSlotsFlatten] at h1 h2 h3
    have hleNeg : minPrefixEffect s.negCyc.flatten <= 0 := minPrefixEffect_nonpos _
    have hleSeg : minPrefixEffect s.seg <= 0 := minPrefixEffect_nonpos _
    exact And.intro (by omega) (And.intro (by omega) (by omega))

/-- **Lemma 5 (Almagor, Boker, Hofman, and Totzke 2020 -- repaired edge-length bound):**
Every executable path `pi` of length `n` from `(p, c)` to `(q, c')` can be reshaped into a valid,
nadir-aligned executable linear form `lf` of the same expanded length `n`, with final counter
`c'' >= c'`, at most `2 * |Q|^2` cycle blocks, and underlying path length at most `|Q|^3 + 3 * |Q|^2`. -/
theorem lem5_linear_form_of_path {alpha Q : Type} [Finite alpha] [Fintype Q] [DecidableEq Q]
    (A : CounterNet alpha Q 1) {p q : Q} {c : Nat} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) (hex : ExecutableFrom c pi) :
    Exists fun lf : LinearForm alpha Q =>
      lf.IsValid A p q /\
      lf.AllNadir A /\
      lf.expand.length = pi.length /\
      ExecutableFrom c lf.expand /\
      pathEffect pi <= pathEffect lf.expand /\
      lf.blocks.length <= 2 * Fintype.card Q * Fintype.card Q /\
      lf.underlyingLength <= Fintype.card Q ^ 3 + 3 * Fintype.card Q ^ 2 := by
  cases init_marked_decomp hv with | intro slots0 h0 =>
    have hex0 : ExecutableFrom c (slotsFlatten slots0) := by rw [h0.2.2]; exact hex
    cases phase1_elim_seg_cycles (segEdges slots0) slots0 rfl h0.1 hex0 with | intro slots h1 =>
      have hmv := h1.1
      have hslLenLe : slots.length <= 2 * Fintype.card Q := by rw [h1.2.1]; exact h0.2.1
      have hsegShort := h1.2.2.1
      have hex1 := h1.2.2.2.1
      have hlen1 : (slotsFlatten slots).length = pi.length := by rw [h1.2.2.2.2.1, h0.2.2]
      have heff1 : pathEffect (slotsFlatten slots) = pathEffect pi := by rw [h1.2.2.2.2.2, h0.2.2]
      have hspec := slotsToLinearForm_spec A q slots p hmv.1 hmv.2.1 hmv.2.2.1
        (fun i hi => And.intro (hmv.2.2.2 i hi).1
          (And.intro (hmv.2.2.2 i hi).2.1 (hmv.2.2.2 i hi).2.2.1))
      let lf := slotsToLinearForm (Fintype.card Q) slots
      have hallSlots : forall s, Membership.mem slots s ->
          (forall g, Membership.mem s.posCyc g -> IsGoodCycle A s.node g) /\
          (forall g, Membership.mem s.negCyc g -> IsNadirCycle A s.node g /\ pathEffect g < 0) := by
        intro s hs
        cases List.mem_iff_getElem.mp hs with | intro i hi => cases hi with | intro hilt heq =>
          rw [<- heq]; exact And.intro (hmv.2.2.2 i hilt).1 (hmv.2.2.2 i hilt).2.1
      have hcomp := compressed_slots_exec_and_eff slots (c : Int) (c : Int) (Int.le_refl _) hallSlots hex1
      let nodes := slots.map MarkedSlot.node
      have hnodesLen : nodes.length = slots.length := by simp [nodes]
      let Ppos : Nat -> Prop := fun i => if hi : i < slots.length then Not ((slots[i]'hi).posCyc = []) else False
      let Pneg : Nat -> Prop := fun i => if hi : i < slots.length then Not ((slots[i]'hi).negCyc = []) else False
      have hcntPos : ((List.range slots.length).filter (fun i => decide (Ppos i))).length <= Fintype.card Q := by
        have h1 : ((List.range nodes.length).filter (fun i => decide (Ppos i))).length <= Fintype.card Q := by
          apply count_distinct_inj_le p nodes Ppos
          intro i hi j hj hpi hpj hEq
          have hi' : i < slots.length := by omega
          have hj' : j < slots.length := by omega
          simp only [Ppos, hi', hj', dite_true] at hpi hpj
          simp only [nodes, List.getElem_map] at hEq
          by_cases hlt : i < j
          . exact absurd hEq ((hmv.2.2.2 j hj').2.2.2.1 hpj i hlt)
          . by_cases hgt : j < i
            . exact absurd hEq.symm ((hmv.2.2.2 i hi').2.2.2.1 hpi j hgt)
            . omega
        rw [hnodesLen] at h1; exact h1
      have hcntNeg : ((List.range slots.length).filter (fun i => decide (Pneg i))).length <= Fintype.card Q := by
        have h1 : ((List.range nodes.length).filter (fun i => decide (Pneg i))).length <= Fintype.card Q := by
          apply count_distinct_inj_le p nodes Pneg
          intro i hi j hj hpi hpj hEq
          have hi' : i < slots.length := by omega
          have hj' : j < slots.length := by omega
          simp only [Pneg, hi', hj', dite_true] at hpi hpj
          simp only [nodes, List.getElem_map] at hEq
          by_cases hlt : i < j
          . exact absurd hEq.symm ((hmv.2.2.2 i hi').2.2.2.2.1 hpi j hj' hlt)
          . by_cases hgt : j < i
            . exact absurd hEq ((hmv.2.2.2 j hj').2.2.2.2.1 hpj i hi' hgt)
            . omega
        rw [hnodesLen] at h1; exact h1
      have hblocksPos : (slots.map (fun s => (compressBag (Fintype.card Q) s.posCyc).length)).sum <=
          Fintype.card Q * Fintype.card Q := by
        have h1 := sum_bound_of_filter_count slots Ppos
          (fun s => (compressBag (Fintype.card Q) s.posCyc).length) (Fintype.card Q) (by
            intro i hi
            have hallG : forall g, Membership.mem (slots[i]'hi).posCyc g ->
                1 <= g.length /\ g.length <= Fintype.card Q := fun g hg =>
              And.intro ((hmv.2.2.2 i hi).1 g hg).1.2.1 (isSimpleCycle_length_le ((hmv.2.2.2 i hi).1 g hg).1)
            have hbd := (compressBag_bounds (Fintype.card Q) (slots[i]'hi).posCyc hallG).1
            simp only [Ppos, hi, dite_true]
            by_cases hne : (slots[i]'hi).posCyc = []
            . simp [hne] at hbd; simp [hne]; exact hbd
            . simp [hne] at hbd; simp [hne]; exact hbd)
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hcntPos)
      have hblocksNeg : (slots.map (fun s => (compressBag (Fintype.card Q) s.negCyc).length)).sum <=
          Fintype.card Q * Fintype.card Q := by
        have h1 := sum_bound_of_filter_count slots Pneg
          (fun s => (compressBag (Fintype.card Q) s.negCyc).length) (Fintype.card Q) (by
            intro i hi
            have hallG : forall g, Membership.mem (slots[i]'hi).negCyc g ->
                1 <= g.length /\ g.length <= Fintype.card Q := fun g hg =>
              And.intro ((hmv.2.2.2 i hi).2.1 g hg).1.1.2.1 (isSimpleCycle_length_le ((hmv.2.2.2 i hi).2.1 g hg).1.1)
            have hbd := (compressBag_bounds (Fintype.card Q) (slots[i]'hi).negCyc hallG).1
            simp only [Pneg, hi, dite_true]
            by_cases hne : (slots[i]'hi).negCyc = []
            . simp [hne] at hbd; simp [hne]; exact hbd
            . simp [hne] at hbd; simp [hne]; exact hbd)
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hcntNeg)
      have hlenPos : (slots.map (fun s =>
          ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum)).sum <=
          Fintype.card Q * (List.range (Fintype.card Q + 1)).sum := by
        have h1 := sum_bound_of_filter_count slots Ppos
          (fun s => ((compressBag (Fintype.card Q) s.posCyc).map (fun x => x.1.length)).sum)
          (List.range (Fintype.card Q + 1)).sum (by
            intro i hi
            have hallG : forall g, Membership.mem (slots[i]'hi).posCyc g ->
                1 <= g.length /\ g.length <= Fintype.card Q := fun g hg =>
              And.intro ((hmv.2.2.2 i hi).1 g hg).1.2.1 (isSimpleCycle_length_le ((hmv.2.2.2 i hi).1 g hg).1)
            have hbd := (compressBag_bounds (Fintype.card Q) (slots[i]'hi).posCyc hallG).2.1
            simp only [Ppos, hi, dite_true]
            by_cases hne : (slots[i]'hi).posCyc = []
            . simp [hne] at hbd; simp [hne]; exact hbd
            . simp [hne] at hbd; simp [hne]; exact hbd)
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hcntPos)
      have hlenNeg : (slots.map (fun s =>
          ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum)).sum <=
          Fintype.card Q * (List.range (Fintype.card Q + 1)).sum := by
        have h1 := sum_bound_of_filter_count slots Pneg
          (fun s => ((compressBag (Fintype.card Q) s.negCyc).map (fun x => x.1.length)).sum)
          (List.range (Fintype.card Q + 1)).sum (by
            intro i hi
            have hallG : forall g, Membership.mem (slots[i]'hi).negCyc g ->
                1 <= g.length /\ g.length <= Fintype.card Q := fun g hg =>
              And.intro ((hmv.2.2.2 i hi).2.1 g hg).1.1.2.1 (isSimpleCycle_length_le ((hmv.2.2.2 i hi).2.1 g hg).1.1)
            have hbd := (compressBag_bounds (Fintype.card Q) (slots[i]'hi).negCyc hallG).2.1
            simp only [Pneg, hi, dite_true]
            by_cases hne : (slots[i]'hi).negCyc = []
            . simp [hne] at hbd; simp [hne]; exact hbd
            . simp [hne] at hbd; simp [hne]; exact hbd)
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hcntNeg)
      have hsegSum : (slots.map (fun s => s.seg.length)).sum <= 2 * Fintype.card Q * Fintype.card Q := by
        have hauxS : forall (l : List (MarkedSlot alpha Q)),
            (forall s, Membership.mem l s -> s.seg.length <= Fintype.card Q) ->
            (l.map (fun s => s.seg.length)).sum <= l.length * Fintype.card Q := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons s rest ihl =>
            intro hl
            have hs := hl s List.mem_cons_self
            have hr := ihl (fun x hx => hl x (List.mem_cons_of_mem s hx))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
        have h1 := hauxS slots (fun s hs => by
          cases List.mem_iff_getElem.mp hs with | intro i hi => cases hi with | intro hilt heq =>
            rw [<- heq]; exact Nat.le_of_lt (hsegShort i hilt))
        exact Nat.le_trans h1 (Nat.mul_le_mul_right _ hslLenLe)
      have hsumAdd : forall (l : List (MarkedSlot alpha Q)) (f g : MarkedSlot alpha Q -> Nat),
          (l.map (fun s => f s + g s)).sum = (l.map f).sum + (l.map g).sum := by
        intro l f g
        induction l with
        | nil => rfl
        | cons s rest ihl => simp only [List.map_cons, List.sum_cons, ihl]; omega
      refine Exists.intro lf (And.intro hspec.1 (And.intro hspec.2.1
        (And.intro (by rw [hspec.2.2.1, hcomp.2.1, hlen1])
          (And.intro (by rw [hspec.2.2.1]; exact hcomp.1)
            (And.intro (by rw [hspec.2.2.1, <- heff1]; exact hcomp.2.2) (And.intro ?_ ?_))))))
      . rw [hspec.2.2.2.1, hsumAdd]
        have hmul2 : 2 * Fintype.card Q * Fintype.card Q =
            Fintype.card Q * Fintype.card Q + Fintype.card Q * Fintype.card Q := by
          rw [Nat.mul_assoc]; omega
        omega
      . rw [hspec.2.2.2.2, hsumAdd, hsumAdd]
        let nQ := Fintype.card Q
        have hrsum := range_sum_formula nQ
        have htri : nQ * (List.range (nQ + 1)).sum + nQ * (List.range (nQ + 1)).sum =
            nQ ^ 3 + nQ ^ 2 := by
          have h1 : nQ * (List.range (nQ + 1)).sum + nQ * (List.range (nQ + 1)).sum =
              nQ * (2 * (List.range (nQ + 1)).sum) := by
            rw [<- Nat.mul_add, Nat.two_mul]
          rw [h1, hrsum, Nat.mul_add, Nat.mul_one, Nat.mul_add]
          have hpow3 : nQ ^ 3 = nQ * (nQ * nQ) := by simp [Nat.pow_succ, Nat.mul_assoc]
          have hpow2 : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
          rw [hpow3, hpow2]
        have hpow2 : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
        have h2sq : 2 * nQ * nQ = 2 * nQ ^ 2 := by rw [hpow2, Nat.mul_assoc]
        dsimp only [nQ] at htri h2sq
        omega

/-- Explicit `|Q| = 3` refutation of the published `2 * |Q|^2` underlying-path edge-length claim
in Lemma 5: `2 * |Q| = 6` marks holding simple cycles of lengths `1, 2, 3` already contribute
`2 * 3 * (1 + 2 + 3) = 36 > 18 = 2 * 3^2` underlying cycle edges (before skeleton edges),
matching the exact repaired `|Q|^3 + |Q|^2` cycle-edge budget and `|Q|^3 + 3 * |Q|^2` total bound. -/
theorem lem5_published_2Q2_refutation :
    let nQ := 3
    let phase2CycleEdges := 2 * nQ * (List.range (nQ + 1)).sum
    phase2CycleEdges = 36 /\
    2 * nQ ^ 2 = 18 /\
    2 * nQ ^ 2 < phase2CycleEdges /\
    phase2CycleEdges = nQ ^ 3 + nQ ^ 2 /\
    phase2CycleEdges <= nQ ^ 3 + 3 * nQ ^ 2 := by
  decide

/-! ## Section 3: Linear-Form Executability and Validity Checker (Lemma 11) -/

/-- Single-pass path summary computing `(pathEffect pi, minPrefixEffect pi)` in `pi.length` steps. -/
def pathSummary {alpha Q : Type} : List (OCNEdge alpha Q) -> Prod Int Int
  | [] => (0, 0)
  | e :: rest =>
    let s := pathSummary rest
    (e.eff + s.1, min 0 (e.eff + s.2))

/-- `pathSummary pi` computes the exact pair `(pathEffect pi, minPrefixEffect pi)`. -/
theorem pathSummary_eq {alpha Q : Type} (pi : List (OCNEdge alpha Q)) :
    pathSummary pi = (pathEffect pi, minPrefixEffect pi) := by
  induction pi with
  | nil => rfl
  | cons e rest ih =>
    simp only [pathSummary, ih, pathEffect, minPrefixEffect]

/-- Closed-form minimum prefix effect of `e` repetitions of a cycle with summary `(eff, mpe)`. -/
def repeatMinPrefixFromSummary (e : Nat) (eff mpe : Int) : Int :=
  if e = 0 then 0
  else if 0 <= eff then mpe
  else ((e - 1 : Nat) : Int) * eff + mpe

/-- `repeatMinPrefixFromSummary` matches `minPrefixEffect (repeatPath e gamma)` for every `e` and
every cycle `gamma` without expanding `repeatPath`. -/
theorem repeatMinPrefixFromSummary_eq {alpha Q : Type} (e : Nat)
    (gamma : List (OCNEdge alpha Q)) :
    repeatMinPrefixFromSummary e (pathEffect gamma) (minPrefixEffect gamma) =
      minPrefixEffect (repeatPath e gamma) := by
  simp only [repeatMinPrefixFromSummary]
  by_cases he : e = 0
  . rw [ite_eq_left he, he]; rfl
  . rw [ite_eq_right he]
    have hpos : 1 <= e := by omega
    by_cases hnn : 0 <= pathEffect gamma
    . rw [ite_eq_left hnn]
      exact (repeatPath_minPrefixEffect_nonneg hnn e hpos).symm
    . rw [ite_eq_right hnn]
      exact (repeatPath_minPrefixEffect_neg (by omega) e hpos).symm

/-- Computes the expanded length of a linear form directly from binary exponents without expanding. -/
def linearFormExpandLen {alpha Q : Type} (lf : LinearForm alpha Q) : Nat :=
  lf.prefixPath.length + (lf.blocks.map (fun b => b.exp * b.cycle.length + b.tail.length)).sum

/-- `linearFormExpandLen lf` equals `lf.expand.length`. -/
theorem linearFormExpandLen_eq {alpha Q : Type} (lf : LinearForm alpha Q) :
    linearFormExpandLen lf = lf.expand.length := by
  simp only [linearFormExpandLen, LinearForm.expand, List.length_append,
    LinearCycleSeg.expandList_length]

/-- Executable single-pass transition checker returning the endpoint state of `pi` from `cur`. -/
def traceValidPathBool {alpha Q : Type} [DecidableEq Q]
    (hasE : OCNEdge alpha Q -> Bool) : Q -> List (OCNEdge alpha Q) -> Option Q
  | cur, [] => some cur
  | cur, e :: rest =>
    if e.src = cur then
      if hasE e then traceValidPathBool hasE e.dst rest else none
    else none

/-- `traceValidPathBool` returns `some q` iff `pi` is a valid path from `p` to `q`. -/
theorem traceValidPathBool_eq_some_iff {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {hasE : OCNEdge alpha Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    (p q : Q) (pi : List (OCNEdge alpha Q)) :
    traceValidPathBool hasE p pi = some q <-> ValidPath A p pi q := by
  induction pi generalizing p with
  | nil =>
    simp only [traceValidPathBool, Option.some.injEq]
    constructor
    . intro h; subst h; exact ValidPath.nil _
    . intro hv; cases hv; rfl
  | cons e rest ih =>
    simp only [traceValidPathBool]
    constructor
    . intro h
      by_cases hs : e.src = p
      . rw [ite_eq_left hs] at h
        cases he : hasE e with
        | false => rw [he] at h; cases h
        | true =>
          rw [he] at h
          exact ValidPath.cons hs rfl ((hE e).mp he) ((ih e.dst).mp h)
      . rw [ite_eq_right hs] at h; cases h
    . intro hv
      cases hv with
      | cons hs hd hedge hrest =>
        subst hd
        rw [ite_eq_left hs, (hE e).mpr hedge]
        exact (ih e.dst).mpr hrest

/-- Executable single-pass validity checker for a list of linear-form blocks. -/
def checkBlocksValidBool {alpha Q : Type} [DecidableEq Q]
    (hasE : OCNEdge alpha Q -> Bool) : Q -> List (LinearCycleSeg alpha Q) -> Option Q
  | cur, [] => some cur
  | cur, b :: rest =>
    if cur = b.pivot then
      match traceValidPathBool hasE b.pivot b.cycle with
      | some cycEnd =>
        if cycEnd = b.pivot then
          match traceValidPathBool hasE b.pivot b.tail with
          | some next => checkBlocksValidBool hasE next rest
          | none => none
        else none
      | none => none
    else none

/-- Soundness of `checkBlocksValidBool`: acceptance implies `ValidPath` of the expanded blocks. -/
theorem checkBlocksValidBool_sound {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {hasE : OCNEdge alpha Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    {cur target : Q} {bs : List (LinearCycleSeg alpha Q)}
    (h : checkBlocksValidBool hasE cur bs = some target) :
    ValidPath A cur (LinearCycleSeg.expandList bs) target := by
  induction bs generalizing cur with
  | nil =>
    simp only [checkBlocksValidBool, Option.some.injEq] at h
    subst h
    exact ValidPath.nil _
  | cons b rest ih =>
    simp only [checkBlocksValidBool] at h
    by_cases hp : cur = b.pivot
    . rw [ite_eq_left hp] at h
      subst hp
      cases hc : traceValidPathBool hasE b.pivot b.cycle with
      | none => rw [hc] at h; cases h
      | some cycEnd =>
        rw [hc] at h; dsimp only at h
        by_cases hce : cycEnd = b.pivot
        . rw [ite_eq_left hce] at h
          subst hce
          cases ht : traceValidPathBool hasE b.pivot b.tail with
          | none => rw [ht] at h; cases h
          | some next =>
            rw [ht] at h; dsimp only at h
            have hvc : ValidPath A b.pivot b.cycle b.pivot :=
              (traceValidPathBool_eq_some_iff hE b.pivot b.pivot b.cycle).mp hc
            have hvt : ValidPath A b.pivot b.tail next :=
              (traceValidPathBool_eq_some_iff hE b.pivot next b.tail).mp ht
            simp only [LinearCycleSeg.expandList]
            exact validPath_append (validPath_append (validPath_repeatPath hvc b.exp) hvt) (ih h)
        . rw [ite_eq_right hce] at h; cases h
    . rw [ite_eq_right hp] at h; cases h

/-- Completeness of `checkBlocksValidBool` on every structurally valid block list. -/
theorem checkBlocksValidBool_of_isValidList {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {hasE : OCNEdge alpha Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    {cur target : Q} {bs : List (LinearCycleSeg alpha Q)}
    (h : LinearCycleSeg.IsValidList A cur bs target) :
    checkBlocksValidBool hasE cur bs = some target := by
  induction bs generalizing cur with
  | nil =>
    simp only [LinearCycleSeg.IsValidList] at h
    subst h
    rfl
  | cons b rest ih =>
    simp only [LinearCycleSeg.IsValidList] at h
    have hcur := h.1
    subst hcur
    cases h.2.2.2 with | intro next hnext =>
      simp only [checkBlocksValidBool, ite_true]
      have hc := (traceValidPathBool_eq_some_iff hE b.pivot b.pivot b.cycle).mpr h.2.1.1
      have ht := (traceValidPathBool_eq_some_iff hE b.pivot next b.tail).mpr hnext.1
      rw [hc]; dsimp only
      simp only [ite_true]
      rw [ht]; dsimp only
      exact ih hnext.2

/-- Executable underlying-path validity verifier for a linear form from `p` to `q`. -/
def checkLinearFormPathValid {alpha Q : Type} [DecidableEq Q]
    (hasE : OCNEdge alpha Q -> Bool) (p q : Q) (lf : LinearForm alpha Q) : Bool :=
  match traceValidPathBool hasE p lf.prefixPath with
  | none => false
  | some mid =>
    match checkBlocksValidBool hasE mid lf.blocks with
    | none => false
    | some fin => decide (fin = q)

/-- Soundness of `checkLinearFormPathValid`: returns `true` only when `lf.expand` is a valid path
from `p` to `q`. -/
theorem lem11_checkLinearFormPathValid_sound {alpha Q : Type} [Finite alpha] [Finite Q] [DecidableEq Q]
    {A : CounterNet alpha Q 1} {hasE : OCNEdge alpha Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    {p q : Q} {lf : LinearForm alpha Q}
    (h : checkLinearFormPathValid hasE p q lf = true) :
    ValidPath A p lf.expand q := by
  simp only [checkLinearFormPathValid] at h
  cases hp : traceValidPathBool hasE p lf.prefixPath with
  | none => rw [hp] at h; cases h
  | some mid =>
    rw [hp] at h; dsimp only at h
    cases hb : checkBlocksValidBool hasE mid lf.blocks with
    | none => rw [hb] at h; cases h
    | some fin =>
      rw [hb] at h; dsimp only at h
      have hfq : fin = q := of_decide_eq_true h
      subst hfq
      exact validPath_append ((traceValidPathBool_eq_some_iff hE p mid lf.prefixPath).mp hp)
        (checkBlocksValidBool_sound hE hb)

/-- Completeness of `checkLinearFormPathValid` on every structurally valid linear form. -/
theorem lem11_checkLinearFormPathValid_of_isValid {alpha Q : Type} [Finite alpha] [Finite Q]
    [DecidableEq Q] {A : CounterNet alpha Q 1} {hasE : OCNEdge alpha Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    {p q : Q} {lf : LinearForm alpha Q}
    (h : lf.IsValid A p q) :
    checkLinearFormPathValid hasE p q lf = true := by
  cases h with | intro mid hm =>
    simp only [checkLinearFormPathValid]
    rw [(traceValidPathBool_eq_some_iff hE p mid lf.prefixPath).mpr hm.1]; dsimp only
    rw [checkBlocksValidBool_of_isValidList hE hm.2]; dsimp only
    exact decide_eq_true rfl

/-- Linear-pass counter tracker checking executability of linear-form blocks from counter value `c`
without expanding cycle exponents. -/
def checkBlocksExecFrom {alpha Q : Type} (c : Int) :
    List (LinearCycleSeg alpha Q) -> Option Int
  | [] => if 0 <= c then some c else none
  | b :: rest =>
    let sc := pathSummary b.cycle
    let mpeRep := repeatMinPrefixFromSummary b.exp sc.1 sc.2
    if 0 <= c + mpeRep then
      let c1 := c + (b.exp : Int) * sc.1
      let st := pathSummary b.tail
      if 0 <= c1 + st.2 then
        checkBlocksExecFrom (c1 + st.1) rest
      else none
    else none

/-- Exact specification of `checkBlocksExecFrom` across any starting integer counter `c`. -/
theorem checkBlocksExecFrom_spec {alpha Q : Type}
    (bs : List (LinearCycleSeg alpha Q)) (c : Int) :
    (0 <= c + minPrefixEffect (LinearCycleSeg.expandList bs) ->
      checkBlocksExecFrom c bs = some (c + pathEffect (LinearCycleSeg.expandList bs))) /\
    (Not (0 <= c + minPrefixEffect (LinearCycleSeg.expandList bs)) ->
      checkBlocksExecFrom c bs = none) := by
  induction bs generalizing c with
  | nil =>
    simp only [LinearCycleSeg.expandList, minPrefixEffect, pathEffect, Int.add_zero,
      checkBlocksExecFrom]
    exact And.intro (fun h => ite_eq_left h) (fun h => ite_eq_right h)
  | cons b rest ih =>
    simp only [LinearCycleSeg.expandList, minPrefixEffect_append, pathEffect_append,
      checkBlocksExecFrom, pathSummary_eq, repeatMinPrefixFromSummary_eq, repeatPath_effect]
    by_cases h1 : 0 <= c + minPrefixEffect (repeatPath b.exp b.cycle)
    . rw [ite_eq_left h1]
      by_cases h2 : 0 <= c + (b.exp : Int) * pathEffect b.cycle + minPrefixEffect b.tail
      . rw [ite_eq_left h2]
        have hih := ih (c + (b.exp : Int) * pathEffect b.cycle + pathEffect b.tail)
        constructor
        . intro hall
          have h3 : 0 <= c + (b.exp : Int) * pathEffect b.cycle + pathEffect b.tail +
              minPrefixEffect (LinearCycleSeg.expandList rest) := by omega
          rw [hih.1 h3]
          exact congrArg Option.some (by omega)
        . intro hno
          have h3 : Not (0 <= c + (b.exp : Int) * pathEffect b.cycle + pathEffect b.tail +
              minPrefixEffect (LinearCycleSeg.expandList rest)) := by omega
          exact hih.2 h3
      . rw [ite_eq_right h2]
        exact And.intro (fun hall => by omega) (fun _ => rfl)
    . rw [ite_eq_right h1]
      exact And.intro (fun hall => by omega) (fun _ => rfl)

/-- Linear-pass executability checker for a linear form `lf` from initial counter `c`, returning
`some finalCounter` iff `lf.expand` is executable from `c`. -/
def checkLinearFormExecFrom {alpha Q : Type} (c : Nat) (lf : LinearForm alpha Q) : Option Int :=
  let sp := pathSummary lf.prefixPath
  if 0 <= (c : Int) + sp.2 then
    checkBlocksExecFrom ((c : Int) + sp.1) lf.blocks
  else none

/-- **Lemma 11 (Exact Final-Counter Specification):** `checkLinearFormExecFrom c lf` returns
`some (c + pathEffect lf.expand)` if `lf.expand` is executable from `c`, and `none` otherwise. -/
theorem lem11_checkLinearFormExecFrom_spec {alpha Q : Type} (c : Nat) (lf : LinearForm alpha Q) :
    (ExecutableFrom c lf.expand ->
      checkLinearFormExecFrom c lf = some ((c : Int) + pathEffect lf.expand)) /\
    (Not (ExecutableFrom c lf.expand) ->
      checkLinearFormExecFrom c lf = none) := by
  simp only [ExecutableFrom, LinearForm.expand, minPrefixEffect_append, pathEffect_append,
    checkLinearFormExecFrom, pathSummary_eq]
  by_cases h1 : 0 <= (c : Int) + minPrefixEffect lf.prefixPath
  . rw [ite_eq_left h1]
    have hbl := checkBlocksExecFrom_spec lf.blocks ((c : Int) + pathEffect lf.prefixPath)
    constructor
    . intro hall
      have h2 : 0 <= (c : Int) + pathEffect lf.prefixPath +
          minPrefixEffect (LinearCycleSeg.expandList lf.blocks) := by omega
      rw [hbl.1 h2]
      exact congrArg Option.some (by omega)
    . intro hno
      have h2 : Not (0 <= (c : Int) + pathEffect lf.prefixPath +
          minPrefixEffect (LinearCycleSeg.expandList lf.blocks)) := by omega
      exact hbl.2 h2
  . rw [ite_eq_right h1]
    exact And.intro (fun hall => by omega) (fun _ => rfl)

/-- Boolean decision procedure for Lemma 11: checks executability of `lf.expand` from `c` in one
pass over `lf.underlying`, independent of binary exponents. -/
def checkLinearFormExec {alpha Q : Type} (c : Nat) (lf : LinearForm alpha Q) : Bool :=
  (checkLinearFormExecFrom c lf).isSome

/-- **Lemma 11 (Almagor, Boker, Hofman, and Totzke 2020):** `checkLinearFormExec c lf` decides
`ExecutableFrom c lf.expand` without expanding cycle repetitions. -/
theorem lem11_checkLinearFormExec_iff {alpha Q : Type} (c : Nat) (lf : LinearForm alpha Q) :
    checkLinearFormExec c lf = true <-> ExecutableFrom c lf.expand := by
  have hsp := lem11_checkLinearFormExecFrom_spec c lf
  simp only [checkLinearFormExec]
  by_cases hex : ExecutableFrom c lf.expand
  . rw [hsp.1 hex]; exact Iff.intro (fun _ => hex) (fun _ => rfl)
  . rw [hsp.2 hex]; exact Iff.intro (fun h => by cases h) (fun h => absurd h hex)

/-- Exact edge-visit count performed by `checkLinearFormExec` (and `checkLinearFormPathValid`) on
`lf`, showing independence of cycle exponents. -/
def checkLinearFormEdgeVisits {alpha Q : Type} (lf : LinearForm alpha Q) : Nat :=
  lf.prefixPath.length + (lf.blocks.map (fun b => b.cycle.length + b.tail.length)).sum

/-- **Lemma 11 (Edge-Visit Complexity):** `checkLinearFormEdgeVisits lf` equals `lf.underlyingLength`
independently of all cycle exponents `b.exp`. -/
theorem lem11_checkLinearFormEdgeVisits_eq {alpha Q : Type} (lf : LinearForm alpha Q) :
    checkLinearFormEdgeVisits lf = lf.underlyingLength := by
  simp only [checkLinearFormEdgeVisits, LinearForm.underlyingLength, LinearForm.underlying,
    List.length_append, LinearCycleSeg.underlyingList_length]

/-! ## Section 4: Generic Unary Lasso DFAs, Finite Products, and Witness Bounds -/

/-- Concatenation law for unary words: `unaryWord (m + n) = unaryWord m ++ unaryWord n`. -/
theorem unaryWord_append (m n : Nat) : unaryWord (m + n) = unaryWord m ++ unaryWord n := by
  simp only [unaryWord, List.replicate_add]

/-- Appending one unit symbol increments `unaryWord n` to `unaryWord (n + 1)`. -/
theorem unaryWord_succ_append (n : Nat) : unaryWord (n + 1) = unaryWord n ++ [()] := by
  rw [unaryWord_append]; rfl

/-- Canonical lasso state reached after reading `n` symbols in a lasso of prefix `pref` and cycle
period `per > 0`. -/
def lassoPos (pref per : Nat) (hper : 0 < per) (n : Nat) : Fin (pref + per) :=
  if h : n < pref then
    Fin.mk n (by omega)
  else
    Fin.mk (pref + (n - pref) % per) (by
      have hlt := Nat.mod_lt (n - pref) hper
      omega)

/-- Single-step transition on the lasso state space `Fin (pref + per)`. -/
def lassoStep (pref per : Nat) (hper : 0 < per) (q : Fin (pref + per)) : Fin (pref + per) :=
  if h : q.val + 1 < pref + per then
    Fin.mk (q.val + 1) h
  else
    Fin.mk pref (by omega)

/-- Generic unary lasso `RS59DFA` with `pref` prefix states and a cycle of length `per > 0`. -/
def lassoDFA (pref per : Nat) (hper : 0 < per)
    (acc : Fin (pref + per) -> Bool) : RS59DFA (Fin (pref + per)) Unit where
  start := Fin.mk 0 (by omega)
  step := fun q _ => lassoStep pref per hper q
  accept := acc

/-- Advancing one step in `lassoDFA` maps `lassoPos n` to `lassoPos (n + 1)`. -/
theorem lassoStep_lassoPos (pref per : Nat) (hper : 0 < per) (n : Nat) :
    lassoStep pref per hper (lassoPos pref per hper n) = lassoPos pref per hper (n + 1) := by
  apply Fin.ext
  by_cases h1 : n < pref
  . simp only [lassoPos, lassoStep, h1, dite_true]
    have hlt : n + 1 < pref + per := by omega
    simp only [hlt, dite_true]
    by_cases h2 : n + 1 < pref
    . simp only [h2, dite_true]
    . simp only [h2, dite_false]
      have heq : n + 1 = pref := by omega
      rw [heq, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
  . have h2 : Not (n + 1 < pref) := by omega
    simp only [lassoPos, lassoStep, h1, h2, dite_false]
    have hmod : (n - pref) % per < per := Nat.mod_lt (n - pref) hper
    have hdiv : per * ((n - pref) / per) + (n - pref) % per = n - pref :=
      Nat.div_add_mod (n - pref) per
    by_cases hr : (n - pref) % per + 1 < per
    . have hlt : pref + (n - pref) % per + 1 < pref + per := by omega
      simp only [hlt, dite_true]
      have hsub : n + 1 - pref = per * ((n - pref) / per) + ((n - pref) % per + 1) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      omega
    . have hge : Not (pref + (n - pref) % per + 1 < pref + per) := by omega
      simp only [hge, dite_false]
      have hsub : n + 1 - pref = per * ((n - pref) / per + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hsub, Nat.mul_mod_right, Nat.add_zero]

/-- Evaluating `lassoDFA` on `unaryWord n` lands exactly at `lassoPos pref per hper n`. -/
theorem lassoDFA_eval_unary (pref per : Nat) (hper : 0 < per)
    (acc : Fin (pref + per) -> Bool) (n : Nat) :
    (lassoDFA pref per hper acc).eval (unaryWord n) = lassoPos pref per hper n := by
  induction n with
  | zero =>
    apply Fin.ext
    simp only [unaryWord, List.replicate_zero, RS59DFA.eval, RS59DFA.evalFrom_nil, lassoDFA, lassoPos]
    by_cases h0 : 0 < pref
    . simp only [h0, dite_true]
    . simp only [h0, dite_false]
      have hp0 : pref = 0 := by omega
      rw [hp0, Nat.sub_self, Nat.zero_mod, Nat.add_zero]
  | succ n ih =>
    rw [unaryWord_succ_append, RS59DFA.eval_append, ih]
    exact lassoStep_lassoPos pref per hper n

/-- After the prefix `pref`, `lassoPos` is strictly periodic with period `per`. -/
theorem lassoPos_add_per (pref per : Nat) (hper : 0 < per) {n : Nat} (hn : pref <= n) :
    lassoPos pref per hper (n + per) = lassoPos pref per hper n := by
  apply Fin.ext
  have h1 : Not (n + per < pref) := by omega
  have h2 : Not (n < pref) := by omega
  simp only [lassoPos, h1, h2, dite_false]
  have hsub : n + per - pref = (n - pref) + per := by omega
  rw [hsub, Nat.add_mod_right]

/-- `lassoDFA` is eventually periodic with prefix `pref` and period `per`. -/
theorem lassoDFA_eventually_periodic (pref per : Nat) (hper : 0 < per)
    (acc : Fin (pref + per) -> Bool) {n : Nat} (hn : pref <= n) :
    (lassoDFA pref per hper acc).accepts (unaryWord (n + per)) <->
      (lassoDFA pref per hper acc).accepts (unaryWord n) := by
  simp only [RS59DFA.accepts, lassoDFA_eval_unary, lassoPos_add_per pref per hper hn]

/-- Exact language characterization of `lassoDFA` for any eventually periodic predicate `P`. -/
theorem lassoDFA_accepts_unary_iff (pref per : Nat) (hper : 0 < per)
    (acc : Fin (pref + per) -> Bool) (P : Nat -> Prop)
    (hacc : forall q : Fin (pref + per), acc q = true <-> P q.val)
    (hperP : forall n, pref <= n -> (P (n + per) <-> P n))
    (n : Nat) :
    (lassoDFA pref per hper acc).accepts (unaryWord n) <-> P n := by
  have hshift : forall (k m : Nat), pref <= m -> (P (m + k * per) <-> P m) := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      have h1 : m + (k + 1) * per = (m + k * per) + per := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [h1]
      exact Iff.trans (hperP (m + k * per) (by omega)) (ih m hm)
  simp only [RS59DFA.accepts]
  rw [lassoDFA_eval_unary]
  dsimp only [lassoDFA]
  rw [hacc (lassoPos pref per hper n)]
  by_cases hlt : n < pref
  . simp only [lassoPos, hlt, dite_true]
  . simp only [lassoPos, hlt, dite_false]
    have hdiv : per * ((n - pref) / per) + (n - pref) % per = n - pref :=
      Nat.div_add_mod (n - pref) per
    have heq : n = (pref + (n - pref) % per) + ((n - pref) / per) * per := by
      rw [Nat.mul_comm]; omega
    conv => rhs; rw [heq]
    exact (hshift ((n - pref) / per) (pref + (n - pref) % per) (by omega)).symm

/-- State count of `lassoDFA pref per hper acc` is exactly `pref + per`. -/
theorem lassoDFA_card (pref per : Nat) :
    Fintype.card (Fin (pref + per)) = pref + per :=
  Fintype.card_fin (pref + per)

/-- Finite indexed product (intersection) of `k` deterministic finite automata. -/
def piInterDFA {k : Nat} {S : Fin k -> Type} {alpha : Type}
    (D : forall i : Fin k, RS59DFA (S i) alpha) : RS59DFA (forall i : Fin k, S i) alpha where
  start := fun i => (D i).start
  step := fun q a i => (D i).step (q i) a
  accept := fun q => (List.finRange k).all (fun i => (D i).accept (q i))

/-- Evaluating `piInterDFA D` tracks every component DFA in lockstep. -/
theorem piInterDFA_evalFrom {k : Nat} {S : Fin k -> Type} {alpha : Type}
    (D : forall i : Fin k, RS59DFA (S i) alpha)
    (q : forall i : Fin k, S i) (w : List alpha) (i : Fin k) :
    (piInterDFA D).evalFrom q w i = (D i).evalFrom (q i) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a rest ih => exact ih (fun j => (D j).step (q j) a)

/-- `piInterDFA D` accepts `w` iff every component `D i` accepts `w`. -/
theorem piInterDFA_accepts {k : Nat} {S : Fin k -> Type} {alpha : Type}
    (D : forall i : Fin k, RS59DFA (S i) alpha) (w : List alpha) :
    (piInterDFA D).accepts w <-> forall i : Fin k, (D i).accepts w := by
  have hev : (piInterDFA D).eval w = fun i => (D i).eval w :=
    funext (fun i => piInterDFA_evalFrom D (fun j => (D j).start) w i)
  simp only [RS59DFA.accepts]
  rw [hev]
  simp only [piInterDFA, List.all_eq_true]
  exact Iff.intro (fun h i => h i (List.mem_finRange i)) (fun h i _ => h i)

/-- State count of `piInterDFA D` is at most `B ^ k` when each component has at most `B` states. -/
theorem piInterDFA_card_le {k : Nat} {S : Fin k -> Type} [forall i, Fintype (S i)]
    (B : Nat) (hB : forall i : Fin k, Fintype.card (S i) <= B) :
    Fintype.card (forall i : Fin k, S i) <= B ^ k := by
  rw [Fintype.card_pi]
  have h1 : Finset.univ.prod (fun i : Fin k => Fintype.card (S i)) <=
      Finset.univ.prod (fun _ : Fin k => B) :=
    Finset.prod_le_prod (fun i _ => hB i)
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h1





