/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KopS17ComplexityUpperBoundTheorem

/-!
# Higher-Order Cons-Free Applicative Term Rewriting Atlas (Kop & Simonsen 2017)

Unified zero-axiom-extension, core-Lean entry point packaging the complete formalization of:
- Cynthia Kop and Jakob Grue Simonsen,
  *"Complexity Hierarchies and Higher-order Cons-free Term Rewriting"*,
  *Logical Methods in Computer Science* (LMCS), Vol. 13(3:8), 2017,
  `doi:10.23638/lmcs-13(3:8)2017`, `arXiv:1611.10334`.

## Contents

1. **Core Rewriting Foundations (`Section 3` and `Section 5.1`):**
   - `B`-safety preservation (Lemma 3.6), first-order constructor restriction (Lemma 3.8),
     labeled rewriting equivalence (Lemma 5.8), labeled strong normalization (Lemma 5.9), and
     semi-outermost reduction completeness (Lemma 5.10).
2. **Counting Modules and Turing Machine Simulation (`Section 4`):**
   - Linear (`C_lin`), product, power-set, exponential (`C_e`), and arbitrary-height tower
     counting modules, together with the repaired Figure 2 simulation equivalence and
     Theorem 4.8 (`E_K TIME <= ConsFree(K)`).
3. **Memoization Upper Bound and `E_K TIME` Characterization (`Section 5.2`):**
   - Semantic-space and statement-count tower bounds (Lemma 5.4), Algorithm 5.2 soundness and
     completeness (Lemma 5.5), Theorem 5.12 (`ConsFree_accept(K) <= E_K TIME`), and
     Corollary 5.13 (`E_K TIME = ConsFree_decide(K) = ConsFree_accept(K)`).
4. **Machine-Checked Witnesses for Four Published-Paper Errata:**
   - Witness 1: Missing `statey NA NA NA -> fail` rule in Figure 2 (p. 11).
   - Witness 2: Missing `[p = 0]` guard in `statex` in Figure 2 (p. 11) with a concrete
     4-state rejecting Turing machine whose unguarded `statex` spawns a ghost accepting head.
   - Witness 3: Representable-domain boundary in `decide cs` (`P(n) >= T(n) + 1` vs `P(n) = T(n)`).
   - Witness 4: Repaired 3-argument `predtest` arity (Lemma 4.5) and 2-argument `zero1lin`
     typing in `C_lin` and `C_e` (Lemma 4.7).
-/

set_option autoImplicit false

namespace PNP.KopS17

open PNP.Huet80AbstractRewritingCore

/-! ## Section 1: Core Rewriting Foundations (Lemmas 3.6, 3.8, 5.8, 5.9, and 5.10) -/

/-- **Lemma 3.6 (`B`-Safety Preservation):** Multi-step reduction in any left-linear cons-free
constructor ATRS preserves `B`-safety and typing. -/
theorem atlas_lem36_bSafe_preserved {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hR : ValidConsFreeATRS R) (hB : ValidBSet R B) {s t : Term sig}
    (hwt : WellTyped s) (hs : IsBSafe B s) (hred : RedStar (Step R) s t) :
    WellTyped t /\ IsBSafe B t :=
  bSafe_preserved_redStar hR hB hwt hs hred

/-- **Lemma 3.8 (First-Order Constructor Restriction):** Every `B`-safe derivation uses only
rules whose constructors have type order at most `1`. -/
theorem atlas_lem38_firstOrder_ctors {sig : Sig} {R : RuleSet sig} {B : Term sig -> Prop}
    (hR : ValidConsFreeATRS R) (hB : ValidBSet R B) {s t : Term sig}
    (hwt : WellTyped s) (hs : IsBSafe B s) (hred : RedStar (Step R) s t) :
    UsesOnlyFOCtors t /\ RedStar (Step (restrictFORules R)) s t :=
  lem38_restrict_redStar hR hB hwt hs hred

/-- **Lemma 5.8 (Labeled Rewriting Equivalence):** Unlabeled multi-step reduction coincides with
the existence of an initial label `i` admitting a labeled derivation to `labelTerm 0 t`. -/
theorem atlas_lem58_labeled_equiv {sig : Sig} {R : RuleSet sig}
    (hCtor : forall rl, R rl -> rl.IsCtorRule) {s t : Term sig} :
    RedStar (Step R) s t <->
      Exists fun i : Nat => RedStar (Step (LabRules R)) (labelTerm i s) (labelTerm 0 t) :=
  lem58_labeled_equiv hCtor

/-- **Lemma 5.9 (Labeled Strong Normalization):** Every well-typed labeled term is strongly
normalizing under `LabRules R` when constructors are first-order. -/
theorem atlas_lem59_labeled_sn {sig : Sig} {R : RuleSet sig}
    (hVal : forall rl, R rl -> rl.Valid) (hFO : FirstOrderCtors sig)
    {s : Term (LabSig sig)} {ty : SType sig.SortId} (ht : HasType s ty) :
    SN (LabRules R) s :=
  lem59_labeled_sn hVal hFO ht

/-- **Lemma 5.10 (Semi-Outermost Labeled Completeness):** Any `B`-safe labeled derivation to a
data term can be reorganized into a semi-outermost derivation. -/
theorem atlas_lem510_semiOutermost {sig : Sig} {R : RuleSet sig} {B : Term (LabSig sig) -> Prop}
    (hR : ValidConsFreeATRS R) (hFO : FirstOrderCtors sig) (hB : ValidBSet (LabRules R) B)
    {s d : Term (LabSig sig)} (hwt : WellTyped s) (hs : IsBSafe B s) (hd : IsData d)
    (hred : RedStar (Step (LabRules R)) s d) :
    SemiOutermost (LabRules R) s d :=
  lem510_semiOutermost_labeled hR hFO hB hwt hs hd hred

/-! ## Section 2: Counting Modules and Turing Machine Simulation (Section 4) -/

/-- Summary of the five counting-module combinators (`C_lin`, product, power-set, `C_e`, and
`towerCountingModule`) establishing the order and capacity laws of Section 4. -/
theorem atlas_counting_modules_summary (K a c n : Nat) (hK : 1 <= K)
    (M1 M2 : PreCountingModule) (MC : CountingModule) :
    linFullCountingModule.P n = n + 1 /\
    linFullCountingModule.orderBound <= 1 /\
    (prodCountingModule M1 M2).P n = M1.P n * M2.P n /\
    (powCountingModule MC).P n = 2 ^ MC.P n /\
    (powCountingModule MC).orderBound = MC.orderBound + 1 /\
    exp1CountingModule.P n = 2 ^ (n + 1) /\
    exp1CountingModule.orderBound <= 1 /\
    (towerCountingModule K a hK).orderBound <= K /\
    exp2Tower K (a * (n + 1)) + 1 <= (towerCountingModule K a hK).P n /\
    c * exp2Tower K (a * n) + 1 <= (towerCountingModule K (a + c + 1) hK).P n :=
  And.intro rfl (And.intro (Nat.le_refl 1)
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro (Nat.le_refl 1)
      (And.intro (towerCountingModule_order_le K a hK)
        (And.intro (towerCountingModule_cap_ge K a hK n)
          (towerCountingModule_ek_cap K a c hK n)))))))))

/-- **Theorem 4.8 (Simulation Equivalence):** For any `KopTM` halting within `T <= CM.P |x| - 1`
steps, the repaired Figure 2 simulation ATRS faithfully reflects acceptance and rejection. -/
theorem atlas_thm48_tm_sim_equiv (M : KopTM) (CM : CountingModule) (x : List Bool)
    {T : Nat} {cfgT : TMConfig M}
    (hT : T <= CM.P x.length - 1) (hrun : tmRun M T (initConfig M x) = some cfgT)
    (hh : cfgT.state = M.acceptState \/ cfgT.state = M.rejectState) :
    (RedStar (Step (tmDeciderATRS M CM).atrs.toRuleSet)
       (.app (.sym (tmDeciderATRS M CM).dDecide) ((tmDeciderATRS M CM).encodeBits x))
       (.sym (tmDeciderATRS M CM).cTrue) <-> cfgT.state = M.acceptState) /\
    (RedStar (Step (tmDeciderATRS M CM).atrs.toRuleSet)
       (.app (.sym (tmDeciderATRS M CM).dDecide) ((tmDeciderATRS M CM).encodeBits x))
       (.sym (tmDeciderATRS M CM).cFalse) <-> cfgT.state = M.rejectState) :=
  thm48_tm_sim_equiv M CM x hT hrun hh

/-- **Theorem 4.8 (`E_K TIME <= ConsFree_decide(K)`):** Every language in `E_K TIME` (`K >= 1`)
is decided by a left-linear cons-free constructor ATRS of type order at most `K`. -/
theorem atlas_thm48_ektime_subset_consFree {K : Nat} {L : List Bool -> Prop}
    (h : InEKTime K L) : DecidableByConsFreeATRS K L :=
  thm48_ektime_subset_consFree h

/-! ## Section 3: Memoization Upper Bound and `E_K TIME` Characterization (Section 5.2) -/

/-- **Lemma 5.4 (Cardinality and Statement-Count Bounds):** Every type of order `<= K` and
sequence length `<= d` has semantic space bounded by `exp2Tower (K + 1) (d ^ K * |B|)`, and the
total Algorithm 5.2 statement count over an order-`K` signature (`K >= 1`) is `O(exp_2^K(a |B|))`. -/
theorem atlas_lem54_card_and_stmt_bounds {sig : Sig} (B : List (Term sig)) (syms : List sig.Sym)
    (K d : Nat) (hK : 1 <= K) (hN : 1 <= B.length) (hord : Sig.orderOfSyms syms <= K) :
    (forall ty : SType sig.SortId, ty.order <= K -> ty.maxSeqLen <= d ->
      semCard B ty <= exp2Tower (K + 1) (d ^ K * B.length)) /\
    totalStmtCount B syms <=
      syms.length * exp2Tower K (((maxSeqLenOfSyms syms) ^ (K - 1) * maxArityOfSyms syms + 1) * B.length) :=
  And.intro (fun ty ho hs => semCard_le_exp2Tower B K d ty ho hs)
    (totalStmtCount_le_exp2Tower B syms K hK hN hord)

/-- **Lemma 5.5 (Algorithm 5.2 Soundness and Completeness):** For every valid cons-free decider
`D` accepting `L`, `algDecide (foDecider D) x = true` iff `L x` on all non-empty inputs `x`,
backed by the general basic-term equivalence `lem55_alg_sound_complete`. -/
theorem atlas_lem55_alg_sound_complete {D : DeciderATRS} {L : List Bool -> Prop}
    (hR : ValidConsFreeATRS D.atrs.toRuleSet) (hacc : D.Accepts L) :
    (forall x : List Bool, 1 <= x.length -> (algDecide (foDecider D) x = true <-> L x)) /\
    (forall (g : (foDecider D).sig.Sym) (args : List (Term (foDecider D).sig))
      (iota : (foDecider D).sig.SortId) (t : Term (foDecider D).sig),
      (foDecider D).sig.isCtor g = false ->
      (forall a, Membership.mem args a -> IsData a) ->
      HasType (Term.mkApps (.sym g) args) (.base iota) ->
      IsData t -> HasType t (.base iota) ->
      let s := Term.mkApps (.sym g) args
      let B := bList (foDecider D).atrs s
      let I := algFixpoint (foDecider D).atrs B (foDecider D).allSyms
      let codeArgs := args.map (fun a =>
        match a.typeOf? with | some (.base iota_a) => semSingleton B iota_a a | _ => 0)
      (Membership.mem (baseBucket B iota) t /\ confAt (foDecider D).atrs B I g codeArgs t = true) <->
        RedStar (Step (foDecider D).atrs.toRuleSet) s t) := by
  refine And.intro (fun _ hx => algDecide_iff_accepts hR hacc hx)
    (fun g args iota t hg hargs hst ht hty => ?_)
  have h := lem55_alg_sound_complete (foDecider D).atrs (foDecider D).allSyms (foDecider D).allSyms_complete
    (foATRS_validConsFree hR) (foDecider_firstOrderCtors D) hg hargs hst ht hty
  dsimp only at h |-
  refine Eq.mp (congrArg (fun cs =>
    (Membership.mem (baseBucket (bList (foDecider D).atrs (Term.mkApps (.sym g) args)) iota) t /\
      confAt (foDecider D).atrs (bList (foDecider D).atrs (Term.mkApps (.sym g) args))
        (algFixpoint (foDecider D).atrs (bList (foDecider D).atrs (Term.mkApps (.sym g) args))
          (foDecider D).allSyms) g cs t = true) <->
    RedStar (Step (foDecider D).atrs.toRuleSet) (Term.mkApps (.sym g) args) t) ?_) h
  conv => rhs; rw [<- list_attach_map_eq]
  refine List.map_congr_left (fun a _ => ?_)
  cases a.1.typeOf? with
  | none => rfl
  | some ty => cases ty <;> rfl

/-- **Theorem 5.12 and Corollary 5.13 (`E_K TIME` Characterization):**
For every `K >= 1` and every binary language `L : List Bool -> Prop`, membership in `E_K TIME`,
decidability by a left-linear cons-free constructor ATRS of order at most `K`, and acceptance
by a left-linear cons-free constructor ATRS of order at most `K` are mutually equivalent. -/
theorem kops17_main_hierarchy_atlas {K : Nat} {L : List Bool -> Prop} (hK : 1 <= K) :
    (InEKTime K L <-> DecidableByConsFreeATRS K L) /\
    (InEKTime K L <-> AcceptableByConsFreeATRS K L) /\
    (AcceptableByConsFreeATRS K L <-> DecidableByConsFreeATRS K L) /\
    (AcceptableByConsFreeATRS K L -> InEKTime K L) /\
    (DecidableByConsFreeATRS K L -> InEKTime K L) :=
  And.intro (cor513_ektime_eq_consFree hK)
    (And.intro (cor513_ektime_eq_consFree_accept hK)
      (And.intro (cor513_acceptable_iff_decidable hK)
        (And.intro (thm512_consFree_subset_ektime hK) (thm512_decidable_subset_ektime hK))))

/-! ## Section 4: Machine-Checked Witnesses for Four Published-Paper Errata -/

/-! ### Erratum 1: Missing `statey NA NA NA -> fail` Rule (Figure 2, p. 11) -/

/-- The closed application `statey NA NA NA` in `tmSig M CM`. -/
def stateyNATerm (M : KopTM) (CM : CountingModule) : Term (tmSig M CM) :=
  Term.mkApps (.sym (.defn .statey : TMSym M CM))
    [.sym (.ctor .na), .sym (.ctor .na), .sym (.ctor .na)]

/-- Helper: every rule in the 8 printed `statey` rules has head `.defn .statey` and arity `3`. -/
private theorem statey8_lhs_shape (M : KopTM) (CM : CountingModule)
    {rl : Rule (tmSig M CM)} (hrl : Membership.mem ((tmStateyRules M CM).take 8) rl) :
    rl.lhs.head = .sym (.defn .statey) /\ rl.lhs.args.length = 3 := by
  unfold tmStateyRules at hrl
  dsimp only [List.take] at hrl
  rcases List.mem_cons.mp hrl with rfl | h1
  . exact And.intro rfl rfl
  . rcases List.mem_cons.mp h1 with rfl | h2
    . exact And.intro rfl rfl
    . rcases List.mem_cons.mp h2 with rfl | h3
      . exact And.intro rfl rfl
      . rcases List.mem_cons.mp h3 with rfl | h4
        . exact And.intro rfl rfl
        . rcases List.mem_cons.mp h4 with rfl | h5
          . exact And.intro rfl rfl
          . rcases List.mem_cons.mp h5 with rfl | h6
            . exact And.intro rfl rfl
            . rcases List.mem_cons.mp h6 with rfl | h7
              . exact And.intro rfl rfl
              . rcases List.mem_cons.mp h7 with rfl | hn
                . exact And.intro rfl rfl
                . exact False.elim (List.not_mem_nil hn)

/-- Helper: no rule in `(tmStateyRules M CM).take 8` reduces a term with fewer than `3` arguments
or a non-`statey` head. -/
private theorem statey8_no_step_of_short (M : KopTM) (CM : CountingModule) :
    forall {u v : Term (tmSig M CM)},
      Step (FinATRS.mk ((tmStateyRules M CM).take 8)).toRuleSet u v ->
      Not (u.head = .sym (.ctor .na) /\ u.args = []) /\
      Not (u.head = .sym (.defn .statey) /\ u.args.length < 3 /\
        forall a, Membership.mem u.args a -> a = .sym (.ctor .na)) := by
  intro u v hstep
  induction hstep with
  | @rule rl hrl g _ =>
    have hsh := statey8_lhs_shape M CM hrl
    have hsub_eq : rl.lhs.subst g =
        Term.mkApps (Term.sym (TMSym.defn TMOwnDef.statey) : Term (tmSig M CM)) (rl.lhs.args.map (Term.subst g)) := by
      have heq := Term.mkApps_head_args rl.lhs
      conv => lhs; rw [<- heq, hsh.1, Term.subst_mkApps]
      rfl
    have hhd : (rl.lhs.subst g).head = .sym (.defn .statey) := by rw [hsub_eq, Term.head_mkApps]; rfl
    have hlen : (rl.lhs.subst g).args.length = 3 := by
      rw [hsub_eq, Term.args_mkApps]; simp [Term.args, hsh.2]
    refine And.intro (fun h => by rw [hhd] at h; cases h.1) (fun h => ?_)
    rw [hlen] at h; exact Nat.lt_irrefl 3 h.2.1
  | @appL s s' t _ ih =>
    refine And.intro (fun h => by simp [Term.args] at h) (fun h => ?_)
    have hlt_app : s.args.length + 1 < 3 := by
      have h0 := h.2.1; simp only [Term.args, List.length_append, List.length_singleton] at h0; exact h0
    have hlt : s.args.length < 3 :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self s.args.length) (Nat.le_of_lt hlt_app)
    have hmem : forall a, Membership.mem s.args a -> a = .sym (.ctor .na) := fun a ha =>
      h.2.2 a (List.mem_append_left [t] ha)
    exact ih.2 (And.intro h.1 (And.intro hlt hmem))
  | @appR s t t' _ ih =>
    refine And.intro (fun h => by simp [Term.args] at h) (fun h => ?_)
    have ht_eq : t = .sym (.ctor .na) := h.2.2 t (List.mem_append_right s.args (List.mem_cons_self ..))
    exact ih.1 (And.intro (by rw [ht_eq]; rfl) (by rw [ht_eq]; rfl))

/-- **Erratum 1 Witness (Missing `statey NA NA NA -> fail` Rule, Figure 2):**
1. `statey NA NA NA` is not a data term (`Not (IsData ...)`).
2. Under the 8 printed rules `(tmStateyRules M CM).take 8`, `statey NA NA NA` is an irreducible
   non-data normal form (`IsNormalForm`).
3. Under the repaired 9-rule `tmStateyRules M CM` (and full `tmAllRules M CM`), `statey NA NA NA`
   reduces to `fail` in a single step, matching `evalStatey M .na .na .na = .fail`. -/
theorem erratum1_statey_na_na_na_witness (M : KopTM) (CM : CountingModule) :
    Not (IsData (stateyNATerm M CM)) /\
    IsNormalForm (Step (FinATRS.mk ((tmStateyRules M CM).take 8)).toRuleSet) (stateyNATerm M CM) /\
    Step (FinATRS.mk (tmStateyRules M CM)).toRuleSet (stateyNATerm M CM) (.sym (.ctor .fail)) /\
    Step (FinATRS.mk (tmAllRules M CM)).toRuleSet (stateyNATerm M CM) (.sym (.ctor .fail)) /\
    evalStatey M .na .na .na = .fail := by
  have hnotData : Not (IsData (stateyNATerm M CM)) :=
    not_isData_of_defn (sig := tmSig M CM) (f := .defn .statey) rfl
      [.sym (.ctor .na), .sym (.ctor .na), .sym (.ctor .na)]
  have hnf : IsNormalForm (Step (FinATRS.mk ((tmStateyRules M CM).take 8)).toRuleSet) (stateyNATerm M CM) := by
    have hgen : forall {u y : Term (tmSig M CM)},
        Step (FinATRS.mk ((tmStateyRules M CM).take 8)).toRuleSet u y ->
        u = stateyNATerm M CM -> False := by
      intro u y hstep hu
      cases hstep with
      | appR hs =>
        injection hu with _ hna; subst hna
        exact (statey8_no_step_of_short M CM hs).1 (And.intro rfl rfl)
      | appL hs =>
        injection hu with h2 _; subst h2
        refine (statey8_no_step_of_short M CM hs).2 (And.intro rfl (And.intro (Nat.lt_succ_self 2) (fun a ha => ?_)))
        rcases List.mem_cons.mp ha with rfl | h1
        . rfl
        . rcases List.mem_cons.mp h1 with rfl | hn
          . rfl
          . exact False.elim (List.not_mem_nil hn)
      | @rule rl hrl g _ =>
        unfold tmStateyRules at hrl; dsimp only [List.take] at hrl
        rcases List.mem_cons.mp hrl with rfl | h1
        . injection hu with h12 _; injection h12 with h11 _; injection h11 with _ ha; cases ha
        . rcases List.mem_cons.mp h1 with rfl | h2
          . injection hu with h12 _; injection h12 with h11 _; injection h11 with _ ha; cases ha
          . rcases List.mem_cons.mp h2 with rfl | h3
            . injection hu with h12 _; injection h12 with h11 _; injection h11 with _ ha; cases ha
            . rcases List.mem_cons.mp h3 with rfl | h4
              . injection hu with h12 _; injection h12 with _ ha; cases ha
              . rcases List.mem_cons.mp h4 with rfl | h5
                . injection hu with h12 _; injection h12 with _ ha; cases ha
                . rcases List.mem_cons.mp h5 with rfl | h6
                  . injection hu with _ ha; cases ha
                  . rcases List.mem_cons.mp h6 with rfl | h7
                    . injection hu with _ ha; cases ha
                    . rcases List.mem_cons.mp h7 with rfl | hn
                      . injection hu with _ ha; cases ha
                      . exact False.elim (List.not_mem_nil hn)
    intro y hstep; exact hgen hstep rfl
  have hmem9 : Membership.mem (tmStateyRules M CM) (Rule.mk (stateyNATerm M CM) (.sym (.ctor .fail))) := by
    unfold tmStateyRules stateyNATerm
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))))
  have hstep9 : Step (FinATRS.mk (tmStateyRules M CM)).toRuleSet (stateyNATerm M CM) (.sym (.ctor .fail)) :=
    Step.rule (R := (FinATRS.mk (tmStateyRules M CM)).toRuleSet) hmem9 Term.var (fun _ => rfl)
  have hmemAll : (FinATRS.mk (tmAllRules M CM)).toRuleSet (Rule.mk (stateyNATerm M CM) (.sym (.ctor .fail))) := by
    refine List.mem_append_right _ ?_
    unfold tmOwnRules
    exact List.mem_append_right _ hmem9
  have hstepAll : Step (FinATRS.mk (tmAllRules M CM)).toRuleSet (stateyNATerm M CM) (.sym (.ctor .fail)) :=
    Step.rule (R := (FinATRS.mk (tmAllRules M CM)).toRuleSet) hmemAll Term.var (fun _ => rfl)
  exact And.intro hnotData (And.intro hnf (And.intro hstep9 (And.intro hstepAll rfl)))

/-! ### Erratum 2: Missing `[p = 0]` Guard in `statex` (Figure 2, p. 11) -/

/-- Concrete rejecting 4-state `KopTM` witnessing the unguarded-`statex` ghost-head defect:
from `(start=0, blank=0)` it moves `R` to cell `1` in state `q3=3`; from `(q3=3, sym0=1)` it
transitions to `reject=2`, whereas from `(q3=3, blank=0)` it transitions to `accept=1`. -/
def ghostHeadTM : KopTM where
  numSyms := 3
  three_le_numSyms := Nat.le_refl 3
  numStates := 4
  three_le_numStates := by decide
  delta := fun q s =>
    match q.1, s.1 with
    | 0, 0 => (Fin.mk 0 (by decide), .R, Fin.mk 3 (by decide))
    | 3, 0 => (Fin.mk 0 (by decide), .R, Fin.mk 1 (by decide))
    | 3, 1 => (Fin.mk 1 (by decide), .R, Fin.mk 2 (by decide))
    | _, _ => (Fin.mk 0 (by decide), .R, Fin.mk 2 (by decide))

/-- **Erratum 2 Witness (Missing `[p = 0]` Guard in `statex`, Figure 2):**
On input `[false]`, `ghostHeadTM` genuinely halts in `rejectState` in 2 steps. Because
`pred [0] = [0]` (Definition 4.1), unguarded `statex` duplicates `transition cs [0] [0]` into
argument 1 of `statey`, spawning a ghost head at cell `0` in state `q3` that then transitions
to `acceptState`. Guarding `p = 0` with `NA` eliminates the ghost head and makes the repaired
`tmDeciderATRS` faithfully reject `[false]`. -/
theorem erratum2_missing_zero_guard_witness :
    let cfg0 := initConfig ghostHeadTM [false]
    let tr0 := evalTransitionCfg ghostHeadTM cfg0 0
    let tr1 := evalTransitionCfg ghostHeadTM cfg0 1
    let ghostState1 := evalStatey ghostHeadTM tr0 tr0 tr1
    let ghostTr1 := evalTransitionHelp ghostHeadTM ghostState1 (cfg0.tape 0)
    let ghostState2 := evalStatey ghostHeadTM ghostTr1 ghostTr1 .na
    let guardedState1 := evalStatey ghostHeadTM .na tr0 tr1
    let CM := towerCountingModule 1 2 (Nat.le_refl 1)
    (Exists fun cfg2 : TMConfig ghostHeadTM =>
      tmRun ghostHeadTM 2 cfg0 = some cfg2 /\ cfg2.state = ghostHeadTM.rejectState) /\
    ghostState1 = .st (Fin.mk 3 (by decide)) /\
    ghostState2 = .st ghostHeadTM.acceptState /\
    guardedState1 = .fail /\
    RedStar (Step (tmDeciderATRS ghostHeadTM CM).atrs.toRuleSet)
      (.app (.sym (tmDeciderATRS ghostHeadTM CM).dDecide) ((tmDeciderATRS ghostHeadTM CM).encodeBits [false]))
      (.sym (tmDeciderATRS ghostHeadTM CM).cFalse) /\
    Not (RedStar (Step (tmDeciderATRS ghostHeadTM CM).atrs.toRuleSet)
      (.app (.sym (tmDeciderATRS ghostHeadTM CM).dDecide) ((tmDeciderATRS ghostHeadTM CM).encodeBits [false]))
      (.sym (tmDeciderATRS ghostHeadTM CM).cTrue)) := by
  intro cfg0 tr0 tr1 ghostState1 ghostTr1 ghostState2 guardedState1 CM
  have hrun1 : tmRun ghostHeadTM 1 cfg0 =
      some { tape := fun i => if i = 0 then Fin.mk 0 (by decide) else cfg0.tape i,
             head := 1, state := Fin.mk 3 (by decide) } := rfl
  let cfg1 : TMConfig ghostHeadTM :=
    { tape := fun i => if i = 0 then Fin.mk 0 (by decide) else cfg0.tape i,
      head := 1, state := Fin.mk 3 (by decide) }
  have hrun2 : tmRun ghostHeadTM 2 cfg0 =
      some { tape := fun i => if i = 1 then Fin.mk 1 (by decide) else cfg1.tape i,
             head := 2, state := ghostHeadTM.rejectState } := rfl
  let cfg2 : TMConfig ghostHeadTM :=
    { tape := fun i => if i = 1 then Fin.mk 1 (by decide) else cfg1.tape i,
      head := 2, state := ghostHeadTM.rejectState }
  have hcap : 2 <= CM.P ([false] : List Bool).length - 1 := by
    have hc := towerCountingModule_cap_ge 1 2 (Nat.le_refl 1) 1
    have h16 : 16 <= exp2Tower 1 (2 * (1 + 1)) := by decide
    have h17 : 17 <= CM.P 1 := Nat.le_trans (Nat.succ_le_succ h16) hc
    exact Nat.le_sub_of_add_le (Nat.le_trans (by decide : 2 + 1 <= 17) h17)
  have heq := thm48_tm_sim_equiv ghostHeadTM CM [false] hcap hrun2 (Or.inr rfl)
  refine And.intro (Exists.intro cfg2 (And.intro hrun2 rfl))
    (And.intro rfl (And.intro rfl (And.intro rfl (And.intro (heq.2.mpr rfl) ?_))))
  intro hacc
  exact ghostHeadTM.accept_ne_reject (heq.1.mp hacc).symm

/-! ### Erratum 3: Representable-Domain Overflow in `decide cs` (Figure 2, p. 11) -/

/-- **Erratum 3 Witness (Domain Overflow in `decide cs`, Figure 2):**
1. Because Definition 4.1 represents `{0, ..., P(n) - 1}` with seed `P(n) - 1`, setting
   `P(n) = T(n)` fails `T(n) <= P(n) - 1` whenever `1 <= T(n)`.
2. Choosing `P(n) >= T(n) + 1` (realized uniformly by `towerCountingModule K (a + c + 1) hK`
   for `T(n) = c * exp2Tower K (a * n)`) guarantees `T(n) <= P(n) - 1` and unlocks the exact
   simulation equivalence `thm48_tm_sim_equiv`. -/
theorem erratum3_domain_overflow_witness (K a c T n : Nat) (hK : 1 <= K) (hT : 1 <= T) :
    Not (T <= T - 1) /\
    c * exp2Tower K (a * n) <= (towerCountingModule K (a + c + 1) hK).P n - 1 /\
    (forall (M : KopTM) (x : List Bool) (cfg : TMConfig M),
      tmRun M (c * exp2Tower K (a * x.length)) (initConfig M x) = some cfg ->
      (cfg.state = M.acceptState \/ cfg.state = M.rejectState) ->
      let D := tmDeciderATRS M (towerCountingModule K (a + c + 1) hK)
      (RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym D.cTrue) <->
        cfg.state = M.acceptState) /\
      (RedStar (Step D.atrs.toRuleSet) (.app (.sym D.dDecide) (D.encodeBits x)) (.sym D.cFalse) <->
        cfg.state = M.rejectState)) := by
  have hnot : Not (T <= T - 1) := by
    cases T with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hT)
    | succ t' => rw [Nat.succ_sub_one]; exact Nat.not_succ_le_self t'
  refine And.intro hnot
    (And.intro (Nat.le_sub_of_add_le (towerCountingModule_ek_cap K a c hK n)) (fun M x cfg hrun hh => ?_))
  exact thm48_tm_sim_equiv M (towerCountingModule K (a + c + 1) hK) x
    (Nat.le_sub_of_add_le (towerCountingModule_ek_cap K a c hK x.length)) hrun hh

/-! ### Erratum 4: Repaired `predtest` Arity (Lemma 4.5) and `zero1lin` Typing (Lemma 4.7) -/

/-- **Erratum 4 Witness (`predtest` Arity in Lemma 4.5 and `zero1lin` Typing in Lemma 4.7):**
1. In `powCountingModule M`, `predtest` has type `list => bool => powFnType M => powFnType M`
   and all three `predtest` occurrences in `powOwnRules M` (RHS of `pred`, LHS of `predtest true`,
   and LHS of `predtest false`) pass exactly `3` arguments, yielding `powAllRules_validCF M`.
2. In `C_lin` and `C_e`, the linear zero test `zero1lin` has binary type
   `list => list => bool` (`argTypes.length = 2`, taking both input string `cs` and counter `n`),
   yielding `linRules_validCF` and `exp1AllRules_validCF`. -/
theorem erratum4_predtest_arity_and_zero1lin_typing (M : CountingModule) :
    powDefType M .predtest =
      .arr (.base .list) (.arr (.base .bool) (.arr (powFnType M) (powFnType M))) /\
    ((powOwnRules M)[7]'(by simp [powOwnRules, mkIfteRules])).rhs.head = .sym (BaseSym.defn .predtest) /\
    ((powOwnRules M)[7]'(by simp [powOwnRules, mkIfteRules])).rhs.args.length = 3 /\
    ((powOwnRules M)[8]'(by simp [powOwnRules, mkIfteRules])).lhs.args.length = 3 /\
    ((powOwnRules M)[9]'(by simp [powOwnRules, mkIfteRules])).lhs.args.length = 3 /\
    ValidConsFreeATRS (FinATRS.mk (powAllRules M)).toRuleSet /\
    linDefType .zero = .arr (.base .list) (.arr (.base .list) (.base .bool)) /\
    (linDefType .zero).argTypes.length = 2 /\
    exp1DefType (.lin .zero) = linDefType .zero /\
    ValidConsFreeATRS (FinATRS.mk linRules).toRuleSet /\
    ValidConsFreeATRS (FinATRS.mk exp1AllRules).toRuleSet :=
  And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl
    (And.intro (powAllRules_validCF M) (And.intro rfl (And.intro rfl (And.intro rfl
      (And.intro linRules_validCF exp1AllRules_validCF)))))))))

end PNP.KopS17
