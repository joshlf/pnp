/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20ApplicationsCore

/-!
# Buechi-Elgot-Trakhtenbrot Theorem for Automata with MSO Graph Storage (`Engelfriet20MSOGraphStorageBETAtlas`)

Unifying zero-Mathlib atlas for Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot
theorem for automata with MSO-expressible storage"*, *DMTCS* Vol. 22:4 #3 (Aug 2020),
`doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

This module imports strictly `PNP.Engelfriet20ApplicationsCore` (transitively covering all 13
upstream core modules with zero Mathlib dependencies and zero black-box assumptions) and bundles
every flagship theorem across Sections 2--8 together with concrete inhabited non-vacuity witnesses.

## 14-Module Architecture
1. `PNP.Engelfriet20MSOFormulaCore`: finite alphabets (`FinAlpha`), finite graphs (`FinGraph`),
   abstract graphs (`AbstractGraph`), MSO logic (`MSOFormula`), relativization, and edge relabeling.
2. `PNP.Engelfriet20StringGraphCore`: isomorphism formulas (`isoFormula`) and MSO-definability of
   string graphs (Example 2.1: `stringFormula`, `evalClosed_stringFormula_iff`).
3. `PNP.Engelfriet20StoragePairCore`: abstract storage types (`StorageType`), `S`-automata
   (`SAutomaton`), pair graphs (Section 3.1), MSO graph storage types (`MSOStorageType`), and
   disjointification (Observation 3.2: `obs3_2_disjointify`).
4. `PNP.Engelfriet20GraphStorageCore`: string-like graphs (`StringLikeDecomp`, `StringLikeGraph`)
   and MSO-definability of `G[S, A]` (Observation 4.1: `evalClosed_stringLikeFormula_iff`).
5. `PNP.Engelfriet20GraphAcceptorsAndLogicCore`: graph acceptors (`GL`, `SRecognizableGraph`),
   Lemmas 4.2 and 4.4 (`lem4_2_graph_recognizable`, `lem4_4_lang_eq`), logic `MSOL(S, A)`
   (`MSOSSFormula`), and Observations 5.1 and 5.3 (`obs5_1_beh_iff`, `obs5_3_definable`).
6. `PNP.Engelfriet20MainBETCore`: finite automata (`FinNFA`, `FinDFA`), subset construction, and the
   classical Buechi-Elgot-Trakhtenbrot theorem on strings (Proposition 2.2: `prop2_2_bet_strings`).
7. `PNP.Engelfriet20GraphBETCore`: Lemmas 2.5 and 2.6, full-trio and reset AFL closures, Lemmas 6.1
   and 6.2, Graph BET (Theorem 6.3), String BET (Theorem 6.4), and Boolean algebra closure
   (Corollary 6.5).
8. `PNP.Engelfriet20TransductionsCore`: MSO graph transducers (`MSOGraphTransducer`), Theorem 7.1
   (`thm7_1_transduction_expressible`), and Corollary 7.2 (`cor7_2_definable_expressible`).
9. `PNP.Engelfriet20BacktranslationCore`: simple noncopying MSO transducers and back-translation
   (`back`, `closed_back`, `evalClosed_back_iff`).
10. `PNP.Engelfriet20AutomaticStorageCore`: string convolutions (`conv2`), regular binary relations,
    automatic storage types (`AutomaticStorageType`), and Theorem 7.4 (`thm7_4_automatic_expressible`).
11. `PNP.Engelfriet20PushdownStorageCore`: pushdown operator `P(S)` (`pushdownStorage`), bar-graph
    encoding (`BarPushdownDecomp`), and MSO formulas `barPhiC` and `barPushdownInstFormula`.
12. `PNP.Engelfriet20PushdownBETCore`: pushdown MSO graph storage construction (`barPushdownStorage`),
    isomorphism (`barPushdownStorage_iso`), and Theorem 7.5 (`thm7_5_pushdown_bet`).
13. `PNP.Engelfriet20ApplicationsCore`: `Triv` storage (Examples 2.4 & 3.4), iterated pushdowns
    `P_n` (Corollary 7.6), partitioned identity & Section 3.2 identity/reset enrichment
    (`idResetStorage`), Section 7.2 `IsAutomaticRepresentable`, Section 8 relation closures and
    emptiness equivalence, and concrete non-vacuity witnesses.
14. `PNP.Engelfriet20MSOGraphStorageBETAtlas` (this file): packaged interfaces, section-by-section
    flagship theorem bundles for Sections 2--8, concrete witness suite, and unified master atlas.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

universe u v u1 v1 u2 v2

/-! ## Section 1: Packaged Interfaces for Full-AFL Storage & MSO-Expressible BET -/

/-- Packaged full-AFL closure suite for an abstract storage type `S` equipped with both an identity
instruction (`HasIdentity S`) and a reset instruction (`HasReset S`), consolidating Lemmas 2.5--2.6
and full-trio closure results across arbitrary finite alphabets. -/
structure StorageFullAFLPackage {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) where
  -- Witness that `S` contains an identity instruction.
  has_id : HasIdentity S
  -- Witness that `S` contains a reset instruction.
  has_reset : HasReset S
  -- Closure of `S`-recognizable languages under union.
  closed_union : forall (A : Type) (L1 L2 : List A -> Prop),
    SRecognizable S L1 -> SRecognizable S L2 -> SRecognizable S (fun w => L1 w \/ L2 w)
  -- Closure of `S`-recognizable languages under intersection with regular languages.
  closed_inter_reg : forall (A : Type) (L R : List A -> Prop),
    SRecognizable S L -> RegLang A R -> SRecognizable S (fun w => L w /\ R w)
  -- Closure of `S`-recognizable languages under inverse homomorphism.
  closed_invHom : forall (A B : Type) [FinAlpha B] [DecidableEq B] (h : B -> List A)
    (L : List A -> Prop), SRecognizable S L -> SRecognizable S (fun w => L (w.flatMap h))
  -- Closure of `S`-recognizable languages under homomorphism.
  closed_hom : forall (A B : Type) [FinAlpha A] [DecidableEq A] (h : A -> List B)
    (L : List A -> Prop), SRecognizable S L ->
    SRecognizable S (fun w => exists u, L u /\ u.flatMap h = w)
  -- Closure of `S`-recognizable languages under concatenation (Lemma 2.6).
  closed_concat : forall (A : Type) (L1 L2 : List A -> Prop),
    SRecognizable S L1 -> SRecognizable S L2 -> SRecognizable S (ConcatLang L1 L2)
  -- Closure of `S`-recognizable languages under Kleene star (Lemma 2.6).
  closed_star : forall (A : Type) (L : List A -> Prop),
    SRecognizable S L -> SRecognizable S (KleeneStar L)

/-- Constructive packager certifying full-AFL closure for any storage type `S` possessing identity
and reset instructions (Section 2.4, Lemmas 2.5--2.6). -/
theorem mkStorageFullAFLPackage {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta)
    (hid : HasIdentity S) (hres : HasReset S) : StorageFullAFLPackage S where
  has_id := hid
  has_reset := hres
  closed_union _ _ _ h1 h2 := srecognizable_union S h1 h2
  closed_inter_reg _ _ _ hL hR := srecognizable_inter_reg S hL hR
  closed_invHom _ _ _ _ h _ hL := srecognizable_invHom S hid h hL
  closed_hom _ _ _ _ h _ hL := srecognizable_hom S hid h hL
  closed_concat _ _ _ h1 h2 := lem2_6_reset_concat S hres h1 h2
  closed_star _ _ hL := lem2_6_reset_star S hres hL

/-- Abbreviation for the Boolean algebra closure statement of Corollary 6.5 on `ValidBehGraph S A`. -/
abbrev GraphBooleanAlgebra {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type)
    [FinAlpha A] : Prop :=
  SRecognizableGraph S (ValidBehGraph S A) /\
  SRecognizableGraph S (fun _ : FinGraph Sigma (Sum Gamma (Option A)) => False) /\
  (forall L1 L2 : FinGraph Sigma (Sum Gamma (Option A)) -> Prop,
    SRecognizableGraph S L1 -> SRecognizableGraph S L2 ->
    SRecognizableGraph S (fun g => L1 g \/ L2 g)) /\
  (forall L1 L2 : FinGraph Sigma (Sum Gamma (Option A)) -> Prop,
    SRecognizableGraph S L1 -> SRecognizableGraph S L2 ->
    SRecognizableGraph S (fun g => L1 g /\ L2 g)) /\
  (forall L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop,
    SRecognizableGraph S L ->
    SRecognizableGraph S (fun g => ValidBehGraph S A g /\ Not (L g)))

/-- Packaged Buechi-Elgot-Trakhtenbrot certificate for an `MSOStorageType`, bundling Theorem 6.3
(Graph BET), Theorem 6.4 (String BET), Corollary 6.5 (Boolean algebra closure), Section 8 emptiness
equivalence, and Section 3.2 identity/reset enrichment. -/
structure MSOStorageBETPackage (Sigma Gamma : Type) where
  -- Underlying MSO graph storage type `M`.
  storage : MSOStorageType Sigma Gamma
  -- Observation 4.1: `stringLikeFormula` defines `StringLikeGraph`.
  stringLike_definable : forall (A : Type) [FinAlpha A] [DecidableEq A]
    (g : FinGraph Sigma (Sum Gamma (Option A))),
    evalClosed (stringLikeFormula storage A) g <-> StringLikeGraph storage A g
  -- Theorem 6.3: `S`-recognizable graph languages coincide with `MSOL(S, A)`-definable ones.
  graph_bet : forall (A : Type) [FinAlpha A] [DecidableEq A]
    (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop),
    SRecognizableGraph storage L <-> MSODefinableGraph storage A L
  -- Theorem 6.4: `S`-recognizable string languages coincide with `MSODefinableString`.
  string_bet : forall (A : Type) [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
    SRecognizable storage.toStorageType L <-> MSODefinableString storage A L
  -- Corollary 6.5: `S`-recognizable graph languages form a Boolean algebra on `ValidBehGraph`.
  boolean_algebra : forall (A : Type) [FinAlpha A] [DecidableEq A], GraphBooleanAlgebra storage A
  -- Section 8: string-language emptiness coincides with graph-language emptiness.
  emptiness_iff : forall (A Q : Type) [FinAlpha A] (aut : SAutomaton storage.Theta A Q),
    (forall w : List A, Not (aut.lang storage.toStorageType w)) <->
      (forall g : FinGraph Sigma (Sum Gamma (Option A)), Not (GL storage aut g))
  -- Section 3.2: identity/reset enrichment preserves MSO-expressibility.
  idReset_expressible : IsMSOExpressibleStorage (idResetStorage storage)

/-- Constructive packager instantiating `MSOStorageBETPackage` for any `MSOStorageType`. -/
def mkMSOStorageBETPackage {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    MSOStorageBETPackage Sigma Gamma where
  storage := M
  stringLike_definable A _ _ g := evalClosed_stringLikeFormula_iff M A g
  graph_bet _ _ _ L := thm6_3_graph_bet M L
  string_bet _ _ _ L := thm6_4_string_bet M L
  boolean_algebra _ _ _ := cor6_5_boolean_algebra M
  emptiness_iff _ _ _ aut := sec8_emptiness_iff_gl_emptiness M aut
  idReset_expressible := idResetStorage_expressible M

/-- Packaged full-AFL certificate for the identity/reset enrichment `idResetStorage M` of any
`MSOStorageType` `M` (Section 3.2). -/
theorem idResetStorage_fullAFLPackage {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma) :
    StorageFullAFLPackage (idResetStorage M) :=
  mkStorageFullAFLPackage (idResetStorage M)
    (idResetStorage_hasIdentity M) (idResetStorage_hasReset M)

/-! ## Section 2: Paper Section 2 -- String BET, `Triv`, and Storage-Automaton Closures -/

/-- Section 2.2--2.4 string-graph and `Triv` bundle: Example 2.1 (MSO-definability of string
graphs), Proposition 2.2 (classical Buechi-Elgot-Trakhtenbrot theorem on strings), and Example 2.4
(`Triv` storage has identity and reset and recognizes exactly the regular languages). -/
theorem atlas_sec2_string_bet_and_triv :
    (forall (Sigma Gamma : Type) [FinAlpha Gamma] [DecidableEq Gamma] (g : FinGraph Sigma Gamma),
      evalClosed (stringFormula : MSOFormula Sigma Gamma) g <->
        exists (w : List Gamma) (l : Fin (w.length + 1) -> Sigma),
          Nonempty (GraphIso g (FinGraph.stringGraph w l))) /\
    (forall (Gamma : Type) [FinAlpha Gamma] [DecidableEq Gamma] (g : FinGraph Unit Gamma),
      evalClosed (stringFormula : MSOFormula Unit Gamma) g <->
        exists w : List Gamma, Nonempty (GraphIso g (edGr w))) /\
    (forall (B : Type) [FinAlpha B] (phi : MSOFormula Unit B) (_ : Closed phi),
      RegLang B (fun w => evalClosed phi (edGr w))) /\
    (forall (B : Type) [FinAlpha B] [DecidableEq B] (L : List B -> Prop),
      RegLang B L <-> exists phi : MSOFormula Unit B, Closed phi /\
        forall g : FinGraph Unit B,
          evalClosed phi g <-> exists w : List B, L w /\ Nonempty (GraphIso g (edGr w))) /\
    HasIdentity trivStorage /\
    HasReset trivStorage /\
    (forall (A : Type) (L : List A -> Prop), SRecognizable trivStorage L <-> RegLang A L) :=
  And.intro (fun _ _ _ _ g => evalClosed_stringFormula_iff g)
    (And.intro (fun _ _ _ g => evalClosed_stringFormula_edGr_iff g)
      (And.intro (fun _ _ phi hcl => msoToRegLang phi hcl)
        (And.intro (fun _ _ _ L => prop2_2_bet_strings L)
          (And.intro triv_hasIdentity
            (And.intro triv_hasReset (fun _ L => ex2_4_triv_rec_iff_reg L))))))

/-- Section 2.4 storage-automaton bundle: storage-isomorphism invariance of `SRecognizable`,
Lemma 2.5 (regular-run characterization), trio/AFL closures under union, regular intersection,
letter/general/partitioned-identity inverse homomorphisms and homomorphisms, and Lemma 2.6 (reset
closure under concatenation and Kleene star). -/
theorem atlas_sec2_storage_characterization_and_afl :
    (forall {Cfg1 : Type u1} {Cfg2 : Type u2} {Theta1 : Type v1} {Theta2 : Type v2} {A : Type}
      {S1 : StorageType Cfg1 Theta1} {S2 : StorageType Cfg2 Theta2},
      StorageIso S1 S2 -> forall L : List A -> Prop, SRecognizable S1 L <-> SRecognizable S2 L) /\
    (forall {Cfg : Type u} {Theta A : Type} (S : StorageType Cfg Theta) (L : List A -> Prop),
      SRecognizable S L <->
        exists R : List (Prod (Option A) Theta) -> Prop,
          RegLang (Prod (Option A) Theta) R /\
          forall w : List A, L w <->
            exists trace : List (Prod (Option A) Theta),
              muE (trace.map Prod.fst) = w /\ Behaviour S (trace.map Prod.snd) /\ R trace) /\
    (forall {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta)
      (L1 L2 : List A -> Prop),
      SRecognizable S L1 -> SRecognizable S L2 -> SRecognizable S (fun w => L1 w \/ L2 w)) /\
    (forall {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta)
      (L R : List A -> Prop),
      SRecognizable S L -> RegLang A R -> SRecognizable S (fun w => L w /\ R w)) /\
    (forall {Cfg : Type u} {Theta : Type v} {A B : Type} (S : StorageType Cfg Theta)
      (f : B -> A) (L : List A -> Prop),
      SRecognizable S L -> SRecognizable S (fun w : List B => L (w.map f))) /\
    (forall {Cfg : Type u} {Theta : Type v} {A B : Type} [FinAlpha B] [DecidableEq B]
      (S : StorageType Cfg Theta), HasIdentity S -> forall (h : B -> List A) (L : List A -> Prop),
      SRecognizable S L -> SRecognizable S (fun w : List B => L (w.flatMap h))) /\
    (forall {Cfg : Type u} {Theta : Type v} {A B : Type} [FinAlpha A] [DecidableEq A]
      (S : StorageType Cfg Theta), HasIdentity S -> forall (h : A -> List B) (L : List A -> Prop),
      SRecognizable S L -> SRecognizable S (fun w : List B => exists u, L u /\ u.flatMap h = w)) /\
    (forall {Cfg : Type u} {Theta : Type v} {A B : Type} [FinAlpha B] [DecidableEq B]
      (S : StorageType Cfg Theta), HasPartitionedIdentity S ->
      forall (h : B -> List A) (L : List A -> Prop),
      SRecognizable S L -> SRecognizable S (fun w : List B => L (w.flatMap h))) /\
    (forall {Cfg : Type u} {Theta : Type v} {A B : Type} [FinAlpha A] [DecidableEq A]
      (S : StorageType Cfg Theta), HasPartitionedIdentity S ->
      forall (h : A -> List B) (L : List A -> Prop),
      SRecognizable S L -> SRecognizable S (fun w : List B => exists u, L u /\ u.flatMap h = w)) /\
    (forall {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta), HasReset S ->
      forall (L1 L2 : List A -> Prop),
      SRecognizable S L1 -> SRecognizable S L2 -> SRecognizable S (ConcatLang L1 L2)) /\
    (forall {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta), HasReset S ->
      forall (L : List A -> Prop), SRecognizable S L -> SRecognizable S (KleeneStar L)) :=
  And.intro (fun iso L => language_equiv_of_iso iso L)
    (And.intro (fun S L => lem2_5_srecognizable_iff S L)
      (And.intro (fun S _ _ h1 h2 => srecognizable_union S h1 h2)
        (And.intro (fun S _ _ hL hR => srecognizable_inter_reg S hL hR)
          (And.intro (fun S f _ hL => srecognizable_invHom_letter S f hL)
            (And.intro (fun S hid h _ hL => srecognizable_invHom S hid h hL)
              (And.intro (fun S hid h _ hL => srecognizable_hom S hid h hL)
                (And.intro (fun S hpid h _ hL => srecognizable_invHom_partId S hpid h hL)
                  (And.intro (fun S hpid h _ hL => srecognizable_hom_partId S hpid h hL)
                    (And.intro (fun S hres _ _ h1 h2 => lem2_6_reset_concat S hres h1 h2)
                      (fun S hres _ hL => lem2_6_reset_star S hres hL))))))))))

/-! ## Section 3: Paper Section 3 -- Pair Graphs, Disjointification, & Enrichment -/

/-- Section 3 bundle: MSO-definability of pair graphs (`pairGraphFormula`), Observation 3.2
(disjointification of MSO-expressible relations into exclusive MSO graph storage types),
Example 3.4 (`Triv` isomorphism to `trivMSOStorage`), and Section 3.2 identity/reset enrichment
preserving MSO-expressibility and conferring full-AFL closures plus MSO BET. -/
theorem atlas_sec3_pair_graphs_and_disjointification :
    (forall (Sigma Gamma : Type) (h : FinGraph Sigma (Sum Gamma Unit)),
      evalClosed (pairGraphFormula : MSOFormula Sigma (Sum Gamma Unit)) h <-> IsPairGraph h) /\
    (forall (Sigma Gamma Theta : Type) [FinAlpha Sigma] [DecidableEq Sigma]
      [FinAlpha Gamma] [DecidableEq Gamma] [FinAlpha Theta] [DecidableEq Theta]
      (phi_c : MSOFormula Sigma Gamma) (hcl : Closed phi_c)
      (g_in : FinGraph Sigma Gamma) (hgin : evalClosed phi_c g_in)
      (m_rel : Theta -> AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
      (forall t G1 G2, m_rel t G1 G2 -> evalAbs phi_c hcl G1 /\ evalAbs phi_c hcl G2) ->
      (forall t, MSOExpressibleRel (m_rel t)) ->
      IsMSOExpressibleStorage
        (Cfg := { G : AbstractGraph Sigma Gamma // evalAbs phi_c hcl G })
        (Theta := Theta)
        { c_in := Subtype.mk (Quotient.mk _ g_in) hgin
          m := fun t c1 c2 => m_rel t c1.1 c2.1 }) /\
    Nonempty (StorageIso trivStorage trivMSOStorage.toStorageType) /\
    (forall (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
      IsMSOExpressibleStorage (idResetStorage M) /\
      StorageFullAFLPackage (idResetStorage M) /\
      (exists (Sigma' Gamma' : Type) (M' : MSOStorageType Sigma' Gamma'),
        Nonempty (StorageIso (idResetStorage M) M'.toStorageType) /\
        forall (A : Type) [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
          SRecognizable (idResetStorage M) L <-> MSODefinableString M' A L)) :=
  And.intro (fun _ _ h => evalClosed_pairGraphFormula_iff h)
    (And.intro
      (fun _ _ _ _ _ _ _ _ _ phi_c hcl g_in hgin m_rel hm_cfg hm_exp =>
        obs3_2_disjointify phi_c hcl g_in hgin m_rel hm_cfg hm_exp)
      (And.intro (Nonempty.intro trivStorage_iso)
        (fun _ _ M =>
          And.intro (idResetStorage_expressible M)
            (And.intro (idResetStorage_fullAFLPackage M)
              (idResetStorage_full_afl_and_bet M).1))))

/-! ## Section 4: Paper Sections 4--5 -- Graph Acceptors & Logic `MSOL(S, A)` -/

/-- Sections 4--5 bundle: string-like decomposition uniqueness, Observation 4.1 (MSO-definability of
`G[S, A]`), Lemma 4.2 (regular-run characterization of `S`-recognizable graph languages), Lemma 4.4
(`L(A)` recovered from traces of `GL(A)`), Observation 5.1 (`behFormula` characterizes nonempty
storage-behavior sets), and Observation 5.3 (`MSOL(S, A)`-definable languages are MSO-definable). -/
theorem atlas_sec4_5_graph_acceptors_and_msos :
    (forall {Sigma Gamma A : Type} {S : MSOStorageType Sigma Gamma}
      {g : FinGraph Sigma (Sum Gamma (Option A))} (d1 d2 : StringLikeDecomp S A g),
      d1.n = d2.n /\ d1.tr = d2.tr /\ forall u : g.V, (d1.comp u).val = (d2.comp u).val) /\
    (forall {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A]
      [DecidableEq A] (g : FinGraph Sigma (Sum Gamma (Option A))),
      evalClosed (stringLikeFormula S A) g <-> StringLikeGraph S A g) /\
    (forall {Sigma Gamma A : Type} (S : MSOStorageType Sigma Gamma)
      (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop),
      SRecognizableGraph S L <->
        exists (Q : Type) (_ : FinAlpha Q) (_ : DecidableEq Q) (aut : SAutomaton S.Theta A Q),
          forall g, L g <->
            exists d : StringLikeDecomp S A g,
              exists bs : List S.Theta,
                BehavioursOnGraph S g d bs /\
                exists hlen : bs.length = d.n,
                  RegRunLang aut ((List.finRange d.n).map (fun i =>
                    (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
                     bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm))))) /\
    (forall {Sigma Gamma A Q : Type} (S : MSOStorageType Sigma Gamma)
      (aut : SAutomaton S.Theta A Q) (w : List A),
      aut.lang S.toStorageType w <->
        exists g : FinGraph Sigma (Sum Gamma (Option A)), wLike S A g w /\ GL S aut g) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
      (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g),
      evalClosedMSOS (behFormula S A) g d <-> exists bs : List S.Theta, BehavioursOnGraph S g d bs) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma)
      (phi : MSOSSFormula S A), ClosedMSOS phi ->
      exists psi : MSOFormula Sigma (Sum Gamma (Option A)),
        Closed psi /\
        forall (g : FinGraph Sigma (Sum Gamma (Option A))),
          evalClosed psi g <->
            exists d : StringLikeDecomp S A g,
              evalClosedMSOS (behFormula S A) g d /\ evalClosedMSOS phi g d) :=
  And.intro (fun d1 d2 => stringLike_decomp_unique d1 d2)
    (And.intro (fun S A _ _ g => evalClosed_stringLikeFormula_iff S A g)
      (And.intro (fun S L => lem4_2_graph_recognizable S L)
        (And.intro (fun S aut w => lem4_4_lang_eq S aut w)
          (And.intro (fun S g d => obs5_1_beh_iff S g d)
            (fun S phi hcl => obs5_3_definable S phi hcl)))))

/-! ## Section 5: Paper Section 6 -- Main Buechi-Elgot-Trakhtenbrot Theorems -/

/-- Existence form of Theorem 6.4 for any abstract MSO-expressible storage type `S`: there exists
an isomorphic `MSOStorageType` `M` whose `MSODefinableString` languages coincide with `S`-recognizable
languages over every finite alphabet `A`. -/
theorem isMSOExpressibleStorage_bet {Cfg : Type u} {Theta : Type v}
    (S : StorageType Cfg Theta) (hexp : IsMSOExpressibleStorage S) :
    exists (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
      Nonempty (StorageIso S M.toStorageType) /\
      forall (A : Type) [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
        SRecognizable S L <-> MSODefinableString M A L := by
  cases hexp with
  | intro Sigma h1 =>
      cases h1 with
      | intro Gamma h2 =>
          cases h2 with
          | intro M hiso =>
              cases hiso with
              | intro iso =>
                  exact Exists.intro Sigma (Exists.intro Gamma (Exists.intro M
                    (And.intro (Nonempty.intro iso) (fun _ _ _ L => thm6_4_iso_storage_bet S M iso L))))

/-- Section 6 flagship bundle: Lemmas 6.1 and 6.2 (mutual translations between `MSOL({*}, A_e x Theta)`
and `MSOL(S, A)`), Theorem 6.3 (Graph BET + MSO definability of `S`-recognizable graph languages),
Theorem 6.4 (String BET for `MSOStorageType` and isomorphic abstract storage types), and
Corollary 6.5 (Boolean algebra closure of `S`-recognizable graph languages on `ValidBehGraph`). -/
theorem atlas_sec6_main_bet_suite :
    (forall {Sigma Gamma A : Type} (S : MSOStorageType Sigma Gamma)
      (phi : MSOFormula Unit (Prod (Option A) S.Theta)), Closed phi ->
      forall (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g)
        (bs : List S.Theta) (hbeh : BehavioursOnGraph S g d bs),
      evalClosed phi (edGr ((List.finRange d.n).map (fun i =>
        (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
         bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm))))) <->
        evalClosedMSOS (regToMSOS S A phi) g d) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
      (phi : MSOSSFormula S A), ClosedMSOS phi ->
      forall (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g)
        (bs : List S.Theta) (hbeh : BehavioursOnGraph S g d bs),
      evalClosedMSOS phi g d <->
        evalClosed (msosToReg S A phi) (edGr ((List.finRange d.n).map (fun i =>
          (d.tr[i.val]'(Nat.lt_of_lt_of_eq i.isLt d.tr_len.symm),
           bs[i.val]'(Nat.lt_of_lt_of_eq i.isLt hbeh.1.symm)))))) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma)
      (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop),
      SRecognizableGraph S L <-> MSODefinableGraph S A L) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma)
      (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop),
      SRecognizableGraph S L ->
        exists psi : MSOFormula Sigma (Sum Gamma (Option A)),
          Closed psi /\ forall g, L g <-> evalClosed psi g) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma)
      (L : List A -> Prop),
      SRecognizable S.toStorageType L <-> MSODefinableString S A L) /\
    (forall {Cfg : Type u} {Theta : Type v} {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
      (S : StorageType Cfg Theta) (M : MSOStorageType Sigma Gamma),
      StorageIso S M.toStorageType -> forall L : List A -> Prop,
      SRecognizable S L <-> MSODefinableString M A L) /\
    (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma),
      GraphBooleanAlgebra S A) :=
  And.intro (fun S phi hcl g d bs hbeh => lem6_1_reg_to_msos S phi hcl g d bs hbeh)
    (And.intro (fun S phi hcl g d bs hbeh => lem6_2_msos_to_reg S phi hcl g d bs hbeh)
      (And.intro (fun S L => thm6_3_graph_bet S L)
        (And.intro (fun S L hL => srecognizableGraph_mso_definable S L hL)
          (And.intro (fun S L => thm6_4_string_bet S L)
            (And.intro (fun S M iso L => thm6_4_iso_storage_bet S M iso L)
              (fun S => cor6_5_boolean_algebra S))))))

/-! ## Section 6: Paper Section 7.1 -- MSO Graph Transductions & Back-Translation -/

/-- Direct BET corollary for every MSO-definable storage type (combining Corollary 7.2 and
Theorem 6.4). -/
theorem cor7_2_definable_storage_bet {Cfg : Type u} {Theta : Type v}
    (S : StorageType Cfg Theta) (hdef : IsMSODefinableStorage S) :
    exists (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
      Nonempty (StorageIso S M.toStorageType) /\
      forall (A : Type) [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
        SRecognizable S L <-> MSODefinableString M A L :=
  isMSOExpressibleStorage_bet S (cor7_2_definable_expressible S hdef)

/-- Section 7.1 bundle: back-translation (`closed_back`, `evalClosed_back_iff`), Theorem 7.1 (every
well-formed MSO graph transduction is an MSO-expressible graph relation), Corollary 7.2 (every
MSO-definable storage type is MSO-expressible), and the resulting MSO BET equivalence. -/
theorem atlas_sec7_1_transductions :
    (forall {SigmaIn GammaIn SigmaOut GammaOut : Type}
      (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
      (alpha : MSOFormula SigmaOut GammaOut), Closed alpha -> Closed (back T alpha)) /\
    (forall {SigmaIn GammaIn SigmaOut GammaOut : Type}
      (T : SimpleNoncopyingTransducer SigmaIn GammaIn SigmaOut GammaOut)
      (hwf : SimpleWellFormed T) (alpha : MSOFormula SigmaOut GammaOut) (_ : Closed alpha)
      (g : FinGraph SigmaIn GammaIn),
      evalClosed (back T alpha) g <->
        exists hchi : evalClosed T.chi g, evalClosed alpha (T.outGraph hwf g hchi)) /\
    (forall {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D)
      (hwf : WellFormedTransducer T),
      @MSOExpressibleRel Sigma Gamma T.finGamma (transducerRel T hwf)) /\
    (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
      IsMSODefinableStorage S -> IsMSOExpressibleStorage S) /\
    (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
      IsMSODefinableStorage S ->
      exists (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
        Nonempty (StorageIso S M.toStorageType) /\
        forall (A : Type) [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
          SRecognizable S L <-> MSODefinableString M A L) :=
  And.intro (fun T _ hcl => closed_back T hcl)
    (And.intro (fun T hwf alpha hcl g => evalClosed_back_iff T hwf alpha hcl g)
      (And.intro (fun T hwf => thm7_1_transduction_expressible T hwf)
        (And.intro (fun S hdef => cor7_2_definable_expressible S hdef)
          (fun S hdef => cor7_2_definable_storage_bet S hdef))))

/-! ## Section 7: Paper Section 7.2 -- Automatic & Automatic-Representable Storage -/

/-- Direct BET corollary for every automatic storage type (combining Theorem 7.4 and Theorem 6.4). -/
theorem thm7_4_automatic_storage_bet (A : AutomaticStorageType) :
    exists (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
      Nonempty (StorageIso A.toStorageType M.toStorageType) /\
      forall (B : Type) [FinAlpha B] [DecidableEq B] (L : List B -> Prop),
        SRecognizable A.toStorageType L <-> MSODefinableString M B L :=
  isMSOExpressibleStorage_bet A.toStorageType (thm7_4_automatic_expressible A)

/-- Section 7.2 bundle: Theorem 7.4 (every regular binary string relation is MSO-expressible over
`edGr`, and every automatic storage type is MSO-expressible), extension to automatic-representable
storage types (`cor7_4_automatic_representable_expressible`), and the resulting MSO BET theorem. -/
theorem atlas_sec7_2_automatic :
    (forall (B : Type) [FinAlpha B] [DecidableEq B] (R : List B -> List B -> Prop),
      RegularRel B R ->
      MSOExpressibleRel (Sigma := Unit) (Gamma := B)
        (fun G1 G2 => exists u v, R u v /\ G1 = Quotient.mk _ (edGr u) /\ G2 = Quotient.mk _ (edGr v))) /\
    (forall A : AutomaticStorageType, IsMSOExpressibleStorage A.toStorageType) /\
    (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
      IsAutomaticRepresentable S -> IsMSOExpressibleStorage S) /\
    (forall A : AutomaticStorageType,
      exists (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
        Nonempty (StorageIso A.toStorageType M.toStorageType) /\
        forall (B : Type) [FinAlpha B] [DecidableEq B] (L : List B -> Prop),
          SRecognizable A.toStorageType L <-> MSODefinableString M B L) :=
  And.intro (fun B _ _ R hreg => thm7_4_regular_rel_expressible B R hreg)
    (And.intro thm7_4_automatic_expressible
      (And.intro (fun S hauto => cor7_4_automatic_representable_expressible S hauto)
        thm7_4_automatic_storage_bet))

/-! ## Section 8: Paper Section 7.3 -- Pushdowns & Iterated Pushdown Hierarchy `P_n` -/

/-- Section 7.3 bundle: concrete pushdown MSO graph storage isomorphism (`barPushdownStorage_iso`),
Theorem 7.5 (`P(S)` preserves MSO-expressibility), Corollary 7.6 (`iterPushdown n` is
MSO-expressible and satisfies the MSO BET for every `n : Nat`), full-trio closure of raw
`iterPushdown n`, and full-AFL closure plus MSO BET for identity/reset-enriched `iterPushdown n`. -/
theorem atlas_sec7_3_pushdown_hierarchy :
    (forall {Sigma Gamma : Type} (M : MSOStorageType Sigma Gamma),
      Nonempty (StorageIso (pushdownStorage M.toStorageType) (barPushdownStorage M).toStorageType)) /\
    (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
      IsMSOExpressibleStorage S -> IsMSOExpressibleStorage (pushdownStorage S)) /\
    (forall n : Nat, IsMSOExpressibleStorage (iterPushdown n)) /\
    (forall (n : Nat) {A : Type} [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
      SRecognizable (iterPushdown n) L <-> MSODefinableString (iterPushdownMSO n) A L) /\
    (forall (n : Nat) {A B : Type} [FinAlpha A] [DecidableEq A] [FinAlpha B] [DecidableEq B],
      (forall L1 L2 : List A -> Prop,
        SRecognizable (iterPushdown n) L1 -> SRecognizable (iterPushdown n) L2 ->
        SRecognizable (iterPushdown n) (fun w => L1 w \/ L2 w)) /\
      (forall L R : List A -> Prop,
        SRecognizable (iterPushdown n) L -> RegLang A R ->
        SRecognizable (iterPushdown n) (fun w => L w /\ R w)) /\
      (forall (h : B -> List A) (L : List A -> Prop),
        SRecognizable (iterPushdown n) L ->
        SRecognizable (iterPushdown n) (fun w => L (w.flatMap h))) /\
      (forall (h : A -> List B) (L : List A -> Prop),
        SRecognizable (iterPushdown n) L ->
        SRecognizable (iterPushdown n) (fun w => exists u, L u /\ u.flatMap h = w))) /\
    (forall n : Nat,
      HasIdentity (idResetStorage (iterPushdownMSO n)) /\
      HasReset (idResetStorage (iterPushdownMSO n)) /\
      IsMSOExpressibleStorage (idResetStorage (iterPushdownMSO n)) /\
      (forall (A : Type) (L1 L2 : List A -> Prop),
        SRecognizable (idResetStorage (iterPushdownMSO n)) L1 ->
        SRecognizable (idResetStorage (iterPushdownMSO n)) L2 ->
        SRecognizable (idResetStorage (iterPushdownMSO n)) (ConcatLang L1 L2)) /\
      (forall (A : Type) (L : List A -> Prop),
        SRecognizable (idResetStorage (iterPushdownMSO n)) L ->
        SRecognizable (idResetStorage (iterPushdownMSO n)) (KleeneStar L))) :=
  And.intro (fun M => Nonempty.intro (barPushdownStorage_iso M))
    (And.intro (fun S hexp => thm7_5_pushdown_bet S hexp)
      (And.intro cor7_6_iterated_pushdown_expressible
        (And.intro (fun n _ _ _ L => cor7_6_iterated_pushdown_bet n L)
          (And.intro (fun n _ _ _ _ _ _ => iterPushdown_full_trio_closures n)
            iterPushdown_enriched_full_afl_and_bet))))

/-! ## Section 9: Paper Section 8 -- Relation Closures & Emptiness Equivalence -/

/-- Section 8 bundle: closure of MSO-expressible graph relations under inverse, union, and
intersection, together with emptiness equivalence `L(A) = empty <-> GL(A) = empty`. -/
theorem atlas_sec8_closures_and_emptiness :
    (forall {Sigma Gamma : Type} [FinAlpha Gamma]
      (R : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
      MSOExpressibleRel R -> MSOExpressibleRel (fun G1 G2 => R G2 G1)) /\
    (forall {Sigma Gamma : Type} [FinAlpha Gamma]
      (R1 R2 : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
      MSOExpressibleRel R1 -> MSOExpressibleRel R2 ->
      MSOExpressibleRel (fun G1 G2 => R1 G1 G2 \/ R2 G1 G2)) /\
    (forall {Sigma Gamma : Type} [FinAlpha Gamma]
      (R1 R2 : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
      MSOExpressibleRel R1 -> MSOExpressibleRel R2 ->
      MSOExpressibleRel (fun G1 G2 => R1 G1 G2 /\ R2 G1 G2)) /\
    (forall {Sigma Gamma A Q : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
      (aut : SAutomaton S.Theta A Q),
      (forall w : List A, Not (aut.lang S.toStorageType w)) <->
        (forall g : FinGraph Sigma (Sum Gamma (Option A)), Not (GL S aut g))) :=
  And.intro (fun _ hR => msoExpressibleRel_inv hR)
    (And.intro (fun _ _ hR1 hR2 => msoExpressibleRel_union hR1 hR2)
      (And.intro (fun _ _ hR1 hR2 => msoExpressibleRel_inter hR1 hR2)
        (fun S aut => sec8_emptiness_iff_gl_emptiness S aut)))

/-! ## Section 10: Concrete Inhabited Non-Vacuity Witnesses & Unified Master Atlas -/

/-- Concrete packaged full-AFL certificate instantiated on `trivStorage`. -/
theorem witnessTrivFullAFLPackage : StorageFullAFLPackage trivStorage :=
  mkStorageFullAFLPackage trivStorage triv_hasIdentity triv_hasReset

/-- Concrete packaged BET certificate instantiated on `trivMSOStorage`. -/
noncomputable def witnessTrivBETPackage : MSOStorageBETPackage Unit Empty :=
  mkMSOStorageBETPackage trivMSOStorage

/-- Concrete packaged BET certificate instantiated on the level-1 pushdown storage `P_1`. -/
noncomputable def witnessP1BETPackage : MSOStorageBETPackage Unit (iterPushdownGamma 1) :=
  mkMSOStorageBETPackage (iterPushdownMSO 1)

/-- Concrete inhabited non-vacuity witness suite establishing that `ValidBehGraph`, `SAutAccepts`,
`Behaviour` on `P_1` and `P_2`, `BarPushdownDecomp`, `iterPushdownMSO`, and `AutomaticStorageType`
(`boolFlipAuto`, `conv2`) are all non-vacuously inhabited without extra axioms. -/
theorem atlas_nonvacuity_witnesses :
    ValidBehGraph trivMSOStorage Bool witnessTrivBehGraph /\
    SAutAccepts trivStorage witnessTrivAut [true, false] /\
    Behaviour (iterPushdown 1)
      [PushdownInst.push PushdownSym.alpha (), PushdownInst.top PushdownSym.alpha,
       PushdownInst.pop, PushdownInst.top PushdownSym.gamma] /\
    Behaviour (iterPushdown 2)
      [PushdownInst.push PushdownSym.alpha (PushdownInst.push PushdownSym.beta ()),
       PushdownInst.top PushdownSym.alpha, PushdownInst.pop, PushdownInst.top PushdownSym.gamma] /\
    (Nonempty (BarPushdownDecomp trivMSOStorage (barPushdownGIn trivMSOStorage)) /\
      evalClosed (iterPushdownMSO 1).phi_c (iterPushdownMSO 1).g_in /\
      evalClosed (iterPushdownMSO 2).phi_c (iterPushdownMSO 2).g_in) /\
    (IsMSOExpressibleStorage boolFlipAuto.toStorageType /\
      boolFlipAuto.toStorageType.m true
        (Subtype.mk [false, true] True.intro) (Subtype.mk [true, false] True.intro) /\
      conv2 [false, true] [true] = [(some false, some true), (some true, none)]) :=
  And.intro witness_triv_validBehGraph
    (And.intro witness_triv_sAutAccepts
      (And.intro witness_p1_behaviour
        (And.intro witness_p2_behaviour
          (And.intro witness_barPushdown_valid witness_boolFlipAuto_nonvacuous))))

/-- Top-level unified atlas theorem for Engelfriet & Vogler (*DMTCS* Vol. 22:4 #3, 2020), joining
all flagship results across Sections 2--8 (string BET, `Triv`, storage-automaton AFL closures,
pair graphs, Observation 3.2 disjointification, identity/reset enrichment, graph acceptors,
`MSOL(S, A)`, Lemmas 6.1--6.2, Graph BET Theorem 6.3, String BET Theorem 6.4, Boolean algebra
Corollary 6.5, MSO graph transductions Theorem 7.1 / Corollary 7.2, automatic storage Theorem 7.4,
pushdowns and iterated pushdowns Theorem 7.5 / Corollary 7.6, Section 8 relation closures and
emptiness equivalence) together with the concrete non-vacuity witness suite. -/
theorem engelfriet20_mso_graph_storage_bet_atlas :
    -- Section 2: Classical String BET & `Triv` (Ex 2.1, Prop 2.2, Ex 2.4)
    ((forall (B : Type) [FinAlpha B] [DecidableEq B] (L : List B -> Prop),
        RegLang B L <-> exists phi : MSOFormula Unit B, Closed phi /\
          forall g : FinGraph Unit B,
            evalClosed phi g <-> exists w : List B, L w /\ Nonempty (GraphIso g (edGr w))) /\
      (forall (A : Type) (L : List A -> Prop), SRecognizable trivStorage L <-> RegLang A L)) /\
    -- Section 2.4: Regular-run characterization & Reset AFL closures (Lemmas 2.5--2.6)
    ((forall {Cfg : Type u} {Theta A : Type} (S : StorageType Cfg Theta) (L : List A -> Prop),
        SRecognizable S L <->
          exists R : List (Prod (Option A) Theta) -> Prop,
            RegLang (Prod (Option A) Theta) R /\
            forall w : List A, L w <->
              exists trace : List (Prod (Option A) Theta),
                muE (trace.map Prod.fst) = w /\ Behaviour S (trace.map Prod.snd) /\ R trace) /\
      (forall {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta),
        HasReset S -> forall (L1 L2 : List A -> Prop),
        SRecognizable S L1 -> SRecognizable S L2 -> SRecognizable S (ConcatLang L1 L2)) /\
      (forall {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta),
        HasReset S -> forall (L : List A -> Prop),
        SRecognizable S L -> SRecognizable S (KleeneStar L))) /\
    -- Section 3: Pair graphs, Observation 3.2 disjointification, & `idResetStorage`
    ((forall (Sigma Gamma : Type) (h : FinGraph Sigma (Sum Gamma Unit)),
        evalClosed (pairGraphFormula : MSOFormula Sigma (Sum Gamma Unit)) h <-> IsPairGraph h) /\
      Nonempty (StorageIso trivStorage trivMSOStorage.toStorageType) /\
      (forall (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
        IsMSOExpressibleStorage (idResetStorage M))) /\
    -- Sections 4--5: String-like graphs, Graph acceptors, & `MSOL(S, A)` (Obs 4.1, Lem 4.2/4.4, Obs 5.1/5.3)
    ((forall {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) (A : Type) [FinAlpha A]
        [DecidableEq A] (g : FinGraph Sigma (Sum Gamma (Option A))),
        evalClosed (stringLikeFormula S A) g <-> StringLikeGraph S A g) /\
      (forall {Sigma Gamma A Q : Type} (S : MSOStorageType Sigma Gamma)
        (aut : SAutomaton S.Theta A Q) (w : List A),
        aut.lang S.toStorageType w <->
          exists g : FinGraph Sigma (Sum Gamma (Option A)), wLike S A g w /\ GL S aut g) /\
      (forall {Sigma Gamma A : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
        (g : FinGraph Sigma (Sum Gamma (Option A))) (d : StringLikeDecomp S A g),
        evalClosedMSOS (behFormula S A) g d <-> exists bs : List S.Theta, BehavioursOnGraph S g d bs)) /\
    -- Section 6: Main Graph BET, String BET, & Boolean Algebra (Thms 6.3--6.4, Cor 6.5)
    ((forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma)
        (L : FinGraph Sigma (Sum Gamma (Option A)) -> Prop),
        SRecognizableGraph S L <-> MSODefinableGraph S A L) /\
      (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma)
        (L : List A -> Prop),
        SRecognizable S.toStorageType L <-> MSODefinableString S A L) /\
      (forall {Cfg : Type u} {Theta : Type v} {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A]
        (S : StorageType Cfg Theta) (M : MSOStorageType Sigma Gamma),
        StorageIso S M.toStorageType -> forall L : List A -> Prop,
        SRecognizable S L <-> MSODefinableString M A L) /\
      (forall {Sigma Gamma A : Type} [FinAlpha A] [DecidableEq A] (S : MSOStorageType Sigma Gamma),
        GraphBooleanAlgebra S A)) /\
    -- Section 7: Transductions (Thm 7.1, Cor 7.2), Automatic (Thm 7.4), Pushdowns (Thm 7.5, Cor 7.6)
    ((forall {Sigma Gamma D : Type} (T : MSOGraphTransducer Sigma Gamma D)
        (hwf : WellFormedTransducer T),
        @MSOExpressibleRel Sigma Gamma T.finGamma (transducerRel T hwf)) /\
      (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
        IsMSODefinableStorage S -> IsMSOExpressibleStorage S) /\
      (forall A : AutomaticStorageType, IsMSOExpressibleStorage A.toStorageType) /\
      (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
        IsAutomaticRepresentable S -> IsMSOExpressibleStorage S) /\
      (forall {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta),
        IsMSOExpressibleStorage S -> IsMSOExpressibleStorage (pushdownStorage S)) /\
      (forall n : Nat, IsMSOExpressibleStorage (iterPushdown n)) /\
      (forall (n : Nat) {A : Type} [FinAlpha A] [DecidableEq A] (L : List A -> Prop),
        SRecognizable (iterPushdown n) L <-> MSODefinableString (iterPushdownMSO n) A L)) /\
    -- Section 8: Relation closures (inv/union/inter) & Emptiness equivalence
    ((forall {Sigma Gamma : Type} [FinAlpha Gamma]
        (R : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
        MSOExpressibleRel R -> MSOExpressibleRel (fun G1 G2 => R G2 G1)) /\
      (forall {Sigma Gamma : Type} [FinAlpha Gamma]
        (R1 R2 : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
        MSOExpressibleRel R1 -> MSOExpressibleRel R2 ->
        MSOExpressibleRel (fun G1 G2 => R1 G1 G2 \/ R2 G1 G2)) /\
      (forall {Sigma Gamma : Type} [FinAlpha Gamma]
        (R1 R2 : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop),
        MSOExpressibleRel R1 -> MSOExpressibleRel R2 ->
        MSOExpressibleRel (fun G1 G2 => R1 G1 G2 /\ R2 G1 G2)) /\
      (forall {Sigma Gamma A Q : Type} [FinAlpha A] (S : MSOStorageType Sigma Gamma)
        (aut : SAutomaton S.Theta A Q),
        (forall w : List A, Not (aut.lang S.toStorageType w)) <->
          (forall g : FinGraph Sigma (Sum Gamma (Option A)), Not (GL S aut g)))) /\
    -- Non-vacuity witnesses
    (ValidBehGraph trivMSOStorage Bool witnessTrivBehGraph /\
      SAutAccepts trivStorage witnessTrivAut [true, false] /\
      Behaviour (iterPushdown 1)
        [PushdownInst.push PushdownSym.alpha (), PushdownInst.top PushdownSym.alpha,
         PushdownInst.pop, PushdownInst.top PushdownSym.gamma] /\
      Behaviour (iterPushdown 2)
        [PushdownInst.push PushdownSym.alpha (PushdownInst.push PushdownSym.beta ()),
         PushdownInst.top PushdownSym.alpha, PushdownInst.pop, PushdownInst.top PushdownSym.gamma] /\
      (Nonempty (BarPushdownDecomp trivMSOStorage (barPushdownGIn trivMSOStorage)) /\
        evalClosed (iterPushdownMSO 1).phi_c (iterPushdownMSO 1).g_in /\
        evalClosed (iterPushdownMSO 2).phi_c (iterPushdownMSO 2).g_in) /\
      (IsMSOExpressibleStorage boolFlipAuto.toStorageType /\
        boolFlipAuto.toStorageType.m true
          (Subtype.mk [false, true] True.intro) (Subtype.mk [true, false] True.intro) /\
        conv2 [false, true] [true] = [(some false, some true), (some true, none)])) :=
  And.intro (And.intro (fun _ _ _ L => prop2_2_bet_strings L) (fun _ L => ex2_4_triv_rec_iff_reg L))
    (And.intro
      (And.intro (fun S L => lem2_5_srecognizable_iff S L)
        (And.intro (fun S hres _ _ h1 h2 => lem2_6_reset_concat S hres h1 h2)
          (fun S hres _ hL => lem2_6_reset_star S hres hL)))
      (And.intro
        (And.intro (fun _ _ h => evalClosed_pairGraphFormula_iff h)
          (And.intro (Nonempty.intro trivStorage_iso) (fun _ _ M => idResetStorage_expressible M)))
        (And.intro
          (And.intro (fun S A _ _ g => evalClosed_stringLikeFormula_iff S A g)
            (And.intro (fun S aut w => lem4_4_lang_eq S aut w) (fun S g d => obs5_1_beh_iff S g d)))
          (And.intro
            (And.intro (fun S L => thm6_3_graph_bet S L)
              (And.intro (fun S L => thm6_4_string_bet S L)
                (And.intro (fun S M iso L => thm6_4_iso_storage_bet S M iso L)
                  (fun S => cor6_5_boolean_algebra S))))
            (And.intro
              (And.intro (fun T hwf => thm7_1_transduction_expressible T hwf)
                (And.intro (fun S hdef => cor7_2_definable_expressible S hdef)
                  (And.intro thm7_4_automatic_expressible
                    (And.intro (fun S hauto => cor7_4_automatic_representable_expressible S hauto)
                      (And.intro (fun S hexp => thm7_5_pushdown_bet S hexp)
                        (And.intro cor7_6_iterated_pushdown_expressible
                          (fun n _ _ _ L => cor7_6_iterated_pushdown_bet n L)))))))
              (And.intro atlas_sec8_closures_and_emptiness atlas_nonvacuity_witnesses))))))

end PNP.Engelfriet20
