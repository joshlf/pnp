/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Engelfriet20StringGraphCore

/-!
# Storage Types, `S`-Automata, Pair Graphs, and Observation 3.2 (`Engelfriet20StoragePairCore`)

Self-contained zero-Mathlib formalization of Section 2.4 and Section 3 of:
- Joost Engelfriet and Heiko Vogler, *"A Buechi-Elgot-Trakhtenbrot theorem for automata with MSO
  graph storage"*, *Discrete Mathematics and Theoretical Computer Science* (DMTCS) Vol. 22:4 #3
  (Aug 2020), `doi:10.23638/DMTCS-22-4-3` / `arXiv:1905.00559v4`.

## Contents

1. **Storage Types and `S`-Automata (`StorageType`, `StorageIso`, `SAutomaton`):**
   - Nondeterministic `S`-automata with epsilon (`none : Option A`) transitions, instantaneous
     descriptions, runs, `SRecognizable`, behaviors `B(S)`, and isomorphism invariance.
2. **Pair Graphs and MSO Graph Storage Types (`PairGraph`, `MSOStorageType`, Observation 3.2):**
   - Partitioned pair graphs `PG_{Sigma, Gamma}`, `rel(H)`, `MSOExpressibleRel`, exclusive
     `MSOStorageType`, and constructive disjointification (`obs3_2_disjointify`) enforcing
     `Not edge_{d_theta}` and intermediate-label exclusion inside configuration formulas.
-/

set_option autoImplicit false

namespace PNP.Engelfriet20

/-! ## Section 3: Storage Types, `S`-Automata, Pair Graphs, and Observation 3.2 -/

universe u v u1 v1 u2 v2

/-- Abstract storage type `S = (C, c_in, Theta, m)` (Section 2.4). -/
structure StorageType (Cfg : Type u) (Theta : Type v) where
  -- Initial storage configuration `c_in`.
  c_in : Cfg
  -- Meaning relation `m(theta) <= C x C` for each instruction `theta`.
  m : Theta -> Cfg -> Cfg -> Prop

/-- Bijection between two types (zero-Mathlib `Equiv`). -/
structure Bijection (alpha : Type u) (beta : Type v) where
  -- Forward map.
  toFun : alpha -> beta
  -- Inverse map.
  invFun : beta -> alpha
  -- Left inverse identity.
  left_inv : forall a, invFun (toFun a) = a
  -- Right inverse identity.
  right_inv : forall b, toFun (invFun b) = b

/-- Isomorphism between storage types `S1` and `S2` (Section 2.4). -/
structure StorageIso {Cfg1 : Type u1} {Theta1 : Type v1} {Cfg2 : Type u2} {Theta2 : Type v2}
    (S1 : StorageType Cfg1 Theta1) (S2 : StorageType Cfg2 Theta2) where
  -- Bijection of configuration sets.
  eCfg : Bijection Cfg1 Cfg2
  -- Bijection of instruction alphabets.
  eTheta : Bijection Theta1 Theta2
  -- Preservation of initial configuration.
  map_init : eCfg.toFun S1.c_in = S2.c_in
  -- Preservation and reflection of instruction relations.
  map_m : forall theta c1 c2,
    S1.m theta c1 c2 <-> S2.m (eTheta.toFun theta) (eCfg.toFun c1) (eCfg.toFun c2)

/-- Erasure homomorphism `mu_e : (Option A)* -> A*` dropping `none` (`e`) symbols (Section 2.4). -/
def muE {A : Type} (xs : List (Option A)) : List A :=
  xs.filterMap id

/-- Nondeterministic finite-state `S`-automaton `A = (Q, Q_in, Q_fin, T)` over alphabet `A` (Section 2.4). -/
structure SAutomaton (Theta : Type v) (A Q : Type) where
  -- Initial state predicate `Q_in`.
  init : Q -> Prop
  -- Accepting state predicate `Q_fin`.
  accept : Q -> Prop
  -- Transition relation `(q, alpha, theta, q') in T` with `alpha in Ae = Option A`.
  trans : Q -> Option A -> Theta -> Q -> Prop

/-- Execution step sequence of an `S`-automaton along a list of `(alpha, theta)` transitions. -/
def SAutSteps {Cfg : Type u} {Theta : Type v} {A Q : Type} (S : StorageType Cfg Theta)
    (aut : SAutomaton Theta A Q) :
    Q -> Cfg -> List (Prod (Option A) Theta) -> Q -> Cfg -> Prop
  | q, c, [], q', c' => q = q' /\ c = c'
  | q, c, (alpha, theta) :: rest, q', c' =>
      exists qMid cMid, aut.trans q alpha theta qMid /\ S.m theta c cMid /\
        SAutSteps S aut qMid cMid rest q' c'

/-- String acceptance by an `S`-automaton `A` (Section 2.4). -/
def SAutAccepts {Cfg : Type u} {Theta : Type v} {A Q : Type} (S : StorageType Cfg Theta)
    (aut : SAutomaton Theta A Q) (w : List A) : Prop :=
  exists (q0 qF : Q) (cF : Cfg) (trace : List (Prod (Option A) Theta)),
    aut.init q0 /\ aut.accept qF /\
    muE (trace.map Prod.fst) = w /\
    SAutSteps S aut q0 S.c_in trace qF cF

/-- Language `L(A)` accepted by `S`-automaton `A`. -/
def SAutomaton.lang {Cfg : Type u} {Theta : Type v} {A Q : Type} (S : StorageType Cfg Theta)
    (aut : SAutomaton Theta A Q) (w : List A) : Prop :=
  SAutAccepts S aut w

/-- A language `L` over `A` is `S`-recognizable if accepted by some finite-state `S`-automaton. -/
def SRecognizable {Cfg : Type u} {Theta : Type v} {A : Type} (S : StorageType Cfg Theta)
    (L : List A -> Prop) : Prop :=
  exists (Q : Type) (_ : FinAlpha Q) (_ : DecidableEq Q) (aut : SAutomaton Theta A Q),
    forall w, L w <-> aut.lang S w

private theorem sAutSteps_iso {Cfg1 : Type u1} {Cfg2 : Type u2}
    {Theta1 : Type v1} {Theta2 : Type v2} {A Q : Type}
    {S1 : StorageType Cfg1 Theta1} {S2 : StorageType Cfg2 Theta2}
    (iso : StorageIso S1 S2) (aut : SAutomaton Theta1 A Q) :
    forall (trace : List (Prod (Option A) Theta1)) (q q' : Q) (c c' : Cfg1),
      SAutSteps S1 aut q c trace q' c' <->
      SAutSteps S2
        ({ init := aut.init
           accept := aut.accept
           trans := fun q a t2 q' => aut.trans q a (iso.eTheta.invFun t2) q' })
        q (iso.eCfg.toFun c) (trace.map (fun (a, t) => (a, iso.eTheta.toFun t)))
        q' (iso.eCfg.toFun c') := by
  intro trace
  induction trace with
  | nil =>
      intro q q' c c'
      simp only [List.map_nil, SAutSteps]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, heq⟩
        have hce : c = c' := by
          have := congrArg iso.eCfg.invFun heq
          simpa [iso.eCfg.left_inv] using this
        exact ⟨rfl, hce⟩
  | cons hd rest ih =>
      intro q q' c c'
      rcases hd with ⟨alpha, theta⟩
      simp only [List.map_cons, SAutSteps]
      constructor
      · rintro ⟨qMid, cMid, htr, hm, hrest⟩
        refine ⟨qMid, iso.eCfg.toFun cMid, ?_, (iso.map_m theta c cMid).mp hm,
          (ih qMid q' cMid c').mp hrest⟩
        simpa [iso.eTheta.left_inv] using htr
      · rintro ⟨qMid, c2Mid, htr, hm, hrest⟩
        refine ⟨qMid, iso.eCfg.invFun c2Mid, ?_, ?_, ?_⟩
        · simpa [iso.eTheta.left_inv] using htr
        · refine (iso.map_m theta c (iso.eCfg.invFun c2Mid)).mpr ?_
          simpa [iso.eCfg.right_inv] using hm
        · refine (ih qMid q' (iso.eCfg.invFun c2Mid) c').mpr ?_
          simpa [iso.eCfg.right_inv] using hrest

private theorem list_map_fst_snd {alpha : Type} {beta : Type v1} {gamma : Type v2}
    (g : beta -> gamma) :
    forall xs : List (Prod alpha beta),
      (xs.map (fun (a, b) => (a, g b))).map Prod.fst = xs.map Prod.fst
  | [] => rfl
  | (_, _) :: xs => congrArg (List.cons _) (list_map_fst_snd g xs)

private theorem list_map_snd_comp {alpha : Type} {beta : Type v1} {gamma : Type v2}
    (f : beta -> gamma) (g : gamma -> beta)
    (hgf : forall x, g (f x) = x) :
    forall xs : List (Prod alpha beta),
      (xs.map (fun (a, b) => (a, f b))).map (fun (a, c) => (a, g c)) = xs
  | [] => rfl
  | (a, b) :: xs => by
      simp only [List.map_cons, hgf b, list_map_snd_comp f g hgf xs]

private theorem sRecognizable_iso_fwd {C1 : Type u1} {C2 : Type u2}
    {T1 : Type v1} {T2 : Type v2} {A : Type}
    {Sa : StorageType C1 T1} {Sb : StorageType C2 T2} (L : List A -> Prop)
    (isab : StorageIso Sa Sb) :
    SRecognizable Sa L -> SRecognizable Sb L := by
  rintro ⟨Q, hfq, hdq, aut, hL⟩
  refine ⟨Q, hfq, hdq,
    { init := aut.init
      accept := aut.accept
      trans := fun q a t2 q' => aut.trans q a (isab.eTheta.invFun t2) q' }, ?_⟩
  intro w
  rw [hL w]
  constructor
  · rintro ⟨q0, qF, cF, trace, hi, ha, hmu, hsteps⟩
    refine ⟨q0, qF, isab.eCfg.toFun cF, trace.map (fun (a, t) => (a, isab.eTheta.toFun t)),
      hi, ha, ?_, ?_⟩
    · rw [list_map_fst_snd isab.eTheta.toFun trace]; exact hmu
    · rw [← isab.map_init]
      exact (sAutSteps_iso isab aut trace q0 qF Sa.c_in cF).mp hsteps
  · rintro ⟨q0, qF, c2F, trace2, hi, ha, hmu, hsteps⟩
    let trace1 := trace2.map (fun (a, t2) => (a, isab.eTheta.invFun t2))
    refine ⟨q0, qF, isab.eCfg.invFun c2F, trace1, hi, ha, ?_, ?_⟩
    · rw [list_map_fst_snd isab.eTheta.invFun trace2]; exact hmu
    · refine (sAutSteps_iso isab aut trace1 q0 qF Sa.c_in (isab.eCfg.invFun c2F)).mpr ?_
      have hmap : trace1.map (fun (a, t) => (a, isab.eTheta.toFun t)) = trace2 :=
        list_map_snd_comp isab.eTheta.invFun isab.eTheta.toFun isab.eTheta.right_inv trace2
      rw [hmap, isab.map_init, isab.eCfg.right_inv]
      exact hsteps

/-- Isomorphic storage types recognize the exact same string languages (`S_1-REC = S_2-REC`). -/
theorem language_equiv_of_iso {Cfg1 : Type u1} {Cfg2 : Type u2}
    {Theta1 : Type v1} {Theta2 : Type v2} {A : Type}
    {S1 : StorageType Cfg1 Theta1} {S2 : StorageType Cfg2 Theta2}
    (iso : StorageIso S1 S2) (L : List A -> Prop) :
    SRecognizable S1 L <-> SRecognizable S2 L := by
  refine ⟨sRecognizable_iso_fwd L iso, sRecognizable_iso_fwd L {
    eCfg := ⟨iso.eCfg.invFun, iso.eCfg.toFun, iso.eCfg.right_inv, iso.eCfg.left_inv⟩
    eTheta := ⟨iso.eTheta.invFun, iso.eTheta.toFun, iso.eTheta.right_inv, iso.eTheta.left_inv⟩
    map_init := by dsimp only; rw [← iso.map_init, iso.eCfg.left_inv]
    map_m := fun t2 c2 c2' => by
      dsimp only
      have h := (iso.map_m (iso.eTheta.invFun t2) (iso.eCfg.invFun c2) (iso.eCfg.invFun c2')).symm
      simpa [iso.eTheta.right_inv, iso.eCfg.right_inv] using h
  }⟩

/-- Storage behaviors `B(S)` (Section 2.4): sequences `theta_1 ... theta_n` with a valid
configuration chain `c_1 = c_in`, `(c_i, c_{i+1}) in m(theta_i)`. -/
def BehaviourChain {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) :
    Cfg -> List Theta -> Prop
  | _, [] => True
  | c, theta :: rest => exists c', S.m theta c c' /\ BehaviourChain S c' rest

/-- Set of `S`-behaviors `B(S) <= Theta*` starting from `S.c_in`. -/
def Behaviour {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta)
    (bs : List Theta) : Prop :=
  BehaviourChain S S.c_in bs

/-! ### Pair Graphs `PG_{Sigma, Gamma}` and MSO Graph Storage Types -/

/-- A graph `h` over `(Sigma, Gamma (+) {nu})` is a pair graph (`PG_{Sigma, Gamma}`, Section 3.1)
if its vertices partition into two nonempty sets `(V1, V2)` such that `nu`-edges run from
every node of `V1` to every node of `V2`, and nowhere else. -/
def IsPairGraph {Sigma Gamma : Type} (h : FinGraph Sigma (Sum Gamma Unit)) : Prop :=
  exists V1 V2 : h.V -> Prop,
    (exists u, V1 u) /\ (exists v, V2 v) /\
    (forall u, (V1 u \/ V2 u) /\ Not (V1 u /\ V2 u)) /\
    (forall u v, h.edge u (Sum.inr ()) v <-> V1 u /\ V2 v)

/-- Canonical first component `V1` of a pair graph: vertices with an outgoing `nu`-edge. -/
def pairV1 {Sigma Gamma : Type} (h : FinGraph Sigma (Sum Gamma Unit)) (u : h.V) : Prop :=
  exists v, h.edge u (Sum.inr ()) v

/-- Canonical second component `V2` of a pair graph: vertices with an incoming `nu`-edge. -/
def pairV2 {Sigma Gamma : Type} (h : FinGraph Sigma (Sum Gamma Unit)) (v : h.V) : Prop :=
  exists u, h.edge u (Sum.inr ()) v

/-- Canonical partition properties of `pairV1` and `pairV2` when `IsPairGraph h`. -/
theorem isPairGraph_components {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (hp : IsPairGraph h) :
    (exists u, pairV1 h u) /\ (exists v, pairV2 h v) /\
    (forall u, (pairV1 h u \/ pairV2 h u) /\ Not (pairV1 h u /\ pairV2 h u)) /\
    (forall u v, h.edge u (Sum.inr ()) v <-> pairV1 h u /\ pairV2 h v) := by
  rcases hp with ⟨V1, V2, ⟨u0, hu0⟩, ⟨v0, hv0⟩, hpart, hnu⟩
  have hv1 : forall u, pairV1 h u <-> V1 u := by
    intro u; constructor
    · rintro ⟨v, he⟩; exact ((hnu u v).mp he).1
    · intro hu; exact ⟨v0, (hnu u v0).mpr ⟨hu, hv0⟩⟩
  have hv2 : forall v, pairV2 h v <-> V2 v := by
    intro v; constructor
    · rintro ⟨u, he⟩; exact ((hnu u v).mp he).2
    · intro hv; exact ⟨u0, (hnu u0 v).mpr ⟨hu0, hv⟩⟩
  refine ⟨⟨u0, (hv1 u0).mpr hu0⟩, ⟨v0, (hv2 v0).mpr hv0⟩, ?_, ?_⟩
  · intro u
    simpa only [hv1 u, hv2 u] using hpart u
  · intro u v
    simpa only [hv1 u, hv2 v] using hnu u v

/-- First component `h[V1]` as a graph over `(Sigma, Gamma)`. -/
noncomputable def pairComp1 {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (hp : IsPairGraph h) : FinGraph Sigma Gamma where
  V := { u : h.V // pairV1 h u }
  finV := h.finV.subtype (pairV1 h) (isPairGraph_components hp).1
  edge u c v := h.edge u.1 (Sum.inl c) v.1
  loopless u c := h.loopless u.1 (Sum.inl c)
  label u := h.label u.1

/-- Second component `h[V2]` as a graph over `(Sigma, Gamma)`. -/
noncomputable def pairComp2 {Sigma Gamma : Type} {h : FinGraph Sigma (Sum Gamma Unit)}
    (hp : IsPairGraph h) : FinGraph Sigma Gamma where
  V := { v : h.V // pairV2 h v }
  finV := h.finV.subtype (pairV2 h) (isPairGraph_components hp).2.1
  edge u c v := h.edge u.1 (Sum.inl c) v.1
  loopless u c := h.loopless u.1 (Sum.inl c)
  label u := h.label u.1

/-- Pair graph characterization formula over `(Sigma, Gamma (+) {nu})` with free `X1, X2`. -/
def pairGraphBodyFormula {Sigma Gamma : Type} (X1 X2 : SVar) :
    MSOFormula Sigma (Sum Gamma Unit) :=
  let u := 0
  let v := 1
  conj (.exNode u (.mem u X1))
    (conj (.exNode u (.mem u X2))
      (conj (allNode u (conj (.disj (.mem u X1) (.mem u X2))
                             (.neg (conj (.mem u X1) (.mem u X2)))))
        (allNode u (allNode v (iff (.edge (Sum.inr ()) u v)
                                   (conj (.mem u X1) (.mem v X2)))))))

/-- Closed MSO formula defining `PG_{Sigma, Gamma}`. -/
def pairGraphFormula {Sigma Gamma : Type} : MSOFormula Sigma (Sum Gamma Unit) :=
  .exSet 1 (.exSet 2 (pairGraphBodyFormula 1 2))

/-- `pairGraphFormula` is closed. -/
theorem pairGraphFormula_closed {Sigma Gamma : Type} :
    Closed (pairGraphFormula : MSOFormula Sigma (Sum Gamma Unit)) := by
  unfold pairGraphFormula pairGraphBodyFormula
  simp only [Closed, FreeF, FreeS, conj, allNode, iff, imp,
    List.append_nil]
  constructor
  · decide
  · decide

/-- `pairGraphFormula` defines `IsPairGraph`. -/
theorem evalClosed_pairGraphFormula_iff {Sigma Gamma : Type}
    (h : FinGraph Sigma (Sum Gamma Unit)) :
    evalClosed (pairGraphFormula : MSOFormula Sigma (Sum Gamma Unit)) h <-> IsPairGraph h := by
  unfold pairGraphFormula pairGraphBodyFormula evalClosed
  simp only [eval, eval_conj, eval_allNode, eval_iff, Valuation.updS, Valuation.updN,
    ite_true, (by decide : Not ((1 : SVar) = 2)), (by decide : Not ((2 : SVar) = 1)),
    (by decide : Not ((0 : FVar) = 1)), ite_false]
  rfl

/-- First component of a `PG_{Sigma, Gamma (+) Delta}` pair graph after dropping `Delta`-edges. -/
noncomputable def dropDeltaComp1 {Sigma Gamma Delta : Type}
    {h : FinGraph Sigma (Sum (Sum Gamma Delta) Unit)} (hp : IsPairGraph h) :
    FinGraph Sigma Gamma where
  V := (pairComp1 hp).V
  finV := (pairComp1 hp).finV
  edge u c v := h.edge u.1 (Sum.inl (Sum.inl c)) v.1
  loopless u c := h.loopless u.1 (Sum.inl (Sum.inl c))
  label u := h.label u.1

/-- Second component of a `PG_{Sigma, Gamma (+) Delta}` pair graph after dropping `Delta`-edges. -/
noncomputable def dropDeltaComp2 {Sigma Gamma Delta : Type}
    {h : FinGraph Sigma (Sum (Sum Gamma Delta) Unit)} (hp : IsPairGraph h) :
    FinGraph Sigma Gamma where
  V := (pairComp2 hp).V
  finV := (pairComp2 hp).finV
  edge u c v := h.edge u.1 (Sum.inl (Sum.inl c)) v.1
  loopless u c := h.loopless u.1 (Sum.inl (Sum.inl c))
  label u := h.label u.1

/-- An MSO-expressible binary relation on abstract graphs over `(Sigma, Gamma)` (Section 3.1).
`H <= PG_{Sigma, Gamma U Delta}` has zero `Delta`-edges inside components `V1` and `V2`. -/
def MSOExpressibleRel {Sigma Gamma : Type} [FinAlpha Gamma]
    (R : AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop) : Prop :=
  exists (k : Nat) (psi : MSOFormula Sigma (Sum (Sum Gamma (Fin k)) Unit)),
    Closed psi /\
    (forall h, evalClosed psi h ->
      exists hp : IsPairGraph h,
        (forall u v d, h.edge u (Sum.inl (Sum.inr d)) v ->
          Not (pairV1 h u /\ pairV1 h v) /\ Not (pairV2 h u /\ pairV2 h v)) /\
        R (Quotient.mk _ (dropDeltaComp1 hp)) (Quotient.mk _ (dropDeltaComp2 hp))) /\
    (forall G1 G2, R G1 G2 ->
      exists h, evalClosed psi h /\
        exists hp : IsPairGraph h,
          Quotient.mk _ (dropDeltaComp1 hp) = G1 /\
          Quotient.mk _ (dropDeltaComp2 hp) = G2)

/-- MSO graph storage type `S = (phi_c, g_in, Theta)` over `(Sigma, Gamma)` (Section 3.2). -/
structure MSOStorageType (Sigma Gamma : Type) where
  -- Finite node-label alphabet witness.
  finSigma : FinAlpha Sigma
  -- Decidable node-label equality.
  decSigma : DecidableEq Sigma
  -- Finite edge-label alphabet witness.
  finGamma : FinAlpha Gamma
  -- Decidable edge-label equality.
  decGamma : DecidableEq Gamma
  -- Closed configuration-defining formula `phi_c in MSOL(Sigma, Gamma)`.
  phi_c : MSOFormula Sigma Gamma
  -- Closedness proof for `phi_c`.
  phi_c_closed : Closed phi_c
  -- Initial storage configuration `g_in`.
  g_in : FinGraph Sigma Gamma
  -- Proof that `g_in` satisfies `phi_c`.
  g_in_valid : evalClosed phi_c g_in
  -- Instruction alphabet `Theta`.
  Theta : Type
  -- Finite instruction alphabet witness.
  finTheta : FinAlpha Theta
  -- Decidable instruction equality.
  decTheta : DecidableEq Theta
  -- Pair-graph formula `theta in MSOL(Sigma, Gamma (+) {nu})` for each instruction.
  instFormula : Theta -> MSOFormula Sigma (Sum Gamma Unit)
  -- Closedness of every instruction formula.
  inst_closed : forall t, Closed (instFormula t)
  -- Every model of `instFormula t` is a pair graph with components in `L(phi_c)`.
  inst_valid : forall t h, evalClosed (instFormula t) h ->
    exists hp : IsPairGraph h,
      evalClosed phi_c (pairComp1 hp) /\ evalClosed phi_c (pairComp2 hp)
  -- Exclusiveness: distinct instruction formulas have disjoint pair-graph languages.
  inst_exclusive : forall t1 t2 h, t1 != t2 ->
    evalClosed (instFormula t1) h -> Not (evalClosed (instFormula t2) h)

/-- `FinAlpha` instance for the instruction type of an `MSOStorageType`. -/
instance instFinAlphaMSOTheta {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) :
    FinAlpha S.Theta :=
  S.finTheta

/-- `DecidableEq` instance for the instruction type of an `MSOStorageType`. -/
instance instDecEqMSOTheta {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) :
    DecidableEq S.Theta :=
  S.decTheta

/-- Abstract configuration type `{ G : AbstractGraph Sigma Gamma // evalAbs S.phi_c G }`. -/
def MSOStorageType.Cfg {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) : Type 1 :=
  { G : AbstractGraph Sigma Gamma // evalAbs S.phi_c S.phi_c_closed G }

/-- Induced `StorageType` of an MSO graph storage type `S` (Section 3.2). -/
def MSOStorageType.toStorageType {Sigma Gamma : Type} (S : MSOStorageType Sigma Gamma) :
    StorageType S.Cfg S.Theta where
  c_in := ⟨Quotient.mk _ S.g_in, S.g_in_valid⟩
  m t c1 c2 :=
    exists h : FinGraph Sigma (Sum Gamma Unit),
      evalClosed (S.instFormula t) h /\
      exists hp : IsPairGraph h,
        Quotient.mk _ (pairComp1 hp) = c1.1 /\
        Quotient.mk _ (pairComp2 hp) = c2.1

/-- An abstract storage type `S` is MSO-expressible if isomorphic to some `MSOStorageType`. -/
def IsMSOExpressibleStorage {Cfg : Type u} {Theta : Type v} (S : StorageType Cfg Theta) : Prop :=
  exists (Sigma Gamma : Type) (M : MSOStorageType Sigma Gamma),
    Nonempty (StorageIso S M.toStorageType)

private theorem closed_bigAnd_bound2 {Sigma Gamma alpha : Type}
    {xs : List alpha} {f : alpha -> MSOFormula Sigma Gamma}
    (hf : forall a z, Membership.mem (FreeF (f a)) z -> z = 0 \/ z = 1)
    (hs : forall a, FreeS (f a) = []) :
    (forall z, Membership.mem (FreeF (bigAnd xs f)) z -> z = 0 \/ z = 1) /\
    FreeS (bigAnd xs f) = [] := by
  refine ⟨?_, freeS_bigAnd_empty hs⟩
  induction xs with
  | nil => intro z hz; simp [bigAnd, msoTrue, FreeF] at hz
  | cons a rest ih =>
      intro z hz
      simp only [bigAnd, conj, FreeF, List.mem_append] at hz
      cases hz with
      | inl h1 => exact hf a z h1
      | inr h2 => exact ih z h2

private theorem finGraph_ext_sameV {Sigma Gamma : Type}
    {V : Type} {finV : FinList V} {e1 e2 : V -> Gamma -> V -> Prop}
    {lo1 : forall u c, Not (e1 u c u)} {lo2 : forall u c, Not (e2 u c u)}
    {l : V -> Sigma} (he : e1 = e2) :
    ({ V := V, finV := finV, edge := e1, loopless := lo1, label := l } : FinGraph Sigma Gamma) =
    { V := V, finV := finV, edge := e2, loopless := lo2, label := l } := by
  subst he; rfl

/-- Observation 3.2 (disjointification hygiene `[EV20-P2-5]`): any storage type over
MSO-definable configurations `L(phi_c)` whose instructions are MSO-expressible relations
is isomorphic to an exclusive `MSOStorageType` over `(Sigma, Gamma (+) Delta_all (+) Theta)`
explicitly forbidding `d_theta` and `Delta` edges inside `phi'_c` and `L(psi'_t)`. -/
theorem obs3_2_disjointify {Sigma Gamma Theta : Type}
    [FinAlpha Sigma] [DecidableEq Sigma] [FinAlpha Gamma] [DecidableEq Gamma]
    [FinAlpha Theta] [DecidableEq Theta]
    (phi_c : MSOFormula Sigma Gamma) (hcl : Closed phi_c)
    (g_in : FinGraph Sigma Gamma) (hgin : evalClosed phi_c g_in)
    (m_rel : Theta -> AbstractGraph Sigma Gamma -> AbstractGraph Sigma Gamma -> Prop)
    (hm_cfg : forall t G1 G2, m_rel t G1 G2 -> evalAbs phi_c hcl G1 /\ evalAbs phi_c hcl G2)
    (hm_exp : forall t, MSOExpressibleRel (m_rel t)) :
    IsMSOExpressibleStorage
      (Cfg := { G : AbstractGraph Sigma Gamma // evalAbs phi_c hcl G })
      (Theta := Theta)
      { c_in := ⟨Quotient.mk _ g_in, hgin⟩
        m := fun t c1 c2 => m_rel t c1.1 c2.1 } := by
  classical
  have hex : forall t : Theta,
      exists (k : Nat) (psi : MSOFormula Sigma (Sum (Sum Gamma (Fin k)) Unit)),
        Closed psi /\
        (forall h, evalClosed psi h ->
          exists hp : IsPairGraph h,
            (forall u v d, h.edge u (Sum.inl (Sum.inr d)) v ->
              Not (pairV1 h u /\ pairV1 h v) /\ Not (pairV2 h u /\ pairV2 h v)) /\
            m_rel t (Quotient.mk _ (dropDeltaComp1 hp)) (Quotient.mk _ (dropDeltaComp2 hp))) /\
        (forall G1 G2, m_rel t G1 G2 ->
          exists h, evalClosed psi h /\
            exists hp : IsPairGraph h,
              Quotient.mk _ (dropDeltaComp1 hp) = G1 /\
              Quotient.mk _ (dropDeltaComp2 hp) = G2) := hm_exp
  let k : Theta -> Nat := fun t => Classical.choose (hex t)
  let psi : forall t, MSOFormula Sigma (Sum (Sum Gamma (Fin (k t))) Unit) :=
    fun t => Classical.choose (Classical.choose_spec (hex t))
  have hpsi_all : forall t,
      Closed (psi t) /\
      (forall h, evalClosed (psi t) h ->
        exists hp : IsPairGraph h,
          (forall u v d, h.edge u (Sum.inl (Sum.inr d)) v ->
            Not (pairV1 h u /\ pairV1 h v) /\ Not (pairV2 h u /\ pairV2 h v)) /\
          m_rel t (Quotient.mk _ (dropDeltaComp1 hp)) (Quotient.mk _ (dropDeltaComp2 hp))) /\
      (forall G1 G2, m_rel t G1 G2 ->
        exists h, evalClosed (psi t) h /\
          exists hp : IsPairGraph h,
            Quotient.mk _ (dropDeltaComp1 hp) = G1 /\
            Quotient.mk _ (dropDeltaComp2 hp) = G2) :=
    fun t => Classical.choose_spec (Classical.choose_spec (hex t))
  let Gamma' := Sum (Sum Gamma (_root_.Sigma (fun t : Theta => Fin (k t)))) Theta
  let liftG : Gamma -> Gamma' := fun c => Sum.inl (Sum.inl c)
  have h_liftG_inj : forall c1 c2, liftG c1 = liftG c2 -> c1 = c2 := fun c1 c2 h =>
    Sum.inl.inj (Sum.inl.inj h)
  let noNonGamma : MSOFormula Sigma Gamma' :=
    allNode 0 (allNode 1 (conj
      (bigAnd (FinAlpha.univ : List (_root_.Sigma (fun t : Theta => Fin (k t))))
        (fun p => .neg (.edge (Sum.inl (Sum.inr p)) 0 1)))
      (bigAnd (FinAlpha.univ : List Theta)
        (fun t => .neg (.edge (Sum.inr t) 0 1)))))
  let phi'_c : MSOFormula Sigma Gamma' := conj (mapEdge liftG phi_c) noNonGamma
  have hnoNonGamma_closed : Closed noNonGamma := by
    have hb1 := closed_bigAnd_bound2 (Sigma := Sigma) (Gamma := Gamma')
      (xs := (FinAlpha.univ : List (_root_.Sigma (fun t : Theta => Fin (k t)))))
      (f := fun p => .neg (.edge (Sum.inl (Sum.inr p)) 0 1))
      (fun _ z hz => by
        simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz)
      (fun _ => rfl)
    have hb2 := closed_bigAnd_bound2 (Sigma := Sigma) (Gamma := Gamma')
      (xs := (FinAlpha.univ : List Theta))
      (f := fun t => .neg (.edge (Sum.inr t) 0 1))
      (fun _ z hz => by
        simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz)
      (fun _ => rfl)
    refine closed_allNode (fun z hz => ?_) ?_
    · simp only [allNode, conj, FreeF, List.mem_filter, List.mem_append] at hz
      rcases hz.1 with h1 | h2
      · rcases hb1.1 z h1 with rfl | rfl
        · rfl
        · simp at hz
      · rcases hb2.1 z h2 with rfl | rfl
        · rfl
        · simp at hz
    · simp [allNode, conj, FreeS, hb1.2, hb2.2]
  have hphi'_closed : Closed phi'_c := closed_conj (closed_mapEdge liftG hcl) hnoNonGamma_closed
  let g'_in : FinGraph Sigma Gamma' := g_in.relabelEdge liftG
  have hg'_valid : evalClosed phi'_c g'_in := by
    unfold evalClosed
    dsimp [phi'_c]
    rw [eval_conj]
    constructor
    · exact (mapEdge_relabel_evalClosed_iff h_liftG_inj g_in hcl).mp hgin
    · dsimp [noNonGamma]
      simp only [eval_allNode, eval_conj, eval_bigAnd, eval,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
      intro u v
      constructor
      · intro p _ ⟨c, _, hc⟩; cases hc
      · intro t _ ⟨c, _, hc⟩; cases hc
  let mapPsiEdge (t : Theta) : Sum (Sum Gamma (Fin (k t))) Unit -> Sum Gamma' Unit
    | Sum.inl (Sum.inl c) => Sum.inl (Sum.inl (Sum.inl c))
    | Sum.inl (Sum.inr d) => Sum.inl (Sum.inl (Sum.inr ⟨t, d⟩))
    | Sum.inr () => Sum.inr ()
  have hmapPsi_inj : forall t c1 c2, mapPsiEdge t c1 = mapPsiEdge t c2 -> c1 = c2 := by
    intro t c1 c2 h
    rcases c1 with (c1 | d1) | ⟨⟩ <;> rcases c2 with (c2 | d2) | ⟨⟩
    · exact congrArg (fun x => Sum.inl (Sum.inl x)) (Sum.inl.inj (Sum.inl.inj (Sum.inl.inj h)))
    · cases h
    · cases h
    · cases h
    · have hs : (⟨t, d1⟩ : _root_.Sigma (fun t' : Theta => Fin (k t'))) = ⟨t, d2⟩ :=
        Sum.inr.inj (Sum.inl.inj (Sum.inl.inj h))
      have hd : d1 = d2 := eq_of_heq (_root_.Sigma.mk.inj hs).2
      rw [hd]
    · cases h
    · cases h
    · cases h
    · rfl
  let nuGuard (t : Theta) : MSOFormula Sigma (Sum Gamma' Unit) :=
    allNode 0 (allNode 1 (conj
      (iff (.edge (Sum.inl (Sum.inr t)) 0 1) (.edge (Sum.inr ()) 0 1))
      (bigAnd ((FinAlpha.univ : List Theta).filter (fun t' => t' != t))
        (fun t' => .neg (.edge (Sum.inl (Sum.inr t')) 0 1)))))
  let deltaGuard (t : Theta) : MSOFormula Sigma (Sum Gamma' Unit) :=
    allNode 0 (allNode 1 (bigAnd
      ((FinAlpha.univ : List (_root_.Sigma (fun t' : Theta => Fin (k t')))).filter (fun p => p.1 != t))
      (fun p => .neg (.edge (Sum.inl (Sum.inl (Sum.inr p))) 0 1))))
  let compNoD (t : Theta) : MSOFormula Sigma (Sum Gamma' Unit) :=
    allNode 0 (allNode 1 (imp
      (.disj (conj (.exNode 2 (.edge (Sum.inr ()) 0 2)) (.exNode 2 (.edge (Sum.inr ()) 1 2)))
             (conj (.exNode 2 (.edge (Sum.inr ()) 2 0)) (.exNode 2 (.edge (Sum.inr ()) 2 1))))
      (bigAnd (FinAlpha.univ : List (Fin (k t)))
        (fun d => .neg (.edge (Sum.inl (Sum.inl (Sum.inr ⟨t, d⟩))) 0 1)))))
  let psi' (t : Theta) : MSOFormula Sigma (Sum Gamma' Unit) :=
    conj (mapEdge (mapPsiEdge t) (psi t))
      (conj pairGraphFormula (conj (nuGuard t) (conj (deltaGuard t) (compNoD t))))
  have hnuGuard_closed : forall t, Closed (nuGuard t) := by
    intro t
    have hb := closed_bigAnd_bound2 (Sigma := Sigma) (Gamma := Sum Gamma' Unit)
      (xs := ((FinAlpha.univ : List Theta).filter (fun t' => t' != t)))
      (f := fun t' => .neg (.edge (Sum.inl (Sum.inr t')) 0 1))
      (fun _ z hz => by
        simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz)
      (fun _ => rfl)
    refine closed_allNode (fun z hz => ?_)
      (by simp only [allNode, conj, iff, imp, FreeS]; rw [hb.2]; rfl)
    simp only [allNode, conj, iff, imp, FreeF, List.mem_filter, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz.1 with (((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl))) | h2
    · rfl
    · simp at hz
    · rfl
    · simp at hz
    · rfl
    · simp at hz
    · rfl
    · simp at hz
    · rcases hb.1 z h2 with rfl | rfl
      · rfl
      · simp at hz
  have hdeltaGuard_closed : forall t, Closed (deltaGuard t) := by
    intro t
    have hb := closed_bigAnd_bound2 (Sigma := Sigma) (Gamma := Sum Gamma' Unit)
      (xs := ((FinAlpha.univ : List (_root_.Sigma (fun t' : Theta => Fin (k t')))).filter (fun p => p.1 != t)))
      (f := fun p => .neg (.edge (Sum.inl (Sum.inl (Sum.inr p))) 0 1))
      (fun _ z hz => by
        simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz)
      (fun _ => rfl)
    refine closed_allNode (fun z hz => ?_) (by simp only [allNode, FreeS]; exact hb.2)
    simp only [allNode, FreeF, List.mem_filter] at hz
    rcases hb.1 z hz.1 with rfl | rfl
    · rfl
    · simp at hz
  have hcompNoD_closed : forall t, Closed (compNoD t) := by
    intro t
    have hb := closed_bigAnd_bound2 (Sigma := Sigma) (Gamma := Sum Gamma' Unit)
      (xs := (FinAlpha.univ : List (Fin (k t))))
      (f := fun d => .neg (.edge (Sum.inl (Sum.inl (Sum.inr ⟨t, d⟩))) 0 1))
      (fun _ z hz => by
        simp only [FreeF, List.mem_cons, List.not_mem_nil, or_false] at hz
        exact hz)
      (fun _ => rfl)
    refine closed_allNode (fun z hz => ?_)
      (by simp only [allNode, imp, conj, FreeS]; rw [hb.2]; rfl)
    simp only [allNode, imp, conj, FreeF, List.mem_filter, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz.1 with ((h1 | h2) | (h3 | h4)) | h5
    · rcases h1.1 with rfl | rfl
      · rfl
      · simp at h1
    · rcases h2.1 with rfl | rfl
      · simp at hz
      · simp at h2
    · rcases h3.1 with rfl | rfl
      · simp at h3
      · rfl
    · rcases h4.1 with rfl | rfl
      · simp at h4
      · simp at hz
    · rcases hb.1 z h5 with rfl | rfl
      · rfl
      · simp at hz
  have hpsi'_closed : forall t, Closed (psi' t) := fun t =>
    closed_conj (closed_mapEdge (mapPsiEdge t) (hpsi_all t).1)
      (closed_conj pairGraphFormula_closed
        (closed_conj (hnuGuard_closed t) (closed_conj (hdeltaGuard_closed t) (hcompNoD_closed t))))
  -- Projection helper from `Sum Gamma' Unit` down to `Sum (Sum Gamma (Fin (k t))) Unit`
  let projH (t : Theta) (h : FinGraph Sigma (Sum Gamma' Unit)) :
      FinGraph Sigma (Sum (Sum Gamma (Fin (k t))) Unit) :=
    { V := h.V
      finV := h.finV
      edge := fun u c v => h.edge u (mapPsiEdge t c) v
      loopless := fun u c => h.loopless u (mapPsiEdge t c)
      label := h.label }
  have hprojH_eval : forall t (h : FinGraph Sigma (Sum Gamma' Unit)),
      evalClosed (mapEdge (mapPsiEdge t) (psi t)) h <-> evalClosed (psi t) (projH t h) := by
    intro t h
    have hmap := mapEdge_eval_iff (g := projH t h) (g' := h) id id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
      (psi t) (defaultValuation (projH t h))
    exact (hmap.trans (eval_closed_iff (closed_mapEdge (mapPsiEdge t) (hpsi_all t).1) _)).symm
  -- Validated `M'` structure
  let M' : MSOStorageType Sigma Gamma' := {
    finSigma := inferInstance
    decSigma := inferInstance
    finGamma := inferInstance
    decGamma := inferInstance
    phi_c := phi'_c
    phi_c_closed := hphi'_closed
    g_in := g'_in
    g_in_valid := hg'_valid
    Theta := Theta
    finTheta := inferInstance
    decTheta := inferInstance
    instFormula := psi'
    inst_closed := hpsi'_closed
    inst_valid := fun t h hev => by
      have hev' := hev
      dsimp [psi', evalClosed] at hev'
      rw [eval_conj, eval_conj, eval_conj, eval_conj] at hev'
      rcases hev' with ⟨hm, hpg, hnu, hdel, hcd⟩
      have hp : IsPairGraph h := (evalClosed_pairGraphFormula_iff h).mp hpg
      have hpProj : IsPairGraph (projH t h) := hp
      have hpsi_ev : evalClosed (psi t) (projH t h) := (hprojH_eval t h).mp hm
      rcases (hpsi_all t).2.1 (projH t h) hpsi_ev with ⟨hp2, _, hmrel⟩
      have hcfg := hm_cfg t _ _ hmrel
      -- Parse `nuGuard`, `deltaGuard`, `compNoD`
      have hnu' : forall u v,
          (h.edge u (Sum.inl (Sum.inr t)) v <-> h.edge u (Sum.inr ()) v) /\
          (forall t', t' != t -> Not (h.edge u (Sum.inl (Sum.inr t')) v)) := by
        dsimp [nuGuard] at hnu
        simp only [eval_allNode, eval_conj, eval_iff, eval_bigAnd, eval, List.mem_filter,
          Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hnu
        intro u v
        refine ⟨(hnu u v).1, fun t' ht' => (hnu u v).2 t' ⟨FinAlpha.mem_univ t', ht'⟩⟩
      have hdel' : forall u v (p : _root_.Sigma (fun t' : Theta => Fin (k t'))),
          p.1 != t -> Not (h.edge u (Sum.inl (Sum.inl (Sum.inr p))) v) := by
        dsimp [deltaGuard] at hdel
        simp only [eval_allNode, eval_bigAnd, eval, List.mem_filter,
          Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hdel
        intro u v p hpne
        exact hdel u v p ⟨FinAlpha.mem_univ p, hpne⟩
      have hcd' : forall u v (d : Fin (k t)),
          ((pairV1 h u /\ pairV1 h v) \/ (pairV2 h u /\ pairV2 h v)) ->
          Not (h.edge u (Sum.inl (Sum.inl (Sum.inr ⟨t, d⟩))) v) := by
        dsimp [compNoD] at hcd
        simp only [eval_allNode, eval_imp, eval, eval_conj, eval_bigAnd,
          Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
          (by decide : Not ((0 : FVar) = 2)),
          (by decide : Not ((1 : FVar) = 2)), ite_false] at hcd
        intro u v d huv
        exact hcd u v huv d (FinAlpha.mem_univ d)
      have hpart := isPairGraph_components hp
      have hcomp1_no : forall (u v : (pairComp1 hp).V),
          (forall p, Not (h.edge u.1 (Sum.inl (Sum.inl (Sum.inr p))) v.1)) /\
          (forall t', Not (h.edge u.1 (Sum.inl (Sum.inr t')) v.1)) := by
        intro u v
        refine ⟨fun ⟨t', d⟩ he => ?_, fun t' he => ?_⟩
        · by_cases ht : t' = t
          · subst ht; exact hcd' u.1 v.1 d (Or.inl ⟨u.2, v.2⟩) he
          · exact hdel' u.1 v.1 ⟨t', d⟩ (bne_iff_ne.mpr ht) he
        · by_cases ht : t' = t
          · subst ht
            have hnu_uv := ((hnu' u.1 v.1).1.mp he)
            have hv2 : pairV2 h v.1 := ((hpart.2.2.2 u.1 v.1).mp hnu_uv).2
            exact (hpart.2.2.1 v.1).2 ⟨v.2, hv2⟩
          · exact (hnu' u.1 v.1).2 t' (bne_iff_ne.mpr ht) he
      have hcomp2_no : forall (u v : (pairComp2 hp).V),
          (forall p, Not (h.edge u.1 (Sum.inl (Sum.inl (Sum.inr p))) v.1)) /\
          (forall t', Not (h.edge u.1 (Sum.inl (Sum.inr t')) v.1)) := by
        intro u v
        refine ⟨fun ⟨t', d⟩ he => ?_, fun t' he => ?_⟩
        · by_cases ht : t' = t
          · subst ht; exact hcd' u.1 v.1 d (Or.inr ⟨u.2, v.2⟩) he
          · exact hdel' u.1 v.1 ⟨t', d⟩ (bne_iff_ne.mpr ht) he
        · by_cases ht : t' = t
          · subst ht
            have hnu_uv := ((hnu' u.1 v.1).1.mp he)
            have hu1 : pairV1 h u.1 := ((hpart.2.2.2 u.1 v.1).mp hnu_uv).1
            exact (hpart.2.2.1 u.1).2 ⟨hu1, u.2⟩
          · exact (hnu' u.1 v.1).2 t' (bne_iff_ne.mpr ht) he
      refine ⟨hp, ?_, ?_⟩
      · dsimp [phi'_c, evalClosed]
        rw [eval_conj]
        constructor
        · have hiso : GraphIso ((dropDeltaComp1 hp2).relabelEdge liftG) (pairComp1 hp) := {
            toFun := fun u => ⟨u.1, u.2⟩
            invFun := fun u => ⟨u.1, u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_edge := fun u c' v => by
              simp only [FinGraph.relabelEdge, dropDeltaComp1, pairComp1]
              constructor
              · rintro ⟨c, hc, rfl⟩; exact hc
              · intro he
                rcases c' with (c | p) | t'
                · exact ⟨c, he, rfl⟩
                · exact False.elim ((hcomp1_no u v).1 p he)
                · exact False.elim ((hcomp1_no u v).2 t' he)
            map_label := fun _ => rfl
          }
          exact (graphIso_evalClosed_iff hiso (closed_mapEdge liftG hcl)).mp
            ((mapEdge_relabel_evalClosed_iff h_liftG_inj (dropDeltaComp1 hp2) hcl).mp hcfg.1)
        · dsimp [noNonGamma]
          simp only [eval_allNode, eval_conj, eval_bigAnd, eval, pairComp1,
            Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
          intro u v
          exact ⟨fun p _ => (hcomp1_no u v).1 p, fun t' _ => (hcomp1_no u v).2 t'⟩
      · dsimp [phi'_c, evalClosed]
        rw [eval_conj]
        constructor
        · have hiso : GraphIso ((dropDeltaComp2 hp2).relabelEdge liftG) (pairComp2 hp) := {
            toFun := fun u => ⟨u.1, u.2⟩
            invFun := fun u => ⟨u.1, u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_edge := fun u c' v => by
              simp only [FinGraph.relabelEdge, dropDeltaComp2, pairComp2]
              constructor
              · rintro ⟨c, hc, rfl⟩; exact hc
              · intro he
                rcases c' with (c | p) | t'
                · exact ⟨c, he, rfl⟩
                · exact False.elim ((hcomp2_no u v).1 p he)
                · exact False.elim ((hcomp2_no u v).2 t' he)
            map_label := fun _ => rfl
          }
          exact (graphIso_evalClosed_iff hiso (closed_mapEdge liftG hcl)).mp
            ((mapEdge_relabel_evalClosed_iff h_liftG_inj (dropDeltaComp2 hp2) hcl).mp hcfg.2)
        · dsimp [noNonGamma]
          simp only [eval_allNode, eval_conj, eval_bigAnd, eval, pairComp2,
            Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
          intro u v
          exact ⟨fun p _ => (hcomp2_no u v).1 p, fun t' _ => (hcomp2_no u v).2 t'⟩
    inst_exclusive := fun t1 t2 h hne hev1 hev2 => by
      dsimp [psi', evalClosed] at hev1 hev2
      rw [eval_conj, eval_conj, eval_conj] at hev1 hev2
      have hp : IsPairGraph h := (evalClosed_pairGraphFormula_iff h).mp hev1.2.1
      rcases isPairGraph_components hp with ⟨⟨u, hu⟩, ⟨v, hv⟩, _, hnuEdge⟩
      have hnu_uv : h.edge u (Sum.inr ()) v := (hnuEdge u v).mpr ⟨hu, hv⟩
      have hnu1 := hev1.2.2.1
      dsimp [nuGuard] at hnu1
      simp only [eval_allNode, eval_conj, eval_iff, eval, Valuation.updN, ite_true,
        (by decide : Not ((0 : FVar) = 1)), ite_false] at hnu1
      have hed : h.edge u (Sum.inl (Sum.inr t1)) v := (hnu1 u v).1.mpr hnu_uv
      have hnu2 := hev2.2.2.1
      dsimp [nuGuard] at hnu2
      simp only [eval_allNode, eval_conj, eval_bigAnd, eval, List.mem_filter,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false] at hnu2
      exact (hnu2 u v).2 t1 ⟨FinAlpha.mem_univ t1, hne⟩ hed
  }
  -- Build `StorageIso` between `S` and `M'.toStorageType`
  let dropGamma (g' : FinGraph Sigma Gamma') : FinGraph Sigma Gamma :=
    { V := g'.V
      finV := g'.finV
      edge := fun u c v => g'.edge u (liftG c) v
      loopless := fun u c => g'.loopless u (liftG c)
      label := g'.label }
  have hdrop_iso : forall {g1 g2 : FinGraph Sigma Gamma'},
      GraphIso g1 g2 -> GraphIso (dropGamma g1) (dropGamma g2) := fun iso => {
    toFun := iso.toFun
    invFun := iso.invFun
    left_inv := iso.left_inv
    right_inv := iso.right_inv
    map_edge := fun u c v => iso.map_edge u (liftG c) v
    map_label := iso.map_label
  }
  have hdrop_eval : forall g' : FinGraph Sigma Gamma',
      evalClosed phi'_c g' -> evalClosed phi_c (dropGamma g') := by
    intro g' hg'
    dsimp [phi'_c, evalClosed] at hg'
    rw [eval_conj] at hg'
    have hmap := mapEdge_eval_iff (g := dropGamma g') (g' := g') id id
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => Iff.rfl)
      phi_c (defaultValuation (dropGamma g'))
    exact hmap.mpr ((eval_closed_iff (closed_mapEdge liftG hcl) _).mpr hg'.1)
  let toAbs : { G : AbstractGraph Sigma Gamma // evalAbs phi_c hcl G } -> M'.Cfg :=
    fun ⟨G, hG⟩ => ⟨Quotient.lift
      (fun g : FinGraph Sigma Gamma => (Quotient.mk _ (g.relabelEdge liftG) : AbstractGraph Sigma Gamma'))
      (fun g1 g2 (h : Nonempty (GraphIso g1 g2)) =>
        h.elim (fun iso => Quotient.sound (s := graphIsoSetoid Sigma Gamma')
          ⟨GraphIso.relabelEdge liftG iso⟩)) G, by
      rcases Quotient.exists_rep G with ⟨g, rfl⟩
      have hm : evalClosed (mapEdge liftG phi_c) (g.relabelEdge liftG) :=
        (mapEdge_relabel_evalClosed_iff h_liftG_inj g hcl).mp hG
      change evalClosed phi'_c (g.relabelEdge liftG)
      dsimp only [evalClosed, phi'_c]
      rw [eval_conj]
      refine ⟨hm, ?_⟩
      dsimp [noNonGamma]
      simp only [eval_allNode, eval_conj, eval_bigAnd, eval, FinGraph.relabelEdge,
        Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
      intro u v
      constructor
      · intro p _ ⟨c, _, hc⟩; cases hc
      · intro t _ ⟨c, _, hc⟩; cases hc⟩
  let invAbs : M'.Cfg -> { G : AbstractGraph Sigma Gamma // evalAbs phi_c hcl G } :=
    fun ⟨G', hG'⟩ => ⟨Quotient.lift
      (fun g' : FinGraph Sigma Gamma' => (Quotient.mk _ (dropGamma g') : AbstractGraph Sigma Gamma))
      (fun g1 g2 (h : Nonempty (GraphIso g1 g2)) =>
        h.elim (fun iso => Quotient.sound (s := graphIsoSetoid Sigma Gamma) ⟨hdrop_iso iso⟩)) G', by
      rcases Quotient.exists_rep G' with ⟨g', rfl⟩
      exact hdrop_eval g' hG'⟩
  have hleft : forall c, invAbs (toAbs c) = c := by
    intro ⟨G, hG⟩
    rcases Quotient.exists_rep G with ⟨g, rfl⟩
    apply Subtype.ext
    apply Quotient.sound
    exact ⟨{
      toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_edge := fun u c v => by
        simp only [dropGamma, FinGraph.relabelEdge, id]
        constructor
        · rintro ⟨c0, h0, hfc⟩; rw [h_liftG_inj c0 c hfc] at h0; exact h0
        · intro h; exact ⟨c, h, rfl⟩
      map_label := fun _ => rfl
    }⟩
  have hright : forall c', toAbs (invAbs c') = c' := by
    intro ⟨G', hG'⟩
    rcases Quotient.exists_rep G' with ⟨g', rfl⟩
    have hno : evalClosed noNonGamma g' := by
      dsimp [M', evalAbs, evalClosed, phi'_c] at hG'
      exact (eval_conj _ _ _).mp hG' |>.2
    dsimp [noNonGamma, evalClosed] at hno
    simp only [eval_allNode, eval_conj, eval_bigAnd, eval, Valuation.updN, ite_true,
      (by decide : Not ((0 : FVar) = 1)), ite_false] at hno
    apply Subtype.ext
    apply Quotient.sound
    exact ⟨{
      toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_edge := fun u c' v => by
        simp only [FinGraph.relabelEdge, dropGamma, id]
        constructor
        · rintro ⟨c, hc, rfl⟩; exact hc
        · intro he
          rcases c' with (c | p) | t
          · exact ⟨c, he, rfl⟩
          · exact False.elim ((hno u v).1 p (FinAlpha.mem_univ p) he)
          · exact False.elim ((hno u v).2 t (FinAlpha.mem_univ t) he)
      map_label := fun _ => rfl
    }⟩
  refine ⟨Sigma, Gamma', M', ⟨{
    eCfg := ⟨toAbs, invAbs, hleft, hright⟩
    eTheta := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
    map_init := rfl
    map_m := fun t c1 c2 => by
      constructor
      · intro hm
        rcases (hpsi_all t).2.2 c1.1 c2.1 hm with ⟨h_raw, hraw_ev, hp_raw, hq1, hq2⟩
        let h' : FinGraph Sigma (Sum Gamma' Unit) := {
          V := h_raw.V
          finV := h_raw.finV
          edge := fun u c' v =>
            match c' with
            | Sum.inl (Sum.inl (Sum.inl c)) => h_raw.edge u (Sum.inl (Sum.inl c)) v
            | Sum.inl (Sum.inl (Sum.inr ⟨t', d⟩)) =>
                if ht : t' = t then h_raw.edge u (Sum.inl (Sum.inr (ht ▸ d))) v else False
            | Sum.inl (Sum.inr t') =>
                if t' = t then h_raw.edge u (Sum.inr ()) v else False
            | Sum.inr () => h_raw.edge u (Sum.inr ()) v
          loopless := fun u c' he => by
            rcases c' with ((c | ⟨t', d⟩) | t') | ⟨⟩
            · exact h_raw.loopless u _ he
            · by_cases ht : t' = t
              · subst ht; simp only [dite_true] at he; exact h_raw.loopless u _ he
              · simp [ht] at he
            · by_cases ht : t' = t
              · simp [ht] at he; exact h_raw.loopless u _ he
              · simp [ht] at he
            · exact h_raw.loopless u _ he
          label := h_raw.label
        }
        have hp' : IsPairGraph h' := hp_raw
        have hproj_eq : projH t h' = h_raw := by
          have hedge : (projH t h').edge = h_raw.edge := by
            funext u c v
            rcases c with (c | d) | ⟨⟩ <;> simp [projH, h', mapPsiEdge]
          rcases h_raw with ⟨V, finV, edge, loopless, label⟩
          exact finGraph_ext_sameV hedge
        have hpV1 : forall x : h_raw.V, pairV1 h' x <-> pairV1 h_raw x := fun x => by
          dsimp [pairV1, h']; exact Iff.rfl
        have hpV2 : forall x : h_raw.V, pairV2 h' x <-> pairV2 h_raw x := fun x => by
          dsimp [pairV2, h']; exact Iff.rfl
        have hev' : evalClosed (psi' t) h' := by
          dsimp [psi', evalClosed]
          rw [eval_conj, eval_conj, eval_conj, eval_conj]
          refine ⟨(hprojH_eval t h').mpr (by rw [hproj_eq]; exact hraw_ev),
            (evalClosed_pairGraphFormula_iff h').mpr hp', ?_, ?_, ?_⟩
          · dsimp [nuGuard]
            simp only [eval_allNode, eval_conj, eval_iff, eval_bigAnd, eval, List.mem_filter,
              Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
            intro u v
            refine ⟨by simp [h'], fun t' ht' => by simp [h', bne_iff_ne.mp ht'.2]⟩
          · dsimp [deltaGuard]
            simp only [eval_allNode, eval_bigAnd, eval, List.mem_filter,
              Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)), ite_false]
            intro u v p hpne
            simp [h', bne_iff_ne.mp hpne.2]
          · dsimp [compNoD]
            simp only [eval_allNode, eval_imp, eval, eval_conj, eval_bigAnd,
              Valuation.updN, ite_true, (by decide : Not ((0 : FVar) = 1)),
              (by decide : Not ((0 : FVar) = 2)),
              (by decide : Not ((1 : FVar) = 2)), ite_false]
            intro u v huv d _
            have hno_d := (hpsi_all t).2.1 h_raw hraw_ev
            rcases hno_d with ⟨hp_raw2, hno_comp, _⟩
            intro he
            dsimp only [h'] at he
            simp only [dite_true] at he
            rcases huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
            · exact (hno_comp u v d he).1 ⟨(hpV1 u).mp hu1, (hpV1 v).mp hv1⟩
            · exact (hno_comp u v d he).2 ⟨(hpV2 u).mp hu2, (hpV2 v).mp hv2⟩
        refine ⟨h', hev', hp', ?_, ?_⟩
        · have hleft1 : Quotient.mk _ (pairComp1 hp') = (toAbs c1).1 := by
            have hq1' : (toAbs c1).1 = Quotient.mk _ ((dropDeltaComp1 hp_raw).relabelEdge liftG) := by
              dsimp [toAbs]; rw [← hq1]; rfl
            rw [hq1']
            apply Quotient.sound
            exact ⟨{
              toFun := fun u => ⟨u.1, (hpV1 u.1).mp u.2⟩
              invFun := fun u => ⟨u.1, (hpV1 u.1).mpr u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_edge := fun u c' v => by
                simp only [pairComp1, FinGraph.relabelEdge, dropDeltaComp1]
                constructor
                · intro he
                  rcases c' with (c | ⟨t', d⟩) | t'
                  · exact ⟨c, he, rfl⟩
                  · by_cases ht : t' = t
                    · cases ht
                      dsimp only [h'] at he
                      simp only [dite_true] at he
                      have := ((hpsi_all t).2.1 h_raw hraw_ev).2.1 u.1 v.1 d he
                      exact False.elim (this.1 ⟨(hpV1 u.1).mp u.2, (hpV1 v.1).mp v.2⟩)
                    · simp [h', ht] at he
                  · by_cases ht : t' = t
                    · simp [h', ht] at he
                      have hpart := isPairGraph_components hp_raw
                      have hv2 : pairV2 h_raw v.1 := ((hpart.2.2.2 u.1 v.1).mp he).2
                      exact False.elim ((hpart.2.2.1 v.1).2 ⟨(hpV1 v.1).mp v.2, hv2⟩)
                    · simp [h', ht] at he
                · rintro ⟨c, he, rfl⟩
                  dsimp only [liftG, h']
                  exact he
              map_label := fun _ => rfl
            }⟩
          exact hleft1
        · have hleft2 : Quotient.mk _ (pairComp2 hp') = (toAbs c2).1 := by
            have hq2' : (toAbs c2).1 = Quotient.mk _ ((dropDeltaComp2 hp_raw).relabelEdge liftG) := by
              dsimp [toAbs]; rw [← hq2]; rfl
            rw [hq2']
            apply Quotient.sound
            exact ⟨{
              toFun := fun u => ⟨u.1, (hpV2 u.1).mp u.2⟩
              invFun := fun u => ⟨u.1, (hpV2 u.1).mpr u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_edge := fun u c' v => by
                simp only [pairComp2, FinGraph.relabelEdge, dropDeltaComp2]
                constructor
                · intro he
                  rcases c' with (c | ⟨t', d⟩) | t'
                  · exact ⟨c, he, rfl⟩
                  · by_cases ht : t' = t
                    · cases ht
                      dsimp only [h'] at he
                      simp only [dite_true] at he
                      have := ((hpsi_all t).2.1 h_raw hraw_ev).2.1 u.1 v.1 d he
                      exact False.elim (this.2 ⟨(hpV2 u.1).mp u.2, (hpV2 v.1).mp v.2⟩)
                    · simp [h', ht] at he
                  · by_cases ht : t' = t
                    · simp [h', ht] at he
                      have hpart := isPairGraph_components hp_raw
                      have hu1 : pairV1 h_raw u.1 := ((hpart.2.2.2 u.1 v.1).mp he).1
                      exact False.elim ((hpart.2.2.1 u.1).2 ⟨hu1, (hpV2 u.1).mp u.2⟩)
                    · simp [h', ht] at he
                · rintro ⟨c, he, rfl⟩
                  dsimp only [liftG, h']
                  exact he
              map_label := fun _ => rfl
            }⟩
          exact hleft2
      · rintro ⟨h', hev', hp', hq1, hq2⟩
        have hm := (eval_conj _ _ _).mp hev' |>.1
        have hpsi_ev : evalClosed (psi t) (projH t h') := (hprojH_eval t h').mp hm
        rcases (hpsi_all t).2.1 (projH t h') hpsi_ev with ⟨hp2, _, hmrel⟩
        have h1 : Quotient.mk _ (dropDeltaComp1 hp2) = (invAbs (toAbs c1)).1 := by
          have hsub : toAbs c1 = ⟨Quotient.mk _ (pairComp1 hp'), (M'.inst_valid t h' hev').2.1⟩ :=
            Subtype.ext hq1.symm
          rw [hsub]
          apply Quotient.sound
          exact ⟨{
            toFun := fun u => ⟨u.1, u.2⟩, invFun := fun u => ⟨u.1, u.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_edge := fun _ _ _ => Iff.rfl, map_label := fun _ => rfl
          }⟩
        have h2 : Quotient.mk _ (dropDeltaComp2 hp2) = (invAbs (toAbs c2)).1 := by
          have hsub : toAbs c2 = ⟨Quotient.mk _ (pairComp2 hp'), (M'.inst_valid t h' hev').2.2⟩ :=
            Subtype.ext hq2.symm
          rw [hsub]
          apply Quotient.sound
          exact ⟨{
            toFun := fun u => ⟨u.1, u.2⟩, invFun := fun u => ⟨u.1, u.2⟩,
            left_inv := fun _ => rfl, right_inv := fun _ => rfl,
            map_edge := fun _ _ _ => Iff.rfl, map_label := fun _ => rfl
          }⟩
        rw [hleft c1] at h1
        rw [hleft c2] at h2
        rw [h1, h2] at hmrel
        exact hmrel
  }⟩⟩

end PNP.Engelfriet20
