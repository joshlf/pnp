/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorBHT20UnaryUnivCore

/-!
# Singleton-Alphabet One-Counter Net Bounded Universality

This module formalizes Section 4.3 (`Definition 16`, `Lemmas 17, 18, 20, 21`, and
`Theorems 19, 22`) of:

- Shaull Almagor, Udi Boker, Piotr Hofman, and Patrick Totzke,
  *"Parametrized Universality Problems for One-Counter Nets"*,
  *31st International Conference on Concurrency Theory (CONCUR 2020)*,
  LIPIcs Vol. 171, Article 47 (`doi:10.4230/LIPIcs.CONCUR.2020.47`, full version `arXiv:2005.03435v2`).

## Main Components

1. **Stable States and Bounded-Length/Depth Zero Cycles (`Definition 16`, `Lemma 17`):**
   - `IsStableState` and `StableLangFrom` formalizing stable states and the stable-state language.
   - Repaired polynomial bound `boundB5` (`O(|Q|^3 * ||delta||^2)`) guaranteeing a zero-effect cycle
     `zeta_q` of length and depth at most `boundB5 |Q| ||delta||` (`lem17_stable_zero_cycle`),
     alongside an explicit `3`-state, `||delta|| = 10` refutation (`840 > 360`) of the published
     `4 * |Q|^2 * ||delta||` bound (`lem17_published_B5_refutation`).
2. **Stable-State Linear Forms and Counter Ceiling (`Lemma 18`, `Theorem 19`):**
   - Clamping linear forms modulo `|zeta_r|` and pumping the simple positive nadir cycle on `r`
     before `zeta_r^t` (`boundB6`, `lem18_linear_form_with_stable_state`).
   - Repaired counter ceiling `stableCounterBound |Q| M c0 = c0 + (2 * B_6 + B_5) * M` for every
     word in `StableLangFrom` (`thm19_stable_lang_bounded`), plus an explicit `M = 2` refutation of
     the published `2 * B_6 + c_0` ceiling (`thm19_published_2B6_refutation`).
3. **Split-Prefix Stable-State Lasso DFAs (`Lemma 20`):**
   - Eventual periodicity of `UnaryLangVia A s0 c0 r` starting at `stablePrefixBound |Q| M = 2 * B_6 + 1`,
     ensuring `t >= 1` so `zeta_r` is entered at counter `>= pathDepth zeta_r` in both directions
     (`unaryLangVia_stable_eventually_periodic`, `boundB7`, `lem20_stable_state_lasso_dfa`).
   - Explicit `3`-state `depth = 4` refutation showing that naive forward closure fails below the
     non-pumpable prefix (`lem20_naive_periodicity_refutation`).
4. **Repaired Bounded-Universality Characterization and Witness Bounds (`Lemma 21`):**
   - Pigeonhole extraction of a zero cycle on bounded runs and graph-theoretic extraction of a
     stable state on every nonempty zero cycle (`exists_stable_of_zero_cycle`).
   - Exact repaired equivalences `lem21_bounded_univ_char`, `lem21_bounded_univ_prefix_char`, and
     `lem21_bounded_univ_witness_bound`, together with an explicit `3`-state refutation of the
     published NFA-universality wording (`lem21_published_nfa_refutation`).
5. **Unary `coNP` and Binary `coNP^NP` Complexity Certificates (`Theorem 22`):**
   - Explicit two-branch unary-encoding certificate (`thm22_unary_bounded_univ_cert`) using
     `dpAcceptsUnary` and `lassoAcceptsFast`, and binary-encoding certificate
     (`thm22_binary_bounded_univ_sigma2_cert`) using `visitOCN` and `verifyLinearFormCert`.
-/

set_option autoImplicit false

namespace PNP.AlmagorBHT20UnaryBoundedUnivCore

open PNP.Almagor24CounterNetDimensionCore
open PNP.AlmagorBHT20ParamOCNCore hiding ite_eq_left ite_eq_right
open PNP.AlmagorBHT20UnaryLinearFormsCore
open PNP.AlmagorBHT20UnaryUnivCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Stable States and Bounded Zero Cycles (Definition 16 and Lemma 17) -/

/-- **Definition 16 (Almagor, Boker, Hofman, and Totzke 2020):**
A state `q` is *stable* if either (1) `q` is at the nadir of a simple zero cycle (`IsGoodCycle`
with `pathEffect = 0`), or (2) `q` is at the nadir of a simple strictly positive cycle and also
admits some (not necessarily simple) negative cycle. -/
def IsStableState {alpha Q : Type} [Finite alpha] [Finite Q]
    (A : CounterNet alpha Q 1) (q : Q) : Prop :=
  (Exists fun zeta => IsGoodCycle A q zeta /\ pathEffect zeta = 0) \/
  ((Exists fun eta => IsGoodCycle A q eta /\ 0 < pathEffect eta) /\
   (Exists fun chi => ValidPath A q chi q /\ pathEffect chi < 0))

/-- Every stable state is a pump state (it admits a simple good cycle). -/
theorem isStableState_imp_isPumpState {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {q : Q} (hs : IsStableState A q) :
    IsPumpState A q := by
  cases hs with
  | inl h0 =>
    cases h0 with | intro zeta hz => exact Exists.intro zeta hz.1
  | inr hpos =>
    cases hpos.1 with | intro eta he => exact Exists.intro eta he.1

/-- The stable-state unary language `S = \bigcup_{r in Stable} L(s0, c0)^r`. -/
def StableLangFrom {Q : Type} [Finite Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 n : Nat) : Prop :=
  Exists fun r => IsStableState A r /\ UnaryLangVia A s0 c0 r n

/-- Every length in `StableLangFrom A s0 c0` lies in `PumpLangFrom A s0 c0`. -/
theorem stableLangFrom_sub_pumpLangFrom {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 n : Nat}
    (h : StableLangFrom A s0 c0 n) : PumpLangFrom A s0 c0 n := by
  cases h with | intro r hr =>
    exact Exists.intro r (And.intro (isStableState_imp_isPumpState hr.1) hr.2)

/-- Every length in `StableLangFrom A s0 c0` lies in `UnaryLangFrom A s0 c0`. -/
theorem stableLangFrom_sub_unaryLangFrom {Q : Type} [Finite Q]
    {A : CounterNet Unit Q 1} {s0 : Q} {c0 n : Nat}
    (h : StableLangFrom A s0 c0 n) : UnaryLangFrom A s0 c0 n :=
  pumpLangFrom_sub_unaryLangFrom (stableLangFrom_sub_pumpLangFrom h)

/-- Every valid path between `a` and `b` shortens to a simple valid path of length `< |Q|`. -/
theorem exists_simple_path_of_validPath {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} :
    forall (n : Nat) {a b : Q} {pi : List (OCNEdge alpha Q)},
      pi.length = n -> ValidPath A a pi b ->
      Exists fun tau => ValidPath A a tau b /\ (pathVerts a tau).Nodup /\ tau.length < Fintype.card Q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b pi hlen hv
    by_cases hnd : (pathVerts a pi).Nodup
    . have hcard := hnd.length_le_card
      rw [pathVerts_length] at hcard
      exact Exists.intro pi (And.intro hv (And.intro hnd (by omega)))
    . cases exists_simple_cycle_of_not_nodup hv hnd with | intro x hx =>
        cases hx with | intro pre hpre =>
          cases hpre with | intro cyc hcyc =>
            cases hcyc with | intro suf hsuf =>
              have hlt : (pre ++ suf).length < n := by
                have h1 : pi.length = pre.length + cyc.length + suf.length := by
                  rw [hsuf.1, List.length_append, List.length_append]
                have hpos := hsuf.2.2.1.2.1
                simp only [List.length_append]
                omega
              exact ih (pre ++ suf).length hlt rfl (validPath_append hsuf.2.1 hsuf.2.2.2)

/-- Every negative cycle at `q` contains a simple negative cycle at some mutually reachable state `x`. -/
private theorem exists_simple_neg_cycle_in_neg_cycle {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} :
    forall (n : Nat) {q : Q} {chi : List (OCNEdge alpha Q)},
      chi.length = n -> ValidPath A q chi q -> pathEffect chi < 0 ->
      Exists fun x => Exists fun pre => Exists fun cyc => Exists fun suf =>
        ValidPath A q pre x /\ IsSimpleCycle A x cyc /\ pathEffect cyc < 0 /\ ValidPath A x suf q := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro q chi hlen hv hneg
    have hpos : 0 < chi.length := by
      cases chi with
      | nil => simp [pathEffect] at hneg
      | cons _ _ => exact Nat.zero_lt_succ _
    cases exists_simple_cycle_in_cycle chi.length rfl hv hpos with | intro x hx =>
      cases hx with | intro pre hpre =>
        cases hpre with | intro cyc hcyc =>
          cases hcyc with | intro suf hsuf =>
            by_cases hcneg : pathEffect cyc < 0
            . exact Exists.intro x (Exists.intro pre (Exists.intro cyc (Exists.intro suf
                (And.intro hsuf.2.1 (And.intro hsuf.2.2.1 (And.intro hcneg hsuf.2.2.2))))))
            . have heff : pathEffect (pre ++ suf) < 0 := by
                have h1 : pathEffect chi = pathEffect pre + pathEffect cyc + pathEffect suf := by
                  rw [hsuf.1, pathEffect_append, pathEffect_append]
                rw [pathEffect_append]
                omega
              have hlt : (pre ++ suf).length < n := by
                have h1 : chi.length = pre.length + cyc.length + suf.length := by
                  rw [hsuf.1, List.length_append, List.length_append]
                have hcp := hsuf.2.2.1.2.1
                simp only [List.length_append]
                omega
              exact ih (pre ++ suf).length hlt rfl (validPath_append hsuf.2.1 hsuf.2.2.2) heff

/-- Repaired polynomial bound `B_5(|Q|, M) = 4 * |Q|^3 * M^2 + 4 * |Q|^2 * M + |Q|` for Lemma 17,
bounding both the length and the depth of a zero-effect cycle at any stable state. -/
def boundB5 (nQ M : Nat) : Nat :=
  4 * nQ ^ 3 * M ^ 2 + 4 * nQ ^ 2 * M + nQ

/-- **Lemma 17 (Almagor, Boker, Hofman, and Totzke 2020 -- repaired `O(|Q|^3 * ||delta||^2)` bound):**
Every stable state `q` admits a nonempty zero-effect cycle `zeta` of length and depth at most
`boundB5 |Q| (maxAbsEffect A)`, which either has depth `0` (nadir of a simple zero cycle) or is
accompanied by a simple strictly positive good cycle on `q`. -/
theorem lem17_stable_zero_cycle {alpha Q : Type} [Finite alpha] [Fintype Q]
    (A : CounterNet alpha Q 1) {q : Q} (hstable : IsStableState A q) :
    Exists fun zeta =>
      ValidPath A q zeta q /\
      0 < zeta.length /\
      pathEffect zeta = 0 /\
      zeta.length <= boundB5 (Fintype.card Q) (maxAbsEffect A) /\
      pathDepth zeta <= boundB5 (Fintype.card Q) (maxAbsEffect A) /\
      (minPrefixEffect zeta = 0 \/ Exists fun eta => IsGoodCycle A q eta /\ 0 < pathEffect eta) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  cases hstable with
  | inl hzero =>
    cases hzero with | intro zeta hz =>
      have hlen : zeta.length <= nQ := isSimpleCycle_length_le hz.1.1
      have hdep : pathDepth zeta = 0 := by simp [pathDepth, hz.1.2.2]
      refine Exists.intro zeta (And.intro hz.1.1.1 (And.intro hz.1.1.2.1 (And.intro hz.2
        (And.intro ?_ (And.intro ?_ (Or.inl hz.1.2.2))))))
      . simp only [boundB5]; dsimp only [nQ] at hlen; omega
      . rw [hdep]; exact Nat.zero_le _
  | inr hpair =>
    cases hpair.1 with | intro eta heta =>
      cases hpair.2 with | intro chi0 hchi0 =>
        have hQpos : 1 <= nQ := Fintype.card_pos_iff.mpr (Nonempty.intro q)
        have hetaLen : eta.length <= nQ := isSimpleCycle_length_le heta.1.1
        have hetaBd := validPath_effect_bounds heta.1.1.1
        have hMpos : 1 <= M := by
          have h1 := hetaBd.2.2.2
          have h2 := heta.2
          by_cases hM0 : M = 0
          . dsimp only [M] at hM0
            rw [hM0, Nat.mul_zero] at h1
            omega
          . omega
        cases exists_simple_neg_cycle_in_neg_cycle chi0.length rfl hchi0.1 hchi0.2 with
        | intro x hx => cases hx with | intro pre hpre => cases hpre with | intro gamma hgam =>
          cases hgam with | intro suf hsuf =>
            cases exists_simple_path_of_validPath pre.length rfl hsuf.1 with | intro tau1 ht1 =>
              cases exists_simple_path_of_validPath suf.length rfl hsuf.2.2.2 with | intro tau2 ht2 =>
                have hgamLen : gamma.length <= nQ := isSimpleCycle_length_le hsuf.2.1
                have hgamPos : 0 < gamma.length := hsuf.2.1.2.1
                have hgamNeg : pathEffect gamma < 0 := hsuf.2.2.1
                have hgamBd := validPath_effect_bounds hsuf.2.1.1
                have ht12Valid : ValidPath A q (tau1 ++ tau2) q := validPath_append ht1.1 ht2.1
                have ht12Bd := validPath_effect_bounds ht12Valid
                have ht12Len : (tau1 ++ tau2).length <= 2 * (nQ - 1) := by
                  simp only [List.length_append]
                  have h1 := ht1.2.2; have h2 := ht2.2.2
                  dsimp only [nQ]; omega
                let s : Nat := (pathEffect (tau1 ++ tau2)).toNat + 1
                have hsPos : 1 <= s := by simp only [s]; omega
                have hsLe : s <= 2 * nQ * M := by
                  have h1 : pathEffect (tau1 ++ tau2) <= (((tau1 ++ tau2).length * M : Nat) : Int) :=
                    ht12Bd.2.2.2
                  have h2 : (tau1 ++ tau2).length * M <= 2 * (nQ - 1) * M :=
                    Nat.mul_le_mul_right M ht12Len
                  have h3 : 2 * (nQ - 1) * M + 2 * M = 2 * nQ * M := by
                    have hsub : 2 * (nQ - 1) + 2 = 2 * nQ := by omega
                    rw [<- Nat.add_mul, hsub]
                  have hto : (pathEffect (tau1 ++ tau2)).toNat <= 2 * (nQ - 1) * M := by omega
                  simp only [s]; omega
                let chi := tau1 ++ repeatPath s gamma ++ tau2
                have hchiValid : ValidPath A q chi q :=
                  validPath_append (validPath_append ht1.1 (validPath_repeatPath hsuf.2.1.1 s)) ht2.1
                have hchiEffEq : pathEffect chi = pathEffect (tau1 ++ tau2) + (s : Int) * pathEffect gamma := by
                  simp only [chi, pathEffect_append, repeatPath_effect]; omega
                have hchiNeg : pathEffect chi < 0 := by
                  have hmul : (s : Int) * pathEffect gamma <= -(s : Int) := by
                    have h1 : (s : Int) * pathEffect gamma <= (s : Int) * (-1) :=
                      Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg s)
                    omega
                  have hsGe : pathEffect (tau1 ++ tau2) + 1 <= (s : Int) := by
                    simp only [s]; omega
                  omega
                have hchiLenLe : chi.length <= 2 * nQ ^ 2 * M + 2 * nQ := by
                  have h1 : chi.length = (tau1 ++ tau2).length + s * gamma.length := by
                    simp only [chi, List.length_append, repeatPath_length]; omega
                  have h2 : s * gamma.length <= (2 * nQ * M) * nQ :=
                    Nat.mul_le_mul hsLe hgamLen
                  have h3 : (2 * nQ * M) * nQ = 2 * nQ ^ 2 * M := by
                    have hsq : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
                    rw [hsq, Nat.mul_right_comm, Nat.mul_assoc 2 nQ nQ]
                  omega
                let a : Nat := (-pathEffect chi).toNat
                let b : Nat := (pathEffect eta).toNat
                have haPos : 1 <= a := by simp only [a]; omega
                have hbPos : 1 <= b := by simp only [b]; have := heta.2; omega
                have haCast : (a : Int) = -pathEffect chi := by simp only [a]; omega
                have hbCast : (b : Int) = pathEffect eta := by simp only [b]; have := heta.2; omega
                have hbLe : b <= nQ * M := by
                  have h1 : pathEffect eta <= ((eta.length * M : Nat) : Int) := hetaBd.2.2.2
                  have h2 : eta.length * M <= nQ * M := Nat.mul_le_mul_right M hetaLen
                  omega
                have haLe : a <= 2 * nQ ^ 2 * M ^ 2 + 2 * nQ * M := by
                  have hnegT : -pathEffect (tau1 ++ tau2) <= ((2 * nQ * M : Nat) : Int) := by
                    have h1 : -(((tau1 ++ tau2).length * M : Nat) : Int) <= pathEffect (tau1 ++ tau2) :=
                      ht12Bd.2.2.1
                    have h2 : (tau1 ++ tau2).length * M <= 2 * nQ * M :=
                      Nat.mul_le_mul_right M (by omega)
                    omega
                  have hnegG : -pathEffect gamma <= ((nQ * M : Nat) : Int) := by
                    have h1 : -((gamma.length * M : Nat) : Int) <= pathEffect gamma := hgamBd.2.2.1
                    have h2 : gamma.length * M <= nQ * M := Nat.mul_le_mul_right M hgamLen
                    omega
                  have hmulG : (s : Int) * (-pathEffect gamma) <=
                      ((2 * nQ * M : Nat) : Int) * ((nQ * M : Nat) : Int) :=
                    Int.mul_le_mul (by omega) hnegG (by omega) (Int.natCast_nonneg _)
                  have hcastProd : (2 * nQ * M) * (nQ * M) = 2 * nQ ^ 2 * M ^ 2 := by
                    have hsqQ : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
                    have hsqM : M ^ 2 = M * M := by simp [Nat.pow_succ]
                    calc
                      (2 * nQ * M) * (nQ * M) = ((2 * nQ) * nQ) * (M * M) := by
                        rw [Nat.mul_assoc (2 * nQ), Nat.mul_left_comm M nQ M, <- Nat.mul_assoc (2 * nQ)]
                      _ = 2 * (nQ * nQ) * (M * M) := by rw [Nat.mul_assoc 2 nQ nQ]
                      _ = 2 * nQ ^ 2 * M ^ 2 := by rw [<- hsqQ, <- hsqM]
                  have hnegChi : -pathEffect chi =
                      -pathEffect (tau1 ++ tau2) + (s : Int) * (-pathEffect gamma) := by
                    rw [hchiEffEq, Int.mul_neg]; omega
                  have hmulCast : ((2 * nQ * M : Nat) : Int) * ((nQ * M : Nat) : Int) =
                      ((2 * nQ ^ 2 * M ^ 2 : Nat) : Int) := by
                    rw [<- Nat.cast_mul, hcastProd]
                  omega
                let zeta := repeatPath a eta ++ repeatPath b chi
                have hzetaValid : ValidPath A q zeta q :=
                  validPath_append (validPath_repeatPath heta.1.1.1 a) (validPath_repeatPath hchiValid b)
                have hzetaPos : 0 < zeta.length := by
                  simp only [zeta, List.length_append, repeatPath_length]
                  have h1 : 1 <= a * eta.length := Nat.mul_pos haPos heta.1.1.2.1
                  omega
                have hzetaEff : pathEffect zeta = 0 := by
                  simp only [zeta, pathEffect_append, repeatPath_effect, haCast, hbCast]
                  rw [Int.neg_mul, Int.mul_comm]
                  omega
                have hzetaLen : zeta.length <= boundB5 nQ M := by
                  simp only [zeta, List.length_append, repeatPath_length]
                  have h1 : a * eta.length <= (2 * nQ ^ 2 * M ^ 2 + 2 * nQ * M) * nQ :=
                    Nat.mul_le_mul haLe hetaLen
                  have h1eq : (2 * nQ ^ 2 * M ^ 2 + 2 * nQ * M) * nQ =
                      2 * nQ ^ 3 * M ^ 2 + 2 * nQ ^ 2 * M := by
                    have hq3 : nQ ^ 3 = nQ ^ 2 * nQ := by simp [Nat.pow_succ]
                    have hq2 : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
                    rw [Nat.add_mul, Nat.mul_right_comm (2 * nQ ^ 2), Nat.mul_assoc 2 (nQ ^ 2),
                      <- hq3, Nat.mul_right_comm (2 * nQ), Nat.mul_assoc 2 nQ, <- hq2]
                  have h2 : b * chi.length <= (nQ * M) * (2 * nQ ^ 2 * M + 2 * nQ) :=
                    Nat.mul_le_mul hbLe hchiLenLe
                  have h2eq : (nQ * M) * (2 * nQ ^ 2 * M + 2 * nQ) =
                      2 * nQ ^ 3 * M ^ 2 + 2 * nQ ^ 2 * M := by
                    have hq3 : nQ ^ 3 = nQ ^ 2 * nQ := by simp [Nat.pow_succ]
                    have hq2 : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
                    have hm2 : M ^ 2 = M * M := by simp [Nat.pow_succ]
                    rw [Nat.mul_add]
                    have ha1 : (nQ * M) * (2 * nQ ^ 2 * M) = 2 * nQ ^ 3 * M ^ 2 := by
                      calc
                        (nQ * M) * (2 * nQ ^ 2 * M) = (nQ * (2 * nQ ^ 2)) * (M * M) := by
                          rw [Nat.mul_assoc nQ, Nat.mul_left_comm M (2 * nQ ^ 2) M, <- Nat.mul_assoc nQ]
                        _ = (2 * (nQ ^ 2 * nQ)) * (M * M) := by
                          rw [Nat.mul_left_comm nQ 2 (nQ ^ 2), Nat.mul_comm nQ (nQ ^ 2)]
                        _ = 2 * nQ ^ 3 * M ^ 2 := by rw [<- hq3, <- hm2]
                    have ha2 : (nQ * M) * (2 * nQ) = 2 * nQ ^ 2 * M := by
                      calc
                        (nQ * M) * (2 * nQ) = (nQ * (2 * nQ)) * M := by
                          rw [Nat.mul_right_comm nQ M (2 * nQ)]
                        _ = (2 * (nQ * nQ)) * M := by rw [Nat.mul_left_comm nQ 2 nQ]
                        _ = 2 * nQ ^ 2 * M := by rw [<- hq2]
                    rw [ha1, ha2]
                  have h4_3 : 4 * nQ ^ 3 * M ^ 2 = 2 * nQ ^ 3 * M ^ 2 + 2 * nQ ^ 3 * M ^ 2 := by
                    rw [Nat.mul_assoc 4, Nat.mul_assoc 2]; omega
                  have h4_2 : 4 * nQ ^ 2 * M = 2 * nQ ^ 2 * M + 2 * nQ ^ 2 * M := by
                    rw [Nat.mul_assoc 4, Nat.mul_assoc 2]; omega
                  simp only [boundB5]
                  omega
                have hzetaDep : pathDepth zeta <= boundB5 nQ M := by
                  have hrepEtaMin : minPrefixEffect (repeatPath a eta) = 0 :=
                    repeatPath_minPrefixEffect_good heta.1.2.1 heta.1.2.2 a
                  have hrepEtaEff : pathEffect (repeatPath a eta) = -((b : Int) * pathEffect chi) := by
                    rw [repeatPath_effect, haCast, hbCast, Int.neg_mul, Int.mul_comm]
                  have hrepChiMin : minPrefixEffect (repeatPath b chi) =
                      ((b - 1 : Nat) : Int) * pathEffect chi + minPrefixEffect chi :=
                    repeatPath_minPrefixEffect_neg hchiNeg b hbPos
                  have hsumEq : pathEffect (repeatPath a eta) + minPrefixEffect (repeatPath b chi) =
                      minPrefixEffect chi - pathEffect chi := by
                    rw [hrepEtaEff, hrepChiMin]
                    have hsub : ((b - 1 : Nat) : Int) = (b : Int) - 1 := by omega
                    rw [hsub, Int.sub_mul, Int.one_mul]
                    omega
                  have hchiBd := validPath_effect_bounds hchiValid
                  have hminZeta : -((chi.length * M : Nat) : Int) <= minPrefixEffect zeta := by
                    simp only [zeta, minPrefixEffect_append, hrepEtaMin, hsumEq]
                    have h1 : -((chi.length * M : Nat) : Int) <= minPrefixEffect chi := hchiBd.1
                    omega
                  have hdepLe : pathDepth zeta <= chi.length * M := by
                    have h1 := neg_pathDepth_eq_minPrefixEffect zeta
                    omega
                  have hmulLe : chi.length * M <= (2 * nQ ^ 2 * M + 2 * nQ) * M :=
                    Nat.mul_le_mul_right M hchiLenLe
                  have hmulEq : (2 * nQ ^ 2 * M + 2 * nQ) * M = 2 * nQ ^ 2 * M ^ 2 + 2 * nQ * M := by
                    have hm2 : M ^ 2 = M * M := by simp [Nat.pow_succ]
                    rw [Nat.add_mul, Nat.mul_assoc (2 * nQ ^ 2), <- hm2]
                  have hq2Le3 : 2 * nQ ^ 2 * M ^ 2 <= 4 * nQ ^ 3 * M ^ 2 := by
                    have hq3 : nQ ^ 3 = nQ ^ 2 * nQ := by simp [Nat.pow_succ]
                    have hle1 : nQ ^ 2 * M ^ 2 <= nQ ^ 3 * M ^ 2 := by
                      rw [hq3]
                      exact Nat.mul_le_mul_right (M ^ 2) (Nat.le_mul_of_pos_right (nQ ^ 2) hQpos)
                    rw [Nat.mul_assoc 2, Nat.mul_assoc 4]; omega
                  have hq1Le2 : 2 * nQ * M <= 4 * nQ ^ 2 * M := by
                    have hq2 : nQ ^ 2 = nQ * nQ := by simp [Nat.pow_succ]
                    have hle1 : nQ * M <= nQ ^ 2 * M := by
                      rw [hq2]
                      exact Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right nQ hQpos)
                    rw [Nat.mul_assoc 2, Nat.mul_assoc 4]; omega
                  simp only [boundB5]
                  omega
                exact Exists.intro zeta (And.intro hzetaValid (And.intro hzetaPos (And.intro hzetaEff
                  (And.intro hzetaLen (And.intro hzetaDep (Or.inr (Exists.intro eta heta)))))))

/-- Concrete `3`-state, `||delta|| = 10` one-counter net refuting the published `4 * |Q|^2 * ||delta||`
bound in the proof of Lemma 17. -/
private def refB5OCN : CounterNet Unit (Fin 3) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide)}
  trans :=
    {(Fin.mk 0 (by decide), (), eff1 10, Fin.mk 0 (by decide)),
     (Fin.mk 0 (by decide), (), eff1 10, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 10, Fin.mk 0 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 (-10), Fin.mk 2 (by decide)),
     (Fin.mk 2 (by decide), (), eff1 (-10), Fin.mk 1 (by decide))}

/-- **Lemma 17 Published `4 * |Q|^2 * ||delta||` Refutation Witness (`|Q| = 3, ||delta|| = 10`):**
In `refB5OCN`, state `0` is stable via the simple positive cycle `eta = [0 -> 0 (+10)]`, simple
bridge paths `tau1 = [0 -> 1 (+10)]` and `tau2 = [1 -> 0 (+10)]`, and simple negative cycle
`gamma = [1 -> 2 (-10), 2 -> 1 (-10)]`. Following the paper's construction
`s = effect(tau1 ++ tau2) + 1 = 21`, `chi = tau1 ++ gamma^21 ++ tau2` (length `44`, effect `-400`),
and `zeta = eta^400 ++ chi^10` yields a valid zero cycle of length `840 > 360 = 4 * |Q|^2 * ||delta||`,
strictly within the repaired bound `boundB5 3 10`. -/
theorem lem17_published_B5_refutation :
    let q0 : Fin 3 := Fin.mk 0 (by decide)
    let q1 : Fin 3 := Fin.mk 1 (by decide)
    let q2 : Fin 3 := Fin.mk 2 (by decide)
    let e00 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 10, dst := q0 }
    let e01 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 10, dst := q1 }
    let e10 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 10, dst := q0 }
    let e12 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := -10, dst := q2 }
    let e21 : OCNEdge Unit (Fin 3) := { src := q2, sym := (), eff := -10, dst := q1 }
    let eta := [e00]
    let chi := [e01] ++ repeatPath 21 [e12, e21] ++ [e10]
    let zeta := repeatPath 400 eta ++ repeatPath 10 chi
    Fintype.card (Fin 3) = 3 /\
    maxAbsEffect refB5OCN = 10 /\
    IsStableState refB5OCN q0 /\
    ValidPath refB5OCN q0 zeta q0 /\
    pathEffect zeta = 0 /\
    zeta.length = 840 /\
    4 * Fintype.card (Fin 3) ^ 2 * maxAbsEffect refB5OCN = 360 /\
    4 * Fintype.card (Fin 3) ^ 2 * maxAbsEffect refB5OCN < zeta.length /\
    zeta.length <= boundB5 (Fintype.card (Fin 3)) (maxAbsEffect refB5OCN) := by
  let q0 : Fin 3 := Fin.mk 0 (by decide)
  let q1 : Fin 3 := Fin.mk 1 (by decide)
  let q2 : Fin 3 := Fin.mk 2 (by decide)
  let e00 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 10, dst := q0 }
  let e01 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 10, dst := q1 }
  let e10 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 10, dst := q0 }
  let e12 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := -10, dst := q2 }
  let e21 : OCNEdge Unit (Fin 3) := { src := q2, sym := (), eff := -10, dst := q1 }
  have h00 : HasEdge refB5OCN e00 := by simp [HasEdge, refB5OCN, e00, q0]
  have h01 : HasEdge refB5OCN e01 := by simp [HasEdge, refB5OCN, e01, q0, q1]
  have h10 : HasEdge refB5OCN e10 := by simp [HasEdge, refB5OCN, e10, q0, q1]
  have h12 : HasEdge refB5OCN e12 := by simp [HasEdge, refB5OCN, e12, q1, q2]
  have h21 : HasEdge refB5OCN e21 := by simp [HasEdge, refB5OCN, e21, q1, q2]
  have hvEta : ValidPath refB5OCN q0 [e00] q0 := ValidPath.cons rfl rfl h00 (ValidPath.nil q0)
  have hvGam : ValidPath refB5OCN q1 [e12, e21] q1 :=
    ValidPath.cons rfl rfl h12 (ValidPath.cons rfl rfl h21 (ValidPath.nil q1))
  have hv01 : ValidPath refB5OCN q0 [e01] q1 := ValidPath.cons rfl rfl h01 (ValidPath.nil q1)
  have hv10 : ValidPath refB5OCN q1 [e10] q0 := ValidPath.cons rfl rfl h10 (ValidPath.nil q0)
  have hvChi : ValidPath refB5OCN q0 ([e01] ++ repeatPath 21 [e12, e21] ++ [e10]) q0 :=
    validPath_append (validPath_append hv01 (validPath_repeatPath hvGam 21)) hv10
  have heffChi : pathEffect ([e01] ++ repeatPath 21 [e12, e21] ++ [e10]) = -400 := by
    simp only [pathEffect_append, repeatPath_effect]
    decide
  have hvZeta : ValidPath refB5OCN q0
      (repeatPath 400 [e00] ++ repeatPath 10 ([e01] ++ repeatPath 21 [e12, e21] ++ [e10])) q0 :=
    validPath_append (validPath_repeatPath hvEta 400) (validPath_repeatPath hvChi 10)
  have heffZeta : pathEffect
      (repeatPath 400 [e00] ++ repeatPath 10 ([e01] ++ repeatPath 21 [e12, e21] ++ [e10])) = 0 := by
    rw [pathEffect_append, repeatPath_effect, repeatPath_effect, heffChi]
    decide
  have hlenZeta : (repeatPath 400 [e00] ++
      repeatPath 10 ([e01] ++ repeatPath 21 [e12, e21] ++ [e10])).length = 840 := by
    simp only [List.length_append, repeatPath_length, List.length_cons, List.length_nil]
  have hM : maxAbsEffect refB5OCN = 10 := by
    simp only [maxAbsEffect, refB5OCN]
    decide
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have hgoodEta : IsGoodCycle refB5OCN q0 [e00] := by
    refine And.intro (And.intro hvEta (And.intro (by decide) ?_)) (And.intro (by decide) (by decide))
    simp [pathVerts]
  have hstab : IsStableState refB5OCN q0 := by
    right
    refine And.intro (Exists.intro [e00] (And.intro hgoodEta (by decide))) ?_
    exact Exists.intro ([e01] ++ repeatPath 21 [e12, e21] ++ [e10]) (And.intro hvChi (by omega))
  dsimp only
  refine And.intro hcard (And.intro hM (And.intro hstab (And.intro hvZeta (And.intro heffZeta
    (And.intro hlenZeta (And.intro ?_ (And.intro ?_ ?_)))))))
  . rw [hcard, hM]; rfl
  . rw [hcard, hM, hlenZeta]; omega
  . rw [hcard, hM, hlenZeta]; simp only [boundB5]; omega

/-! ## Section 2: Stable-State Linear Forms and Counter Ceiling (Lemma 18 and Theorem 19) -/

/-- Negative-drop capacity bound `D_max^S(|Q|, M)` covering clamped prefix and suffix linear forms
modulo a stable zero cycle of length at most `boundB5 |Q| M`. -/
def dMaxStableBound (nQ M : Nat) : Nat :=
  2 * (boundB5 nQ M + 1) * (nQ ^ 3 + 3 * nQ ^ 2) * M

/-- Explicit polynomial length bound `B_6(|Q|, M)` on the prefix `eta1` and suffix `eta2` in
Lemma 18 for any stable state `r`. -/
def boundB6 (nQ M : Nat) : Nat :=
  2 * (dMaxStableBound nQ M + boundB5 nQ M + 1) * (nQ ^ 3 + 3 * nQ ^ 2) +
    boundB5 nQ M * boundB5 nQ M * nQ

/-- Clamps a single linear-form block's exponent modulo `L` with positive-cycle threshold `K`. -/
private def clampBlockS {alpha Q : Type} (L K : Nat) (b : LinearCycleSeg alpha Q) :
    LinearCycleSeg alpha Q :=
  let newExp :=
    if pathEffect b.cycle <= 0 then
      b.exp % L
    else if b.exp <= K then
      b.exp
    else
      K + (b.exp - K) % L
  { pivot := b.pivot, cycle := b.cycle, exp := newExp, tail := b.tail }

/-- Number of copies of a length-`L` cycle transferred out of a single clamped block. -/
private def transferCountS {alpha Q : Type} (L K : Nat) (b : LinearCycleSeg alpha Q) : Nat :=
  let q :=
    if pathEffect b.cycle <= 0 then
      b.exp / L
    else if b.exp <= K then
      0
    else
      (b.exp - K) / L
  q * b.cycle.length

/-- Clamps all blocks in a linear form modulo `L` with positive-cycle threshold `K`. -/
private def clampBlocksS {alpha Q : Type} (L K : Nat)
    (bs : List (LinearCycleSeg alpha Q)) : List (LinearCycleSeg alpha Q) :=
  bs.map (clampBlockS L K)

/-- Total length-`L` cycle copies transferred out of a list of linear-form blocks. -/
private def totalTransferS {alpha Q : Type} (L K : Nat)
    (bs : List (LinearCycleSeg alpha Q)) : Nat :=
  (bs.map (transferCountS L K)).sum

/-- Total non-positive-cycle and connector edges in a list of blocks. -/
private def negEdgeCountS {alpha Q : Type} (bs : List (LinearCycleSeg alpha Q)) : Nat :=
  (bs.map (fun b => (if pathEffect b.cycle <= 0 then b.exp * b.cycle.length else 0) + b.tail.length)).sum

private theorem clampBlockS_length_transfer {alpha Q : Type} (L K : Nat)
    (b : LinearCycleSeg alpha Q) :
    (clampBlockS L K b).exp * b.cycle.length + transferCountS L K b * L = b.exp * b.cycle.length := by
  simp only [clampBlockS, transferCountS]
  by_cases hnp : pathEffect b.cycle <= 0
  . rw [ite_eq_left hnp, ite_eq_left hnp]
    have hdiv : L * (b.exp / L) + b.exp % L = b.exp := Nat.div_add_mod b.exp L
    have h1 : b.exp / L * b.cycle.length * L = (L * (b.exp / L)) * b.cycle.length := by
      rw [Nat.mul_right_comm, Nat.mul_comm (b.exp / L) L]
    rw [h1, <- Nat.add_mul, Nat.add_comm (b.exp % L), hdiv]
  . rw [ite_eq_right hnp, ite_eq_right hnp]
    by_cases hle : b.exp <= K
    . rw [ite_eq_left hle, ite_eq_left hle]; simp
    . rw [ite_eq_right hle, ite_eq_right hle]
      have hdiv : L * ((b.exp - K) / L) + (b.exp - K) % L = b.exp - K := Nat.div_add_mod (b.exp - K) L
      have h1 : (b.exp - K) / L * b.cycle.length * L = (L * ((b.exp - K) / L)) * b.cycle.length := by
        rw [Nat.mul_right_comm, Nat.mul_comm ((b.exp - K) / L) L]
      have h2 : K + (b.exp - K) % L + L * ((b.exp - K) / L) = b.exp := by omega
      rw [h1, <- Nat.add_mul, h2]

private theorem clampBlockS_exp_lt {alpha Q : Type} (L K : Nat) (hL : 0 < L)
    (b : LinearCycleSeg alpha Q) :
    (clampBlockS L K b).exp < K + L /\
    (pathEffect b.cycle <= 0 -> (clampBlockS L K b).exp < L) := by
  simp only [clampBlockS]
  by_cases hnp : pathEffect b.cycle <= 0
  . rw [ite_eq_left hnp]
    have hm := Nat.mod_lt b.exp hL
    exact And.intro (by omega) (fun _ => hm)
  . rw [ite_eq_right hnp]
    refine And.intro ?_ (fun h => absurd h hnp)
    by_cases hle : b.exp <= K
    . rw [ite_eq_left hle]; omega
    . rw [ite_eq_right hle]
      have hm := Nat.mod_lt (b.exp - K) hL
      omega

private theorem clampBlocksS_valid {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {L K : Nat} {cur target : Q}
    {bs : List (LinearCycleSeg alpha Q)}
    (hv : LinearCycleSeg.IsValidList A cur bs target) :
    LinearCycleSeg.IsValidList A cur (clampBlocksS L K bs) target := by
  induction bs generalizing cur with
  | nil => exact hv
  | cons b rest ih =>
    simp only [clampBlocksS, List.map_cons, LinearCycleSeg.IsValidList]
    simp only [LinearCycleSeg.IsValidList] at hv
    simp only [clampBlockS]
    cases hv.2.2.2 with | intro next hn =>
      exact And.intro hv.1 (And.intro hv.2.1 (And.intro hv.2.2.1
        (Exists.intro next (And.intro hn.1 (ih hn.2)))))

private theorem clampBlocksS_length_transfer {alpha Q : Type} (L K : Nat)
    (bs : List (LinearCycleSeg alpha Q)) :
    (LinearCycleSeg.expandList (clampBlocksS L K bs)).length + totalTransferS L K bs * L =
      (LinearCycleSeg.expandList bs).length := by
  induction bs with
  | nil => simp [clampBlocksS, totalTransferS, LinearCycleSeg.expandList]
  | cons b rest ih =>
    dsimp only [clampBlocksS, totalTransferS] at ih
    simp only [clampBlocksS, List.map_cons, totalTransferS, List.sum_cons,
      LinearCycleSeg.expandList, List.length_append, repeatPath_length, Nat.add_mul]
    have hb := clampBlockS_length_transfer L K b
    have hcb : (clampBlockS L K b).cycle = b.cycle := rfl
    have htb : (clampBlockS L K b).tail = b.tail := rfl
    rw [hcb, htb]
    omega

private theorem clampBlocksS_expand_length_le {alpha Q : Type} (L K : Nat) (hL : 0 < L)
    (bs : List (LinearCycleSeg alpha Q)) :
    (LinearCycleSeg.expandList (clampBlocksS L K bs)).length <=
      (K + L + 1) * (LinearCycleSeg.underlyingList bs).length := by
  induction bs with
  | nil => simp [clampBlocksS, LinearCycleSeg.expandList, LinearCycleSeg.underlyingList]
  | cons b rest ih =>
    dsimp only [clampBlocksS] at ih
    simp only [clampBlocksS, List.map_cons, LinearCycleSeg.expandList, LinearCycleSeg.underlyingList,
      List.length_append, repeatPath_length]
    have hlt := (clampBlockS_exp_lt L K hL b).1
    have hcb : (clampBlockS L K b).cycle = b.cycle := rfl
    have htb : (clampBlockS L K b).tail = b.tail := rfl
    rw [hcb, htb]
    have h1 : (clampBlockS L K b).exp * b.cycle.length <= (K + L + 1) * b.cycle.length :=
      Nat.mul_le_mul_right b.cycle.length (by omega)
    have h2 : b.tail.length <= (K + L + 1) * b.tail.length :=
      Nat.le_mul_of_pos_left b.tail.length (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega

private theorem clampBlocksS_negEdgeCount_le {alpha Q : Type} (L K : Nat) (hL : 0 < L)
    (bs : List (LinearCycleSeg alpha Q)) :
    negEdgeCountS (clampBlocksS L K bs) <= (L + 1) * (LinearCycleSeg.underlyingList bs).length := by
  induction bs with
  | nil => simp [clampBlocksS, negEdgeCountS, LinearCycleSeg.underlyingList]
  | cons b rest ih =>
    dsimp only [clampBlocksS, negEdgeCountS] at ih
    simp only [clampBlocksS, List.map_cons, negEdgeCountS, List.sum_cons,
      LinearCycleSeg.underlyingList, List.length_append]
    have hcb : (clampBlockS L K b).cycle = b.cycle := rfl
    have htb : (clampBlockS L K b).tail = b.tail := rfl
    rw [hcb, htb]
    have hcyc : (if pathEffect b.cycle <= 0 then (clampBlockS L K b).exp * b.cycle.length else 0) <=
        (L + 1) * b.cycle.length := by
      by_cases hnp : pathEffect b.cycle <= 0
      . rw [ite_eq_left hnp]
        have hlt := (clampBlockS_exp_lt L K hL b).2 hnp
        exact Nat.mul_le_mul_right b.cycle.length (by omega)
      . rw [ite_eq_right hnp]; exact Nat.zero_le _
    have htail : b.tail.length <= (L + 1) * b.tail.length :=
      Nat.le_mul_of_pos_left b.tail.length (by omega)
    rw [Nat.mul_add, Nat.mul_add]
    omega

private theorem clampBlocksS_exec_two_mode {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {L K : Nat} :
    forall (bs : List (LinearCycleSeg alpha Q)) (cur target : Q) (cOrig cClamp : Int) (remCap : Nat),
      LinearCycleSeg.IsValidList A cur bs target ->
      (forall b, Membership.mem bs b -> IsNadirCycle A b.pivot b.cycle) ->
      (negEdgeCountS (clampBlocksS L K bs) * maxAbsEffect A + remCap <= K) ->
      0 <= cOrig + minPrefixEffect (LinearCycleSeg.expandList bs) ->
      (cOrig <= cClamp \/ ((negEdgeCountS (clampBlocksS L K bs) * maxAbsEffect A + remCap : Nat) : Int) <= cClamp) ->
      0 <= cClamp + minPrefixEffect (LinearCycleSeg.expandList (clampBlocksS L K bs)) /\
      (cOrig + pathEffect (LinearCycleSeg.expandList bs) <=
          cClamp + pathEffect (LinearCycleSeg.expandList (clampBlocksS L K bs)) \/
        (remCap : Int) <= cClamp + pathEffect (LinearCycleSeg.expandList (clampBlocksS L K bs))) := by
  intro bs
  induction bs with
  | nil =>
    intro cur target cOrig cClamp remCap _ _ _ hOrig hMode
    simp only [LinearCycleSeg.expandList, minPrefixEffect, Int.add_zero] at hOrig
    simp only [clampBlocksS, List.map_nil, negEdgeCountS, List.sum_nil, Nat.zero_mul,
      Nat.zero_add] at hMode
    simp only [clampBlocksS, List.map_nil, LinearCycleSeg.expandList, minPrefixEffect, pathEffect,
      Int.add_zero]
    cases hMode with
    | inl hle => exact And.intro (by omega) (Or.inl hle)
    | inr hcap => exact And.intro (by omega) (Or.inr hcap)
  | cons b rest ih =>
    intro cur target cOrig cClamp remCap hv hnadir hK hOrig hMode
    simp only [LinearCycleSeg.IsValidList] at hv
    cases hv.2.2.2 with | intro next hn =>
      have hbNadir : IsNadirCycle A b.pivot b.cycle := hnadir b List.mem_cons_self
      have hrestNadir : forall x, Membership.mem rest x -> IsNadirCycle A x.pivot x.cycle :=
        fun x hx => hnadir x (List.mem_cons_of_mem b hx)
      let b' := clampBlockS L K b
      have hb'c : b'.cycle = b.cycle := rfl
      have hb't : b'.tail = b.tail := rfl
      have htailBd := validPath_effect_bounds hn.1
      have hcycBd := validPath_effect_bounds hv.2.1.1
      let capB := (if pathEffect b.cycle <= 0 then b'.exp * b.cycle.length else 0) + b.tail.length
      have hcapEq : negEdgeCountS (clampBlocksS L K (b :: rest)) =
          capB + negEdgeCountS (clampBlocksS L K rest) := by
        simp only [clampBlocksS, List.map_cons, negEdgeCountS, List.sum_cons, capB, b']
        rfl
      have hKrest : negEdgeCountS (clampBlocksS L K rest) * maxAbsEffect A + remCap <= K := by
        rw [hcapEq, Nat.add_mul] at hK; omega
      simp only [LinearCycleSeg.expandList, minPrefixEffect_append, pathEffect_append] at hOrig
      have hOrigCyc : 0 <= cOrig + minPrefixEffect (repeatPath b.exp b.cycle) := by omega
      have hOrigTail : 0 <= cOrig + pathEffect (repeatPath b.exp b.cycle) + minPrefixEffect b.tail := by omega
      have hOrigRest : 0 <= (cOrig + pathEffect (repeatPath b.exp b.cycle) + pathEffect b.tail) +
          minPrefixEffect (LinearCycleSeg.expandList rest) := by omega
      have hcOrigGe0 : 0 <= cOrig := by
        have := minPrefixEffect_nonpos (repeatPath b.exp b.cycle); omega
      have hstepBounds :
          0 <= cClamp + minPrefixEffect (repeatPath b'.exp b.cycle) /\
          0 <= cClamp + pathEffect (repeatPath b'.exp b.cycle) + minPrefixEffect b.tail /\
          (cOrig + pathEffect (repeatPath b.exp b.cycle) + pathEffect b.tail <=
              cClamp + pathEffect (repeatPath b'.exp b.cycle) + pathEffect b.tail \/
            ((negEdgeCountS (clampBlocksS L K rest) * maxAbsEffect A + remCap : Nat) : Int) <=
              cClamp + pathEffect (repeatPath b'.exp b.cycle) + pathEffect b.tail) := by
        have htailMin : -((b.tail.length * maxAbsEffect A : Nat) : Int) <= minPrefixEffect b.tail := htailBd.1
        have htailEff : -((b.tail.length * maxAbsEffect A : Nat) : Int) <= pathEffect b.tail := htailBd.2.2.1
        have hcycNegBound : forall (e : Nat), pathEffect b.cycle < 0 ->
            minPrefixEffect (repeatPath e b.cycle) = pathEffect (repeatPath e b.cycle) /\
            -((e * b.cycle.length * maxAbsEffect A : Nat) : Int) <= pathEffect (repeatPath e b.cycle) := by
          intro e hneg
          have hmpe : minPrefixEffect b.cycle = pathEffect b.cycle := by
            have h1 := hbNadir.2
            simp only [Int.min_def] at h1
            rw [ite_eq_right (by omega : Not (0 <= pathEffect b.cycle))] at h1; exact h1
          have h1 : minPrefixEffect (repeatPath e b.cycle) = pathEffect (repeatPath e b.cycle) := by
            cases e with
            | zero => rfl
            | succ e' =>
              rw [repeatPath_minPrefixEffect_neg hneg (e' + 1) (Nat.succ_pos _), hmpe,
                repeatPath_effect]
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [Int.add_mul, Int.one_mul]
          have h2 : -((e * b.cycle.length * maxAbsEffect A : Nat) : Int) <=
              pathEffect (repeatPath e b.cycle) := by
            rw [repeatPath_effect]
            have h3 := hcycBd.2.2.1
            have hmul := Int.mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg e)
            have hcast : ((e * b.cycle.length * maxAbsEffect A : Nat) : Int) =
                (e : Int) * ((b.cycle.length * maxAbsEffect A : Nat) : Int) := by
              rw [Nat.mul_assoc, Nat.cast_mul]
            rw [Int.mul_neg] at hmul
            omega
          exact And.intro h1 h2
        have hcycGood : 0 <= pathEffect b.cycle ->
            forall (e : Nat), minPrefixEffect (repeatPath e b.cycle) = 0 /\
              0 <= pathEffect (repeatPath e b.cycle) := by
          intro hnn e
          have hgd := hv.2.2.1 hnn
          exact And.intro (repeatPath_minPrefixEffect_good hnn hgd.2.2 e)
            (by rw [repeatPath_effect]; exact Int.mul_nonneg (Int.natCast_nonneg e) hnn)
        cases hMode with
        | inr hcap =>
          rw [hcapEq, Nat.add_mul, Nat.add_assoc, Nat.cast_add] at hcap
          have hcapBMul : ((capB * maxAbsEffect A : Nat) : Int) =
              (((if pathEffect b.cycle <= 0 then b'.exp * b.cycle.length else 0) * maxAbsEffect A : Nat) : Int) +
              ((b.tail.length * maxAbsEffect A : Nat) : Int) := by
            simp only [capB, Nat.add_mul, Nat.cast_add]
          by_cases hnn : 0 <= pathEffect b.cycle
          . have hg := hcycGood hnn b'.exp
            refine And.intro (by omega) (And.intro (by omega) (Or.inr (by omega)))
          . have hneg : pathEffect b.cycle < 0 := by omega
            have hnp : pathEffect b.cycle <= 0 := by omega
            rw [ite_eq_left hnp] at hcapBMul
            have hnb := hcycNegBound b'.exp hneg
            refine And.intro (by omega) (And.intro (by omega) (Or.inr (by omega)))
        | inl hle =>
          by_cases hnp : pathEffect b.cycle <= 0
          . have hexpLe : b'.exp <= b.exp := by
              simp only [b', clampBlockS, ite_eq_left hnp]
              exact Nat.mod_le b.exp L
            by_cases hz : pathEffect b.cycle = 0
            . have hg1 := hcycGood (by omega) b.exp
              have hg2 := hcycGood (by omega) b'.exp
              have he1 : pathEffect (repeatPath b.exp b.cycle) = 0 := by rw [repeatPath_effect, hz]; simp
              have he2 : pathEffect (repeatPath b'.exp b.cycle) = 0 := by rw [repeatPath_effect, hz]; simp
              refine And.intro (by omega) (And.intro (by omega) (Or.inl (by omega)))
            . have hneg : pathEffect b.cycle < 0 := by omega
              have hnb1 := hcycNegBound b.exp hneg
              have hnb2 := hcycNegBound b'.exp hneg
              have heffGe : pathEffect (repeatPath b.exp b.cycle) <= pathEffect (repeatPath b'.exp b.cycle) := by
                rw [repeatPath_effect, repeatPath_effect]
                have hdiff : (b'.exp : Int) <= (b.exp : Int) := by omega
                have hnegPos : 0 <= -pathEffect b.cycle := by omega
                have hm := Int.mul_le_mul_of_nonneg_right hdiff hnegPos
                rw [Int.mul_neg, Int.mul_neg] at hm; omega
              refine And.intro (by omega) (And.intro (by omega) (Or.inl (by omega)))
          . have hpos : 0 < pathEffect b.cycle := by omega
            have hg1 := hcycGood (by omega) b.exp
            have hg2 := hcycGood (by omega) b'.exp
            by_cases hkle : b.exp <= K
            . have hexpEq : b'.exp = b.exp := by
                simp only [b', clampBlockS, ite_eq_right hnp, ite_eq_left hkle]
              rw [hexpEq]
              refine And.intro (by omega) (And.intro (by omega) (Or.inl (by omega)))
            . have hexpGe : K <= b'.exp := by
                simp only [b', clampBlockS, ite_eq_right hnp, ite_eq_right hkle]; omega
              have heffGeK : (K : Int) <= pathEffect (repeatPath b'.exp b.cycle) := by
                rw [repeatPath_effect]
                have h1 : (K : Int) * 1 <= (b'.exp : Int) * pathEffect b.cycle :=
                  Int.mul_le_mul (by omega) (by omega) (by omega) (Int.natCast_nonneg _)
                omega
              have hcapSplit : ((b.tail.length * maxAbsEffect A : Nat) : Int) +
                  ((negEdgeCountS (clampBlocksS L K rest) * maxAbsEffect A + remCap : Nat) : Int) <=
                  (K : Int) := by
                rw [hcapEq, Nat.add_mul] at hK
                have hcb0 : capB = b.tail.length := by
                  simp only [capB, ite_eq_right hnp, Nat.zero_add]
                rw [hcb0] at hK
                omega
              refine And.intro (by omega) (And.intro (by omega) (Or.inr (by omega)))
      have hih := ih next target
        (cOrig + pathEffect (repeatPath b.exp b.cycle) + pathEffect b.tail)
        (cClamp + pathEffect (repeatPath b'.exp b.cycle) + pathEffect b.tail)
        remCap hn.2 hrestNadir hKrest hOrigRest hstepBounds.2.2
      dsimp only [clampBlocksS] at hih
      simp only [clampBlocksS, List.map_cons, LinearCycleSeg.expandList, minPrefixEffect_append,
        pathEffect_append]
      have hcbEq : clampBlockS L K b = b' := rfl
      rw [hcbEq, hb'c, hb't]
      refine And.intro ?_ ?_
      . have h1 := hstepBounds.1; have h2 := hstepBounds.2.1; have h3 := hih.1; omega
      . cases hih.2 with
        | inl hl => exact Or.inl (by omega)
        | inr hr => exact Or.inr (by omega)

/-- **Lemma 18 (Almagor, Boker, Hofman, and Totzke 2020):**
For any stable state `r` with a zero cycle `zeta_r` satisfying Lemma 17 (length and depth at most
`boundB5 |Q| M`, and either `minPrefixEffect zeta_r = 0` or `r` admits a simple positive good cycle),
every `n in UnaryLangVia A s0 c0 r` has an accepting run `eta1 ++ repeatPath t zeta_r ++ eta2` with
`eta1.length <= boundB6 |Q| M` and `eta2.length <= boundB6 |Q| M`. -/
theorem lem18_linear_form_with_stable_state {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {s0 r : Q} {c0 n : Nat}
    {zeta_r : List (OCNEdge Unit Q)}
    (hposZ : 0 < zeta_r.length)
    (heffZ : pathEffect zeta_r = 0)
    (hlenZ : zeta_r.length <= boundB5 (Fintype.card Q) (maxAbsEffect A))
    (hdepZ : pathDepth zeta_r <= boundB5 (Fintype.card Q) (maxAbsEffect A))
    (hmodeZ : minPrefixEffect zeta_r = 0 \/ Exists fun eta => IsGoodCycle A r eta /\ 0 < pathEffect eta)
    (hvia : UnaryLangVia A s0 c0 r n) :
    Exists fun qf => Exists fun eta1 => Exists fun eta2 => Exists fun t : Nat =>
      ValidPath A s0 eta1 r /\ ValidPath A r eta2 qf /\
      Membership.mem A.final qf /\
      eta1.length <= boundB6 (Fintype.card Q) (maxAbsEffect A) /\
      eta2.length <= boundB6 (Fintype.card Q) (maxAbsEffect A) /\
      ExecutableFrom c0 (eta1 ++ repeatPath t zeta_r ++ eta2) /\
      eta1.length + t * zeta_r.length + eta2.length = n := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let B5 := boundB5 nQ M
  let L := zeta_r.length
  let D := pathDepth zeta_r
  let K := dMaxStableBound nQ M
  let L1 := (K + B5 + 1) * (nQ ^ 3 + 3 * nQ ^ 2)
  cases hvia with | intro qf h1 => cases h1 with | intro pi1 h2 => cases h2 with | intro pi2 h3 =>
    have hv1 := h3.1
    have hv2 := h3.2.1
    have hfin := h3.2.2.1
    have hex12 := h3.2.2.2.1
    have hlen12 := h3.2.2.2.2
    have hsp := (executableFrom_append c0 pi1 pi2).mp hex12
    cases lem5_linear_form_of_path A hv1 hsp.1 with | intro lf1 hlf1 =>
      cases lem5_linear_form_of_path A hv2 hsp.2 with | intro lf2 hlf2 =>
        let lf1' : LinearForm Unit Q := { prefixPath := lf1.prefixPath, blocks := clampBlocksS L K lf1.blocks }
        let lf2' : LinearForm Unit Q := { prefixPath := lf2.prefixPath, blocks := clampBlocksS L K lf2.blocks }
        let T := totalTransferS L K lf1.blocks + totalTransferS L K lf2.blocks
        have hvalid1 : ValidPath A s0 lf1'.expand r := by
          apply LinearForm.validPath_expand
          cases hlf1.1 with | intro m1 hm1 =>
            exact Exists.intro m1 (And.intro hm1.1 (clampBlocksS_valid hm1.2))
        have hvalid2 : ValidPath A r lf2'.expand qf := by
          apply LinearForm.validPath_expand
          cases hlf2.1 with | intro m2 hm2 =>
            exact Exists.intro m2 (And.intro hm2.1 (clampBlocksS_valid hm2.2))
        have hLleB5 : L <= B5 := hlenZ
        have hlenBound : forall (lf : LinearForm Unit Q),
            lf.underlyingLength <= nQ ^ 3 + 3 * nQ ^ 2 ->
            (lf.prefixPath ++ LinearCycleSeg.expandList (clampBlocksS L K lf.blocks)).length <= L1 := by
          intro lf hul
          have hcb := clampBlocksS_expand_length_le L K hposZ lf.blocks
          have h1 : (K + L + 1) * (LinearCycleSeg.underlyingList lf.blocks).length <=
              (K + B5 + 1) * (LinearCycleSeg.underlyingList lf.blocks).length :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : lf.prefixPath.length <= (K + B5 + 1) * lf.prefixPath.length :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h3 : (K + B5 + 1) * lf.underlyingLength <= (K + B5 + 1) * (nQ ^ 3 + 3 * nQ ^ 2) :=
            Nat.mul_le_mul_left _ hul
          simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append] at h3
          rw [Nat.mul_add] at h3
          simp only [List.length_append, L1]
          omega
        have hlen1Le : lf1'.expand.length <= L1 := hlenBound lf1 hlf1.2.2.2.2.2.2
        have hlen2Le : lf2'.expand.length <= L1 := hlenBound lf2 hlf2.2.2.2.2.2.2
        have hlenEqT : lf1'.expand.length + T * L + lf2'.expand.length = n := by
          have ht1 := clampBlocksS_length_transfer L K lf1.blocks
          have ht2 := clampBlocksS_length_transfer L K lf2.blocks
          have h1 : lf1.expand.length = pi1.length := hlf1.2.2.1
          have h2 : lf2.expand.length = pi2.length := hlf2.2.2.1
          simp only [LinearForm.expand, List.length_append] at h1 h2
          simp only [lf1', lf2', LinearForm.expand, List.length_append, T, Nat.add_mul]
          omega
        have hcapLf : forall (lf : LinearForm Unit Q),
            lf.underlyingLength <= nQ ^ 3 + 3 * nQ ^ 2 ->
            (lf.prefixPath.length + negEdgeCountS (clampBlocksS L K lf.blocks)) <=
              (B5 + 1) * (nQ ^ 3 + 3 * nQ ^ 2) := by
          intro lf hul
          have hn := clampBlocksS_negEdgeCount_le L K hposZ lf.blocks
          have h1 : (L + 1) * (LinearCycleSeg.underlyingList lf.blocks).length <=
              (B5 + 1) * (LinearCycleSeg.underlyingList lf.blocks).length :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : lf.prefixPath.length <= (B5 + 1) * lf.prefixPath.length :=
            Nat.le_mul_of_pos_left _ (by omega)
          have h3 : (B5 + 1) * lf.underlyingLength <= (B5 + 1) * (nQ ^ 3 + 3 * nQ ^ 2) :=
            Nat.mul_le_mul_left _ hul
          simp only [LinearForm.underlyingLength, LinearForm.underlying, List.length_append] at h3
          rw [Nat.mul_add] at h3
          omega
        have hcap1 := hcapLf lf1 hlf1.2.2.2.2.2.2
        have hcap2 := hcapLf lf2 hlf2.2.2.2.2.2.2
        let rem2 := (lf2.prefixPath.length + negEdgeCountS (clampBlocksS L K lf2.blocks)) * M
        have hK1 : negEdgeCountS (clampBlocksS L K lf1.blocks) * M + rem2 <= K := by
          have hsum : negEdgeCountS (clampBlocksS L K lf1.blocks) +
              (lf2.prefixPath.length + negEdgeCountS (clampBlocksS L K lf2.blocks)) <=
              2 * (B5 + 1) * (nQ ^ 3 + 3 * nQ ^ 2) := by
            rw [Nat.mul_assoc, Nat.two_mul]; omega
          have hm := Nat.mul_le_mul_right M hsum
          simp only [rem2, K, dMaxStableBound]
          rw [Nat.add_mul] at hm; exact hm
        have hK2 : negEdgeCountS (clampBlocksS L K lf2.blocks) * M + 0 <= K := by
          have hsum : negEdgeCountS (clampBlocksS L K lf2.blocks) <=
              2 * (B5 + 1) * (nQ ^ 3 + 3 * nQ ^ 2) := by
            rw [Nat.mul_assoc, Nat.two_mul]; omega
          have hm := Nat.mul_le_mul_right M hsum
          simp only [K, dMaxStableBound, Nat.add_zero]; exact hm
        -- Shared clamping executability helper: any extra depth-0 non-negative prefix `pump` at `r`
        -- raising the counter to at least `D` (or `t = 0`) makes `lf1' ++ pump ++ zeta_r^t ++ lf2'` executable.
        have hexCombine : forall (pump : List (OCNEdge Unit Q)) (t : Nat),
            minPrefixEffect pump = 0 ->
            0 <= pathEffect pump ->
            (t = 0 \/ (D : Int) <= (c0 : Int) + pathEffect lf1'.expand + pathEffect pump) ->
            ExecutableFrom c0 ((lf1'.expand ++ pump) ++ repeatPath t zeta_r ++ lf2'.expand) := by
          intro pump t hpMin hpEff hDepthCov
          cases hlf1.1 with | intro m1 hm1 =>
            cases hlf2.1 with | intro m2 hm2 =>
              have hexLf1 : ExecutableFrom c0 lf1.expand := hlf1.2.2.2.1
              simp only [ExecutableFrom, LinearForm.expand, minPrefixEffect_append] at hexLf1
              have hpre1Exec : 0 <= (c0 : Int) + minPrefixEffect lf1.prefixPath := by omega
              have hbl1Orig : 0 <= ((c0 : Int) + pathEffect lf1.prefixPath) +
                  minPrefixEffect (LinearCycleSeg.expandList lf1.blocks) := by omega
              have hmode1 := clampBlocksS_exec_two_mode (A := A) (L := L) (K := K)
                lf1.blocks m1 r ((c0 : Int) + pathEffect lf1.prefixPath)
                ((c0 : Int) + pathEffect lf1.prefixPath) rem2 hm1.2 hlf1.2.1 hK1 hbl1Orig
                (Or.inl (Int.le_refl _))
              have hrepEff : pathEffect (repeatPath t zeta_r) = 0 := by
                rw [repeatPath_effect, heffZ]; simp
              have hrepMinExec : 0 <= (c0 : Int) + pathEffect lf1'.expand + pathEffect pump +
                  minPrefixEffect (repeatPath t zeta_r) := by
                cases hDepthCov with
                | inl ht0 =>
                  subst ht0
                  simp only [repeatPath, minPrefixEffect, Int.add_zero]
                  have h1 := hmode1.1
                  have hleBl1 := minPrefixEffect_le_pathEffect
                    (LinearCycleSeg.expandList (clampBlocksS L K lf1.blocks))
                  simp only [lf1', LinearForm.expand, pathEffect_append]; omega
                | inr hcov =>
                  cases t with
                  | zero =>
                    simp only [repeatPath, minPrefixEffect, Int.add_zero]
                    have h1 := hmode1.1
                    have hleBl1 := minPrefixEffect_le_pathEffect
                      (LinearCycleSeg.expandList (clampBlocksS L K lf1.blocks))
                    simp only [lf1', LinearForm.expand, pathEffect_append]; omega
                  | succ t' =>
                    have hzb := (repeatPath_zero_bounds heffZ (t' + 1) (Nat.succ_pos _)).1
                    rw [hzb]
                    have hnd := neg_pathDepth_eq_minPrefixEffect zeta_r
                    dsimp only [D] at hcov; omega
              let cMidOrig := (c0 : Int) + pathEffect lf1.expand
              let cMidClamp := (c0 : Int) + pathEffect lf1'.expand + pathEffect pump +
                pathEffect (repeatPath t zeta_r)
              have hcMidMode : cMidOrig <= cMidClamp \/ (rem2 : Int) <= cMidClamp := by
                have h1 := hmode1.2
                simp only [cMidOrig, cMidClamp, lf1', LinearForm.expand, pathEffect_append, hrepEff]
                cases h1 with
                | inl hl => exact Or.inl (by omega)
                | inr hr => exact Or.inr (by omega)
              have hpre2Bd := validPath_effect_bounds hm2.1
              have hexLf2Orig : 0 <= cMidOrig + minPrefixEffect lf2.expand := by
                have h1 : ExecutableFrom ((c0 : Int) + pathEffect pi1).toNat lf2.expand := hlf2.2.2.2.1
                have hpi1Le : pathEffect pi1 <= pathEffect lf1.expand := hlf1.2.2.2.2.1
                have hc1nn : 0 <= (c0 : Int) + pathEffect pi1 := by
                  have := minPrefixEffect_le_pathEffect pi1
                  have he1 := hsp.1
                  simp only [ExecutableFrom] at he1; omega
                simp only [ExecutableFrom] at h1
                simp only [cMidOrig]
                omega
              simp only [LinearForm.expand, minPrefixEffect_append] at hexLf2Orig
              have hpre2Exec : 0 <= cMidClamp + minPrefixEffect lf2.prefixPath /\
                  (cMidOrig + pathEffect lf2.prefixPath <= cMidClamp + pathEffect lf2.prefixPath \/
                    ((negEdgeCountS (clampBlocksS L K lf2.blocks) * maxAbsEffect A + 0 : Nat) : Int) <=
                      cMidClamp + pathEffect lf2.prefixPath) := by
                cases hcMidMode with
                | inl hl => exact And.intro (by omega) (Or.inl (by omega))
                | inr hr =>
                  have hremSplit : (rem2 : Int) = ((lf2.prefixPath.length * maxAbsEffect A : Nat) : Int) +
                      ((negEdgeCountS (clampBlocksS L K lf2.blocks) * maxAbsEffect A : Nat) : Int) := by
                    simp only [rem2, M, Nat.add_mul, Nat.cast_add]
                  have h1 := hpre2Bd.1; have h2 := hpre2Bd.2.2.1
                  simp only [Nat.add_zero]
                  exact And.intro (by omega) (Or.inr (by omega))
              have hmode2 := clampBlocksS_exec_two_mode (A := A) (L := L) (K := K)
                lf2.blocks m2 qf (cMidOrig + pathEffect lf2.prefixPath)
                (cMidClamp + pathEffect lf2.prefixPath) 0 hm2.2 hlf2.2.1 hK2 (by omega) hpre2Exec.2
              simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hpMin, hrepEff,
                lf1', lf2', LinearForm.expand]
              have h1 := hmode1.1
              have h2 := hpre2Exec.1
              have h3 := hmode2.1
              have hleBl1 := minPrefixEffect_le_pathEffect (LinearCycleSeg.expandList (clampBlocksS L K lf1.blocks))
              simp only [cMidClamp, lf1', LinearForm.expand, pathEffect_append, hrepEff] at h2 h3
              simp only [lf1', LinearForm.expand, pathEffect_append] at hrepMinExec
              omega
        have hB6eq : boundB6 nQ M = 2 * L1 + B5 * B5 * nQ := by
          simp only [boundB6, L1, K, B5, Nat.mul_assoc]
        -- Branch on whether `minPrefixEffect zeta_r = 0` or we pump a simple positive good cycle `eta`
        cases hmodeZ with
        | inl hmp0 =>
          have hD0 : D = 0 := by simp [D, pathDepth, hmp0]
          have hexFull : ExecutableFrom c0 (lf1'.expand ++ repeatPath T zeta_r ++ lf2'.expand) := by
            have h1 := hexCombine [] T rfl (Int.le_refl 0) (Or.inr (by
              have hle1 : 0 <= (c0 : Int) + pathEffect lf1'.expand := by
                have h2 := hexCombine [] 0 rfl (Int.le_refl 0) (Or.inl rfl)
                simp only [List.append_nil, repeatPath, ExecutableFrom, minPrefixEffect_append] at h2
                have hle := minPrefixEffect_le_pathEffect lf1'.expand
                omega
              simp only [pathEffect, Int.add_zero, hD0]; omega))
            simpa using h1
          refine Exists.intro qf (Exists.intro lf1'.expand (Exists.intro lf2'.expand (Exists.intro T
            (And.intro hvalid1 (And.intro hvalid2 (And.intro hfin
              (And.intro ?_ (And.intro ?_ (And.intro hexFull hlenEqT)))))))))
          . change lf1'.expand.length <= boundB6 nQ M; rw [hB6eq]; omega
          . change lf2'.expand.length <= boundB6 nQ M; rw [hB6eq]; omega
        | inr hetaEx =>
          cases hetaEx with | intro eta heta =>
            have hetaLen : eta.length <= nQ := isSimpleCycle_length_le heta.1.1
            by_cases hTlt : T < D * eta.length
            . -- Few transferred cycles: original run already has length `<= boundB6`, take `t = 0`.
              have hTL : T * L <= D * eta.length * L := Nat.mul_le_mul_right L (by omega)
              have hDetaL : D * eta.length * L <= B5 * B5 * nQ := by
                have h1 : D * eta.length <= B5 * nQ := Nat.mul_le_mul hdepZ hetaLen
                have h2 : D * eta.length * L <= (B5 * nQ) * B5 := Nat.mul_le_mul h1 hlenZ
                have h3 : (B5 * nQ) * B5 = B5 * B5 * nQ := by
                  rw [Nat.mul_right_comm]
                omega
              have hnLe : n <= boundB6 nQ M := by
                rw [hB6eq]; omega
              refine Exists.intro qf (Exists.intro pi1 (Exists.intro pi2 (Exists.intro 0
                (And.intro hv1 (And.intro hv2 (And.intro hfin
                  (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))
              . change pi1.length <= boundB6 nQ M; omega
              . change pi2.length <= boundB6 nQ M; omega
              . simpa [repeatPath] using hex12
              . simp; exact hlen12
            . -- Enough transferred cycles: replace `D * eta.length` copies of `zeta_r` by `D * L` copies of `eta`.
              let pump := repeatPath (D * L) eta
              let t := T - D * eta.length
              have hpValid : ValidPath A r pump r := validPath_repeatPath heta.1.1.1 (D * L)
              have hpMin : minPrefixEffect pump = 0 :=
                repeatPath_minPrefixEffect_good heta.1.2.1 heta.1.2.2 (D * L)
              have hpEffGeD : (D : Int) <= pathEffect pump := by
                simp only [pump, repeatPath_effect]
                have h1 : D <= D * L := Nat.le_mul_of_pos_right D hposZ
                have h2 : (D : Int) * 1 <= ((D * L : Nat) : Int) * pathEffect eta :=
                  Int.mul_le_mul (by omega) (by have := heta.2; omega) (by omega) (Int.natCast_nonneg _)
                omega
              have hlf1Nonneg : 0 <= (c0 : Int) + pathEffect lf1'.expand := by
                have h2 := hexCombine [] 0 rfl (Int.le_refl 0) (Or.inl rfl)
                simp only [List.append_nil, repeatPath, ExecutableFrom, minPrefixEffect_append] at h2
                have hle := minPrefixEffect_le_pathEffect lf1'.expand
                omega
              have hexFull := hexCombine pump t hpMin (by omega) (Or.inr (by omega))
              have hpLenLe : pump.length <= B5 * B5 * nQ := by
                simp only [pump, repeatPath_length]
                have h1 : D * L <= B5 * B5 := Nat.mul_le_mul hdepZ hlenZ
                exact Nat.mul_le_mul h1 hetaLen
              have heta1Len : (lf1'.expand ++ pump).length <= boundB6 nQ M := by
                simp only [List.length_append]
                rw [hB6eq]; omega
              have heta2Len : lf2'.expand.length <= boundB6 nQ M := by
                rw [hB6eq]; omega
              have hlenCons : (lf1'.expand ++ pump).length + t * L + lf2'.expand.length = n := by
                simp only [List.length_append, pump, repeatPath_length]
                have hmul1 : D * L * eta.length = D * eta.length * L := Nat.mul_right_comm D L eta.length
                have hmul2 : D * eta.length * L + t * L = T * L := by
                  rw [<- Nat.add_mul]
                  have hsub : D * eta.length + t = T := by simp only [t]; omega
                  rw [hsub]
                omega
              exact Exists.intro qf (Exists.intro (lf1'.expand ++ pump) (Exists.intro lf2'.expand (Exists.intro t
                (And.intro (validPath_append hvalid1 hpValid) (And.intro hvalid2 (And.intro hfin
                  (And.intro heta1Len (And.intro heta2Len (And.intro hexFull hlenCons)))))))))

/-- Repaired polynomial counter ceiling `c0 + (2 * boundB6 |Q| M + boundB5 |Q| M) * M` for
Theorem 19, accounting for edge weight multiplier `M = maxAbsEffect A` and the internal height of
`zeta_r`. -/
def stableCounterBound (nQ M c0 : Nat) : Nat :=
  c0 + (2 * boundB6 nQ M + boundB5 nQ M) * M

/-- **Theorem 19 (Almagor, Boker, Hofman, and Totzke 2020 -- repaired counter ceiling):**
Every length `n in StableLangFrom A s0 c0` is accepted by a run whose counter stays within
`[0, stableCounterBound |Q| (maxAbsEffect A) c0]`. -/
theorem thm19_stable_lang_bounded {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {s0 : Q} {c0 n : Nat}
    (hs : StableLangFrom A s0 c0 n) :
    BoundedLangFrom A s0 c0 (stableCounterBound (Fintype.card Q) (maxAbsEffect A) c0) (unaryWord n) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let B5 := boundB5 nQ M
  let B6 := boundB6 nQ M
  cases hs with | intro r hr =>
    cases lem17_stable_zero_cycle A hr.1 with | intro zeta_r hz =>
      cases lem18_linear_form_with_stable_state A hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1
        hz.2.2.2.2.2 hr.2 with
      | intro qf h1 => cases h1 with | intro eta1 h2 => cases h2 with | intro eta2 h3 =>
        cases h3 with | intro t ht =>
          let pi := eta1 ++ repeatPath t zeta_r ++ eta2
          have hvPi : ValidPath A s0 pi qf :=
            validPath_append (validPath_append ht.1 (validPath_repeatPath hz.1 t)) ht.2.1
          have hwordPi : pathWord pi = unaryWord n := by
            rw [pathWord_unary]
            simp only [pi, List.length_append, repeatPath_length, ht.2.2.2.2.2.2]
          have hbd1 := validPath_effect_bounds ht.1
          have hbdZ := validPath_effect_bounds hz.1
          have hbd2 := validPath_effect_bounds ht.2.1
          have hmax1 : maxPrefixEffect eta1 <= ((B6 * M : Nat) : Int) := by
            have h1 : maxPrefixEffect eta1 <= ((eta1.length * M : Nat) : Int) := hbd1.2.1
            have h2 : eta1.length * M <= B6 * M := Nat.mul_le_mul_right M ht.2.2.2.1
            omega
          have heff1 : pathEffect eta1 <= ((B6 * M : Nat) : Int) := by
            have h1 : pathEffect eta1 <= ((eta1.length * M : Nat) : Int) := hbd1.2.2.2
            have h2 : eta1.length * M <= B6 * M := Nat.mul_le_mul_right M ht.2.2.2.1
            omega
          have hmaxZ : maxPrefixEffect (repeatPath t zeta_r) <= ((B5 * M : Nat) : Int) := by
            cases t with
            | zero =>
              simp only [repeatPath, maxPrefixEffect]
              exact Int.natCast_nonneg _
            | succ t' =>
              rw [(repeatPath_zero_bounds hz.2.2.1 (t' + 1) (Nat.succ_pos _)).2]
              have h1 : maxPrefixEffect zeta_r <= ((zeta_r.length * M : Nat) : Int) := hbdZ.2.1
              have h2 : zeta_r.length * M <= B5 * M := Nat.mul_le_mul_right M hz.2.2.2.1
              omega
          have heffZRep : pathEffect (repeatPath t zeta_r) = 0 := by
            rw [repeatPath_effect, hz.2.2.1]; simp
          have hmax2 : maxPrefixEffect eta2 <= ((B6 * M : Nat) : Int) := by
            have h1 : maxPrefixEffect eta2 <= ((eta2.length * M : Nat) : Int) := hbd2.2.1
            have h2 : eta2.length * M <= B6 * M := Nat.mul_le_mul_right M ht.2.2.2.2.1
            omega
          have hmaxPi : (c0 : Int) + maxPrefixEffect pi <= (stableCounterBound nQ M c0 : Int) := by
            simp only [pi, maxPrefixEffect_append, pathEffect_append, heffZRep, Int.add_zero]
            have hceil : ((stableCounterBound nQ M c0 : Nat) : Int) =
                (c0 : Int) + ((B6 * M : Nat) : Int) + ((B6 * M : Nat) : Int) + ((B5 * M : Nat) : Int) := by
              have h1 : (2 * B6 + B5) * M = B6 * M + B6 * M + B5 * M := by
                rw [Nat.add_mul, Nat.two_mul, Nat.add_mul]
              have h2 : stableCounterBound nQ M c0 = c0 + (B6 * M + B6 * M + B5 * M) := by
                simp only [B6, B5] at h1
                simp only [stableCounterBound, B6, B5]
                rw [h1]
              rw [h2]
              simp only [Nat.cast_add]; omega
            omega
          rw [boundedLangFrom_iff_path]
          exact Exists.intro qf (Exists.intro pi
            (And.intro hvPi (And.intro ht.2.2.1 (And.intro hwordPi (And.intro ht.2.2.2.2.2.1 hmaxPi)))))

/-- Concrete `3`-state, `||delta|| = 2` one-counter net refuting the published `2 * B_6 + c_0`
counter ceiling in Theorem 19 when edge weights exceed `1`. -/
private def refThm19OCN : CounterNet Unit (Fin 3) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 2 (by decide)}
  trans :=
    {(Fin.mk 0 (by decide), (), eff1 2, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 0, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 2, Fin.mk 2 (by decide))}

/-- **Theorem 19 Published `2 * B_6 + c_0` Refutation Witness (`M = 2`):**
In `refThm19OCN` (`c_0 = 0`, `M = 2`), state `1` is stable via the simple zero cycle `1 -> 1 (0)`,
and every word in `StableLangFrom refThm19OCN 0 0` admits a Lemma 18 decomposition with `|eta1| = 1`
and `|eta2| = 1` (so `B_6 = 1` suffices). Yet the unique accepting run for `n = 2` reaches counter
value `4 > 2 = 2 * 1 + 0`, so `Not (BoundedLangFrom refThm19OCN 0 0 (2 * 1 + 0) (unaryWord 2))`,
whereas the repaired ceiling `0 + (2 * 1 + 1) * 2 = 6` holds. -/
theorem thm19_published_2B6_refutation :
    let q0 : Fin 3 := Fin.mk 0 (by decide)
    let q1 : Fin 3 := Fin.mk 1 (by decide)
    maxAbsEffect refThm19OCN = 2 /\
    IsStableState refThm19OCN q1 /\
    StableLangFrom refThm19OCN q0 0 2 /\
    Not (BoundedLangFrom refThm19OCN q0 0 (2 * 1 + 0) (unaryWord 2)) /\
    BoundedLangFrom refThm19OCN q0 0 (0 + (2 * 1 + 1) * 2) (unaryWord 2) := by
  let q0 : Fin 3 := Fin.mk 0 (by decide)
  let q1 : Fin 3 := Fin.mk 1 (by decide)
  let q2 : Fin 3 := Fin.mk 2 (by decide)
  let e01 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 2, dst := q1 }
  let e11 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 0, dst := q1 }
  let e12 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 2, dst := q2 }
  have h01 : HasEdge refThm19OCN e01 := by simp [HasEdge, refThm19OCN, e01, q0, q1]
  have h11 : HasEdge refThm19OCN e11 := by simp [HasEdge, refThm19OCN, e11, q1]
  have h12 : HasEdge refThm19OCN e12 := by simp [HasEdge, refThm19OCN, e12, q1, q2]
  have hM : maxAbsEffect refThm19OCN = 2 := by
    simp only [maxAbsEffect, refThm19OCN]; decide
  have hgood1 : IsGoodCycle refThm19OCN q1 [e11] := by
    refine And.intro (And.intro (ValidPath.cons rfl rfl h11 (ValidPath.nil q1))
      (And.intro (by decide) (by simp [pathVerts]))) (And.intro (by decide) (by decide))
  have hstab1 : IsStableState refThm19OCN q1 :=
    Or.inl (Exists.intro [e11] (And.intro hgood1 rfl))
  have hv01 : ValidPath refThm19OCN q0 [e01] q1 := ValidPath.cons rfl rfl h01 (ValidPath.nil q1)
  have hv12 : ValidPath refThm19OCN q1 [e12] q2 := ValidPath.cons rfl rfl h12 (ValidPath.nil q2)
  have hfin2 : Membership.mem refThm19OCN.final q2 := by simp [refThm19OCN, q2]
  have hstable2 : StableLangFrom refThm19OCN q0 0 2 := by
    refine Exists.intro q1 (And.intro hstab1 (Exists.intro q2 (Exists.intro [e01] (Exists.intro [e12]
      (And.intro hv01 (And.intro hv12 (And.intro hfin2 (And.intro ?_ rfl))))))))
    simp [ExecutableFrom, minPrefixEffect, e01, e12]
  have hnotB2 : Not (BoundedLangFrom refThm19OCN q0 0 (2 * 1 + 0) (unaryWord 2)) := by
    rw [boundedLangFrom_iff_path]
    intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      have hqfEq : qf = q2 := by
        have hf := hpi.2.1
        simp only [refThm19OCN, Finset.mem_singleton] at hf; exact hf
      subst hqfEq
      have hlen : pi.length = 2 := by
        have hw := congrArg List.length hpi.2.2.1
        rw [pathWord_length, unaryWord_length] at hw; exact hw
      cases pi with
      | nil => simp at hlen
      | cons a r1 =>
        cases r1 with
        | nil => simp at hlen
        | cons b r2 =>
          cases r2 with
          | cons _ _ => simp at hlen
          | nil =>
            cases hpi.1 with
            | cons hsa hda hea hrest =>
              cases hrest with
              | cons hsb hdb heb hnil =>
                cases hnil
                have haEq : a.eff = 2 /\ a.dst = q1 := by
                  simp only [HasEdge, refThm19OCN, Finset.mem_insert, Finset.mem_singleton,
                    Prod.mk.injEq] at hea
                  rcases hea with h | h | h
                  . exact And.intro (eff1_inj h.2.2.1) h.2.2.2
                  . exfalso; have := h.1; rw [hsa] at this; exact absurd this (by decide)
                  . exfalso; have := h.1; rw [hsa] at this; exact absurd this (by decide)
                have hbSrc : b.src = q1 := by rw [hsb, <- hda, haEq.2]
                have hbDst : b.dst = q2 := hdb
                have hbEff : b.eff = 2 := by
                  simp only [HasEdge, refThm19OCN, Finset.mem_insert, Finset.mem_singleton,
                    Prod.mk.injEq] at heb
                  rcases heb with h | h | h
                  . exfalso; have := h.1; rw [hbSrc] at this; exact absurd this (by decide)
                  . exfalso; have := h.2.2.2; rw [hbDst] at this; exact absurd this (by decide)
                  . exact eff1_inj h.2.2.1
                have hbd := hpi.2.2.2.2
                simp only [maxPrefixEffect, haEq.1, hbEff] at hbd
                omega
  have hB6 : BoundedLangFrom refThm19OCN q0 0 (0 + (2 * 1 + 1) * 2) (unaryWord 2) := by
    rw [boundedLangFrom_iff_path]
    refine Exists.intro q2 (Exists.intro [e01, e12]
      (And.intro (validPath_append hv01 hv12) (And.intro hfin2 (And.intro rfl ?_))))
    simp [BoundedExecutable, ExecutableFrom, minPrefixEffect, maxPrefixEffect, e01, e12]
  exact And.intro hM (And.intro hstab1 (And.intro hstable2 (And.intro hnotB2 hB6)))

/-! ## Section 3: Split-Prefix Stable-State Lasso DFAs (Lemma 20) -/

/-- Non-pumpable prefix length `2 * boundB6 |Q| M + 1` for Lemma 20: for every `n >= 2 * B_6 + 1`,
every Lemma 18 decomposition `eta1 ++ zeta_r^t ++ eta2` of length `n` (or `n + |zeta_r|`) forces
`t >= 1`, ensuring the counter enters `zeta_r` at `>= pathDepth zeta_r` in both directions. -/
def stablePrefixBound (nQ M : Nat) : Nat :=
  2 * boundB6 nQ M + 1

/-- Explicit polynomial state-count ceiling `B_7(|Q|, M) = 2 * boundB6 |Q| M + 1 + boundB5 |Q| M`
for the stable-state lasso DFA in Lemma 20. -/
def boundB7 (nQ M : Nat) : Nat :=
  stablePrefixBound nQ M + boundB5 nQ M

/-- Eventual periodicity of `UnaryLangVia A s0 c0 r` starting at `stablePrefixBound |Q| M` with
period `zeta_r.length` for any stable zero cycle `zeta_r` satisfying Lemma 17. -/
theorem unaryLangVia_stable_eventually_periodic {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {s0 r : Q} {c0 : Nat}
    {zeta_r : List (OCNEdge Unit Q)}
    (hvZ : ValidPath A r zeta_r r)
    (hposZ : 0 < zeta_r.length)
    (heffZ : pathEffect zeta_r = 0)
    (hlenZ : zeta_r.length <= boundB5 (Fintype.card Q) (maxAbsEffect A))
    (hdepZ : pathDepth zeta_r <= boundB5 (Fintype.card Q) (maxAbsEffect A))
    (hmodeZ : minPrefixEffect zeta_r = 0 \/ Exists fun eta => IsGoodCycle A r eta /\ 0 < pathEffect eta)
    {n : Nat} (hn : stablePrefixBound (Fintype.card Q) (maxAbsEffect A) <= n) :
    UnaryLangVia A s0 c0 r (n + zeta_r.length) <-> UnaryLangVia A s0 c0 r n := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let L := zeta_r.length
  let B6 := boundB6 nQ M
  have hge : 2 * B6 + 1 <= n := hn
  constructor
  . intro hadd
    cases lem18_linear_form_with_stable_state A hposZ heffZ hlenZ hdepZ hmodeZ hadd with
    | intro qf h1 => cases h1 with | intro eta1 h2 => cases h2 with | intro eta2 h3 =>
      cases h3 with | intro t ht =>
        have hlen1 : eta1.length <= B6 := ht.2.2.2.1
        have hlen2 : eta2.length <= B6 := ht.2.2.2.2.1
        have hlenEq : eta1.length + t * L + eta2.length = n + L := ht.2.2.2.2.2.2
        have htGe2 : 2 <= t := by
          have htL : 1 * L < t * L := by omega
          have h1lt : 1 < t := by
            by_cases hle : t <= 1
            . have hmul : t * L <= 1 * L := Nat.mul_le_mul_right L hle
              omega
            . omega
          omega
        have hexDrop : ExecutableFrom c0 (eta1 ++ repeatPath (t - 1) zeta_r ++ eta2) := by
          have hm1 := (repeatPath_zero_bounds heffZ t (by omega)).1
          have hm2 := (repeatPath_zero_bounds heffZ (t - 1) (by omega)).1
          have he1 : pathEffect (repeatPath t zeta_r) = 0 := by rw [repeatPath_effect, heffZ]; simp
          have he2 : pathEffect (repeatPath (t - 1) zeta_r) = 0 := by rw [repeatPath_effect, heffZ]; simp
          have hex := ht.2.2.2.2.2.1
          simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hm1, he1] at hex
          simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hm2, he2]
          exact hex
        refine Exists.intro qf (Exists.intro eta1 (Exists.intro (repeatPath (t - 1) zeta_r ++ eta2)
          (And.intro ht.1 (And.intro (validPath_append (validPath_repeatPath hvZ (t - 1)) ht.2.1)
            (And.intro ht.2.2.1 (And.intro ?_ ?_))))))
        . rw [<- List.append_assoc]; exact hexDrop
        . simp only [List.length_append, repeatPath_length]
          have hsub : (t - 1) * L + L = t * L := by
            have hteq : t = (t - 1) + 1 := by omega
            conv => rhs; rw [hteq, Nat.add_mul, Nat.one_mul]
          dsimp only [L] at hsub hlenEq
          omega
  . intro hcur
    cases lem18_linear_form_with_stable_state A hposZ heffZ hlenZ hdepZ hmodeZ hcur with
    | intro qf h1 => cases h1 with | intro eta1 h2 => cases h2 with | intro eta2 h3 =>
      cases h3 with | intro t ht =>
        have hlen1 : eta1.length <= B6 := ht.2.2.2.1
        have hlen2 : eta2.length <= B6 := ht.2.2.2.2.1
        have hlenEq : eta1.length + t * L + eta2.length = n := ht.2.2.2.2.2.2
        have htPos : 1 <= t := by
          by_cases ht0 : t = 0
          . rw [ht0, Nat.zero_mul] at hlenEq; omega
          . omega
        have hexAdd : ExecutableFrom c0 (eta1 ++ repeatPath (t + 1) zeta_r ++ eta2) := by
          have hm1 := (repeatPath_zero_bounds heffZ t htPos).1
          have hm2 := (repeatPath_zero_bounds heffZ (t + 1) (by omega)).1
          have he1 : pathEffect (repeatPath t zeta_r) = 0 := by rw [repeatPath_effect, heffZ]; simp
          have he2 : pathEffect (repeatPath (t + 1) zeta_r) = 0 := by rw [repeatPath_effect, heffZ]; simp
          have hex := ht.2.2.2.2.2.1
          simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hm1, he1] at hex
          simp only [ExecutableFrom, minPrefixEffect_append, pathEffect_append, hm2, he2]
          exact hex
        refine Exists.intro qf (Exists.intro eta1 (Exists.intro (repeatPath (t + 1) zeta_r ++ eta2)
          (And.intro ht.1 (And.intro (validPath_append (validPath_repeatPath hvZ (t + 1)) ht.2.1)
            (And.intro ht.2.2.1 (And.intro ?_ ?_))))))
        . rw [<- List.append_assoc]; exact hexAdd
        . simp only [List.length_append, repeatPath_length, Nat.add_mul, Nat.one_mul]
          dsimp only [L] at hlenEq
          omega

/-- **Lemma 20 (Almagor, Boker, Hofman, and Totzke 2020 -- repaired split-prefix lasso DFA):**
For every stable state `r` with zero cycle `zeta_r` satisfying Lemma 17, there exists a unary lasso
`RS59DFA` with non-pumpable prefix `stablePrefixBound |Q| M = 2 * B_6 + 1`, cycle period
`zeta_r.length`, and total state count `<= boundB7 |Q| M` that accepts `UnaryLangVia A s0 c0 r`. -/
theorem lem20_stable_state_lasso_dfa {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 r : Q) (c0 : Nat)
    {zeta_r : List (OCNEdge Unit Q)}
    (hvZ : ValidPath A r zeta_r r)
    (hposZ : 0 < zeta_r.length)
    (heffZ : pathEffect zeta_r = 0)
    (hlenZ : zeta_r.length <= boundB5 (Fintype.card Q) (maxAbsEffect A))
    (hdepZ : pathDepth zeta_r <= boundB5 (Fintype.card Q) (maxAbsEffect A))
    (hmodeZ : minPrefixEffect zeta_r = 0 \/ Exists fun eta => IsGoodCycle A r eta /\ 0 < pathEffect eta) :
    let pref := stablePrefixBound (Fintype.card Q) (maxAbsEffect A)
    let per := zeta_r.length
    Exists fun acc : Fin (pref + per) -> Bool =>
      Fintype.card (Fin (pref + per)) <= boundB7 (Fintype.card Q) (maxAbsEffect A) /\
      forall n, (lassoDFA pref per hposZ acc).accepts (unaryWord n) <->
        UnaryLangVia A s0 c0 r n := by
  let pref := stablePrefixBound (Fintype.card Q) (maxAbsEffect A)
  let per := zeta_r.length
  classical
  let acc : Fin (pref + per) -> Bool := fun q => decide (UnaryLangVia A s0 c0 r q.val)
  refine Exists.intro acc (And.intro ?_ ?_)
  . rw [lassoDFA_card]
    simp only [boundB7]
    omega
  . intro n
    exact lassoDFA_accepts_unary_iff pref per hposZ acc (UnaryLangVia A s0 c0 r)
      (fun q => by simp [acc])
      (fun m hm => unaryLangVia_stable_eventually_periodic A hvZ hposZ heffZ hlenZ hdepZ hmodeZ hm) n

/-- Concrete `3`-state, `4`-edge one-counter net with a stable state `0` whose zero cycle has
depth `4`, refuting unconditional forward closure `n -> n + |zeta_r|` in Lemma 20. -/
private def refLem20OCN : CounterNet Unit (Fin 3) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide)}
  trans :=
    {(Fin.mk 0 (by decide), (), eff1 2, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 1, Fin.mk 0 (by decide)),
     (Fin.mk 0 (by decide), (), eff1 (-4), Fin.mk 2 (by decide)),
     (Fin.mk 2 (by decide), (), eff1 0, Fin.mk 1 (by decide))}

/-- **Lemma 20 Naive Periodicity Refutation Witness (`3` states, `depth = 4`):**
In `refLem20OCN` (`s_0 = 0`, `c_0 = 0`, `final = {0}`), state `0` is stable via the simple positive
cycle `[0 -> 1 (+2), 1 -> 0 (+1)]` and negative cycle `[0 -> 2 (-4), 2 -> 1 (0), 1 -> 0 (+1)]`,
admitting the zero cycle `zeta` of length `5` and depth `4`. Yet `0 in UnaryLangVia refLem20OCN 0 0 0`
while `5 = 0 + zeta.length` is NOT in `UnaryLangVia refLem20OCN 0 0 0`, proving that a non-trivial
non-pumpable prefix (as in `lem20_stable_state_lasso_dfa`) is required. -/
theorem lem20_naive_periodicity_refutation :
    let q0 : Fin 3 := Fin.mk 0 (by decide)
    let q1 : Fin 3 := Fin.mk 1 (by decide)
    let q2 : Fin 3 := Fin.mk 2 (by decide)
    let e01 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 2, dst := q1 }
    let e10 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 1, dst := q0 }
    let e02 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := -4, dst := q2 }
    let e21 : OCNEdge Unit (Fin 3) := { src := q2, sym := (), eff := 0, dst := q1 }
    let zeta := [e02, e21, e10, e01, e10]
    Fintype.card (Fin 3) = 3 /\
    IsStableState refLem20OCN q0 /\
    ValidPath refLem20OCN q0 zeta q0 /\
    zeta.length = 5 /\
    pathEffect zeta = 0 /\
    pathDepth zeta = 4 /\
    UnaryLangVia refLem20OCN q0 0 q0 0 /\
    Not (UnaryLangVia refLem20OCN q0 0 q0 (0 + zeta.length)) := by
  let q0 : Fin 3 := Fin.mk 0 (by decide)
  let q1 : Fin 3 := Fin.mk 1 (by decide)
  let q2 : Fin 3 := Fin.mk 2 (by decide)
  let e01 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 2, dst := q1 }
  let e10 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 1, dst := q0 }
  let e02 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := -4, dst := q2 }
  let e21 : OCNEdge Unit (Fin 3) := { src := q2, sym := (), eff := 0, dst := q1 }
  have h01 : HasEdge refLem20OCN e01 := by simp [HasEdge, refLem20OCN, e01, q0, q1]
  have h10 : HasEdge refLem20OCN e10 := by simp [HasEdge, refLem20OCN, e10, q0, q1]
  have h02 : HasEdge refLem20OCN e02 := by simp [HasEdge, refLem20OCN, e02, q0, q2]
  have h21 : HasEdge refLem20OCN e21 := by simp [HasEdge, refLem20OCN, e21, q1, q2]
  have hvEta : ValidPath refLem20OCN q0 [e01, e10] q0 :=
    ValidPath.cons rfl rfl h01 (ValidPath.cons rfl rfl h10 (ValidPath.nil q0))
  have hvChi : ValidPath refLem20OCN q0 [e02, e21, e10] q0 :=
    ValidPath.cons rfl rfl h02 (ValidPath.cons rfl rfl h21 (ValidPath.cons rfl rfl h10 (ValidPath.nil q0)))
  have hvZeta : ValidPath refLem20OCN q0 [e02, e21, e10, e01, e10] q0 :=
    validPath_append hvChi hvEta
  have hgoodEta : IsGoodCycle refLem20OCN q0 [e01, e10] := by
    refine And.intro (And.intro hvEta (And.intro (by decide) ?_)) (And.intro (by decide) (by decide))
    simp [pathVerts, e01, e10, q0, q1]
  have hstab : IsStableState refLem20OCN q0 :=
    Or.inr (And.intro (Exists.intro [e01, e10] (And.intro hgoodEta (by decide)))
      (Exists.intro [e02, e21, e10] (And.intro hvChi (by decide))))
  have hvia0 : UnaryLangVia refLem20OCN q0 0 q0 0 := by
    refine Exists.intro q0 (Exists.intro [] (Exists.intro []
      (And.intro (ValidPath.nil q0) (And.intro (ValidPath.nil q0)
        (And.intro (by simp [refLem20OCN, q0]) (And.intro (by simp [ExecutableFrom, minPrefixEffect]) rfl))))))
  have hnot5 : Not (UnaryLangVia refLem20OCN q0 0 q0 5) := by
    intro hvia5
    have hlang5 : UnaryLangFrom refLem20OCN q0 0 5 := unaryLangVia_sub_unaryLangFrom hvia5
    let edges : List (OCNEdge Unit (Fin 3)) := [e01, e10, e02, e21]
    let states : List (Fin 3) := [q0, q1, q2]
    let isFinal : Fin 3 -> Bool := fun q => decide (q = q0)
    have hEdges : forall e, Membership.mem edges e <-> HasEdge refLem20OCN e := by
      intro e
      constructor
      . intro h
        simp only [edges, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        . exact h01
        . exact h10
        . exact h02
        . exact h21
      . intro h
        cases e with | mk s sym eff d =>
          cases sym
          simp only [HasEdge, refLem20OCN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
          simp only [edges, List.mem_cons, List.not_mem_nil, or_false, e01, e10, e02, e21,
            OCNEdge.mk.injEq, true_and]
          rcases h with h | h | h | h
          . left; exact And.intro h.1 (And.intro (eff1_inj h.2.2.1) h.2.2.2)
          . right; left; exact And.intro h.1 (And.intro (eff1_inj h.2.2.1) h.2.2.2)
          . right; right; left; exact And.intro h.1 (And.intro (eff1_inj h.2.2.1) h.2.2.2)
          . right; right; right; exact And.intro h.1 (And.intro (eff1_inj h.2.2.1) h.2.2.2)
    have hFinal : forall q, isFinal q = true <-> Membership.mem refLem20OCN.final q := by
      intro q; simp [isFinal, refLem20OCN, q0]
    have hStates : forall q, Membership.mem states q := by
      intro q
      cases q with | mk v hv =>
        simp only [states, List.mem_cons, List.not_mem_nil, or_false, q0, q1, q2, Fin.mk.injEq]
        omega
    have hdpTrue := (dpAcceptsUnary_iff hEdges hFinal hStates q0 0 5).mpr hlang5
    have hdpFalse : dpAcceptsUnary edges isFinal states q0 0 5 = false := by decide
    rw [hdpFalse] at hdpTrue
    cases hdpTrue
  exact And.intro (Fintype.card_fin 3) (And.intro hstab (And.intro hvZeta
    (And.intro rfl (And.intro (by decide) (And.intro (by decide) (And.intro hvia0 hnot5))))))

/-! ## Section 4: Repaired Bounded-Universality Characterization and Witness Bounds (Lemma 21) -/

/-- The start vertex always lies in `pathVerts p pi`. -/
private theorem mem_pathVerts_head {alpha Q : Type} (p : Q) (pi : List (OCNEdge alpha Q)) :
    Membership.mem (pathVerts p pi) p := by
  cases pi <;> simp [pathVerts]

/-- The endpoint of a valid path lies in `pathVerts p pi`. -/
private theorem mem_pathVerts_last {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q : Q} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A p pi q) : Membership.mem (pathVerts p pi) q := by
  induction hv with
  | nil p0 => simp [pathVerts]
  | @cons p0 r0 q0 e rest _ hd _ _ ih =>
    subst hd; simp only [pathVerts, List.mem_cons]; exact Or.inr ih

/-- Vertex membership in the left prefix lifts into `pathVerts p (pi1 ++ pi2)`. -/
private theorem mem_pathVerts_of_append_left {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r : Q} {pi1 pi2 : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi1 r) {v : Q} (hv : Membership.mem (pathVerts p pi1) v) :
    Membership.mem (pathVerts p (pi1 ++ pi2)) v := by
  induction h1 with
  | nil p0 =>
    simp only [pathVerts, List.mem_singleton] at hv
    subst hv
    simp only [List.nil_append]
    exact mem_pathVerts_head _ pi2
  | @cons p0 r0 q0 e rest _ hd _ _ ih =>
    subst hd
    simp only [pathVerts, List.mem_cons] at hv
    simp only [List.cons_append, pathVerts, List.mem_cons]
    cases hv with
    | inl hEq => exact Or.inl hEq
    | inr hTail => exact Or.inr (ih hTail)

/-- Vertex membership in the right suffix lifts into `pathVerts p (pi1 ++ pi2)`. -/
private theorem mem_pathVerts_of_append_right {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p r : Q} {pi1 pi2 : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi1 r) {v : Q} (hv : Membership.mem (pathVerts r pi2) v) :
    Membership.mem (pathVerts p (pi1 ++ pi2)) v := by
  rw [pathVerts_append h1, List.mem_append]
  exact Or.inr hv

/-- Every vertex of `pre ++ suf` also occurs in `pre ++ cyc ++ suf`. -/
private theorem mem_pathVerts_insert_cycle {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p x : Q} {pre cyc suf : List (OCNEdge alpha Q)}
    (hpre : ValidPath A p pre x) (hcyc : ValidPath A x cyc x) {v : Q}
    (hv : Membership.mem (pathVerts p (pre ++ suf)) v) :
    Membership.mem (pathVerts p (pre ++ cyc ++ suf)) v := by
  rw [pathVerts_append hpre, List.mem_append] at hv
  cases hv with
  | inl hL =>
    have hmemPre : Membership.mem (pathVerts p pre) v :=
      List.Sublist.subset (List.dropLast_sublist _) hL
    have hmemPC : Membership.mem (pathVerts p (pre ++ cyc)) v :=
      mem_pathVerts_of_append_left hpre hmemPre
    exact mem_pathVerts_of_append_left (validPath_append hpre hcyc) hmemPC
  | inr hR =>
    exact mem_pathVerts_of_append_right (validPath_append hpre hcyc) hR

/-- Every strictly positive cycle contains a simple strictly positive cycle as a reachable component
whose vertices all lie in the original cycle. -/
private theorem exists_simple_pos_cycle_in_pos_cycle {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} :
    forall (n : Nat) {p : Q} {delta : List (OCNEdge alpha Q)},
      delta.length = n -> ValidPath A p delta p -> 0 < pathEffect delta ->
      Exists fun y => Exists fun d1 => Exists fun posCyc => Exists fun d2 =>
        ValidPath A p d1 y /\ IsSimpleCycle A y posCyc /\ 0 < pathEffect posCyc /\
        ValidPath A y d2 p /\
        forall v, Membership.mem (pathVerts y posCyc) v -> Membership.mem (pathVerts p delta) v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p delta hlen hv hposEff
    have hposLen : 0 < delta.length := by
      cases delta with
      | nil => simp [pathEffect] at hposEff
      | cons _ _ => exact Nat.zero_lt_succ _
    cases exists_simple_cycle_in_cycle delta.length rfl hv hposLen with | intro x hx =>
      cases hx with | intro pre hpre =>
        cases hpre with | intro cyc hcyc =>
          cases hcyc with | intro suf hsuf =>
            by_cases hcp : 0 < pathEffect cyc
            . refine Exists.intro x (Exists.intro pre (Exists.intro cyc (Exists.intro suf
                (And.intro hsuf.2.1 (And.intro hsuf.2.2.1 (And.intro hcp (And.intro hsuf.2.2.2 ?_)))))))
              intro v hvCyc
              rw [hsuf.1]
              exact mem_pathVerts_of_append_left (validPath_append hsuf.2.1 hsuf.2.2.1.1)
                (mem_pathVerts_of_append_right hsuf.2.1 hvCyc)
            . have hremEff : 0 < pathEffect (pre ++ suf) := by
                have h1 : pathEffect delta = pathEffect pre + pathEffect cyc + pathEffect suf := by
                  rw [hsuf.1, pathEffect_append, pathEffect_append]
                rw [pathEffect_append]; omega
              have hlt : (pre ++ suf).length < n := by
                have h1 : delta.length = pre.length + cyc.length + suf.length := by
                  rw [hsuf.1, List.length_append, List.length_append]
                have hlenC := hsuf.2.2.1.2.1
                simp only [List.length_append]; omega
              cases ih (pre ++ suf).length hlt rfl (validPath_append hsuf.2.1 hsuf.2.2.2) hremEff with
              | intro y hy => cases hy with | intro d1 hd1 => cases hd1 with | intro posCyc hp =>
                cases hp with | intro d2 hd2 =>
                  refine Exists.intro y (Exists.intro d1 (Exists.intro posCyc (Exists.intro d2
                    (And.intro hd2.1 (And.intro hd2.2.1 (And.intro hd2.2.2.1
                      (And.intro hd2.2.2.2.1 ?_)))))))
                  intro v hvP
                  rw [hsuf.1]
                  exact mem_pathVerts_insert_cycle hsuf.2.1 hsuf.2.2.1.1 (hd2.2.2.2.2 v hvP)

/-- Every nonempty zero-effect cycle in any one-counter net visits at least one stable state. -/
theorem exists_stable_of_zero_cycle {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p : Q} {gamma : List (OCNEdge alpha Q)}
    (hv : ValidPath A p gamma p) (hpos : 0 < gamma.length) (hzero : pathEffect gamma = 0) :
    Exists fun r => Membership.mem (pathVerts p gamma) r /\ IsStableState A r := by
  cases exists_simple_cycle_in_cycle gamma.length rfl hv hpos with | intro x hx =>
    cases hx with | intro pre hpre =>
      cases hpre with | intro cyc hcyc =>
        cases hcyc with | intro suf hsuf =>
          have hsubCyc : forall v, Membership.mem (pathVerts x cyc) v ->
              Membership.mem (pathVerts p gamma) v := by
            intro v hvC
            rw [hsuf.1]
            exact mem_pathVerts_of_append_left (validPath_append hsuf.2.1 hsuf.2.2.1.1)
              (mem_pathVerts_of_append_right hsuf.2.1 hvC)
          by_cases hcz : pathEffect cyc = 0
          . cases obs3_shiftedCycle_good hsuf.2.2.1 (by omega) with | intro r hr =>
              cases hr with | intro cyc' h' =>
                refine Exists.intro r (And.intro (hsubCyc r h'.2.2.2) ?_)
                exact Or.inl (Exists.intro cyc' (And.intro h'.1 (by omega)))
          . by_cases hcp : 0 < pathEffect cyc
            . cases obs3_shiftedCycle_nadir hsuf.2.2.1 with | intro r hr =>
                cases hr with | intro u hu => cases hu with | intro v hvPair =>
                  have hgood : IsGoodCycle A r (v ++ u) := by
                    have hnad := hvPair.2.2.2.1
                    have heff := hvPair.2.2.2.2.2
                    have hmp : minPrefixEffect (v ++ u) = 0 := by have := hnad.2; omega
                    exact And.intro hnad.1 (And.intro (by omega) hmp)
                  have hrMemCyc : Membership.mem (pathVerts x cyc) r := by
                    rw [hvPair.1]
                    exact mem_pathVerts_of_append_left hvPair.2.1 (mem_pathVerts_last hvPair.2.1)
                  let sp := suf ++ pre
                  have hvSP : ValidPath A x sp x := validPath_append hsuf.2.2.2 hsuf.2.1
                  let chi := v ++ sp ++ sp ++ u
                  have hvChi : ValidPath A r chi r :=
                    validPath_append (validPath_append (validPath_append hvPair.2.2.1 hvSP) hvSP) hvPair.2.1
                  have heffChi : pathEffect chi < 0 := by
                    have hgamEff : pathEffect pre + pathEffect cyc + pathEffect suf = 0 := by
                      rw [<- pathEffect_append, <- pathEffect_append, <- hsuf.1, hzero]
                    have hvuEff : pathEffect v + pathEffect u = pathEffect cyc := by
                      rw [<- pathEffect_append]; exact hvPair.2.2.2.2.2
                    simp only [chi, sp, pathEffect_append]; omega
                  refine Exists.intro r (And.intro (hsubCyc r hrMemCyc) ?_)
                  exact Or.inr (And.intro
                    (Exists.intro (v ++ u) (And.intro hgood (by rw [hvPair.2.2.2.2.2]; exact hcp)))
                    (Exists.intro chi (And.intro hvChi heffChi)))
            . have hcneg : pathEffect cyc < 0 := by omega
              let delta := suf ++ pre
              have hvDelta : ValidPath A x delta x := validPath_append hsuf.2.2.2 hsuf.2.1
              have heffDelta : 0 < pathEffect delta := by
                have hgamEff : pathEffect pre + pathEffect cyc + pathEffect suf = 0 := by
                  rw [<- pathEffect_append, <- pathEffect_append, <- hsuf.1, hzero]
                simp only [delta, pathEffect_append]; omega
              have hsubDelta : forall w, Membership.mem (pathVerts x delta) w ->
                  Membership.mem (pathVerts p gamma) w := by
                intro w hw
                rw [hsuf.1]
                simp only [delta] at hw
                rw [pathVerts_append hsuf.2.2.2, List.mem_append] at hw
                cases hw with
                | inl hS =>
                  exact mem_pathVerts_of_append_right (validPath_append hsuf.2.1 hsuf.2.2.1.1)
                    (List.Sublist.subset (List.dropLast_sublist _) hS)
                | inr hP =>
                  exact mem_pathVerts_of_append_left (validPath_append hsuf.2.1 hsuf.2.2.1.1)
                    (mem_pathVerts_of_append_left hsuf.2.1 hP)
              cases exists_simple_pos_cycle_in_pos_cycle delta.length rfl hvDelta heffDelta with
              | intro y hy => cases hy with | intro d1 hd1 => cases hd1 with | intro posCyc hp =>
                cases hp with | intro d2 hd2 =>
                  cases obs3_shiftedCycle_nadir hd2.2.1 with | intro r hr =>
                    cases hr with | intro u hu => cases hu with | intro v hvPair =>
                      have hgood : IsGoodCycle A r (v ++ u) := by
                        have hnad := hvPair.2.2.2.1
                        have heff := hvPair.2.2.2.2.2
                        have hposP := hd2.2.2.1
                        have hmp : minPrefixEffect (v ++ u) = 0 := by have := hnad.2; omega
                        exact And.intro hnad.1 (And.intro (by omega) hmp)
                      have hrMemP : Membership.mem (pathVerts y posCyc) r := by
                        rw [hvPair.1]
                        exact mem_pathVerts_of_append_left hvPair.2.1 (mem_pathVerts_last hvPair.2.1)
                      let tau1 := v ++ d2
                      let tau2 := d1 ++ u
                      have hvT1 : ValidPath A r tau1 x := validPath_append hvPair.2.2.1 hd2.2.2.2.1
                      have hvT2 : ValidPath A x tau2 r := validPath_append hd2.1 hvPair.2.1
                      let s : Nat := (pathEffect (tau1 ++ tau2)).toNat + 1
                      let chi := tau1 ++ repeatPath s cyc ++ tau2
                      have hvChi : ValidPath A r chi r :=
                        validPath_append (validPath_append hvT1 (validPath_repeatPath hsuf.2.2.1.1 s)) hvT2
                      have heffChi : pathEffect chi < 0 := by
                        have hmul : (s : Int) * pathEffect cyc <= -(s : Int) := by
                          have h1 : (s : Int) * pathEffect cyc <= (s : Int) * (-1) :=
                            Int.mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg s)
                          omega
                        have hsGe : pathEffect (tau1 ++ tau2) + 1 <= (s : Int) := by simp only [s]; omega
                        simp only [chi, pathEffect_append, repeatPath_effect]
                        simp only [pathEffect_append] at hsGe
                        omega
                      refine Exists.intro r (And.intro (hsubDelta r (hd2.2.2.2.2 r hrMemP)) ?_)
                      exact Or.inr (And.intro
                        (Exists.intro (v ++ u) (And.intro hgood (by rw [hvPair.2.2.2.2.2]; exact hd2.2.2.1)))
                        (Exists.intro chi (And.intro hvChi heffChi)))

/-- Uniqueness of the destination state determined by a valid path from a given start state. -/
private theorem validPath_dst_unique {alpha Q : Type} [Finite alpha] [Finite Q]
    {A : CounterNet alpha Q 1} {p q1 q2 : Q} {pi : List (OCNEdge alpha Q)}
    (h1 : ValidPath A p pi q1) (h2 : ValidPath A p pi q2) : q1 = q2 := by
  induction h1 generalizing q2 with
  | nil _ => cases h2; rfl
  | cons _ hd1 _ _ ih =>
    cases h2 with
    | cons _ hd2 _ hrest2 =>
      rw [hd1] at hd2
      subst hd2
      exact ih hrest2

/-- Every prefix `pi.take i` has effect bounded below by `minPrefixEffect pi` and above by
`maxPrefixEffect pi`. -/
private theorem pathEffect_take_bounds {alpha Q : Type} (pi : List (OCNEdge alpha Q)) :
    forall i : Nat,
      minPrefixEffect pi <= pathEffect (pi.take i) /\
      pathEffect (pi.take i) <= maxPrefixEffect pi := by
  induction pi with
  | nil => intro i; simp [pathEffect, minPrefixEffect, maxPrefixEffect]
  | cons e rest ih =>
    intro i
    cases i with
    | zero =>
      simp only [List.take_zero, pathEffect]
      exact And.intro (minPrefixEffect_nonpos _) (maxPrefixEffect_nonneg _)
    | succ i' =>
      simp only [List.take_succ_cons, pathEffect, minPrefixEffect, maxPrefixEffect]
      have h := ih i'
      omega

/-- Every `b`-bounded valid path of length at least `|Q| * (b + 1)` visits a stable state (by
pigeonhole on `(state, counter)` pairs producing a zero-effect cycle). -/
theorem exists_stable_of_bounded_len_ge {alpha Q : Type} [Finite alpha] [Fintype Q]
    {A : CounterNet alpha Q 1} {s0 qf : Q} {c0 b : Nat} {pi : List (OCNEdge alpha Q)}
    (hv : ValidPath A s0 pi qf) (hbd : BoundedExecutable c0 b pi)
    (hlen : Fintype.card Q * (b + 1) <= pi.length) :
    Exists fun r => Membership.mem (pathVerts s0 pi) r /\ IsStableState A r := by
  have hsplit : forall i : Nat, Exists fun r =>
      ValidPath A s0 (pi.take i) r /\ ValidPath A r (pi.drop i) qf := fun i =>
    validPath_append_iff.mp (by rw [List.take_append_drop]; exact hv)
  let stateAt : Fin (pi.length + 1) -> Q := fun i => Classical.choose (hsplit i.val)
  have hstateSpec : forall i : Fin (pi.length + 1),
      ValidPath A s0 (pi.take i.val) (stateAt i) /\ ValidPath A (stateAt i) (pi.drop i.val) qf :=
    fun i => Classical.choose_spec (hsplit i.val)
  have hcntBounds : forall i : Fin (pi.length + 1),
      0 <= (c0 : Int) + pathEffect (pi.take i.val) /\
      (c0 : Int) + pathEffect (pi.take i.val) <= (b : Int) := by
    intro i
    have htb := pathEffect_take_bounds pi i.val
    have hex := hbd.1; have hmax := hbd.2
    simp only [ExecutableFrom] at hex
    omega
  let cntAt : Fin (pi.length + 1) -> Fin (b + 1) :=
    fun i => Fin.mk ((c0 : Int) + pathEffect (pi.take i.val)).toNat (by have := hcntBounds i; omega)
  let f : Fin (pi.length + 1) -> Prod Q (Fin (b + 1)) := fun i => (stateAt i, cntAt i)
  have hltCard : Fintype.card (Prod Q (Fin (b + 1))) < Fintype.card (Fin (pi.length + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  cases Fintype.exists_ne_map_eq_of_card_lt f hltCard with | intro a ha =>
    cases ha with | intro a' haa =>
      have hne : Not (a.val = a'.val) := fun h => haa.1 (Fin.ext h)
      have hExtract : forall (i j : Fin (pi.length + 1)), i.val < j.val -> f i = f j ->
          Exists fun r => Membership.mem (pathVerts s0 pi) r /\ IsStableState A r := by
        intro i j hij hEq
        have hstEq : stateAt i = stateAt j := congrArg Prod.fst hEq
        have hcntEq : (cntAt i).val = (cntAt j).val := congrArg Fin.val (congrArg Prod.snd hEq)
        let pre := pi.take i.val
        let mid := (pi.drop i.val).take (j.val - i.val)
        let suf := pi.drop j.val
        have htakeJ : pi.take j.val = pre ++ mid := by
          have h1 : j.val = i.val + (j.val - i.val) := by omega
          conv => lhs; rw [h1, List.take_add]
        have hpiEq : pi = pre ++ mid ++ suf := by
          rw [<- htakeJ, List.take_append_drop]
        have hvi : ValidPath A s0 pre (stateAt i) := (hstateSpec i).1
        have hvj : ValidPath A s0 (pre ++ mid) (stateAt i) := by
          rw [<- htakeJ, hstEq]; exact (hstateSpec j).1
        have hvsuf : ValidPath A (stateAt i) suf qf := by
          rw [hstEq]; exact (hstateSpec j).2
        cases validPath_append_iff.mp hvj with | intro m hm =>
          have hmEq : m = stateAt i := validPath_dst_unique hm.1 hvi
          subst hmEq
          have hmidPos : 0 < mid.length := by
            simp only [mid, List.length_take, List.length_drop]
            have := j.isLt; omega
          have hmidEff : pathEffect mid = 0 := by
            have hbi := hcntBounds i; have hbj := hcntBounds j
            simp only [cntAt] at hcntEq
            have heqInt : (c0 : Int) + pathEffect (pi.take i.val) =
                (c0 : Int) + pathEffect (pi.take j.val) := by omega
            rw [htakeJ, pathEffect_append] at heqInt
            dsimp only [pre] at heqInt
            omega
          cases exists_stable_of_zero_cycle hm.2 hmidPos hmidEff with | intro r hr =>
            refine Exists.intro r (And.intro ?_ hr.2)
            rw [hpiEq]
            exact mem_pathVerts_of_append_left (validPath_append hvi hm.2)
              (mem_pathVerts_of_append_right hvi hr.1)
      by_cases hlt : a.val < a'.val
      . exact hExtract a a' hlt haa.2
      . exact hExtract a' a (by omega) haa.2.symm

/-- **Lemma 21 (Almagor, Boker, Hofman, and Totzke 2020 -- repaired exact characterization):**
A singleton-alphabet one-counter net is bounded-universal from `(s0, c0)` iff it is universal from
`(s0, c0)` and `N \ StableLangFrom A s0 c0` is finite. -/
theorem lem21_bounded_univ_char {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) :
    IsBoundedUniversal A s0 c0 <->
      IsUniversalFrom A s0 c0 /\
      Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n := by
  constructor
  . intro hbu
    cases hbu with | intro b hb =>
      have huniv : IsUniversalFrom A s0 c0 := by
        intro w
        have hbw := hb w
        rw [boundedLangFrom_iff_path] at hbw
        rw [langFrom_iff_path]
        cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1 (And.intro hpi.2.2.1 hpi.2.2.2.1))))
      refine And.intro huniv (Exists.intro (Fintype.card Q * (b + 1)) (fun n hn => ?_))
      have hbw := hb (unaryWord n)
      rw [boundedLangFrom_iff_path] at hbw
      cases hbw with | intro qf hqf => cases hqf with | intro pi hpi =>
        have hlen : pi.length = n := by
          have hw := congrArg List.length hpi.2.2.1
          rw [pathWord_length, unaryWord_length] at hw; exact hw
        cases exists_stable_of_bounded_len_ge hpi.1 hpi.2.2.2 (by omega) with | intro r hr =>
          cases validPath_split_of_mem_pathVerts hpi.1 hr.1 with | intro pi1 h1 =>
            cases h1 with | intro pi2 h2 =>
              refine Exists.intro r (And.intro hr.2 (Exists.intro qf (Exists.intro pi1 (Exists.intro pi2
                (And.intro h2.2.1 (And.intro h2.2.2 (And.intro hpi.2.1 (And.intro ?_ ?_))))))))
              . rw [<- h2.1]; exact hpi.2.2.2.1
              . rw [<- List.length_append, <- h2.1, hlen]
  . intro h
    cases h.2 with | intro N0 hN0 =>
      let M := maxAbsEffect A
      let bStable := stableCounterBound (Fintype.card Q) M c0
      let bShort := c0 + N0 * M
      refine Exists.intro (max bStable bShort) (fun w => ?_)
      have hwEq : w = unaryWord w.length := by
        induction w with
        | nil => rfl
        | cons u rest ih =>
          cases u
          simp only [List.length_cons, unaryWord, List.replicate_succ]
          exact congrArg (List.cons ()) ih
      rw [hwEq]
      by_cases hge : N0 <= w.length
      . exact boundedLangFrom_mono A s0 c0 (Nat.le_max_left bStable bShort) (unaryWord w.length)
          (thm19_stable_lang_bounded A (hN0 w.length hge))
      . have hlang := h.1 (unaryWord w.length)
        rw [langFrom_iff_path] at hlang
        rw [boundedLangFrom_iff_path]
        cases hlang with | intro qf hqf => cases hqf with | intro pi hpi =>
          have hlen : pi.length = w.length := by
            have hw := congrArg List.length hpi.2.2.1
            rw [pathWord_length, unaryWord_length] at hw; exact hw
          have hbd := validPath_effect_bounds hpi.1
          have hmaxLe : (c0 : Int) + maxPrefixEffect pi <= ((max bStable bShort : Nat) : Int) := by
            have h1 : maxPrefixEffect pi <= ((pi.length * M : Nat) : Int) := hbd.2.1
            have h2 : pi.length * M <= N0 * M := Nat.mul_le_mul_right M (by omega)
            have h3 : bShort <= max bStable bShort := Nat.le_max_right bStable bShort
            dsimp only [bShort] at h3
            omega
          exact Exists.intro qf (Exists.intro pi
            (And.intro hpi.1 (And.intro hpi.2.1
              (And.intro hpi.2.2.1 (And.intro hpi.2.2.2 hmaxLe)))))

/-- Concrete `3`-state one-counter net refuting the published NFA-universality wording of Lemma 21:
`L_N(0) = N` and `N \ S` is finite (`S` contains all `n >= 2`), yet `n = 1` fails executability
from `c_0 = 0` so the net is neither universal nor bounded-universal. -/
private def refLem21OCN : CounterNet Unit (Fin 3) 1 where
  init := {Fin.mk 0 (by decide)}
  final := {Fin.mk 0 (by decide), Fin.mk 2 (by decide)}
  trans :=
    {(Fin.mk 0 (by decide), (), eff1 (-1), Fin.mk 2 (by decide)),
     (Fin.mk 0 (by decide), (), eff1 0, Fin.mk 1 (by decide)),
     (Fin.mk 1 (by decide), (), eff1 0, Fin.mk 2 (by decide)),
     (Fin.mk 2 (by decide), (), eff1 0, Fin.mk 2 (by decide))}

/-- **Lemma 21 Published NFA-Universality Refutation Witness (`3` states):**
In `refLem21OCN` (`s_0 = 0`, `c_0 = 0`, `final = {0, 2}`), the underlying NFA is universal
(`forall n, UnaryNFALang refLem21OCN 0 n`) and `StableLangFrom refLem21OCN 0 0 n` holds for all
`n >= 2` (so `N \ S` is finite), yet `n = 1` is rejected from `c_0 = 0` and therefore
`Not (IsBoundedUniversal refLem21OCN 0 0)`. -/
theorem lem21_published_nfa_refutation :
    let q0 : Fin 3 := Fin.mk 0 (by decide)
    (forall n, UnaryNFALang refLem21OCN q0 n) /\
    (forall n, 2 <= n -> StableLangFrom refLem21OCN q0 0 n) /\
    Not (UnaryLangFrom refLem21OCN q0 0 1) /\
    Not (IsBoundedUniversal refLem21OCN q0 0) := by
  let q0 : Fin 3 := Fin.mk 0 (by decide)
  let q1 : Fin 3 := Fin.mk 1 (by decide)
  let q2 : Fin 3 := Fin.mk 2 (by decide)
  let e02 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := -1, dst := q2 }
  let e01 : OCNEdge Unit (Fin 3) := { src := q0, sym := (), eff := 0, dst := q1 }
  let e12 : OCNEdge Unit (Fin 3) := { src := q1, sym := (), eff := 0, dst := q2 }
  let e22 : OCNEdge Unit (Fin 3) := { src := q2, sym := (), eff := 0, dst := q2 }
  have h02 : HasEdge refLem21OCN e02 := by simp [HasEdge, refLem21OCN, e02, q0, q2]
  have h01 : HasEdge refLem21OCN e01 := by simp [HasEdge, refLem21OCN, e01, q0, q1]
  have h12 : HasEdge refLem21OCN e12 := by simp [HasEdge, refLem21OCN, e12, q1, q2]
  have h22 : HasEdge refLem21OCN e22 := by simp [HasEdge, refLem21OCN, e22, q2]
  have hfin0 : Membership.mem refLem21OCN.final q0 := by simp [refLem21OCN, q0]
  have hfin2 : Membership.mem refLem21OCN.final q2 := by simp [refLem21OCN, q2]
  have hv22 : ValidPath refLem21OCN q2 [e22] q2 := ValidPath.cons rfl rfl h22 (ValidPath.nil q2)
  have hgood2 : IsGoodCycle refLem21OCN q2 [e22] := by
    refine And.intro (And.intro hv22 (And.intro (by decide) (by simp [pathVerts])))
      (And.intro (by decide) (by decide))
  have hstab2 : IsStableState refLem21OCN q2 := Or.inl (Exists.intro [e22] (And.intro hgood2 rfl))
  have hge2 : forall n, 2 <= n -> StableLangFrom refLem21OCN q0 0 n := by
    intro n hn
    have hvPre : ValidPath refLem21OCN q0 [e01, e12] q2 :=
      ValidPath.cons rfl rfl h01 (ValidPath.cons rfl rfl h12 (ValidPath.nil q2))
    have hvSuf : ValidPath refLem21OCN q2 (repeatPath (n - 2) [e22]) q2 :=
      validPath_repeatPath hv22 (n - 2)
    have hrepMin : minPrefixEffect (repeatPath (n - 2) [e22]) = 0 :=
      repeatPath_minPrefixEffect_good (gamma := [e22]) (by decide) (by decide) (n - 2)
    refine Exists.intro q2 (And.intro hstab2 (Exists.intro q2 (Exists.intro [e01, e12]
      (Exists.intro (repeatPath (n - 2) [e22])
        (And.intro hvPre (And.intro hvSuf (And.intro hfin2 (And.intro ?_ ?_))))))))
    . simp only [ExecutableFrom, minPrefixEffect_append, hrepMin]; decide
    . simp only [List.length_cons, List.length_nil, repeatPath_length]; omega
  have hnfa : forall n, UnaryNFALang refLem21OCN q0 n := by
    intro n
    rw [unaryNFALang_iff]
    cases n with
    | zero => exact Exists.intro q0 (Exists.intro [] (And.intro (ValidPath.nil q0) (And.intro hfin0 rfl)))
    | succ k =>
      cases k with
      | zero =>
        exact Exists.intro q2 (Exists.intro [e02]
          (And.intro (ValidPath.cons rfl rfl h02 (ValidPath.nil q2)) (And.intro hfin2 rfl)))
      | succ k' =>
        have hs := stableLangFrom_sub_unaryLangFrom (hge2 (k' + 2) (by omega))
        exact (unaryNFALang_iff refLem21OCN q0 (k' + 2)).mp (unaryLangFrom_sub_unaryNFALang hs)
  have hnot1 : Not (UnaryLangFrom refLem21OCN q0 0 1) := by
    rw [unaryLangFrom_iff]
    intro h
    cases h with | intro qf hqf => cases hqf with | intro pi hpi =>
      cases pi with
      | nil => simp at hpi
      | cons e rest =>
        cases rest with
        | cons _ _ => simp at hpi
        | nil =>
          cases hpi.1 with
          | cons hs hd he hnil =>
            cases hnil
            simp only [HasEdge, refLem21OCN, Finset.mem_insert, Finset.mem_singleton,
              Prod.mk.injEq] at he
            rcases he with h | h | h | h
            . have heff : e.eff = -1 := eff1_inj h.2.2.1
              have hex := hpi.2.2.1
              simp only [ExecutableFrom, minPrefixEffect, heff] at hex; omega
            . have hqfEq : qf = q1 := by rw [<- hd]; exact h.2.2.2
              have hf := hpi.2.1
              rw [hqfEq] at hf
              simp only [refLem21OCN, Finset.mem_insert, Finset.mem_singleton] at hf
              rcases hf with h0 | h2
              . exact absurd h0 (by decide)
              . exact absurd h2 (by decide)
            . have hsrc := h.1; rw [hs] at hsrc; exact absurd hsrc (by decide)
            . have hsrc := h.1; rw [hs] at hsrc; exact absurd hsrc (by decide)
  have hnotBU : Not (IsBoundedUniversal refLem21OCN q0 0) := by
    intro hbu
    have huniv := (lem21_bounded_univ_char refLem21OCN q0 0).mp hbu
    exact hnot1 ((isUniversalFrom_unary_iff refLem21OCN q0 0).mp huniv.1 1)
  exact And.intro hnfa (And.intro hge2 (And.intro hnot1 hnotBU))

/-- Exponential product-DFA size ceiling `M_7(|Q|, M) = boundB7(|Q|, M)^|Q|` for bounded
universality witness checking. -/
def boundM7 (nQ M : Nat) : Nat :=
  boundB7 nQ M ^ nQ

/-- Helper enumerating all stable states of `A` as an explicit list of length `<= |Q|`. -/
private theorem exists_stable_state_list {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) :
    Exists fun ss : List Q =>
      ss.length <= Fintype.card Q /\
      forall r : Q, Membership.mem ss r <-> IsStableState A r := by
  classical
  let s := Finset.univ.filter (fun r : Q => IsStableState A r)
  refine Exists.intro s.toList (And.intro ?_ ?_)
  . rw [Finset.length_toList]
    exact Finset.card_le_univ s
  . intro r
    simp [s]

/-- Helper establishing `1 <= boundB7 nQ M`. -/
private theorem one_le_boundB7 (nQ M : Nat) : 1 <= boundB7 nQ M := by
  simp only [boundB7, stablePrefixBound]; omega

/-- Product-DFA equivalence for cofiniteness of `StableLangFrom A s0 c0`: cofiniteness holds iff
`StableLangFrom` holds for every length `>= stablePrefixBound |Q| M`, and iff no length in
`[boundM7 |Q| M, 2 * boundM7 |Q| M)` lies outside `StableLangFrom`. -/
theorem stableLangFrom_cofinite_iff {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    ((Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) <->
      (forall n, stablePrefixBound nQ M <= n -> StableLangFrom A s0 c0 n)) /\
    ((Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) <->
      Not (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        Not (StableLangFrom A s0 c0 n))) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let pref := stablePrefixBound nQ M
  have hB7pos : 1 <= boundB7 nQ M := one_le_boundB7 nQ M
  classical
  cases exists_stable_state_list A with | intro ss hss =>
    let k := ss.length
    have hkLe : k <= nQ := hss.1
    have hzeta : forall i : Fin k, Exists fun z =>
        ValidPath A (ss[i.val]'i.isLt) z (ss[i.val]'i.isLt) /\ 0 < z.length /\ pathEffect z = 0 /\
        z.length <= boundB5 nQ M /\ pathDepth z <= boundB5 nQ M /\
        (minPrefixEffect z = 0 \/ Exists fun eta => IsGoodCycle A (ss[i.val]'i.isLt) eta /\ 0 < pathEffect eta) :=
      fun i => lem17_stable_zero_cycle A ((hss.2 (ss[i.val]'i.isLt)).mp (List.getElem_mem i.isLt))
    let zetas : Fin k -> List (OCNEdge Unit Q) := fun i => Classical.choose (hzeta i)
    have hzetaSpec : forall i : Fin k,
        ValidPath A (ss[i.val]'i.isLt) (zetas i) (ss[i.val]'i.isLt) /\
        0 < (zetas i).length /\ pathEffect (zetas i) = 0 /\
        (zetas i).length <= boundB5 nQ M /\ pathDepth (zetas i) <= boundB5 nQ M /\
        (minPrefixEffect (zetas i) = 0 \/
          Exists fun eta => IsGoodCycle A (ss[i.val]'i.isLt) eta /\ 0 < pathEffect eta) :=
      fun i => Classical.choose_spec (hzeta i)
    let pers : Fin k -> Nat := fun i => (zetas i).length
    let S : Fin k -> Type := fun i => Fin (pref + pers i)
    let accs : forall i : Fin k, S i -> Bool :=
      fun i => Classical.choose (lem20_stable_state_lasso_dfa A s0 (ss[i.val]'i.isLt) c0
        (hzetaSpec i).1 (hzetaSpec i).2.1 (hzetaSpec i).2.2.1 (hzetaSpec i).2.2.2.1
        (hzetaSpec i).2.2.2.2.1 (hzetaSpec i).2.2.2.2.2)
    have haccSpec : forall i : Fin k,
        Fintype.card (S i) <= boundB7 nQ M /\
        forall n, (lassoDFA pref (pers i) (hzetaSpec i).2.1 (accs i)).accepts (unaryWord n) <->
          UnaryLangVia A s0 c0 (ss[i.val]'i.isLt) n :=
      fun i => Classical.choose_spec (lem20_stable_state_lasso_dfa A s0 (ss[i.val]'i.isLt) c0
        (hzetaSpec i).1 (hzetaSpec i).2.1 (hzetaSpec i).2.2.1 (hzetaSpec i).2.2.2.1
        (hzetaSpec i).2.2.2.2.1 (hzetaSpec i).2.2.2.2.2)
    let compD : forall i : Fin k, RS59DFA (S i) Unit :=
      fun i => RS59DFA.complementDFA (lassoDFA pref (pers i) (hzetaSpec i).2.1 (accs i))
    let D := piInterDFA compD
    have hDacc : forall n, D.accepts (unaryWord n) <-> Not (StableLangFrom A s0 c0 n) := by
      intro n
      rw [piInterDFA_accepts]
      constructor
      . intro hAll hStab
        cases hStab with | intro r hr =>
          have hmem : Membership.mem ss r := (hss.2 r).mpr hr.1
          cases List.mem_iff_getElem.mp hmem with | intro idx hidx =>
            cases hidx with | intro hilt heq =>
              let i : Fin k := Fin.mk idx hilt
              have hi := hAll i
              simp only [compD] at hi
              rw [RS59DFA.complementDFA_accepts, (haccSpec i).2 n] at hi
              have hrEq : ss[i.val]'i.isLt = r := heq
              rw [hrEq] at hi
              exact hi hr.2
      . intro hNotS i
        simp only [compD]
        rw [RS59DFA.complementDFA_accepts, (haccSpec i).2 n]
        intro hvia
        exact hNotS (Exists.intro (ss[i.val]'i.isLt)
          (And.intro ((hss.2 _).mp (List.getElem_mem i.isLt)) hvia))
    have hDcard : Fintype.card (forall i : Fin k, S i) <= boundM7 nQ M := by
      have h1 : Fintype.card (forall i : Fin k, S i) <= boundB7 nQ M ^ k :=
        piInterDFA_card_le (boundB7 nQ M) (fun i => (haccSpec i).1)
      have h2 : boundB7 nQ M ^ k <= boundB7 nQ M ^ nQ := Nat.pow_le_pow_right hB7pos hkLe
      exact Nat.le_trans h1 h2
    have hper : forall i : Fin k, forall m, pref <= m ->
        ((compD i).accepts (unaryWord (m + pers i)) <-> (compD i).accepts (unaryWord m)) := by
      intro i m hm
      simp only [compD, RS59DFA.complementDFA_accepts]
      exact not_congr (lassoDFA_eventually_periodic pref (pers i) (hzetaSpec i).2.1 (accs i) hm)
    have hpart1 : (Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) <->
        (forall n, pref <= n -> StableLangFrom A s0 c0 n) := by
      constructor
      . intro hCof n hn
        cases hCof with | intro N0 hN0 =>
          apply Classical.byContradiction
          intro hNotS
          have hinf := piInterDFA_infinite_of_periodic_ge compD pref pers
            (fun i => (hzetaSpec i).2.1) hper hn ((hDacc n).mpr hNotS)
          cases hinf N0 with | intro m hm =>
            exact ((hDacc m).mp hm.2) (hN0 m hm.1)
      . intro hAll
        exact Exists.intro pref hAll
    have hwit := (unaryDFA_infinite_iff_witness D hDcard).2.1
    have hpart2 : (Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) <->
        Not (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
          Not (StableLangFrom A s0 c0 n)) := by
      constructor
      . intro hCof hEx
        cases hCof with | intro N0 hN0 =>
          cases hEx with | intro m hm =>
            have hinf := hwit.mpr (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 ((hDacc m).mpr hm.2.2))))
            cases hinf N0 with | intro n hn =>
              exact ((hDacc n).mp hn.2) (hN0 n hn.1)
      . intro hNoWit
        apply Classical.byContradiction
        intro hNotCof
        have hinf : forall K, Exists fun n => K <= n /\ D.accepts (unaryWord n) := by
          intro K
          apply Classical.byContradiction
          intro hNoK
          apply hNotCof
          refine Exists.intro K (fun n hn => Classical.byContradiction (fun hnotS => ?_))
          exact hNoK (Exists.intro n (And.intro hn ((hDacc n).mpr hnotS)))
        cases hwit.mp hinf with | intro m hm =>
          exact hNoWit (Exists.intro m (And.intro hm.1 (And.intro hm.2.1 ((hDacc m).mp hm.2.2))))
    exact And.intro hpart1 hpart2

/-- Prefix-bounded characterization of bounded universality: bounded universality holds iff every
short length `n < stablePrefixBound |Q| M` belongs to `UnaryLangFrom A s0 c0` and
`N \ StableLangFrom A s0 c0` is finite. -/
theorem lem21_bounded_univ_prefix_char {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    IsBoundedUniversal A s0 c0 <->
      (forall n, n < stablePrefixBound nQ M -> UnaryLangFrom A s0 c0 n) /\
      (Exists fun N0 => forall n, N0 <= n -> StableLangFrom A s0 c0 n) := by
  rw [lem21_bounded_univ_char A s0 c0, isUniversalFrom_unary_iff]
  have hstep := (stableLangFrom_cofinite_iff A s0 c0).1
  dsimp only
  constructor
  . intro h; exact And.intro (fun n _ => h.1 n) h.2
  . intro h
    refine And.intro (fun n => ?_) h.2
    by_cases hlt : n < stablePrefixBound (Fintype.card Q) (maxAbsEffect A)
    . exact h.1 n hlt
    . exact stableLangFrom_sub_unaryLangFrom (hstep.mp h.2 n (by omega))

/-- Exact two-branch witness characterization for non-bounded-universality (analogue of Lemma 9):
bounded universality fails iff either some short length `n < stablePrefixBound |Q| M` lies outside
`UnaryLangFrom A s0 c0`, or some large witness `n in [boundM7 |Q| M, 2 * boundM7 |Q| M)` lies
outside `StableLangFrom A s0 c0`. -/
theorem lem21_bounded_univ_witness_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    Not (IsBoundedUniversal A s0 c0) <->
      (Exists fun n => n < stablePrefixBound nQ M /\ Not (UnaryLangFrom A s0 c0 n)) \/
      (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        Not (StableLangFrom A s0 c0 n)) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  have hpref := lem21_bounded_univ_prefix_char A s0 c0
  have hcof := (stableLangFrom_cofinite_iff A s0 c0).2
  dsimp only at hpref hcof
  dsimp only
  rw [hpref, hcof]
  constructor
  . intro hNot
    apply Classical.byContradiction
    intro hNoDisj
    apply hNot
    refine And.intro (fun n hlt => Classical.byContradiction (fun hnotU =>
      hNoDisj (Or.inl (Exists.intro n (And.intro hlt hnotU))))) ?_
    intro hEx
    exact hNoDisj (Or.inr hEx)
  . intro hDisj hBoth
    cases hDisj with
    | inl hSmall =>
      cases hSmall with | intro n hn => exact hn.2 (hBoth.1 n hn.1)
    | inr hLarge =>
      exact hBoth.2 hLarge

/-! ## Section 5: Unary `coNP` and Binary `coNP^NP` Complexity Certificates (Theorem 22) -/

/-- **Theorem 22 (Unary-Encoding `coNP` Certificate, Almagor-Boker-Hofman-Totzke 2020):**
Non-bounded-universality of a unary-weight singleton-alphabet OCN admits an explicit two-branch
certificate: either a short witness `n < stablePrefixBound |Q| M` rejected by `dpAcceptsUnary`, or
a binary-encoded witness `n in [boundM7 |Q| M, 2 * boundM7 |Q| M)` rejected by all `k <= |Q|`
polynomial-size stable-state lasso DFAs via `lassoAcceptsFast`. -/
theorem thm22_unary_bounded_univ_cert {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {edges : List (OCNEdge Unit Q)}
    {isFinal : Q -> Bool} {states : List Q}
    (hEdges : forall e, Membership.mem edges e <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (hStates : forall q, Membership.mem states q)
    (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    let pref := stablePrefixBound nQ M
    Exists fun k : Nat => Exists fun pers : Fin k -> Nat => Exists fun hperPos : forall i, 0 < pers i =>
      Exists fun accs : forall i : Fin k, Fin (pref + pers i) -> Bool =>
        k <= nQ /\
        (forall i : Fin k, pref + pers i <= boundB7 nQ M) /\
        (Not (IsBoundedUniversal A s0 c0) <->
          (Exists fun n => n < pref /\ dpAcceptsUnary edges isFinal states s0 c0 n = false) \/
          (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false)) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  let pref := stablePrefixBound nQ M
  classical
  cases exists_stable_state_list A with | intro ss hss =>
    let k := ss.length
    have hzeta : forall i : Fin k, Exists fun z =>
        ValidPath A (ss[i.val]'i.isLt) z (ss[i.val]'i.isLt) /\ 0 < z.length /\ pathEffect z = 0 /\
        z.length <= boundB5 nQ M /\ pathDepth z <= boundB5 nQ M /\
        (minPrefixEffect z = 0 \/ Exists fun eta => IsGoodCycle A (ss[i.val]'i.isLt) eta /\ 0 < pathEffect eta) :=
      fun i => lem17_stable_zero_cycle A ((hss.2 (ss[i.val]'i.isLt)).mp (List.getElem_mem i.isLt))
    let zetas : Fin k -> List (OCNEdge Unit Q) := fun i => Classical.choose (hzeta i)
    have hzetaSpec : forall i : Fin k,
        ValidPath A (ss[i.val]'i.isLt) (zetas i) (ss[i.val]'i.isLt) /\
        0 < (zetas i).length /\ pathEffect (zetas i) = 0 /\
        (zetas i).length <= boundB5 nQ M /\ pathDepth (zetas i) <= boundB5 nQ M /\
        (minPrefixEffect (zetas i) = 0 \/
          Exists fun eta => IsGoodCycle A (ss[i.val]'i.isLt) eta /\ 0 < pathEffect eta) :=
      fun i => Classical.choose_spec (hzeta i)
    let pers : Fin k -> Nat := fun i => (zetas i).length
    let hperPos : forall i : Fin k, 0 < pers i := fun i => (hzetaSpec i).2.1
    let accs : forall i : Fin k, Fin (pref + pers i) -> Bool :=
      fun i => Classical.choose (lem20_stable_state_lasso_dfa A s0 (ss[i.val]'i.isLt) c0
        (hzetaSpec i).1 (hzetaSpec i).2.1 (hzetaSpec i).2.2.1 (hzetaSpec i).2.2.2.1
        (hzetaSpec i).2.2.2.2.1 (hzetaSpec i).2.2.2.2.2)
    have haccSpec : forall i : Fin k,
        Fintype.card (Fin (pref + pers i)) <= boundB7 nQ M /\
        forall n, (lassoDFA pref (pers i) (hperPos i) (accs i)).accepts (unaryWord n) <->
          UnaryLangVia A s0 c0 (ss[i.val]'i.isLt) n :=
      fun i => Classical.choose_spec (lem20_stable_state_lasso_dfa A s0 (ss[i.val]'i.isLt) c0
        (hzetaSpec i).1 (hzetaSpec i).2.1 (hzetaSpec i).2.2.1 (hzetaSpec i).2.2.2.1
        (hzetaSpec i).2.2.2.2.1 (hzetaSpec i).2.2.2.2.2)
    refine Exists.intro k (Exists.intro pers (Exists.intro hperPos (Exists.intro accs
      (And.intro hss.1 (And.intro ?_ ?_)))))
    . intro i
      have h1 := (haccSpec i).1
      rw [lassoDFA_card] at h1; exact h1
    . have hwit := lem21_bounded_univ_witness_bound A s0 c0
      dsimp only at hwit
      rw [hwit]
      have hsmall : (Exists fun n => n < pref /\ Not (UnaryLangFrom A s0 c0 n)) <->
          (Exists fun n => n < pref /\ dpAcceptsUnary edges isFinal states s0 c0 n = false) := by
        constructor
        . intro h; cases h with | intro n hn =>
            refine Exists.intro n (And.intro hn.1 ?_)
            cases hd : dpAcceptsUnary edges isFinal states s0 c0 n with
            | false => rfl
            | true => exact absurd ((dpAcceptsUnary_iff hEdges hFinal hStates s0 c0 n).mp hd) hn.2
        . intro h; cases h with | intro n hn =>
            refine Exists.intro n (And.intro hn.1 ?_)
            intro hu
            have htr := (dpAcceptsUnary_iff hEdges hFinal hStates s0 c0 n).mpr hu
            rw [hn.2] at htr; cases htr
      have hlarge : (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
            Not (StableLangFrom A s0 c0 n)) <->
          (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false) := by
        have hstabIff : forall n, Not (StableLangFrom A s0 c0 n) <->
            forall i : Fin k, lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n = false := by
          intro n
          constructor
          . intro hns i
            cases hf : lassoAcceptsFast pref (pers i) (hperPos i) (accs i) n with
            | false => rfl
            | true =>
              rw [lassoAcceptsFast_eq_acceptsBool] at hf
              have hvia := ((haccSpec i).2 n).mp hf
              exact absurd (Exists.intro (ss[i.val]'i.isLt)
                (And.intro ((hss.2 _).mp (List.getElem_mem i.isLt)) hvia)) hns
          . intro hall hs
            cases hs with | intro r hr =>
              have hmem := (hss.2 r).mpr hr.1
              cases List.mem_iff_getElem.mp hmem with | intro idx hidx =>
                cases hidx with | intro hilt heq =>
                  let i : Fin k := Fin.mk idx hilt
                  have hf := hall i
                  rw [lassoAcceptsFast_eq_acceptsBool] at hf
                  have htr : (lassoDFA pref (pers i) (hperPos i) (accs i)).accepts (unaryWord n) := by
                    rw [(haccSpec i).2 n]
                    have hrEq : ss[i.val]'i.isLt = r := heq
                    rw [hrEq]; exact hr.2
                  have htrB : (lassoDFA pref (pers i) (hperPos i) (accs i)).acceptsBool (unaryWord n) = true :=
                    htr
                  rw [hf] at htrB; cases htrB
        constructor
        . intro h; cases h with | intro n hn =>
            exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hstabIff n).mp hn.2.2)))
        . intro h; cases h with | intro n hn =>
            exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hstabIff n).mpr hn.2.2)))
      exact or_congr hsmall hlarge

/-- **Theorem 22 (Binary-Encoding `NP^NP` / `coNP^NP` Certificate, Almagor-Boker-Hofman-Totzke 2020):**
For binary-encoded weights, non-bounded-universality of a singleton-alphabet OCN holds iff either
some binary length `n < stablePrefixBound |Q| M` admits no passing short `LinearForm` certificate
in `A`, or some binary length `n in [boundM7 |Q| M, 2 * boundM7 |Q| M)` admits no passing short
`LinearForm` certificate in `visitOCN A r` for any stable state `r`. -/
theorem thm22_binary_bounded_univ_sigma2_cert {Q : Type} [Fintype Q] [DecidableEq Q]
    (A : CounterNet Unit Q 1) {hasE : OCNEdge Unit Q -> Bool} {isFinal : Q -> Bool}
    (hE : forall e, hasE e = true <-> HasEdge A e)
    (hFinal : forall q, isFinal q = true <-> Membership.mem A.final q)
    (s0 : Q) (c0 : Nat) :
    let nQ := Fintype.card Q
    let M := maxAbsEffect A
    Not (IsBoundedUniversal A s0 c0) <->
      (Exists fun n => n < stablePrefixBound nQ M /\
        forall qf lf, verifyLinearFormCert hasE isFinal s0 c0 n qf lf = false) \/
      (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        forall r : Q, IsStableState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false) := by
  let nQ := Fintype.card Q
  let M := maxAbsEffect A
  have hwit := lem21_bounded_univ_witness_bound A s0 c0
  dsimp only at hwit
  rw [hwit]
  have hsmall : (Exists fun n => n < stablePrefixBound nQ M /\ Not (UnaryLangFrom A s0 c0 n)) <->
      (Exists fun n => n < stablePrefixBound nQ M /\
        forall qf lf, verifyLinearFormCert hasE isFinal s0 c0 n qf lf = false) := by
    constructor
    . intro h; cases h with | intro n hn =>
        refine Exists.intro n (And.intro hn.1 (fun qf lf => ?_))
        cases hv : verifyLinearFormCert hasE isFinal s0 c0 n qf lf with
        | false => rfl
        | true =>
          exact absurd ((verifyLinearFormCert_iff hE hFinal s0 c0 n).mpr
            (Exists.intro qf (Exists.intro lf hv))) hn.2
    . intro h; cases h with | intro n hn =>
        refine Exists.intro n (And.intro hn.1 (fun hu => ?_))
        cases (verifyLinearFormCert_iff hE hFinal s0 c0 n).mp hu with | intro qf hqf =>
          cases hqf with | intro lf hlf =>
            rw [hn.2 qf lf] at hlf; cases hlf
  have hlarge : (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        Not (StableLangFrom A s0 c0 n)) <->
      (Exists fun n => boundM7 nQ M <= n /\ n < 2 * boundM7 nQ M /\
        forall r : Q, IsStableState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false) := by
    have hfinV : forall (r : Q) (qb : Prod Q Bool),
        (isFinal qb.1 && qb.2) = true <-> Membership.mem (visitOCN A r).final qb := by
      intro r qb
      simp only [visitOCN, Finset.mem_image, Bool.and_eq_true, hFinal]
      constructor
      . intro h; exact Exists.intro qb.1 (And.intro h.1 (by cases qb with | mk q1 b1 => simp only at h; rw [h.2]))
      . intro h; cases h with | intro q0 hq0 =>
          have h1 := hq0.2; subst h1; exact And.intro hq0.1 rfl
    have hnotStab : forall n, Not (StableLangFrom A s0 c0 n) <->
        forall r : Q, IsStableState A r ->
          forall qf lf,
            verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
              (s0, decide (s0 = r)) c0 n qf lf = false := by
      intro n
      constructor
      . intro hns r hr qf lf
        cases hv : verifyLinearFormCert (visitHasEdgeBool hasE r) (fun qb => isFinal qb.1 && qb.2)
            (s0, decide (s0 = r)) c0 n qf lf with
        | false => rfl
        | true =>
          have huV := (verifyLinearFormCert_iff (visitHasEdgeBool_iff hE r) (hfinV r)
            (s0, decide (s0 = r)) c0 n).mpr (Exists.intro qf (Exists.intro lf hv))
          have hvia := (unaryLangFrom_visitOCN_iff A s0 r c0 n).mp huV
          exact absurd (Exists.intro r (And.intro hr hvia)) hns
      . intro hall hs
        cases hs with | intro r hr =>
          have huV := (unaryLangFrom_visitOCN_iff A s0 r c0 n).mpr hr.2
          cases (verifyLinearFormCert_iff (visitHasEdgeBool_iff hE r) (hfinV r)
              (s0, decide (s0 = r)) c0 n).mp huV with | intro qf hqf =>
            cases hqf with | intro lf hlf =>
              rw [hall r hr.1 qf lf] at hlf; cases hlf
    constructor
    . intro h; cases h with | intro n hn =>
        exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hnotStab n).mp hn.2.2)))
    . intro h; cases h with | intro n hn =>
        exact Exists.intro n (And.intro hn.1 (And.intro hn.2.1 ((hnotStab n).mpr hn.2.2)))
  exact or_congr hsmall hlarge

end PNP.AlmagorBHT20UnaryBoundedUnivCore
