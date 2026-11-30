/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RSUVS11AndS12Calculi

/-!
# Level-1 Forward RSUV Proof Compiler & `PV₁` Graph Collapse (`V¹ → S¹₂`, Cook–Nguyen Thm V.4.25)

This module establishes the forward Level-1 RSUV proof compilers from two-sorted `V¹`
(`CookNguyenV1Proof` and `SecondOrderPSpaceExpArith.V1Proof`) into single-sorted `S¹₂`
(`FullS12ProofAx S12RsuvAx`), together with syntactic `PV₁` computation-table collapse and
provable single-sorted RSUV round-trip equivalence in `S¹₂`, built on `PNP.RSUVIsomorphismCore`
and `PNP.RSUVS11AndS12Calculi`. (The backward Level-1 compiler `s12_to_v1_rsuv`, full `SOForm`
calculus `V1SOProof`, bi-interpretability `v1_rsuv_biinterpretable_s12`, and cross-sort flagship
transfers follow in `PNP.RSUVCrossSortTransfers`.)

## Main Results

1. **Forward Level-1 RSUV Compilers (`V¹ → S¹₂`, `Section 1`):**
   - `s12Rsuv_ind_step_transfer`, `soProof_to_s12_rsuv`, `cookNguyenV1_to_s12_rsuv`, and
     `v1Proof_to_s12_rsuv`: compile both `CookNguyenV1Proof` (`Σ^B_1-IND` on lengths) and
     `SecondOrderPSpaceExpArith.V1Proof` (`U¹₂` restricted to `IsV1`) into `FullS12ProofAx S12RsuvAx`.

2. **Single-Sorted `PV₁` Graph Collapse & Syntactic Round-Trip in `S¹₂` (`Section 2`):**
   - `s12_pv1FuncEval_iff` and `s12_bindPV1Term_iff`: prove in `S¹₂` (via `s12Rsuv_lind`) that the
     RSUV translation of every two-sorted `pv1FuncEval` computation-table graph is equivalent to
     the quantifier-free `PV₁` equation `qfPV1Eq`.
   - `s12_rsuvBussAux_sigma0b_iff`, `s12_rsuvBussAux_sigma1b_iff`, and `s12_roundTrip_iff`:
     prove syntactic `S¹₂` round-trip equivalence `rsuvRoundTripSingleSorted ψ ⊣⊢ ψ` for every
     `Σ₁ᵇ` formula `ψ`.
-/

namespace PNP.RSUVIsomorphism

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderPSpaceExpArith
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination

/-! ## Section 1: Forward Level-1 RSUV Proof Compilers (`V¹ → S¹₂`) -/

private theorem rsuvBind_toEnvs_rename' {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (B : RSUVBind c₁) (env : Fin c₂ → Nat) :
    (B.rename r).toNumEnv env = B.toNumEnv (fun i => env (r i)) ∧
    (B.rename r).toStrEnv env = B.toStrEnv (fun i => env (r i)) :=
  ⟨funext fun z => by
      dsimp only [RSUVBind.toNumEnv, RSUVBind.rename]
      unfold evalTermPure; rw [evalTerm_rename defaultOracleFamily],
   funext fun Z => by
      dsimp only [RSUVBind.toStrEnv, RSUVBind.rename]
      unfold evalTermPure; rw [evalTerm_rename defaultOracleFamily]⟩

/-- Induction-step transfer lemma bridging `SOProof` `ind`/`pind` steps to `FullS12ProofAx S12RsuvAx`. -/
theorem s12Rsuv_ind_step_transfer {c : Nat} (B : RSUVBind c) (x y X x' : Nat)
    (t s_unused : NumTerm) (φ : SigmaB0Form) (stepTerm : NumTerm) {Γ' : List SigmaB0Form}
    {Γ₀ : List (BussForm c)} (hx'_t : t.maxVar < x') (hx'_φ : φ.maxVar < x')
    (hstX : StrFreshT X stepTerm) (hf : IndFresh y X t s_unused φ Γ')
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (c_prev c_next : PV1Term false c)
    (hstep_val : ∀ env : Fin c → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      stepTerm.eval (updateEnv (B.toNumEnv env) y (bitLen (evalTermPure env c_prev))) (B.toStrEnv env) =
        bitLen (evalTermPure env c_next))
    (ihStep : ∀ {c'} (B' : RSUVBind c'),
      FullS12ProofAx S12RsuvAx
        ((.eq (.len X) t :: φ.substNum x (.var y) :: Γ').map (rsuvToSingle0 B'))
        [rsuvToSingle B' (.exStr X t (.s0 (φ.substNum x stepTerm)))]) :
    FullS12ProofAx S12RsuvAx
      (rsuvToSingle (setNumBind B x' c_prev) (.exStr X t (.s0 (φ.substNum x (.var x')))) ::
        (Γ'.map (rsuvToSingle0 B) ++ Γ₀))
      [rsuvToSingle (setNumBind B x' c_next) (.exStr X t (.s0 (φ.substNum x (.var x'))))] := by
  let φ' := φ.substNum x (.var x')
  let Bp := setNumBind B x' c_prev; let Bn := setNumBind B x' c_next
  let ctp := rsuvCarrier Bp t
  let Gp := BussForm.conj (.conj (.le oneTerm (.var 0))
    (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ctp.rename Fin.succ))))
    (rsuvToSingle0 (Bp.pushStr X) φ')
  let Bq : RSUVBind (c + 1) :=
    ⟨fun z => if z = y then c_prev.rename Fin.succ else (B.numC z).rename Fin.succ,
     fun Z => if Z = X then .var 0 else (B.strC Z).rename Fin.succ⟩
  have hBq_envs : ∀ (w_y : Nat) (env : Fin c → Nat),
      Bq.toNumEnv (consEnv w_y env) = updateEnv (B.toNumEnv env) y (bitLen (evalTermPure env c_prev)) ∧
      Bq.toStrEnv (consEnv w_y env) = updateEnv (B.toStrEnv env) X (decodeWordRSUV w_y) := fun w_y env => by
    constructor
    · funext z; dsimp only [RSUVBind.toNumEnv, Bq, updateEnv]
      rcases Decidable.em (z = y) with hz | hz <;>
        simp only [hz, ↓reduceIte, evalTermPure_rename_succ]
    · funext Z; dsimp only [RSUVBind.toStrEnv, Bq, updateEnv]
      rcases Decidable.em (Z = X) with hZ | hZ
      · simp only [hZ, ↓reduceIte]; rfl
      · simp only [hZ, ↓reduceIte, evalTermPure_rename_succ]
  let Γ_ext := .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ctp)).rename Fin.succ) ::
    Gp :: (Γ'.map (rsuvToSingle0 B) ++ Γ₀).map (·.rename Fin.succ)
  have hΓ_ext_s0 : ∀ g ∈ Γ_ext, IsSigma0b g = true := fun g mg => by
    rcases List.mem_cons.mp mg with rfl | mg1
    · rfl
    · rcases List.mem_cons.mp mg1 with rfl | mg2
      · dsimp only [Gp, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl
      · obtain ⟨a, ma, rfl⟩ := List.mem_map.mp mg2; rw [isSigma0b_rename]
        rcases List.mem_append.mp ma with m1 | m2
        · obtain ⟨γ, _, rfl⟩ := List.mem_map.mp m1; exact isSigma0b_rsuvToSingle0 B γ
        · exact hΓ₀ a m2
  have hconvL : ∀ f ∈ ((.eq (.len X) t :: φ.substNum x (.var y) :: Γ').map (rsuvToSingle0 Bq)),
      FullS12ProofAx S12RsuvAx Γ_ext [f] := fun f mf => by
    obtain ⟨α, mα, rfl⟩ := List.mem_map.mp mf
    refine s12Rsuv_s0_1 hΓ_ext_s0 (isSigma0b_rsuvToSingle0 Bq α) fun ρ' hall => ?_
    let w_y := ρ' 0; let env : Fin c → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv w_y env := by funext i; cases i using Fin.cases <;> rfl
    have hGp := (evalSigma0b_iff_sat ρ' (by dsimp [Gp, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl)).mp
      (hall Gp (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hr] at hGp; obtain ⟨⟨_, hylen⟩, hφ'_sat⟩ := hGp
    have hh0 : evalTermPure (consEnv w_y env) (halfTerm (.var 0)) = w_y / 2 := rfl
    rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm, evalTermPure_rename_succ,
      bitLen_eval_rsuvCarrier, (setNumBind_envs B x' c_prev env).1, (setNumBind_envs B x' c_prev env).2,
      eval_numTerm_update_fresh _ _ _ _ t hx'_t] at hylen
    rw [rsuvToSingle0_sat_iff, (Bp.pushStr_envs env X w_y).1, (Bp.pushStr_envs env X w_y).2,
      (setNumBind_envs B x' c_prev env).1, (setNumBind_envs B x' c_prev env).2,
      sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ)] at hφ'_sat
    simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] at hφ'_sat
    rw [hr]; apply (evalSigma0b_iff_sat _ (isSigma0b_rsuvToSingle0 Bq α)).mpr
    rw [rsuvToSingle0_sat_iff, (hBq_envs w_y env).1, (hBq_envs w_y env).2]
    rcases List.mem_cons.mp mα with rfl | mα1
    · change decide ((updateEnv (B.toStrEnv env) X (decodeWordRSUV w_y) X).length =
          t.eval (updateEnv (B.toNumEnv env) y (bitLen (evalTermPure env c_prev)))
            (updateEnv (B.toStrEnv env) X (decodeWordRSUV w_y))) = true
      rw [updateEnv_same, length_decodeWordRSUV, hf.htX]
      have ht_fr : t.eval (updateEnv (B.toNumEnv env) y (bitLen (evalTermPure env c_prev))) (B.toStrEnv env) =
          t.eval (B.toNumEnv env) (B.toStrEnv env) := hf.ht _ _ _
      rw [ht_fr, hylen]; exact decide_eq_true rfl
    · rcases List.mem_cons.mp mα1 with rfl | mα2
      · rw [sat_substNum_fresh x y _ (.var y) φ _ _ hf.hφ]
        simpa only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hφ'_sat
      · rw [hf.hΓX α mα2, hf.hΓ α mα2]
        have hm := hall ((rsuvToSingle0 B α).rename Fin.succ)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem mα2)))))
        rw [hr, evalSigma0b_rename] at hm
        exact (rsuvToSingle0_sat_iff B env α).mp ((evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 B α)).mp hm)
  have hstep_q := fullS12_cutAllL _ Γ_ext hconvL
    (.weaken (fun a ma => List.mem_append_left _ ma) (fun _ m => m) (ihStep Bq))
  have hconvR := s12Rsuv_exStr_congr hΓ_ext_s0 Bq (Bn.rename Fin.succ) X t t
    (φ.substNum x stepTerm) φ' fun ρ' hall => by
    let w_y := ρ' 0; let env : Fin c → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv w_y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ₀_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ mg))))
      rwa [hr, evalSigma0b_rename] at hm
    have hcons_succ : (fun i : Fin c => consEnv w_y env i.succ) = env := rfl
    rw [hr, (hBq_envs w_y env).1, (hBq_envs w_y env).2,
      (rsuvBind_toEnvs_rename' Fin.succ Bn (consEnv w_y env)).1,
      (rsuvBind_toEnvs_rename' Fin.succ Bn (consEnv w_y env)).2, hcons_succ]
    have hBn_n : Bn.toNumEnv env = updateEnv (B.toNumEnv env) x' (bitLen (evalTermPure env c_next)) :=
      (setNumBind_envs B x' c_next env).1
    have hBn_s : Bn.toStrEnv env = B.toStrEnv env := (setNumBind_envs B x' c_next env).2
    rw [hBn_n, hBn_s, eval_numTerm_update_fresh _ _ _ _ t hx'_t, hf.htX]
    have ht_fr2 : t.eval (updateEnv (B.toNumEnv env) y (bitLen (evalTermPure env c_prev))) (B.toStrEnv env) =
        t.eval (B.toNumEnv env) (B.toStrEnv env) := hf.ht _ _ _
    rw [ht_fr2]
    refine ⟨rfl, fun w _ hw => ?_⟩
    rw [updateEnv_idem, sat_substNum_fresh x y _ stepTerm φ _ _ hf.hφ] at hw
    have hst_eq : stepTerm.eval (updateEnv (B.toNumEnv env) y (bitLen (evalTermPure env c_prev)))
        (updateEnv (B.toStrEnv env) X w) = bitLen (evalTermPure env c_next) :=
      (hstX _ _ _).trans (hstep_val env hΓ₀_ev)
    rw [hst_eq] at hw
    rw [sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ)]
    simpa only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hw
  rw [← rsuvToSingle_rename Fin.succ Bn (.exStr X t (.s0 φ'))] at hconvR
  exact .exBL (.cut _ (fullS12_wknR1 hstep_q) hconvR)

/-- **Unified Forward RSUV Proof Compiler (`SOProof T → FullS12ProofAx S12RsuvAx`):**
Compiles every two-sorted `SOProof T Γ Δ` (both `T = .v12` `CookNguyenV1Proof` with `Σ^B_1-IND` on
lengths and `T = .u12` `U12Proof` / `SecondOrderPSpaceExpArith.V1Proof` with `Σ^B_1-PIND` on
lengths) constructively into single-sorted `FullS12ProofAx S12RsuvAx`. -/
theorem soProof_to_s12_rsuv {T : Theory} {Γ : List SigmaB0Form} {Δ : List Sig11}
    (q : SOProof T Γ Δ) :
    ∀ {ctx : Nat} (B : RSUVBind ctx),
      FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle0 B)) (Δ.map fun d => rsuvToSingle B d.toSO) := by
  induction q with
  | @ax Γ' φ Δ' h =>
      intro ctx B
      refine s12Rsuv_s0_1
        (fun g mg => let ⟨γ, _, he⟩ := List.mem_map.mp mg; he ▸ isSigma0b_rsuvToSingle0 B γ)
        (isSigma0b_rsuvToSingle0 B φ) fun env hall => ?_
      apply (evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 B φ)).mpr
      rw [rsuvToSingle0_sat_iff]
      exact h _ _ fun γ mγ => (rsuvToSingle0_sat_iff B env γ).mp
        ((evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 B γ)).mp (hall _ (List.mem_map_of_mem mγ)))
  | weakL h _ ih =>
      intro ctx B
      exact .weaken (fun g mg => let ⟨γ, mγ, he⟩ := List.mem_map.mp mg; he ▸ List.mem_map_of_mem (h γ mγ))
        (fun _ m => m) (ih B)
  | weakR _ _ ih =>
      intro ctx B; exact .weaken (fun _ m => m) (fun _ m => List.mem_cons_of_mem _ m) (ih B)
  | exchR Δ₁ δ₁ δ₂ _ ih =>
      intro ctx B
      refine .weaken (fun _ m => m) (fun d md => ?_) (ih B)
      simp only [List.map_append, List.map_cons] at md ⊢
      rcases List.mem_append.mp md with m1 | m2
      · exact List.mem_append_left _ m1
      · rcases List.mem_cons.mp m2 with rfl | m3
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp m3 with rfl | m4
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m4))
  | contrR _ _ ih =>
      intro ctx B
      refine .weaken (fun _ m => m) (fun d md => ?_) (ih B)
      rcases List.mem_cons.mp md with rfl | m1
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp m1 with rfl | m2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ m2
  | negR _ _ ih => intro ctx B; exact .negR (ih B)
  | cutS0 φ _ _ ih1 ih2 => intro ctx B; exact .cut (rsuvToSingle0 B φ) (ih1 B) (ih2 B)
  | @exR Γ' Δ' X F φ _ ih =>
      intro ctx B
      let ct := rsuvCarrier B F.lenTerm
      let θ := rsuvToSingle0 (B.pushNum F.bitVar ct) F.bitForm
      let u := packSigma0bTerm ct θ
      let G := BussForm.conj (.conj (.le oneTerm (.var 0))
        (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
        (rsuvToSingle0 (B.pushStr X) φ)
      have hθ : IsSigma0b θ = true := isSigma0b_rsuvToSingle0 _ _
      have hu_eval : ∀ env : Fin ctx → Nat,
          decodeWordRSUV (evalTermPure env u) = F.eval (B.toNumEnv env) (B.toStrEnv env) := fun env => by
        dsimp only [u]; rw [evalTermPure_packSigma0bTerm env ct θ hθ]
        unfold decodeWordRSUV SigmaB0StrDef.eval
        rw [bitLen_half_encodeStrNat, bitLen_eval_rsuvCarrier]
        refine tab_congr (F.lenTerm.eval (B.toNumEnv env) (B.toStrEnv env)) _ _ fun i hi => ?_
        rw [testBit_encodeStrNat_lt _ hi]; apply Bool.eq_iff_iff.mpr
        rw [evalSigma0b_iff_sat _ hθ, rsuvToSingle0_sat_iff]
        have hle : i ≤ bitLen (evalTermPure env ct) := Nat.le_of_lt (by rwa [bitLen_eval_rsuvCarrier])
        rw [(B.pushNum_envs env F.bitVar i ct hle).1, (B.pushNum_envs env F.bitVar i ct hle).2]
      have hbound : FullS12ProofAx S12RsuvAx [rsuvToSingle0 B (φ.substStr X F)]
          [.le u (rsuvSmashTerm twoPV1Term (s1Term ct)), rsuvToSingle B (.exStr X F.lenTerm (.s0 φ))] := by
        refine s12Rsuv_s0_1
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ isSigma0b_rsuvToSingle0 _ _)
            (fun m' => False.elim (List.not_mem_nil m'))) rfl fun env _ => ?_
        rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSmashTerm]
        have henc : evalTermPure env u = encodeWordRSUV (decodeWordRSUV (evalTermPure env u)) :=
          (encodeWordRSUV_decodeWordRSUV (by
            dsimp only [u]; rw [evalTermPure_packSigma0bTerm env ct θ hθ]; exact encodeStrNat_pos _ _)).symm
        rw [henc]
        exact encodeWordRSUV_le_smash_two_s1 _ _
          (by rw [hu_eval, SigmaB0StrDef.eval_length]; exact (bitLen_eval_rsuvCarrier B env F.lenTerm).symm)
      have hbody : FullS12ProofAx S12RsuvAx [rsuvToSingle0 B (φ.substStr X F)]
          [G.subst (substOne u), rsuvToSingle B (.exStr X F.lenTerm (.s0 φ))] := by
        have hGs0 : IsSigma0b (G.subst (substOne u)) = true := by
          rw [isSigma0b_subst]; dsimp only [G, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl
        refine s12Rsuv_s0_1
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ isSigma0b_rsuvToSingle0 _ _)
            (fun m' => False.elim (List.not_mem_nil m'))) hGs0 fun env hall => ?_
        have hsub_sat := (rsuvToSingle0_sat_iff B env _).mp
          ((evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 _ _)).mp (hall _ List.mem_cons_self))
        rw [satSigmaB0_substStr] at hsub_sat
        apply (evalSigma0b_iff_sat env hGs0).mpr; rw [sat_subst]
        have hc : (fun i => evalTermPure env (substOne u i)) = consEnv (evalTermPure env u) env := by
          funext i; cases i using Fin.cases <;> rfl
        rw [hc]; refine ⟨⟨?_, ?_⟩, ?_⟩
        · dsimp only [Sat, u]; rw [evalTermPure_packSigma0bTerm env ct θ hθ]; exact encodeStrNat_pos _ _
        · have hh : evalTermPure (consEnv (evalTermPure env u) env) (halfTerm (.var 0)) =
              evalTermPure env u / 2 := rfl
          rw [Sat, evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
          dsimp only [u]; rw [evalTermPure_packSigma0bTerm env ct θ hθ, bitLen_half_encodeStrNat]
        · rw [rsuvToSingle0_sat_iff, (B.pushStr_envs env X _).1, (B.pushStr_envs env X _).2, hu_eval]
          exact hsub_sat
      have hex : FullS12ProofAx S12RsuvAx [rsuvToSingle0 B (φ.substStr X F)]
          [rsuvToSingle B (.exStr X F.lenTerm (.s0 φ))] :=
        .weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
          (fun m' => (List.mem_cons.mp m').elim (fun e => e ▸ List.mem_cons_self)
            (fun m'' => False.elim (List.not_mem_nil m'')))) (FullS12ProofAx.exBR u hbound hbody)
      exact .cut (rsuvToSingle0 B (φ.substStr X F))
        (.weaken (fun _ m => m) (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
          (fun m' => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m'))) (ih B))
        (fullS12_wknL1 (fullS12_wknR1 hex))
  | @cutS1 Γ' Δ' X Z t ψ hZ _ _ ih1 ih2 =>
      intro ctx B
      let ct := rsuvCarrier B t
      let G := BussForm.conj (.conj (.le oneTerm (.var 0))
        (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ))))
        (rsuvToSingle0 (B.pushStr X) ψ)
      have h2_raw := ih2 (B.pushStr Z)
      have h2_Δ : FullS12ProofAx S12RsuvAx
          (rsuvToSingle0 (B.pushStr Z) (.eq (.len Z) t) ::
            rsuvToSingle0 (B.pushStr Z) (ψ.substStr X (strVarDef Z)) ::
            Γ'.map (rsuvToSingle0 (B.pushStr Z)))
          ((Δ'.map fun d => rsuvToSingle B d.toSO).map (·.rename Fin.succ)) := by
        dsimp only [List.map] at h2_raw
        have hm := fullS12_mapR (fun d : Sig11 => rsuvToSingle (B.pushStr Z) d.toSO)
          (fun d => (rsuvToSingle B d.toSO).rename Fin.succ) Δ' []
          (fun d md => by rw [rsuvToSingle_rename]; exact s12Rsuv_sig11_freshZ B Z d (hZ.hΔ d md))
          (by rwa [List.append_nil])
        rw [List.append_nil] at hm; rw [List.map_map]; exact hm
      let Γ_ext := .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct)).rename Fin.succ) ::
        G :: (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ)
      have hΓ_ext_s0 : ∀ g ∈ Γ_ext, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · rfl
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · dsimp only [G, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl
          · obtain ⟨_, m1, rfl⟩ := List.mem_map.mp mg2; obtain ⟨γ, _, rfl⟩ := List.mem_map.mp m1
            rw [isSigma0b_rename]; exact isSigma0b_rsuvToSingle0 B γ
      have hconvL : ∀ α ∈ (.eq (.len Z) t :: ψ.substStr X (strVarDef Z) :: Γ'),
          FullS12ProofAx S12RsuvAx Γ_ext [rsuvToSingle0 (B.pushStr Z) α] := fun α mα => by
        refine s12Rsuv_s0_1 hΓ_ext_s0 (isSigma0b_rsuvToSingle0 _ α) fun ρ' hall => ?_
        let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
        have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
        have hG := (evalSigma0b_iff_sat ρ' (by dsimp [G, IsSigma0b]; rw [isSigma0b_rsuvToSingle0]; rfl)).mp
          (hall G (List.mem_cons_of_mem _ List.mem_cons_self))
        rw [hr] at hG; obtain ⟨⟨_, hylen⟩, hψ_sat⟩ := hG
        have hh0 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
        rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
          evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hylen
        rw [rsuvToSingle0_sat_iff, (B.pushStr_envs env X y).1, (B.pushStr_envs env X y).2] at hψ_sat
        rw [hr]; apply (evalSigma0b_iff_sat _ (isSigma0b_rsuvToSingle0 _ α)).mpr
        rw [rsuvToSingle0_sat_iff, (B.pushStr_envs env Z y).1, (B.pushStr_envs env Z y).2]
        rcases List.mem_cons.mp mα with rfl | mα1
        · change decide ((updateEnv (B.toStrEnv env) Z (decodeWordRSUV y) Z).length =
              t.eval (B.toNumEnv env) (updateEnv (B.toStrEnv env) Z (decodeWordRSUV y))) = true
          rw [hZ.ht, updateEnv_same, length_decodeWordRSUV, hylen]; exact decide_eq_true rfl
        · rcases List.mem_cons.mp mα1 with rfl | mα2
          · rw [satSigmaB0_substStr, strVarDef_eval, updateEnv_same]
            rcases hZ.hψ with rfl | hfr
            · rw [updateEnv_idem]; exact hψ_sat
            · rcases Decidable.em (X = Z) with rfl | hne
              · rw [updateEnv_idem]; exact hψ_sat
              · rw [updateEnv_comm _ _ _ (Ne.symm hne), hfr]; exact hψ_sat
          · rw [hZ.hΓ α mα2]
            have hm := hall ((rsuvToSingle0 B α).rename Fin.succ)
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem mα2))))
            rw [hr, evalSigma0b_rename] at hm
            exact (rsuvToSingle0_sat_iff B env α).mp
              ((evalSigma0b_iff_sat env (isSigma0b_rsuvToSingle0 B α)).mp hm)
      have h2_cut := fullS12_cutAllL
        ((.eq (.len Z) t :: ψ.substStr X (strVarDef Z) :: Γ').map (rsuvToSingle0 (B.pushStr Z))) Γ_ext
        (fun f mf => by obtain ⟨α, mα, rfl⟩ := List.mem_map.mp mf; exact hconvL α mα)
        (.weaken (fun a ma => List.mem_append_left _ ma) (fun _ m => m) h2_Δ)
      exact .cut (rsuvToSingle B (.exStr X t (.s0 ψ))) (ih1 B) (.exBL h2_cut)
  | @ind Γ' _ x y X t s φ hf _ _ ih0 ih1 =>
      intro ctx B
      let x' := max t.maxVar φ.maxVar + 1
      have hx'_t : t.maxVar < x' := Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hx'_φ : φ.maxVar < x' := Nat.lt_succ_of_le (Nat.le_max_right _ _)
      let φ' := φ.substNum x (.var x')
      let cs := rsuvCarrier B s
      let B_k : RSUVBind (ctx + 1) :=
        setNumBind (B.rename Fin.succ) x' (shlCarrierTerm (cs.rename Fin.succ) (.var 0))
      let E_k := rsuvToSingle B_k (.exStr X t (.s0 φ'))
      let ψ_ind : BussForm (ctx + 1) := .impl (.le (.var 0) (bitLenTerm (cs.rename Fin.succ))) E_k
      have hψ_s1 : IsSigma1b ψ_ind = true := by
        dsimp only [ψ_ind, IsSigma1b, IsSigma0b]; rw [Bool.true_and]; exact isSigma1b_rsuvToSingle _ _ rfl
      have hsub_Bk : ∀ {c₂} (σ : Fin (ctx + 1) → PV1Term false c₂),
          (E_k.subst σ) = rsuvToSingle (setNumBind (B.subst (fun i => σ i.succ)) x'
            (shlCarrierTerm (cs.subst (fun i => σ i.succ)) (σ 0))) (.exStr X t (.s0 φ')) := fun σ => by
        dsimp only [E_k]; rw [rsuvToSingle_subst]
        congr 1; dsimp only [B_k, setNumBind, RSUVBind.subst, RSUVBind.rename]; congr 1
        · funext z; rcases Decidable.em (z = x') with hz | hz
          · simp only [hz, ↓reduceIte, shlCarrierTerm_subst, pv1Term_subst_rename]; rfl
          · simp only [hz, ↓reduceIte, pv1Term_subst_rename]
        · funext Z; exact pv1Term_subst_rename Fin.succ σ (B.strC Z)
      have hbase : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle0 B)) [ψ_ind.subst (substOne zeroTerm)] := by
        dsimp only [ψ_ind, BussForm.subst]; rw [hsub_Bk (substOne zeroTerm)]
        have hB_id : B.subst (fun i => substOne zeroTerm i.succ) = B := by
          cases B with | mk nC sC =>
          dsimp only [RSUVBind.subst]; congr 1 <;> (funext _; exact pv1Term_subst_var _)
        have hcs_id : cs.subst (fun i => substOne zeroTerm i.succ) = cs := pv1Term_subst_var cs
        rw [hB_id, hcs_id]
        have hconv0 := s12Rsuv_exStr_congr
          (Γ₀ := [(BussForm.le (.var 0) (bitLenTerm (cs.rename Fin.succ))).subst (substOne zeroTerm)])
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ by rw [isSigma0b_subst]; rfl)
            (fun m' => False.elim (List.not_mem_nil m')))
          B (setNumBind B x' (shlCarrierTerm cs (substOne zeroTerm 0))) X t t (φ.substNum x .zero) φ'
          fun env _ => by
            rw [(setNumBind_envs B x' _ env).1, (setNumBind_envs B x' _ env).2,
              eval_numTerm_update_fresh _ _ _ _ t hx'_t]
            refine ⟨rfl, fun w _ hw => ?_⟩
            rw [satSigmaB0_substNum] at hw
            rw [sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ),
              bitLen_evalTermPure_shlCarrierTerm]
            have hz0 : evalTermPure env (substOne zeroTerm 0) = 0 := rfl
            rw [hz0]; simpa only [Nat.zero_min, NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hw
        exact .implR (.cut (rsuvToSingle B (.exStr X t (.s0 (φ.substNum x .zero))))
          (fullS12_wknR1 (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) (ih0 B)))
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact False.elim (List.not_mem_nil mg2))
            (fun _ m => m) hconv0))
      have hstep : FullS12ProofAx S12RsuvAx
          (ψ_ind :: (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ))
          [ψ_ind.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))] := by
        let σs := substZeroInPlace (rsuvSuccTerm (.var (b := false) (0 : Fin (ctx + 1))))
        have htail_s : (fun i : Fin ctx => σs i.succ) = fun i => .var i.succ := rfl
        have hB_s : B.subst (fun i => σs i.succ) = B.rename Fin.succ := by
          cases B with | mk nC sC =>
          dsimp only [RSUVBind.subst, RSUVBind.rename]; rw [htail_s]
          congr 1 <;> (funext _; exact pv1Term_subst_of_rename Fin.succ _)
        have hcs_s : cs.subst (fun i => σs i.succ) = cs.rename Fin.succ := by
          rw [htail_s]; exact pv1Term_subst_of_rename Fin.succ cs
        dsimp only [ψ_ind, BussForm.subst]; rw [hsub_Bk σs, hB_s, hcs_s]
        let hs_guard : BussForm (ctx + 1) :=
          (BussForm.le (.var 0) (bitLenTerm (cs.rename Fin.succ))).subst σs
        have hguard_imp : FullS12ProofAx S12RsuvAx
            (hs_guard :: (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ))
            [.le (.var 0) (bitLenTerm (cs.rename Fin.succ)),
             rsuvToSingle (setNumBind (B.rename Fin.succ) x' (shlCarrierTerm (cs.rename Fin.succ) (σs 0)))
               (.exStr X t (.s0 φ'))] := by
          refine s12Rsuv_s0_1 (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · rw [isSigma0b_subst]; rfl
              · obtain ⟨_, m1, rfl⟩ := List.mem_map.mp mg1; obtain ⟨γ, _, rfl⟩ := List.mem_map.mp m1
                rw [isSigma0b_rename]; exact isSigma0b_rsuvToSingle0 B γ)
            rfl fun ρ' hall => ?_
          have hg := (evalSigma0b_iff_sat ρ' (by rw [isSigma0b_subst]; rfl)).mp (hall _ List.mem_cons_self)
          rw [sat_subst] at hg
          change evalTermPure ρ' (rsuvSuccTerm (.var 0)) ≤
            evalTermPure (fun i => evalTermPure ρ' (σs i)) (bitLenTerm (cs.rename Fin.succ)) at hg
          rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm] at hg
          have hcs_ev : evalTermPure (fun i => evalTermPure ρ' (σs i))
              (cs.rename Fin.succ) = evalTermPure ρ' (cs.rename Fin.succ) := by
            unfold evalTermPure
            rw [evalTerm_rename defaultOracleFamily, evalTerm_rename defaultOracleFamily]; rfl
          rw [hcs_ev] at hg; dsimp only [evalSigma0b]; rw [evalTermPure_bitLenTerm]
          exact decide_eq_true (Nat.le_of_succ_le hg)
        have htrans := s12Rsuv_ind_step_transfer (B.rename Fin.succ) x y X x' t s φ (numSucc y)
          (Γ₀ := [hs_guard]) hx'_t hx'_φ (fun _ _ _ => rfl) hf
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ by rw [isSigma0b_subst]; rfl)
            (fun m' => False.elim (List.not_mem_nil m')))
          (shlCarrierTerm (cs.rename Fin.succ) (.var 0))
          (shlCarrierTerm (cs.rename Fin.succ) (σs 0))
          (fun ρ' hall => by
            have hg := (evalSigma0b_iff_sat ρ' (by rw [isSigma0b_subst]; rfl)).mp (hall _ List.mem_cons_self)
            rw [sat_subst] at hg
            change evalTermPure ρ' (rsuvSuccTerm (.var 0)) ≤
              evalTermPure (fun i => evalTermPure ρ' (σs i)) (bitLenTerm (cs.rename Fin.succ)) at hg
            rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm] at hg
            have hcs_ev : evalTermPure (fun i => evalTermPure ρ' (σs i))
                (cs.rename Fin.succ) = evalTermPure ρ' (cs.rename Fin.succ) := by
              unfold evalTermPure
              rw [evalTerm_rename defaultOracleFamily, evalTerm_rename defaultOracleFamily]; rfl
            rw [hcs_ev] at hg
            have hv0_p : evalTermPure ρ' (.var 0) = ρ' 0 := rfl
            have hσs0 : σs 0 = rsuvSuccTerm (.var 0) := rfl
            dsimp only [numSucc, NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_same, bitLen_evalTermPure_shlCarrierTerm, bitLen_evalTermPure_shlCarrierTerm,
              hσs0, evalTermPure_rsuvSuccTerm, hv0_p]
            have hm1 : min (ρ' 0) (bitLen (evalTermPure ρ' (cs.rename Fin.succ))) = ρ' 0 :=
              Nat.min_eq_left (Nat.le_of_succ_le hg)
            have hm2 : min (ρ' 0 + 1) (bitLen (evalTermPure ρ' (cs.rename Fin.succ))) = ρ' 0 + 1 :=
              Nat.min_eq_left hg
            rw [hm1, hm2]) ih1
        have hΓ_map : (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ) =
            Γ'.map (rsuvToSingle0 (B.rename Fin.succ)) := by
          rw [List.map_map]; exact List.map_congr_left fun γ _ => rsuvToSingle0_rename Fin.succ B γ
        exact .implR (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | mg1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp mg1 with rfl | mg2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2))
          (fun _ m => m)
          (.implL hguard_imp (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_self
              · rcases List.mem_append.mp mg1 with m1 | m2
                · rw [← hΓ_map] at m1; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1)
                · rcases List.mem_cons.mp m2 with rfl | m3
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact False.elim (List.not_mem_nil m3))
            (fun _ m => m) htrans)))
      have hlind := s12Rsuv_lind ψ_ind cs hψ_s1 hbase hstep
      dsimp only [ψ_ind, BussForm.subst] at hlind
      rw [hsub_Bk (substOne (bitLenTerm cs))] at hlind
      have hB_c : B.subst (fun i => substOne (bitLenTerm cs) i.succ) = B := by
        cases B with | mk nC sC =>
        dsimp only [RSUVBind.subst]; congr 1 <;> (funext _; exact pv1Term_subst_var _)
      have hcs_c : cs.subst (fun i => substOne (bitLenTerm cs) i.succ) = cs := pv1Term_subst_var cs
      rw [hB_c, hcs_c] at hlind
      have hrefl_cs : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle0 B))
          [(BussForm.le (.var 0) (bitLenTerm (cs.rename Fin.succ))).subst (substOne (bitLenTerm cs)),
           rsuvToSingle B (.exStr X t (.s0 (φ.substNum x s)))] := by
        refine s12Rsuv_s0_1
          (fun g mg => let ⟨γ, _, he⟩ := List.mem_map.mp mg; he ▸ isSigma0b_rsuvToSingle0 B γ)
          (by rw [isSigma0b_subst]; rfl) fun env _ => ?_
        apply (evalSigma0b_iff_sat env (by rw [isSigma0b_subst]; rfl)).mpr; rw [sat_subst]
        change evalTermPure env (bitLenTerm cs) ≤
          evalTermPure (fun i => evalTermPure env (substOne (bitLenTerm cs) i))
            (bitLenTerm (cs.rename Fin.succ))
        rw [evalTermPure_bitLenTerm, evalTermPure_bitLenTerm]
        have hcs_ev : evalTermPure (fun i => evalTermPure env (substOne (bitLenTerm cs) i))
            (cs.rename Fin.succ) = evalTermPure env cs := by
          unfold evalTermPure; rw [evalTerm_rename defaultOracleFamily]; rfl
        rw [hcs_ev]
      have hconv_fin := s12Rsuv_exStr_congr (Γ₀ := []) (fun _ m => False.elim (List.not_mem_nil m))
        (setNumBind B x' (shlCarrierTerm cs (substOne (bitLenTerm cs) 0))) B X t t φ' (φ.substNum x s)
        fun env _ => by
          rw [(setNumBind_envs B x' _ env).1, (setNumBind_envs B x' _ env).2,
            eval_numTerm_update_fresh _ _ _ _ t hx'_t]
          refine ⟨rfl, fun w _ hw => ?_⟩
          have hs0 : substOne (bitLenTerm cs) 0 = bitLenTerm cs := rfl
          rw [sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ),
            bitLen_evalTermPure_shlCarrierTerm, hs0, evalTermPure_bitLenTerm, Nat.min_self,
            bitLen_eval_rsuvCarrier] at hw
          rw [satSigmaB0_substNum, hf.hsX]
          simpa only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hw
      exact fullS12_cut1L _ hlind (.implL hrefl_cs (fullS12_wknL1 hconv_fin))
  | @pind Γ' _ x y X t s φ hf _ _ _ ih0 ih1 ih2 =>
      intro ctx B
      let x' := max t.maxVar φ.maxVar + 1
      have hx'_t : t.maxVar < x' := Nat.lt_succ_of_le (Nat.le_max_left _ _)
      have hx'_φ : φ.maxVar < x' := Nat.lt_succ_of_le (Nat.le_max_right _ _)
      let φ' := φ.substNum x (.var x')
      let cs := rsuvCarrier B s
      let cs1 := cs.rename Fin.succ
      let cs2 := cs1.rename Fin.succ
      let B_z : RSUVBind (ctx + 2) :=
        setNumBind ((B.rename Fin.succ).rename Fin.succ) x' (shlCarrierTerm cs2 (.var 0))
      let E_z := rsuvToSingle B_z (.exStr X t (.s0 φ'))
      let ψ_pind : BussForm (ctx + 1) :=
        .impl (.le (.var 0) (bitLenTerm cs1))
          (.allSharp cs1 (.impl (.le (.var 0) (.var 1)) E_z))
      have hψ_s1 : IsSigma1b ψ_pind = true := by
        dsimp only [ψ_pind, IsSigma1b, IsSigma0b]; simp only [Bool.true_and]
        exact isSigma1b_rsuvToSingle _ _ rfl
      have hsub_Ez : ∀ {c₂} (σ : Fin (ctx + 2) → PV1Term false c₂),
          E_z.subst σ = rsuvToSingle (setNumBind (B.subst (fun i => σ i.succ.succ)) x'
            (shlCarrierTerm (cs.subst (fun i => σ i.succ.succ)) (σ 0))) (.exStr X t (.s0 φ')) := fun σ => by
        dsimp only [E_z]; rw [rsuvToSingle_subst]
        congr 1; dsimp only [B_z, cs2, cs1, setNumBind, RSUVBind.subst, RSUVBind.rename]
        congr 1
        · funext z; rcases Decidable.em (z = x') with hz | hz
          · simp only [hz, ↓reduceIte, shlCarrierTerm_subst, pv1Term_subst_rename]; rfl
          · simp only [hz, ↓reduceIte, pv1Term_subst_rename]
        · funext Z; rw [pv1Term_subst_rename, pv1Term_subst_rename]
      have hbase : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle0 B)) [ψ_pind.subst (substOne zeroTerm)] := by
        dsimp only [ψ_pind, BussForm.subst]
        rw [hsub_Ez (liftSubst (substOne zeroTerm))]
        have hfn_1 : (fun i : Fin ctx => liftSubst (b := false) (substOne zeroTerm) i.succ.succ) =
            (fun i => .var i.succ) := by
          funext i; simp only [liftSubst, substOne, Fin.cases_succ, PV1Term.rename]
        have hB_1 : B.subst (fun i => liftSubst (substOne zeroTerm) i.succ.succ) = B.rename Fin.succ := by
          rw [hfn_1]; cases B with | mk nC sC =>
          dsimp only [RSUVBind.subst, RSUVBind.rename]
          congr 1 <;> (funext _; exact pv1Term_subst_of_rename Fin.succ _)
        have hcs_1 : cs.subst (fun i => liftSubst (substOne zeroTerm) i.succ.succ) = cs1 := by
          rw [hfn_1]; exact pv1Term_subst_of_rename Fin.succ cs
        rw [hB_1, hcs_1]
        have h0_ren := fullS12ProofAx_rename s12RsuvAxSpec Fin.succ (ih0 B)
        simp only [List.map_cons, List.map_nil, rsuvToSingle_rename] at h0_ren
        have hΓ_1 : (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ) =
            Γ'.map (rsuvToSingle0 (B.rename Fin.succ)) := by
          rw [List.map_map]; exact List.map_congr_left fun γ _ => rsuvToSingle0_rename Fin.succ B γ
        rw [hΓ_1] at h0_ren
        let g_z0 : BussForm (ctx + 1) :=
          (BussForm.le (.var 0) (.var 1)).subst (liftSubst (substOne zeroTerm))
        have hconv0 := s12Rsuv_exStr_congr (Γ₀ := [g_z0])
          (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ by rw [isSigma0b_subst]; rfl)
            (fun m' => False.elim (List.not_mem_nil m')))
          (B.rename Fin.succ) (setNumBind (B.rename Fin.succ) x' (shlCarrierTerm cs1 (.var 0))) X t t
          (φ.substNum x .zero) φ' fun ρ' hall => by
            have hz0 := (evalSigma0b_iff_sat ρ' (by rw [isSigma0b_subst]; rfl)).mp (hall _ List.mem_cons_self)
            rw [sat_subst] at hz0
            have hz_eq : ρ' 0 = 0 := Nat.le_zero.mp hz0
            rw [(setNumBind_envs _ x' _ ρ').1, (setNumBind_envs _ x' _ ρ').2,
              eval_numTerm_update_fresh _ _ _ _ t hx'_t]
            refine ⟨rfl, fun w _ hw => ?_⟩
            rw [satSigmaB0_substNum] at hw
            rw [sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ),
              bitLen_evalTermPure_shlCarrierTerm]
            simpa only [evalTermPure, evalTerm, hz_eq, Nat.zero_min, NumTerm.eval,
              NumTerm.evalLen, updateEnv_same] using hw
        refine .implR (.allSharpR (.implR ?_))
        exact .cut (rsuvToSingle (B.rename Fin.succ) (.exStr X t (.s0 (φ.substNum x .zero))))
          (.weaken (fun g mg => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (hΓ_1 ▸ mg))))
          (fun d md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
            (fun m' => False.elim (List.not_mem_nil m'))) h0_ren)
          (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact False.elim (List.not_mem_nil mg2))
            (fun _ m => m) hconv0)
      have hstep : FullS12ProofAx S12RsuvAx
          (ψ_pind :: (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ))
          [ψ_pind.subst (substZeroInPlace (rsuvSuccTerm (.var 0)))] := by
        let σs := substZeroInPlace (rsuvSuccTerm (.var (b := false) (0 : Fin (ctx + 1))))
        have hfn_2 : (fun i : Fin ctx => liftSubst σs i.succ.succ) = (fun i => .var i.succ.succ) := by
          funext i; simp only [liftSubst, σs, substZeroInPlace, Fin.cases_succ, PV1Term.rename]
        have hB_2 : B.subst (fun i => liftSubst σs i.succ.succ) = (B.rename Fin.succ).rename Fin.succ := by
          rw [hfn_2]; cases B with | mk nC sC =>
          dsimp only [RSUVBind.subst, RSUVBind.rename]
          congr 1
          · funext z; rw [← pv1Term_subst_of_rename, pv1Term_subst_rename]
          · funext Z; rw [← pv1Term_subst_of_rename, pv1Term_subst_rename]
        have hcs_2 : cs.subst (fun i => liftSubst σs i.succ.succ) = cs2 := by
          rw [hfn_2]; dsimp only [cs2, cs1]
          rw [← pv1Term_subst_of_rename, pv1Term_subst_rename]
        have hcs1_s : cs1.subst σs = cs1 := by
          dsimp only [cs1]; rw [pv1Term_subst_rename]; exact pv1Term_subst_of_rename Fin.succ cs
        dsimp only [ψ_pind, BussForm.subst]
        rw [hsub_Ez (liftSubst σs), hB_2, hcs_2, hcs1_s]
        let hs_guard : BussForm (ctx + 1) := (BussForm.le (.var 0) (bitLenTerm cs1)).subst σs
        have hguard_imp : FullS12ProofAx S12RsuvAx
            (hs_guard :: (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ))
            [.le (.var 0) (bitLenTerm cs1),
             .allSharp cs1 (.impl ((BussForm.le (.var 0) (.var 1)).subst (liftSubst σs)) E_z)] := by
          refine s12Rsuv_s0_1 (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · rw [isSigma0b_subst]; rfl
              · obtain ⟨_, m1, rfl⟩ := List.mem_map.mp mg1; obtain ⟨γ, _, rfl⟩ := List.mem_map.mp m1
                rw [isSigma0b_rename]; exact isSigma0b_rsuvToSingle0 B γ)
            rfl fun ρ' hall => ?_
          have hg := (evalSigma0b_iff_sat ρ' (by rw [isSigma0b_subst]; rfl)).mp (hall _ List.mem_cons_self)
          rw [sat_subst] at hg
          change evalTermPure ρ' (rsuvSuccTerm (.var 0)) ≤
            evalTermPure (fun i => evalTermPure ρ' (σs i)) (bitLenTerm cs1) at hg
          rw [evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm] at hg
          have hcs_ev : evalTermPure (fun i => evalTermPure ρ' (σs i)) cs1 = evalTermPure ρ' cs1 := by
            dsimp only [cs1]; unfold evalTermPure
            rw [evalTerm_rename defaultOracleFamily, evalTerm_rename defaultOracleFamily]; rfl
          rw [hcs_ev] at hg; dsimp only [evalSigma0b]; rw [evalTermPure_bitLenTerm]
          exact decide_eq_true (Nat.le_of_succ_le hg)
        let gz_le_succ : BussForm (ctx + 2) := (BussForm.le (.var 0) (.var 1)).subst (liftSubst σs)
        let c_z0 : BussForm (ctx + 2) := .eq (.var 0) zeroTerm
        let c_ev : BussForm (ctx + 2) :=
          .conj (.le (halfTerm (.var 0)) (.var 1)) (.eq (.var 0) (s0Term (halfTerm (.var 0))))
        let c_od : BussForm (ctx + 2) :=
          .conj (.le (halfTerm (.var 0)) (.var 1)) (.eq (.var 0) (s1Term (halfTerm (.var 0))))
        have hcases_z : FullS12ProofAx S12RsuvAx [gz_le_succ] [.disj c_z0 (.disj c_ev c_od)] := by
          refine s12Rsuv_s0_1
            (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ by rw [isSigma0b_subst]; rfl)
              (fun m' => False.elim (List.not_mem_nil m'))) rfl fun ρ₂ hall => ?_
          have hg := (evalSigma0b_iff_sat ρ₂ (by rw [isSigma0b_subst]; rfl)).mp (hall _ List.mem_cons_self)
          rw [sat_subst] at hg
          change ρ₂ 0 ≤ evalTermPure ρ₂ ((rsuvSuccTerm (.var 0)).rename Fin.succ) at hg
          have hv1 : evalTermPure ρ₂ ((rsuvSuccTerm (.var 0)).rename Fin.succ) = ρ₂ 1 + 1 := by
            rw [rsuvSuccTerm_rename, evalTermPure_rsuvSuccTerm]; rfl
          rw [hv1] at hg
          have hz_le : ρ₂ 0 ≤ ρ₂ 1 + 1 := hg
          dsimp only [c_z0, c_ev, c_od, evalSigma0b]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          have hv0_z : evalTermPure ρ₂ (.var 0) = ρ₂ 0 := rfl
          have hz0_t : evalTermPure ρ₂ zeroTerm = 0 := rfl
          rw [hv0_z, hz0_t]
          cases hz : ρ₂ 0 with
          | zero => exact Or.inl rfl
          | succ m =>
              have hh : evalTermPure ρ₂ (halfTerm (.var 0)) = (m + 1) / 2 := by
                change ρ₂ 0 / 2 = _; rw [hz]
              have hs0 : evalTermPure ρ₂ (s0Term (halfTerm (.var 0))) = 2 * ((m + 1) / 2) := by
                change 2 * evalTermPure ρ₂ (halfTerm (.var 0)) = _; rw [hh]
              have hs1 : evalTermPure ρ₂ (s1Term (halfTerm (.var 0))) = 2 * ((m + 1) / 2) + 1 := by
                change 2 * evalTermPure ρ₂ (halfTerm (.var 0)) + 1 = _; rw [hh]
              have hdiv_le : (m + 1) / 2 ≤ ρ₂ 1 := by omega
              rcases Nat.mod_two_eq_zero_or_one (m + 1) with hm0 | hm1
              · exact Or.inr (Or.inl ⟨by rw [hh]; exact hdiv_le, by rw [hs0]; omega⟩)
              · exact Or.inr (Or.inr ⟨by rw [hh]; exact hdiv_le, by rw [hs1]; omega⟩)
        let B2 := (B.rename Fin.succ).rename Fin.succ
        have hΓ_2 : ((Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ)).map (·.rename Fin.succ) =
            Γ'.map (rsuvToSingle0 B2) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun γ _ => by
            dsimp only [Function.comp]; rw [rsuvToSingle0_rename, rsuvToSingle0_rename]
        have hbr0 : FullS12ProofAx S12RsuvAx (c_z0 :: Γ'.map (rsuvToSingle0 B2)) [E_z] := by
          have h0_2 := fullS12ProofAx_rename s12RsuvAxSpec Fin.succ
            (fullS12ProofAx_rename s12RsuvAxSpec Fin.succ (ih0 B))
          simp only [List.map_cons, List.map_nil, rsuvToSingle_rename, hΓ_2] at h0_2
          have hc0 := s12Rsuv_exStr_congr (Γ₀ := [c_z0])
            (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ rfl) (fun m' => False.elim (List.not_mem_nil m')))
            B2 B_z X t t (φ.substNum x .zero) φ' fun ρ₂ hall => by
              have hz0 : ρ₂ 0 = 0 := of_decide_eq_true (hall _ List.mem_cons_self)
              rw [(setNumBind_envs _ x' _ ρ₂).1, (setNumBind_envs _ x' _ ρ₂).2,
                eval_numTerm_update_fresh _ _ _ _ t hx'_t]
              refine ⟨rfl, fun w _ hw => ?_⟩
              rw [satSigmaB0_substNum] at hw
              rw [sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ),
                bitLen_evalTermPure_shlCarrierTerm]
              simpa only [evalTermPure, evalTerm, hz0, Nat.zero_min, NumTerm.eval,
                NumTerm.evalLen, updateEnv_same] using hw
          exact .cut (rsuvToSingle B2 (.exStr X t (.s0 (φ.substNum x .zero))))
            (fullS12_wknR1 (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) h0_2))
            (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | mg1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp mg1 with rfl | mg2
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact False.elim (List.not_mem_nil mg2))
              (fun _ m => m) hc0)
        let ih_all : BussForm (ctx + 2) :=
          (BussForm.allSharp cs1 (.impl (.le (.var 0) (.var 1)) E_z)).rename Fin.succ
        have hbr_step : ∀ (isOdd : Bool),
            let c_par := if isOdd then c_od else c_ev
            let stT := if isOdd then numDbl1 y else numDbl y
            (∀ {c'} (B' : RSUVBind c'),
              FullS12ProofAx S12RsuvAx
                ((.eq (.len X) t :: φ.substNum x (.var y) :: Γ').map (rsuvToSingle0 B'))
                [rsuvToSingle B' (.exStr X t (.s0 (φ.substNum x stT)))]) →
            FullS12ProofAx S12RsuvAx
              (c_par :: .le (.var 0) (bitLenTerm cs2) :: ih_all :: Γ'.map (rsuvToSingle0 B2)) [E_z] := by
          intro isOdd c_par stT ihSt
          dsimp only [ih_all, BussForm.rename]
          let u_half : PV1Term false (ctx + 2) := halfTerm (.var 0)
          have hu_le_cs2 : FullS12ProofAx S12RsuvAx [.le (.var 0) (bitLenTerm cs2)]
              [.le u_half (bitLenTerm cs2), E_z] := by
            refine s12Rsuv_s0_1
              (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ rfl) (fun m' => False.elim (List.not_mem_nil m')))
              rfl fun ρ₂ hall => ?_
            have hle : ρ₂ 0 ≤ bitLen (evalTermPure ρ₂ cs2) := by
              have h := of_decide_eq_true (hall _ List.mem_cons_self)
              rwa [evalTermPure_bitLenTerm] at h
            dsimp only [evalSigma0b, u_half]; rw [evalTermPure_bitLenTerm]
            exact decide_eq_true (Nat.le_trans (Nat.div_le_self (ρ₂ 0) 2) hle)
          have hsub_all : ((BussForm.impl (BussForm.le (.var 0) (.var 1)) E_z).rename
              (liftRen Fin.succ)).subst (substOne u_half) =
              BussForm.impl (.le u_half (.var 1))
                (rsuvToSingle (setNumBind B2 x' (shlCarrierTerm cs2 u_half)) (.exStr X t (.s0 φ'))) := by
            rw [bussForm_subst_rename]; dsimp only [BussForm.subst]; rw [hsub_Ez]
            have hfn_h : (fun i : Fin ctx => (fun j => substOne u_half (liftRen Fin.succ j)) i.succ.succ) =
                (fun i => .var i.succ.succ) := by
              funext i; simp only [liftRen, substOne, Fin.cases_succ]
            have hB_h : B.subst (fun i => (fun j => substOne u_half (liftRen Fin.succ j)) i.succ.succ) = B2 := by
              rw [hfn_h]; cases B with | mk nC sC =>
              dsimp only [RSUVBind.subst, B2, RSUVBind.rename]; congr 1
              · funext z; rw [← pv1Term_subst_of_rename, pv1Term_subst_rename]
              · funext Z; rw [← pv1Term_subst_of_rename, pv1Term_subst_rename]
            have hcs_h : cs.subst (fun i => (fun j => substOne u_half (liftRen Fin.succ j)) i.succ.succ) = cs2 := by
              rw [hfn_h]; dsimp only [cs2, cs1]; rw [← pv1Term_subst_of_rename, pv1Term_subst_rename]
            rw [hB_h, hcs_h]; rfl
          have hu_le_k : FullS12ProofAx S12RsuvAx [c_par] [.le u_half (.var 1), E_z] := by
            refine s12Rsuv_s0_1
              (fun _ m => (List.mem_cons.mp m).elim (fun e => e ▸ by cases isOdd <;> rfl)
                (fun m' => False.elim (List.not_mem_nil m'))) rfl fun ρ₂ hall => ?_
            have hc := hall _ List.mem_cons_self
            cases isOdd
            · simp only [c_par, Bool.false_eq_true, ↓reduceIte, c_ev, evalSigma0b, Bool.and_eq_true] at hc
              exact hc.1
            · simp only [c_par, ↓reduceIte, c_od, evalSigma0b, Bool.and_eq_true] at hc
              exact hc.1
          have htr := s12Rsuv_ind_step_transfer B2 x y X x' t s φ stT
            (Γ₀ := [c_par, .le (.var 0) (bitLenTerm cs2)]) hx'_t hx'_φ
            (by cases isOdd <;> exact fun _ _ _ => rfl) hf
            (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · cases isOdd <;> rfl
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · rfl
                · exact False.elim (List.not_mem_nil mg2))
            (shlCarrierTerm cs2 u_half) (shlCarrierTerm cs2 (.var 0))
            (fun ρ₂ hall => by
              have hc := hall c_par List.mem_cons_self
              have hle_b := of_decide_eq_true (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
              rw [evalTermPure_bitLenTerm] at hle_b
              have hh_le : ρ₂ 0 / 2 ≤ bitLen (evalTermPure ρ₂ cs2) :=
                Nat.le_trans (Nat.div_le_self _ 2) hle_b
              rw [bitLen_evalTermPure_shlCarrierTerm, bitLen_evalTermPure_shlCarrierTerm]
              have hm1 : min (evalTermPure ρ₂ u_half) (bitLen (evalTermPure ρ₂ cs2)) = ρ₂ 0 / 2 :=
                Nat.min_eq_left hh_le
              have hm2 : min (ρ₂ 0) (bitLen (evalTermPure ρ₂ cs2)) = ρ₂ 0 := Nat.min_eq_left hle_b
              have hv0_p : evalTermPure ρ₂ (.var 0) = ρ₂ 0 := rfl
              rw [hv0_p, hm1, hm2]
              cases isOdd with
              | false =>
                  simp only [c_par, Bool.false_eq_true, ↓reduceIte, c_ev, evalSigma0b,
                    Bool.and_eq_true, decide_eq_true_eq] at hc
                  have heq : ρ₂ 0 = 2 * (ρ₂ 0 / 2) := hc.2
                  simp only [stT, Bool.false_eq_true, ↓reduceIte, numDbl, NumTerm.eval,
                    NumTerm.evalLen, updateEnv_same]; omega
              | true =>
                  simp only [c_par, ↓reduceIte, c_od, evalSigma0b,
                    Bool.and_eq_true, decide_eq_true_eq] at hc
                  have heq : ρ₂ 0 = 2 * (ρ₂ 0 / 2) + 1 := hc.2
                  simp only [stT, ↓reduceIte, numDbl1, NumTerm.eval,
                    NumTerm.evalLen, updateEnv_same]; omega)
            ihSt
          have hallL : FullS12ProofAx S12RsuvAx
              (ih_all :: c_par :: .le (.var 0) (bitLenTerm cs2) :: Γ'.map (rsuvToSingle0 B2)) [E_z] := by
            dsimp only [ih_all, BussForm.rename]
            change FullS12ProofAx S12RsuvAx
              (.allSharp cs2 ((BussForm.impl (.le (.var 0) (.var 1)) E_z).rename (liftRen Fin.succ)) ::
                c_par :: .le (.var 0) (bitLenTerm cs2) :: Γ'.map (rsuvToSingle0 B2)) [E_z]
            refine .allSharpL u_half
              (.weaken (fun g m => by
                rcases List.mem_cons.mp m with rfl | m'
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact False.elim (List.not_mem_nil m')) (fun _ m => m) hu_le_cs2) ?_
            rw [hsub_all]
            exact .implL
              (.weaken (fun g m => by
                rcases List.mem_cons.mp m with rfl | m'
                · exact List.mem_cons_self
                · exact False.elim (List.not_mem_nil m')) (fun _ m => m) hu_le_k)
              (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | mg1
                · exact List.mem_cons_self
                · rcases List.mem_append.mp mg1 with m1 | m2
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m1))
                  · rcases List.mem_cons.mp m2 with rfl | m3
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · rcases List.mem_cons.mp m3 with rfl | m4
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · exact False.elim (List.not_mem_nil m4))
                (fun _ m => m) htr)
          exact .weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp mg2 with rfl | mg3
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg3)))
            (fun _ m => m) hallL
        have hall_body : FullS12ProofAx S12RsuvAx
            (gz_le_succ :: .le (.var 0) (bitLenTerm cs2) :: ih_all :: Γ'.map (rsuvToSingle0 B2)) [E_z] :=
          fullS12_cut1L (.disj c_z0 (.disj c_ev c_od))
            (fullS12_wknL1 hcases_z)
            (.disjL
              (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | mg'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg')))) (fun _ m => m) hbr0)
              (.disjL
                (.weaken (fun g mg => by
                  rcases List.mem_cons.mp mg with rfl | mg'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg'))
                  (fun _ m => m) (hbr_step false ih1))
                (.weaken (fun g mg => by
                  rcases List.mem_cons.mp mg with rfl | mg'
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg'))
                  (fun _ m => m) (hbr_step true ih2))))
        have hallR : FullS12ProofAx S12RsuvAx
            (.allSharp cs1 (.impl (.le (.var 0) (.var 1)) E_z) ::
              (Γ'.map (rsuvToSingle0 B)).map (·.rename Fin.succ))
            [.allSharp cs1 (.impl gz_le_succ E_z)] := by
          refine .allSharpR (.implR ?_)
          rw [List.map_cons, hΓ_2]
          dsimp only [List.map, cs2, ih_all] at hall_body ⊢
          exact hall_body
        exact .implR (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | mg1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp mg1 with rfl | mg2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2))
          (fun _ m => m)
          (.implL hguard_imp (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg1))
            (fun _ m => m) hallR)))
      have hlind := s12Rsuv_lind ψ_pind cs hψ_s1 hbase hstep
      let A_all : BussForm ctx :=
        (BussForm.allSharp cs1 (.impl (.le (.var 0) (.var 1)) E_z)).subst (substOne (bitLenTerm cs))
      have hlind_eq : ψ_pind.subst (substOne (bitLenTerm cs)) =
          .impl (.le (bitLenTerm cs) (bitLenTerm cs)) A_all := by
        dsimp only [ψ_pind, A_all, BussForm.subst]
        have hcs1_top : cs1.subst (substOne (bitLenTerm cs)) = cs := by
          dsimp only [cs1]; rw [pv1Term_subst_rename]; exact pv1Term_subst_var cs
        rw [bitLenTerm_subst, hcs1_top]; rfl
      rw [hlind_eq] at hlind
      have hrefl_cs : FullS12ProofAx S12RsuvAx (Γ'.map (rsuvToSingle0 B))
          [.le (bitLenTerm cs) (bitLenTerm cs),
           rsuvToSingle B (.exStr X t (.s0 (φ.substNum x s)))] :=
        .weaken (fun _ m => False.elim (List.not_mem_nil m)) (fun _ m => m)
          (s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) rfl
            fun _ _ => decide_eq_true (Nat.le_refl _))
      have hrefl2 : FullS12ProofAx S12RsuvAx []
          [.le (bitLenTerm cs) (bitLenTerm cs), rsuvToSingle B (.exStr X t (.s0 (φ.substNum x s)))] :=
        s12Rsuv_s0_1 (fun _ m => False.elim (List.not_mem_nil m)) rfl
          fun _ _ => decide_eq_true (Nat.le_refl _)
      have hinst_cs : (((BussForm.impl (.le (.var 0) (.var 1)) E_z).subst
          (liftSubst (substOne (bitLenTerm cs)))).subst (substOne (bitLenTerm cs))) =
          BussForm.impl (.le (bitLenTerm cs) (bitLenTerm cs))
            (rsuvToSingle (setNumBind B x' (shlCarrierTerm cs (bitLenTerm cs))) (.exStr X t (.s0 φ'))) := by
        rw [bussForm_subst_comp]; dsimp only [BussForm.subst]; rw [hsub_Ez]
        have hB_t : B.subst (fun i => (fun j => (liftSubst (substOne (bitLenTerm cs)) j).subst
            (substOne (bitLenTerm cs))) i.succ.succ) = B := by
          cases B with | mk nC sC =>
          dsimp only [RSUVBind.subst, liftSubst, substOne, PV1Term.subst]
          congr 1 <;> (funext _; exact pv1Term_subst_var _)
        have hcs_t : cs.subst (fun i => (fun j => (liftSubst (substOne (bitLenTerm cs)) j).subst
            (substOne (bitLenTerm cs))) i.succ.succ) = cs := pv1Term_subst_var cs
        have hv1_t : ((liftSubst (substOne (bitLenTerm cs)) (0 : Fin (ctx + 1)).succ).subst
            (substOne (bitLenTerm cs))) = bitLenTerm cs := by
          simp only [liftSubst, substOne, Fin.cases_succ, Fin.cases_zero,
            pv1Term_subst_rename, pv1Term_subst_var]
        rw [hB_t, hcs_t]
        change BussForm.impl (.le (substOne (bitLenTerm cs) 0)
            ((liftSubst (substOne (bitLenTerm cs)) (0 : Fin (ctx + 1)).succ).subst
              (substOne (bitLenTerm cs)))) _ = _
        rw [hv1_t]; rfl
      have hconv_fin := s12Rsuv_exStr_congr (Γ₀ := []) (fun _ m => False.elim (List.not_mem_nil m))
        (setNumBind B x' (shlCarrierTerm cs (bitLenTerm cs))) B X t t φ' (φ.substNum x s)
        fun env _ => by
          rw [(setNumBind_envs B x' _ env).1, (setNumBind_envs B x' _ env).2,
            eval_numTerm_update_fresh _ _ _ _ t hx'_t]
          refine ⟨rfl, fun w _ hw => ?_⟩
          rw [sat_substNum_fresh x x' _ (.var x') φ _ _ (NumFresh.of_maxVar hx'_φ),
            bitLen_evalTermPure_shlCarrierTerm, evalTermPure_bitLenTerm, Nat.min_self,
            bitLen_eval_rsuvCarrier] at hw
          rw [satSigmaB0_substNum, hf.hsX]
          simpa only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hw
      have hA_unfold : A_all = .allSharp cs
          (((BussForm.impl (.le (.var 0) (.var 1)) E_z).subst (liftSubst (substOne (bitLenTerm cs))))) := by
        dsimp only [A_all, BussForm.subst]
        have hcs1_top : cs1.subst (substOne (bitLenTerm cs)) = cs := by
          dsimp only [cs1]; rw [pv1Term_subst_rename]; exact pv1Term_subst_var cs
        rw [hcs1_top]
      have hall_elim : FullS12ProofAx S12RsuvAx [A_all]
          [rsuvToSingle B (.exStr X t (.s0 (φ.substNum x s)))] := by
        rw [hA_unfold]; refine .allSharpL (bitLenTerm cs) hrefl2 ?_
        rw [hinst_cs]; exact .implL hrefl2 hconv_fin
      exact fullS12_cut1L (.impl (.le (bitLenTerm cs) (bitLenTerm cs)) A_all) hlind
        (.implL hrefl_cs (fullS12_wknL1 hall_elim))

/-- **Forward RSUV Compiler for `SecondOrderPSpaceExpArith.V1Proof` (`V¹ → S¹₂`):**
Every `V¹` proof (`SecondOrderPSpaceExpArith.V1Proof S Γ Δ`) compiles via `soProof_to_s12_rsuv`
into a single-sorted `S¹₂` derivation (`FullS12ProofAx S12RsuvAx`). -/
theorem v1Proof_to_s12_rsuv {S : Nat → Bool} {Γ : List SigmaB0Form} {Δ : List Sig11}
    (q : V1Proof S Γ Δ) {ctx : Nat} (B : RSUVBind ctx) :
    FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle0 B)) (Δ.map fun d => rsuvToSingle B d.toSO) :=
  soProof_to_s12_rsuv q.proof B

/-- **Forward RSUV Compiler for Cook–Nguyen `V¹` (`CookNguyenV1Proof → S¹₂`):**
Every Cook–Nguyen `V¹` derivation (`Σ^B_1-IND` on lengths) compiles into `S¹₂`. -/
theorem cookNguyenV1_to_s12_rsuv {Γ : List SigmaB0Form} {Δ : List Sig11}
    (q : CookNguyenV1Proof Γ Δ) {ctx : Nat} (B : RSUVBind ctx) :
    FullS12ProofAx S12RsuvAx (Γ.map (rsuvToSingle0 B)) (Δ.map fun d => rsuvToSingle B d.toSO) :=
  soProof_to_s12_rsuv q B

/-! ## Section 2: `PV₁` Graph Collapse (`s12_pv1FuncEval_iff`) & Syntactic Round-Trip in `S¹₂` -/

/-- Single-sorted quantifier-free equation asserting `stripSentinelTerm outVar = f(stripSentinelTerm inVars)`. -/
def qfPV1Eq {ctx k : Nat} (B : RSUVBind ctx) (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar : Nat) : BussForm ctx :=
  .eq (stripSentinelTerm (B.strC outVar))
      (.app f (fun i => stripSentinelTerm (B.strC (inVars i))))

/-- Semantic evaluation law for `qfPV1Eq`. -/
@[simp] theorem sat_qfPV1Eq {ctx k : Nat} (env : Fin ctx → Nat) (B : RSUVBind ctx)
    (f : PV1Func false k) (inVars : Fin k → Nat) (outVar : Nat) :
    Sat env (qfPV1Eq B f inVars outVar) ↔
      binWordToNat (B.toStrEnv env outVar) =
        evalPV1Pure f (fun i => binWordToNat (B.toStrEnv env (inVars i))) := by
  dsimp only [qfPV1Eq, Sat]
  rw [evalTermPure_stripSentinelTerm_any]
  change binWordToNat (B.toStrEnv env outVar) =
    evalPV1Pure f (fun i => evalTermPure env (stripSentinelTerm (B.strC (inVars i)))) ↔ _
  simp only [evalTermPure_stripSentinelTerm_any, RSUVBind.toStrEnv]

/-- Unique-witness collapse for `.exStr Z tL (.and (pv1FuncEval f inVars Z nBase sNext) body)` in `S¹₂`. -/
theorem s12_exStr_pv1_iff {ctx k : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true)
    (B : RSUVBind ctx) (f : PV1Func false k) (inVars : Fin k → Nat)
    (Z nBase sNext : Nat) (tL : NumTerm) (body : SOForm)
    (hinZ : ∀ i : Fin k, inVars i ≠ Z)
    (ih_f : ∀ {c'} {Γ₀' : List (BussForm c')}, (∀ g ∈ Γ₀', IsSigma0b g = true) →
      ∀ B' : RSUVBind c',
        S12Iff Γ₀' (rsuvToSingle B' (pv1FuncEval f inVars Z nBase sNext)) (qfPV1Eq B' f inVars Z))
    (hlen : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalPV1Pure f (fun i => binWordToNat (B.toStrEnv env (inVars i)))) ≤
        tL.eval (B.toNumEnv env) (B.toStrEnv env)) :
    S12Iff Γ₀
      (rsuvToSingle B (.exStr Z tL (.and (pv1FuncEval f inVars Z nBase sNext) body)))
      (rsuvToSingle (setStrBind B Z
        (padBinCodeTerm (rsuvCarrier B tL) (.app f (fun i => stripSentinelTerm (B.strC (inVars i)))))) body) := by
  let valT : PV1Term false ctx := .app f (fun i => stripSentinelTerm (B.strC (inVars i)))
  let u_Z : PV1Term false ctx := padBinCodeTerm (rsuvCarrier B tL) valT
  have hval_ev : ∀ env : Fin ctx → Nat,
      evalTermPure env valT = evalPV1Pure f (fun i => binWordToNat (B.toStrEnv env (inVars i))) := fun env => by
    change evalPV1Pure f (fun i => evalTermPure env (stripSentinelTerm (B.strC (inVars i)))) = _
    simp only [evalTermPure_stripSentinelTerm_any, RSUVBind.toStrEnv]
  let guardZ : BussForm (ctx + 1) :=
    .conj (.le oneTerm (.var 0)) (.eq (bitLenTerm (halfTerm (.var 0)))
      (bitLenTerm ((rsuvCarrier B tL).rename Fin.succ)))
  have hΓ_gd : ∀ g ∈ guardZ :: Γ₀.map (·.rename Fin.succ), IsSigma0b g = true := fun g mg => by
    rcases List.mem_cons.mp mg with rfl | m'
    · rfl
    · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
  have huniq_qf : FullS12ProofAx S12RsuvAx
      (qfPV1Eq (B.pushStr Z) f inVars Z :: guardZ :: Γ₀.map (·.rename Fin.succ))
      [.eq (.var 0) (u_Z.rename Fin.succ)] := by
    refine s12Rsuv_s0_1 (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m'
        · rfl
        · exact hΓ_gd g m') rfl fun ρ' hall => ?_
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ₀_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg)))
      rwa [hr, evalSigma0b_rename] at hm
    have hgd := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ (List.mem_cons_of_mem _ List.mem_cons_self))
    rw [hr] at hgd; obtain ⟨hy1, hylen⟩ := hgd
    have hy1' : 1 ≤ y := hy1
    have hh0 : evalTermPure (consEnv y env) (halfTerm (.var 0)) = y / 2 := rfl
    rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
      evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hylen
    have hqf := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
    rw [hr, sat_qfPV1Eq, (B.pushStr_envs env Z y).2, updateEnv_same] at hqf
    have hin_eq : (fun i => binWordToNat (updateEnv (B.toStrEnv env) Z (decodeWordRSUV y) (inVars i))) =
        (fun i => binWordToNat (B.toStrEnv env (inVars i))) :=
      funext fun i => by rw [updateEnv_ne _ _ (hinZ i)]
    rw [hin_eq] at hqf
    have hw_eq : decodeWordRSUV y = decodeWordRSUV (evalTermPure env u_Z) := by
      dsimp only [u_Z]; rw [decodeWordRSUV_eval_padBinCodeTerm, bitLen_eval_rsuvCarrier, hval_ev]
      exact eq_padBinWord_of_binWordToNat (by rw [length_decodeWordRSUV]; exact hylen) hqf
    have hy_eq : y = evalTermPure env u_Z := by
      rw [← encodeWordRSUV_decodeWordRSUV hy1', hw_eq,
        encodeWordRSUV_decodeWordRSUV (evalTermPure_padBinCodeTerm_pos env _ _)]
    rw [hr]
    change decide (y = evalTermPure (consEnv y env) (u_Z.rename Fin.succ)) = true
    rw [evalTermPure_rename_succ]; exact decide_eq_true hy_eq
  have hwit_qf : FullS12ProofAx S12RsuvAx Γ₀ [qfPV1Eq (setStrBind B Z u_Z) f inVars Z] := by
    refine s12Rsuv_s0_1 hΓ₀ rfl fun env hall => ?_
    apply (evalSigma0b_iff_sat env rfl).mpr
    rw [sat_qfPV1Eq, (setStrBind_envs B Z u_Z env).2, updateEnv_same]
    have hin_eq : (fun i => binWordToNat
        (updateEnv (B.toStrEnv env) Z (decodeWordRSUV (evalTermPure env u_Z)) (inVars i))) =
        (fun i => binWordToNat (B.toStrEnv env (inVars i))) :=
      funext fun i => by rw [updateEnv_ne _ _ (hinZ i)]
    rw [hin_eq]; dsimp only [u_Z]
    rw [decodeWordRSUV_eval_padBinCodeTerm, bitLen_eval_rsuvCarrier, hval_ev]
    exact binWordToNat_padBinWord (hlen env hall)
  exact s12_uniqueExStr_iff hΓ₀ B Z tL (pv1FuncEval f inVars Z nBase sNext) body u_Z
    (fullS12_cut1L _ (ih_f hΓ_gd (B.pushStr Z)).1
      (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m) huniq_qf))
    (fun env _ => ⟨evalTermPure_padBinCodeTerm_pos env _ _,
      (bitLen_half_eval_padBinCodeTerm env _ _).trans (bitLen_eval_rsuvCarrier B env tL)⟩)
    (fullS12_cut1L _ hwit_qf (ih_f hΓ₀ (setStrBind B Z u_Z)).2)

private theorem ite_ne_nat {α : Type} {a b : Nat} (h : a ≠ b) (t e : α) :
    (if a = b then t else e) = e := by
  rcases Decidable.em (a = b) with he | hne
  · exact False.elim (h he)
  · simp only [hne, ↓reduceIte]

private theorem ite_eq_nat {α : Type} (a : Nat) (t e : α) :
    (if a = a then t else e) = t := by
  simp only [↓reduceIte]

private theorem sat_binMinForm_eq (ρ : Nat → Nat) (σ : Nat → Word) (A B R nBase : Nat) :
    satSigmaB0 ρ σ (binMinForm A B R nBase) =
      decide (binWordToNat (σ R) = min (binWordToNat (σ A)) (binWordToNat (σ B))) := by
  dsimp only [binMinForm]; simp only [satSigmaB0, sat_binLeForm, sat_binEqForm]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  rcases Nat.lt_or_ge (binWordToNat (σ B)) (binWordToNat (σ A)) with hlt | hle
  · rw [Nat.min_eq_right (Nat.le_of_lt hlt)]
    exact ⟨fun h => h.elim (fun h1 => absurd h1.1 (Nat.not_le_of_gt hlt)) And.right,
           fun h => Or.inr ⟨Nat.not_le_of_gt hlt, h⟩⟩
  · rw [Nat.min_eq_left hle]
    exact ⟨fun h => h.elim And.right (fun h2 => absurd hle h2.1), fun h => Or.inl ⟨hle, h⟩⟩

/-- Transfer semantic equivalence from any `S12Iff Γ₀ A B` derivation via `fullS12Ax_sound`. -/
theorem S12Iff.sat_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)} {A B : BussForm ctx}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (h : S12Iff Γ₀ A B)
    (env : Fin ctx → Nat) (hall : ∀ g ∈ Γ₀, evalSigma0b env g = true) :
    Sat env A ↔ Sat env B := by
  have hs : ∀ g ∈ Γ₀, Sat env g := fun g mg => (evalSigma0b_iff_sat env (hΓ₀ g mg)).mp (hall g mg)
  have hS0_ax : ∀ {c} {φ : BussForm c}, S12RsuvAx c φ → IsSigma0b φ = true := by
    intro _ _ hx; exact hx.1
  have hSnd_ax : ∀ {c} (r : Fin c → Nat) {φ : BussForm c}, S12RsuvAx c φ → evalSigma0b r φ = true := by
    intro _ r _ hx; exact hx.2 r
  constructor
  · intro hA
    obtain ⟨d, md, hd⟩ := fullS12Ax_sound hS0_ax hSnd_ax h.1 env
      (fun g mg => by rcases List.mem_cons.mp mg with rfl | m'; exact hA; exact hs g m')
    rcases List.mem_cons.mp md with rfl | m'
    · exact hd
    · exact False.elim (List.not_mem_nil m')
  · intro hB
    obtain ⟨d, md, hd⟩ := fullS12Ax_sound hS0_ax hSnd_ax h.2 env
      (fun g mg => by rcases List.mem_cons.mp mg with rfl | m'; exact hB; exact hs g m')
    rcases List.mem_cons.mp md with rfl | m'
    · exact hd
    · exact False.elim (List.not_mem_nil m')

/-- `PV₁` term computing `s * |ctW| + j` when `s ≤ |cN1|` and `j ≤ |ctW|` via unary carriers. -/
def rowColIdxTerm {c : Nat} (cN1 ctW sTerm jTerm : PV1Term false c) : PV1Term false c :=
  bitLenTerm (concatOnesTerm (halfSmashTerm (shlCarrierTerm cN1 sTerm) ctW)
    (shlCarrierTerm ctW jTerm))

/-- Evaluation law for `rowColIdxTerm`. -/
theorem evalTermPure_rowColIdxTerm {c : Nat} (env : Fin c → Nat)
    (cN1 ctW sTerm jTerm : PV1Term false c)
    (hs : evalTermPure env sTerm ≤ bitLen (evalTermPure env cN1))
    (hj : evalTermPure env jTerm ≤ bitLen (evalTermPure env ctW)) :
    evalTermPure env (rowColIdxTerm cN1 ctW sTerm jTerm) =
      evalTermPure env sTerm * bitLen (evalTermPure env ctW) + evalTermPure env jTerm := by
  dsimp only [rowColIdxTerm]
  rw [evalTermPure_bitLenTerm, bitLen_evalTermPure_concatOnesTerm,
    bitLen_evalTermPure_halfSmashTerm, bitLen_evalTermPure_shlCarrierTerm,
    bitLen_evalTermPure_shlCarrierTerm, Nat.min_eq_left hs, Nat.min_eq_left hj]

/-- `PV₁` term extracting row `sTerm` of width `|ctW|` from RSUV table code `yT` as an RSUV code. -/
def rowCodeTerm {c : Nat} (yT cN1 ctW sTerm : PV1Term false c) : PV1Term false c :=
  packSigma0bTerm ctW (.eq
    (bitTestTerm (yT.rename Fin.succ)
      (rowColIdxTerm (cN1.rename Fin.succ) (ctW.rename Fin.succ) (sTerm.rename Fin.succ) (.var 0)))
    oneTerm)

/-- `rowCodeTerm` decodes to `extractRow (decodeWordRSUV yT) |ctW| s` whenever `s + 1 ≤ |cN1|` and
`bitLen (yT / 2) = |cN1| * |ctW|`. -/
theorem decodeWordRSUV_eval_rowCodeTerm {c : Nat} (env : Fin c → Nat)
    (yT cN1 ctW sTerm : PV1Term false c)
    (hs : evalTermPure env sTerm + 1 ≤ bitLen (evalTermPure env cN1))
    (hyT : bitLen (evalTermPure env yT / 2) =
      bitLen (evalTermPure env cN1) * bitLen (evalTermPure env ctW)) :
    1 ≤ evalTermPure env (rowCodeTerm yT cN1 ctW sTerm) ∧
    bitLen (evalTermPure env (rowCodeTerm yT cN1 ctW sTerm) / 2) = bitLen (evalTermPure env ctW) ∧
    decodeWordRSUV (evalTermPure env (rowCodeTerm yT cN1 ctW sTerm)) =
      extractRow (decodeWordRSUV (evalTermPure env yT))
        (bitLen (evalTermPure env ctW)) (evalTermPure env sTerm) := by
  dsimp only [rowCodeTerm]
  rw [evalTermPure_packSigma0bTerm env ctW _ rfl]
  refine ⟨encodeStrNat_pos _ _, bitLen_half_encodeStrNat _ _, ?_⟩
  let W := bitLen (evalTermPure env ctW)
  let s := evalTermPure env sTerm
  unfold decodeWordRSUV extractRow
  rw [bitLen_half_encodeStrNat]
  refine tab_congr W _ _ fun j hj => ?_
  rw [testBit_encodeStrNat_lt _ hj]
  have hlt_tab : s * W + j < bitLen (evalTermPure env yT / 2) := by
    rw [hyT]; dsimp only [W, s]
    have hmul : (evalTermPure env sTerm + 1) * bitLen (evalTermPure env ctW) ≤
        bitLen (evalTermPure env cN1) * bitLen (evalTermPure env ctW) :=
      Nat.mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  rw [lookup_tab, decide_eq_true hlt_tab, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  dsimp only [evalSigma0b]
  have h1 : evalTermPure (consEnv j env) oneTerm = 1 := rfl
  rw [h1, decide_eq_true_eq, bitTestTerm_eq_one_iff_testBit, evalTermPure_rename_succ]
  have hidx : evalTermPure (consEnv j env)
      (rowColIdxTerm (cN1.rename Fin.succ) (ctW.rename Fin.succ) (sTerm.rename Fin.succ) (.var 0)) =
      s * W + j := by
    have hv0 : evalTermPure (consEnv j env) (.var 0) = j := rfl
    rw [evalTermPure_rowColIdxTerm (consEnv j env) _ _ _ _
      (by simp only [evalTermPure_rename_succ]; omega)
      (by simp only [evalTermPure_rename_succ, hv0]; exact Nat.le_of_lt hj)]
    simp only [evalTermPure_rename_succ, hv0]; rfl
  rw [hidx]

/-- Check whether `IsSigma0b` holds after unfolding `rsuvToSingle`. -/
private theorem s12_pv1FuncEval_s0 {k ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (B : RSUVBind ctx) (f : PV1Func false k)
    (inVars : Fin k → Nat) (outVar nBase sBase : Nat)
    (hpos : 0 < nBase) (hin : ∀ i : Fin k, inVars i < sBase) (hout : outVar < sBase)
    (hs0 : IsSigma0b (rsuvToSingle B (pv1FuncEval f inVars outVar nBase sBase)) = true) :
    S12Iff Γ₀ (rsuvToSingle B (pv1FuncEval f inVars outVar nBase sBase))
      (qfPV1Eq B f inVars outVar) :=
  S12Iff.ofSigma0b hΓ₀ hs0 rfl fun env _ => by
    rw [rsuvToSingle_sat_iff, pv1FuncEval_sat_iff f inVars outVar nBase sBase _ _ hpos hin hout, sat_qfPV1Eq]

/-- Recursive `PV₁` term computing the RSUV code of the `(N + 1) × W` `lrn` computation table. -/
def lrnTableCodeTerm {c k : Nat} (f_lrn : PV1Func false (k + 1))
    (cX0 ctW ctTab : PV1Term false c) (inTerms : Fin (k + 1) → PV1Term false c) : PV1Term false c :=
  let x0T := inTerms 0
  let LT := bitLenTerm x0T
  let cN1 := s1Term cX0
  let cX0_1 := cX0.rename Fin.succ
  let ctW_2 := (ctW.rename Fin.succ).rename Fin.succ
  let ctW_3 := ctW_2.rename Fin.succ
  let cN1_3 := ((cN1.rename Fin.succ).rename Fin.succ).rename Fin.succ
  let cL_3 := ((shlCarrierTerm cX0 LT).rename Fin.succ |>.rename Fin.succ).rename Fin.succ
  let x0_3 := ((x0T.rename Fin.succ).rename Fin.succ).rename Fin.succ
  let rest_3 : Fin k → PV1Term false (c + 3) :=
    fun i => (((inTerms i.succ).rename Fin.succ).rename Fin.succ).rename Fin.succ
  let subLs := bitLenTerm (.app shrFunc (vec2 cL_3 (.var 1)))
  let cur_s := PV1Term.app shrFunc (vec2 x0_3 subLs)
  let pref_s := PV1Term.app f_lrn (Fin.cases cur_s rest_3)
  let θ_tab : BussForm (c + 1) :=
    .exSharp cX0_1
      (.exSharp ctW_2
        (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm ctW_3))
          (.conj (.eq (.var 2) (rowColIdxTerm cN1_3 ctW_3 (.var 1) (.var 0)))
            (.eq (bitTestTerm pref_s (.var 0)) oneTerm))))
  packSigma0bTerm ctTab θ_tab

/-- Semantic decoding law for `lrnTableCodeTerm`: decodes to `(N + 1) × W` table of `f_lrn` prefixes. -/
theorem decodeWordRSUV_eval_lrnTableCodeTerm {c k : Nat} (env : Fin c → Nat)
    (f_lrn : PV1Func false (k + 1)) (cX0 ctW ctTab : PV1Term false c)
    (inTerms : Fin (k + 1) → PV1Term false c)
    (hL_le_N : bitLen (evalTermPure env (inTerms 0)) ≤ bitLen (evalTermPure env cX0))
    (hTab : bitLen (evalTermPure env ctTab) =
      (bitLen (evalTermPure env cX0) + 1) * bitLen (evalTermPure env ctW)) :
    let N := bitLen (evalTermPure env cX0)
    let W := bitLen (evalTermPure env ctW)
    let x0 := evalTermPure env (inTerms 0)
    let L := bitLen x0
    let rest := fun i : Fin k => evalTermPure env (inTerms i.succ)
    1 ≤ evalTermPure env (lrnTableCodeTerm f_lrn cX0 ctW ctTab inTerms) ∧
    bitLen (evalTermPure env (lrnTableCodeTerm f_lrn cX0 ctW ctTab inTerms) / 2) = (N + 1) * W ∧
    decodeWordRSUV (evalTermPure env (lrnTableCodeTerm f_lrn cX0 ctW ctTab inTerms)) =
      tab ((N + 1) * W) (fun idx =>
        (evalPV1Pure f_lrn (consEnv (x0 / 2 ^ (L - idx / W)) rest)).testBit (idx % W)) := by
  intro N W x0 L rest
  dsimp only [lrnTableCodeTerm]
  rw [evalTermPure_packSigma0bTerm env ctTab _ rfl]
  refine ⟨encodeStrNat_pos _ _, (bitLen_half_encodeStrNat _ _).trans hTab, ?_⟩
  unfold decodeWordRSUV
  rw [bitLen_half_encodeStrNat, hTab]
  refine tab_congr ((N + 1) * W) _ _ fun idx hidx => ?_
  rw [testBit_encodeStrNat_lt _ hidx]
  have hW_pos : 0 < W := by
    cases hW : W with
    | zero => exfalso; have h0 : idx < (N + 1) * 0 := hW ▸ hidx; exact Nat.not_lt_zero _ h0
    | succ m => exact Nat.succ_pos m
  have hq_le_N : idx / W ≤ N := by
    rcases Nat.lt_or_ge (idx / W) (N + 1) with hlt | hge
    · exact Nat.lt_succ_iff.mp hlt
    · exfalso
      have hm : (N + 1) * W ≤ (idx / W) * W := Nat.mul_le_mul_right W hge
      have hdiv : W * (idx / W) + idx % W = idx := Nat.div_add_mod idx W
      rw [Nat.mul_comm] at hdiv
      exact Nat.not_lt_of_ge (Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdiv))) hidx
  have hr_lt_W : idx % W < W := Nat.mod_lt idx hW_pos
  apply Bool.eq_iff_iff.mpr
  rw [evalSigma0b_iff_sat (consEnv idx env) rfl]
  dsimp only [Sat]
  simp only [evalTermPure_bitLenTerm, evalTermPure_rename_succ]
  have hsub_ev : ∀ (s j : Nat),
      let env3 := consEnv j (consEnv s (consEnv idx env))
      evalTermPure env3 (bitLenTerm (.app shrFunc (vec2
        (((shlCarrierTerm cX0 (bitLenTerm (inTerms 0))).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)
        (.var 1)))) = L - s := fun s j => by
    intro env3
    rw [evalTermPure_bitLenTerm]
    change bitLen (evalPV1Pure shrFunc _) = L - s
    rw [evalPV1Pure_shrFunc, vec2_zero, vec2_one, bitLen_div_two_pow]
    change bitLen (evalTermPure env3
        (((shlCarrierTerm cX0 (bitLenTerm (inTerms 0))).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)) -
      evalTermPure env3 (.var 1) = L - s
    simp only [env3, evalTermPure_rename_succ, bitLen_evalTermPure_shlCarrierTerm, evalTermPure_bitLenTerm]
    have hv1 : evalTermPure (consEnv j (consEnv s (consEnv idx env))) (.var 1) = s := rfl
    rw [hv1, Nat.min_eq_left hL_le_N]
  have hpref_ev : ∀ (s j : Nat),
      let env3 := consEnv j (consEnv s (consEnv idx env))
      evalTermPure env3 (.app f_lrn (Fin.cases
        (.app shrFunc (vec2 (((inTerms 0).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)
          (bitLenTerm (.app shrFunc (vec2
            (((shlCarrierTerm cX0 (bitLenTerm (inTerms 0))).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)
            (.var 1))))))
        (fun i => (((inTerms i.succ).rename Fin.succ).rename Fin.succ).rename Fin.succ))) =
      evalPV1Pure f_lrn (consEnv (x0 / 2 ^ (L - s)) rest) := fun s j => by
    intro env3
    have hcur : evalTermPure env3 (.app shrFunc (vec2
        (((inTerms 0).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)
        (bitLenTerm (.app shrFunc (vec2
          (((shlCarrierTerm cX0 (bitLenTerm (inTerms 0))).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)
          (.var 1)))))) = x0 / 2 ^ (L - s) := by
      change evalPV1Pure shrFunc _ = _
      rw [evalPV1Pure_shrFunc, vec2_zero, vec2_one]
      change evalTermPure env3 (((inTerms 0).rename Fin.succ |>.rename Fin.succ).rename Fin.succ) /
        2 ^ evalTermPure env3 (bitLenTerm (.app shrFunc (vec2
          (((shlCarrierTerm cX0 (bitLenTerm (inTerms 0))).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)
          (.var 1)))) = x0 / 2 ^ (L - s)
      rw [hsub_ev s j]
      simp only [env3, evalTermPure_rename_succ]; rfl
    change evalPV1Pure f_lrn _ = _
    congr 1; funext m; cases m using Fin.cases with
    | zero => exact hcur
    | succ i =>
        change evalTermPure env3 ((((inTerms i.succ).rename Fin.succ).rename Fin.succ).rename Fin.succ) = _
        simp only [env3, evalTermPure_rename_succ]; rfl
  constructor
  · rintro ⟨s, hsN, j, _, hjlt, hrc, htb⟩
    let env3 := consEnv j (consEnv s (consEnv idx env))
    have hv0 : evalTermPure env3 (.var 0) = j := rfl
    have hv1 : evalTermPure env3 (.var 1) = s := rfl
    have hv2 : evalTermPure env3 (.var 2) = idx := rfl
    have h1 : evalTermPure env3 oneTerm = 1 := rfl
    rw [evalTermPure_rsuvSuccTerm, hv0] at hjlt
    have hjW : j < W := hjlt
    have hcN1_ev : bitLen (evalTermPure env3 (((s1Term cX0).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)) =
        N + 1 := by simp only [env3, evalTermPure_rename_succ]; exact bitLen_s1 _
    have hctW_ev : bitLen (evalTermPure env3 (((ctW.rename Fin.succ).rename Fin.succ).rename Fin.succ)) = W := by
      simp only [env3, evalTermPure_rename_succ]; rfl
    rw [hv2, evalTermPure_rowColIdxTerm env3 _ _ _ _
      (by rw [hv1, hcN1_ev]; omega) (by rw [hv0, hctW_ev]; omega), hv1, hv0, hctW_ev] at hrc
    rw [h1, bitTestTerm_eq_one_iff_testBit, hpref_ev s j, hv0] at htb
    subst hrc
    obtain ⟨hd, hm⟩ := div_mod_row_col hjW
    rwa [hd, hm]
  · intro htb
    let s := idx / W; let j := idx % W
    refine ⟨s, hq_le_N, j, Nat.le_of_lt hr_lt_W, ?_, ?_, ?_⟩
    · rw [evalTermPure_rsuvSuccTerm]; exact hr_lt_W
    · let env3 := consEnv j (consEnv s (consEnv idx env))
      have hv0 : evalTermPure env3 (.var 0) = j := rfl
      have hv1 : evalTermPure env3 (.var 1) = s := rfl
      have hv2 : evalTermPure env3 (.var 2) = idx := rfl
      have hcN1_ev : bitLen (evalTermPure env3 (((s1Term cX0).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)) =
          N + 1 := by simp only [env3, evalTermPure_rename_succ]; exact bitLen_s1 _
      have hctW_ev : bitLen (evalTermPure env3 (((ctW.rename Fin.succ).rename Fin.succ).rename Fin.succ)) = W := by
        simp only [env3, evalTermPure_rename_succ]; rfl
      rw [hv2, evalTermPure_rowColIdxTerm env3 _ _ _ _
        (by rw [hv1, hcN1_ev]; omega) (by rw [hv0, hctW_ev]; omega), hv1, hv0, hctW_ev]
      have hd := Nat.div_add_mod idx W; dsimp only [s, j]; rw [Nat.mul_comm] at hd; omega
    · let env3 := consEnv j (consEnv s (consEnv idx env))
      have hv0 : evalTermPure env3 (.var 0) = j := rfl
      have h1 : evalTermPure env3 oneTerm = 1 := rfl
      rw [h1, bitTestTerm_eq_one_iff_testBit, hpref_ev s j, hv0]; exact htb

private theorem s12_exStr_rowCopy_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (B : RSUVBind ctx)
    (vj R T : Nat) (tW tRow : NumTerm) (body : SOForm)
    (cN1 sTerm : PV1Term false ctx)
    (hRT : T ≠ R) (hvj : 0 < vj) (htW_mv : tW.maxVar = 0)
    (htW_upd : ∀ (env : Fin ctx → Nat) (wR : Word),
      tW.eval (B.toNumEnv env) (updateEnv (B.toStrEnv env) R wR) =
        tW.eval (B.toNumEnv env) (B.toStrEnv env))
    (htRow : ∀ (env : Fin ctx → Nat) (wR : Word) (j : Nat),
      tRow.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R wR) =
        tRow.eval (B.toNumEnv env) (B.toStrEnv env))
    (hs_val : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      evalTermPure env sTerm = tRow.eval (B.toNumEnv env) (B.toStrEnv env) ∧
      evalTermPure env sTerm + 1 ≤ bitLen (evalTermPure env cN1) ∧
      bitLen (evalTermPure env (B.strC T) / 2) =
        bitLen (evalTermPure env cN1) * tW.eval (B.toNumEnv env) (B.toStrEnv env)) :
    S12Iff Γ₀
      (rsuvToSingle B (.exStr R tW (.and (.s0 (lrnRowCopyForm vj R T tW tRow)) body)))
      (rsuvToSingle (setStrBind B R (rowCodeTerm (B.strC T) cN1 (rsuvCarrier B tW) sTerm)) body) := by
  refine s12_exStr_s0_iff hΓ₀ B R tW (lrnRowCopyForm vj R T tW tRow) body
    (rowCodeTerm (B.strC T) cN1 (rsuvCarrier B tW) sTerm) fun env hall => ?_
  obtain ⟨hs_eq, hs_lt, hT_len⟩ := hs_val env hall
  let W := tW.eval (B.toNumEnv env) (B.toStrEnv env)
  have hctW : bitLen (evalTermPure env (rsuvCarrier B tW)) = W := bitLen_eval_rsuvCarrier B env tW
  obtain ⟨hpos, hlen, hdec⟩ := decodeWordRSUV_eval_rowCodeTerm env (B.strC T) cN1 (rsuvCarrier B tW) sTerm
    hs_lt (by rwa [hctW])
  rw [hctW] at hlen; rw [hctW, hs_eq] at hdec
  refine ⟨hpos, hlen, ?_, ?_⟩
  · rw [hdec]; dsimp only [lrnRowCopyForm]
    let w0 := extractRow (decodeWordRSUV (evalTermPure env (B.strC T))) W
      (tRow.eval (B.toNumEnv env) (B.toStrEnv env))
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq, htW_upd env]
    intro j hj
    have hW_j : tW.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R w0) = W :=
      (eval_update_fresh vj j (B.toNumEnv env) (updateEnv (B.toStrEnv env) R w0) tW
        (by rw [htW_mv]; exact hvj)).trans (htW_upd env w0)
    change OracleCircuit.lookup (updateEnv (B.toStrEnv env) R w0 R) (updateEnv (B.toNumEnv env) vj j vj) =
      OracleCircuit.lookup (updateEnv (B.toStrEnv env) R w0 T)
        (tRow.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R w0) *
          tW.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R w0) +
          updateEnv (B.toNumEnv env) vj j vj)
    rw [updateEnv_same, updateEnv_same, updateEnv_ne _ _ hRT, htRow env w0 j, hW_j]
    dsimp only [w0, extractRow]; rw [lookup_tab, decide_eq_true hj, Bool.true_and]; rfl
  · intro w hw hcp
    rw [hdec]; dsimp only [lrnRowCopyForm] at hcp
    simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq, htW_upd env] at hcp
    rw [← tab_lookup_self w, hw]; refine tab_congr W _ _ fun j hj => ?_
    have h := hcp j hj
    have hW_j : tW.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R w) = W :=
      (eval_update_fresh vj j (B.toNumEnv env) (updateEnv (B.toStrEnv env) R w) tW
        (by rw [htW_mv]; exact hvj)).trans (htW_upd env w)
    change OracleCircuit.lookup (updateEnv (B.toStrEnv env) R w R) (updateEnv (B.toNumEnv env) vj j vj) =
      OracleCircuit.lookup (updateEnv (B.toStrEnv env) R w T)
        (tRow.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R w) *
          tW.eval (updateEnv (B.toNumEnv env) vj j) (updateEnv (B.toStrEnv env) R w) +
          updateEnv (B.toNumEnv env) vj j vj) at h
    rwa [updateEnv_same, updateEnv_same, updateEnv_ne _ _ hRT, htRow env w j, hW_j] at h

/-- **Single-Sorted `PV₁` Graph Collapse in `S¹₂` (`s12_pv1FuncEval_iff`):**
For every pure Cobham `PV₁` function `f : PV1Func false k`, `FullS12ProofAx S12RsuvAx` proves the
bidirectional equivalence `rsuvToSingle B (pv1FuncEval f inVars outVar nBase sBase) ⊣⊢ qfPV1Eq B f inVars outVar`. -/
theorem s12_pv1FuncEval_iff {k : Nat} (f : PV1Func false k) :
    ∀ {ctx : Nat} {Γ₀ : List (BussForm ctx)} (_ : ∀ g ∈ Γ₀, IsSigma0b g = true)
      (B : RSUVBind ctx) (inVars : Fin k → Nat) (outVar nBase sBase : Nat),
      0 < nBase → (∀ i : Fin k, inVars i < sBase) → outVar < sBase →
      S12Iff Γ₀ (rsuvToSingle B (pv1FuncEval f inVars outVar nBase sBase))
        (qfPV1Eq B f inVars outVar) := by
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro ctx Γ₀ hΓ₀ B inVars outVar nBase sBase hpos hin hout
      exact s12_pv1FuncEval_s0 hΓ₀ B _ inVars outVar nBase sBase hpos hin hout
        (isSigma0b_rsuvToSingle0 B _)
  | @comp m _ g hs ihg ihhs =>
      intro ctx Γ₀ hΓ₀ B inVars outVar nBase sBase hpos hin hout
      dsimp only [pv1FuncEval]
      let tM := sumInputLens inVars
      have hloop : ∀ (rem idx : Nat) (B' : RSUVBind ctx) (_ : rem + idx = m),
          (∀ i, B'.strC (inVars i) = B.strC (inVars i)) → B'.strC outVar = B.strC outVar →
          (∀ j (hj : j < idx) (env : Fin ctx → Nat),
            binWordToNat (B'.toStrEnv env (sBase + j)) =
              evalPV1Pure (hs ⟨j, by omega⟩) (fun i => binWordToNat (B.toStrEnv env (inVars i)))) →
          S12Iff Γ₀ (rsuvToSingle B'
            (bindCompArgs m (fun i Z => pv1FuncEval (hs i) inVars Z nBase (sBase + m))
              (fun i => polyBoundNumTerm (lenPoly (hs i)) tM)
              (pv1FuncEval g (fun j => sBase + j.val) outVar nBase (sBase + m)) sBase rem idx))
            (qfPV1Eq B (.comp g hs) inVars outVar) := by
        intro rem; induction rem with
        | zero =>
            intro idx B' hsum _ hout_eq hprev
            have hidx : idx = m := by omega
            subst idx; dsimp only [bindCompArgs]
            refine (ihg hΓ₀ B' (fun j => sBase + j.val) outVar nBase (sBase + m)
              hpos (fun j => by have := j.isLt; omega) (by omega)).trans ?_
            refine S12Iff.ofSigma0b hΓ₀ rfl rfl fun env _ => ?_
            rw [sat_qfPV1Eq, sat_qfPV1Eq, evalPV1Pure_comp]
            have ho : B'.toStrEnv env outVar = B.toStrEnv env outVar := by
              dsimp [RSUVBind.toStrEnv]; rw [hout_eq]
            rw [ho]
            exact iff_of_eq (congrArg (binWordToNat (B.toStrEnv env outVar) = evalPV1Pure g ·)
              (funext fun j => hprev j.val j.isLt env))
        | succ rem ih =>
            intro idx B' hsum hin_eq hout_eq hprev
            have hlt : idx < m := by omega
            dsimp only [bindCompArgs]; simp only [hlt, ↓reduceDIte]
            let tL_i := polyBoundNumTerm (lenPoly (hs ⟨idx, hlt⟩)) tM
            refine (s12_exStr_pv1_iff hΓ₀ B' (hs ⟨idx, hlt⟩) inVars (sBase + idx) nBase (sBase + m) tL_i _
              (fun i => Nat.ne_of_lt (by have := hin i; omega))
              (fun hg' B'' => ihhs ⟨idx, hlt⟩ hg' B'' inVars (sBase + idx) nBase (sBase + m)
                hpos (fun i => by have := hin i; omega) (by omega))
              (fun env _ => by
                dsimp only [tL_i]; rw [eval_polyBoundNumTerm]
                exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily (hs ⟨idx, hlt⟩) _)
                  ((lenPoly (hs ⟨idx, hlt⟩)).eval_mono (maxBitLen_le_sumInputLens inVars _ _)))).trans ?_
            let u_i := padBinCodeTerm (rsuvCarrier B' tL_i)
              (.app (hs ⟨idx, hlt⟩) (fun i => stripSentinelTerm (B'.strC (inVars i))))
            exact ih (idx + 1) (setStrBind B' (sBase + idx) u_i) (by omega)
              (fun i => by
                dsimp [setStrBind]
                rw [ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega)), hin_eq i])
              (by dsimp [setStrBind]; rw [ite_ne_nat (Nat.ne_of_lt (by omega)), hout_eq])
              (fun j hj env => by
                rw [(setStrBind_envs B' (sBase + idx) u_i env).2]
                rcases Nat.lt_or_ge j idx with hji | hge
                · rw [updateEnv_ne _ _ (by omega)]; exact hprev j hji env
                · have hj_eq : sBase + j = sBase + idx := by omega
                  rw [hj_eq, updateEnv_same]; dsimp only [u_i]
                  rw [decodeWordRSUV_eval_padBinCodeTerm, bitLen_eval_rsuvCarrier]
                  have hv_eq : evalTermPure env (.app (hs ⟨idx, hlt⟩)
                      (fun i => stripSentinelTerm (B'.strC (inVars i)))) =
                      evalPV1Pure (hs ⟨idx, hlt⟩) (fun i => binWordToNat (B.toStrEnv env (inVars i))) := by
                    change evalPV1Pure (hs ⟨idx, hlt⟩) _ = _
                    congr 1; funext i
                    change evalTermPure env (stripSentinelTerm (B'.strC (inVars i))) = _
                    rw [evalTermPure_stripSentinelTerm_any]; dsimp [RSUVBind.toStrEnv]; rw [hin_eq i]
                  rw [hv_eq]
                  have hM_eq : tL_i.eval (B'.toNumEnv env) (B'.toStrEnv env) =
                      (lenPoly (hs ⟨idx, hlt⟩)).eval
                        ((sumInputLens inVars).eval (B.toNumEnv env) (B.toStrEnv env)) := by
                    dsimp only [tL_i]; rw [eval_polyBoundNumTerm]
                    exact congrArg _ (sumInputLens_congr inVars _ _ _ _ fun i => by
                      dsimp [RSUVBind.toStrEnv]; rw [hin_eq i])
                  rw [hM_eq]
                  exact (binWordToNat_padBinWord (Nat.le_trans
                    (pv1_rel_poly_bitLen defaultOracleFamily (hs ⟨idx, hlt⟩) _)
                    ((lenPoly (hs ⟨idx, hlt⟩)).eval_mono (maxBitLen_le_sumInputLens inVars _ _)))).trans
                    (by
                      have hj_eq : idx = j := by omega
                      exact congrArg (fun p : Fin m => evalPV1Pure (hs p) _) (Fin.ext hj_eq)))
      exact hloop m 0 B (Nat.add_zero m) (fun _ => rfl) rfl (fun _ h => absurd h (Nat.not_lt_zero _))
  | @lrn k base step0 step1 bound ih_base ih_st0 ih_st1 ih_bnd =>
      intro ctx Γ₀ hΓ₀ B inVars outVar nBase sBase _ hin hout
      let f_lrn := PV1Func.lrn base step0 step1 bound
      let X0 := inVars 0; let restVars : Fin k → Nat := fun j => inVars j.succ
      let tM := sumInputLens inVars; let pLRN := lenPoly f_lrn
      let tW := NumTerm.add (polyBoundNumTerm pLRN tM) .one
      let tTab := NumTerm.mul (.add (.len X0) .one) tW
      let nRec := nBase + 6; let sRec := sBase + 8
      let tabForm := lrnTableBodyForm X0 outVar tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1)
        nBase sBase
        (pv1FuncEval base restVars (sBase + 1) nRec sRec)
        (pv1FuncEval bound (Fin.cases (sBase + 3) restVars) (sBase + 6) nRec sRec)
        (pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars)) (sBase + 7) nRec sRec)
        (pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars)) (sBase + 7) nRec sRec)
      have htW_mv : tW.maxVar = 0 := by
        dsimp [tW, NumTerm.maxVar]; rw [maxVar_polyBoundNumTerm pLRN tM (maxVar_sumInputLens inVars)]; rfl
      have htW_ev : ∀ {c'} (B' : RSUVBind c') (env' : Fin c' → Nat) (ρ' : Nat → Nat) (σ' : Nat → Word),
          (∀ i, (σ' (inVars i)).length = (B'.toStrEnv env' (inVars i)).length) →
          tW.eval ρ' σ' = pLRN.eval ((sumInputLens inVars).eval (B'.toNumEnv env') (B'.toStrEnv env')) + 1 :=
        fun B' env' ρ' σ' hlen => by
          change (polyBoundNumTerm pLRN tM).eval ρ' σ' + 1 = _
          rw [eval_polyBoundNumTerm, sumInputLens_congr inVars ρ' _ σ' _ hlen]
      -- Step 1: Collapse `nBase` (`L = bitLen x0`)
      let LT := bitLenTerm (stripSentinelTerm (B.strC X0))
      have hStep1 := s12_bEx_s0_iff hΓ₀ B nBase (.add (.len X0) .one)
        (isBinBitLenForm X0 (.var nBase) (nBase + 4)) (.exStr sBase tTab tabForm) LT
        (fun env _ => by
          have hv : evalTermPure env LT = bitLen (binWordToNat (B.toStrEnv env X0)) := by
            dsimp [LT]; rw [evalTermPure_bitLenTerm, evalTermPure_stripSentinelTerm_any]; rfl
          rw [hv]; dsimp only [NumTerm.eval, NumTerm.evalLen]
          refine ⟨Nat.lt_succ_of_le (bitLen_binWordToNat_le _), ?_, fun y _ hy => ?_⟩
          · rw [sat_isBinBitLenForm _ _ X0 (.var nBase) (nBase + 4) (by dsimp [NumTerm.maxVar]; omega),
              decide_eq_true_eq]
            simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
          · rw [sat_isBinBitLenForm _ _ X0 (.var nBase) (nBase + 4) (by dsimp [NumTerm.maxVar]; omega),
              decide_eq_true_eq] at hy
            simpa only [NumTerm.eval, NumTerm.evalLen, updateEnv_same] using hy)
      let B₁ := setNumBind B nBase (shlCarrierTerm (rsuvCarrier B (.add (.len X0) .one)) LT)
      have hB₁_L : ∀ env : Fin ctx → Nat,
          B₁.toNumEnv env nBase = bitLen (binWordToNat (B.toStrEnv env X0)) := fun env => by
        rw [(setNumBind_envs B nBase _ env).1, updateEnv_same, bitLen_evalTermPure_shlCarrierTerm,
          bitLen_eval_rsuvCarrier]
        have hv : evalTermPure env LT = bitLen (binWordToNat (B.toStrEnv env X0)) := by
          dsimp [LT]; rw [evalTermPure_bitLenTerm, evalTermPure_stripSentinelTerm_any]; rfl
        rw [hv]; dsimp [NumTerm.eval, NumTerm.evalLen]
        exact Nat.min_eq_left (Nat.le_trans (bitLen_binWordToNat_le _) (Nat.le_succ _))
      -- Step 2: Collapse `tabForm` inside `.exStr sBase tTab`
      let ctTab := rsuvCarrier B₁ tTab
      let guardTab : BussForm (ctx + 1) :=
        .conj (.le oneTerm (.var 0)) (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ctTab.rename Fin.succ)))
      let B_T := B₁.pushStr sBase
      let Γ_T : List (BussForm (ctx + 1)) :=
        guardTab :: .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ctTab)).rename Fin.succ) ::
          Γ₀.map (·.rename Fin.succ)
      have hΓ_T : ∀ g ∈ Γ_T, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | mg1
        · rfl
        · rcases List.mem_cons.mp mg1 with rfl | mg2
          · rfl
          · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp mg2; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
      have hBT_tab : ∀ ρ' : Fin (ctx + 1) → Nat, (∀ g ∈ Γ_T, evalSigma0b ρ' g = true) →
          bitLen (evalTermPure ρ' (B_T.strC sBase) / 2) =
            bitLen (evalTermPure ρ' (s1Term (halfTerm (B_T.strC X0)))) *
              tW.eval (B_T.toNumEnv ρ') (B_T.toStrEnv ρ') ∧
          B_T.toNumEnv ρ' nBase = bitLen (binWordToNat (B_T.toStrEnv ρ' X0)) := fun ρ' hall => by
        let yT := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
        have hr : ρ' = consEnv yT env := by funext i; cases i using Fin.cases <;> rfl
        have hgd := (evalSigma0b_iff_sat ρ' rfl).mp (hall guardTab List.mem_cons_self)
        rw [hr] at hgd; obtain ⟨_, hylen⟩ := hgd
        have hh0 : evalTermPure (consEnv yT env) (halfTerm (.var 0)) = yT / 2 := rfl
        rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm, evalTermPure_rename_succ,
          bitLen_eval_rsuvCarrier] at hylen
        have hBs : B_T.strC sBase = .var 0 := by dsimp [B_T, RSUVBind.pushStr]; simp
        have hBX : B_T.strC X0 = (B.strC X0).rename Fin.succ := by
          dsimp [B_T, B₁, setNumBind, RSUVBind.pushStr]; rw [ite_ne_nat (Nat.ne_of_lt (hin 0))]
        rw [hr, hBs, hBX, (B₁.pushStr_envs env sBase yT).1, (B₁.pushStr_envs env sBase yT).2]
        have hcN1 : bitLen (evalTermPure (consEnv yT env) (s1Term (halfTerm ((B.strC X0).rename Fin.succ)))) =
            (B.toStrEnv env X0).length + 1 := by
          change bitLen (2 * (evalTermPure (consEnv yT env) ((B.strC X0).rename Fin.succ) / 2) + 1) = _
          rw [bitLen_s1, evalTermPure_rename_succ]; exact congrArg (· + 1) (length_decodeWordRSUV _).symm
        have htW_same : tW.eval (B₁.toNumEnv env) (updateEnv (B₁.toStrEnv env) sBase (decodeWordRSUV yT)) =
            tW.eval (B₁.toNumEnv env) (B₁.toStrEnv env) := by
          rw [htW_ev B₁ env _ _ (fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (hin i))]),
            htW_ev B₁ env _ _ (fun _ => rfl)]
        refine ⟨?_, ?_⟩
        · change bitLen (yT / 2) = _
          rw [hcN1, htW_same]; exact hylen
        · rw [hB₁_L env, updateEnv_ne _ _ (Nat.ne_of_lt (hin 0))]; rfl
      -- Part 1 of `tabForm`: row 0 `evalBase`
      let cN1_T := s1Term (halfTerm (B_T.strC X0))
      let B_r0 := setStrBind B_T (sBase + 1) (rowCodeTerm (B_T.strC sBase) cN1_T (rsuvCarrier B_T tW) zeroTerm)
      have hP1 : S12Iff Γ_T
          (rsuvToSingle B_T (.exStr (sBase + 1) tW
            (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 1) sBase tW .zero))
              (pv1FuncEval base restVars (sBase + 1) nRec sRec))))
          (qfPV1Eq B_r0 base restVars (sBase + 1)) :=
        (s12_exStr_rowCopy_iff hΓ_T B_T (nBase + 3) (sBase + 1) sBase tW .zero _ cN1_T zeroTerm
          (by omega) (by omega) htW_mv
          (fun env' wR => by
            rw [htW_ev B_T env' (B_T.toNumEnv env') (updateEnv (B_T.toStrEnv env') (sBase + 1) wR)
              (fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega))]),
              htW_ev B_T env' (B_T.toNumEnv env') (B_T.toStrEnv env') (fun _ => rfl)])
          (fun _ _ _ => rfl)
          (fun ρ' hall => by
            refine ⟨rfl, ?_, (hBT_tab ρ' hall).1⟩
            change 0 + 1 ≤ bitLen (2 * _ + 1); rw [bitLen_s1]; omega)).trans
        (ih_base hΓ_T B_r0 restVars (sBase + 1) nRec sRec (by dsimp [nRec]; omega)
          (fun j => by dsimp [restVars, sRec]; have := hin j.succ; omega) (by dsimp [sRec]; omega))
      -- Part 2 of `tabForm`: `lrnStepBodyForm`
      have hP2_inner : ∀ {cS : Nat} {Γ_S : List (BussForm cS)} (hΓ_S : ∀ g ∈ Γ_S, IsSigma0b g = true)
          (B_S : RSUVBind cS) (sTerm : PV1Term false cS)
          (hS_inv : ∀ ρS : Fin cS → Nat, (∀ g ∈ Γ_S, evalSigma0b ρS g = true) →
            evalTermPure ρS sTerm = B_S.toNumEnv ρS (nBase + 1) ∧
            B_S.toNumEnv ρS (nBase + 1) < B_S.toNumEnv ρS nBase ∧
            B_S.toNumEnv ρS nBase = bitLen (binWordToNat (B_S.toStrEnv ρS X0)) ∧
            bitLen (evalTermPure ρS (B_S.strC sBase) / 2) =
              bitLen (evalTermPure ρS (s1Term (halfTerm (B_S.strC X0)))) *
                tW.eval (B_S.toNumEnv ρS) (B_S.toStrEnv ρS)),
          ∃ S0_Step : BussForm cS, IsSigma0b S0_Step = true ∧
            S12Iff Γ_S
              (rsuvToSingle B_S
                (.bEx (nBase + 2) (.len X0)
                  (.and (.s0 (.eq (.add (.add (.var (nBase + 2)) (.var (nBase + 1))) .one) (.var nBase)))
                    (.exStr (sBase + 3) (.len X0)
                      (.and (.s0 (.bAll (nBase + 3) (.len X0)
                          (.iff (.mem (.var (nBase + 3)) (sBase + 3))
                            (.mem (.add (.var (nBase + 2)) (.var (nBase + 3))) X0))))
                        (.exStr (sBase + 4) tW
                          (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 4) sBase tW (.var (nBase + 1))))
                            (.exStr (sBase + 5) tW
                              (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 5) sBase tW
                                  (.add (.var (nBase + 1)) .one)))
                                (.exStr (sBase + 6) (polyBoundNumTerm (lenPoly bound) (.add tM .one))
                                  (.and (pv1FuncEval bound (Fin.cases (sBase + 3) restVars) (sBase + 6) nRec sRec)
                                    (.or
                                      (.and (.s0 (.neg (.mem (.var (nBase + 2)) X0)))
                                        (.exStr (sBase + 7) (polyBoundNumTerm (lenPoly step0) (.add (.add tM tW) .one))
                                          (.and (pv1FuncEval step0
                                              (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                                              (sBase + 7) nRec sRec)
                                            (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))))))
                                      (.and (.s0 (.mem (.var (nBase + 2)) X0))
                                        (.exStr (sBase + 7) (polyBoundNumTerm (lenPoly step1) (.add (.add tM tW) .one))
                                          (.and (pv1FuncEval step1
                                              (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                                              (sBase + 7) nRec sRec)
                                            (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5)
                                              (nBase + 4))))))))))))))))))
              S0_Step := by
        intro cS Γ_S hΓ_S B_S sTerm hS_inv
        let body_B : SOForm :=
          .or
            (.and (.s0 (.neg (.mem (.var (nBase + 2)) X0)))
              (.exStr (sBase + 7) (polyBoundNumTerm (lenPoly step0) (.add (.add tM tW) .one))
                (.and (pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                    (sBase + 7) nRec sRec)
                  (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))))))
            (.and (.s0 (.mem (.var (nBase + 2)) X0))
              (.exStr (sBase + 7) (polyBoundNumTerm (lenPoly step1) (.add (.add tM tW) .one))
                (.and (pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                    (sBase + 7) nRec sRec)
                  (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))))))
        let body_R : SOForm :=
          .exStr (sBase + 6) (polyBoundNumTerm (lenPoly bound) (.add tM .one))
            (.and (pv1FuncEval bound (Fin.cases (sBase + 3) restVars) (sBase + 6) nRec sRec) body_B)
        let body_P : SOForm :=
          .exStr (sBase + 5) tW
            (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 5) sBase tW (.add (.var (nBase + 1)) .one))) body_R)
        let body_C : SOForm :=
          .exStr (sBase + 4) tW
            (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 4) sBase tW (.var (nBase + 1)))) body_P)
        let body_d : SOForm :=
          .exStr (sBase + 3) (.len X0)
            (.and (.s0 (.bAll (nBase + 3) (.len X0)
                (.iff (.mem (.var (nBase + 3)) (sBase + 3))
                  (.mem (.add (.var (nBase + 2)) (.var (nBase + 3))) X0)))) body_C)
        let dT : PV1Term false cS :=
          bitLenTerm (.app shrFunc (vec2 (rsuvCarrier B_S (.var nBase)) (rsuvSuccTerm sTerm)))
        -- 1. Collapse vd := nBase + 2
        have hd_iff := s12_bEx_s0_iff hΓ_S B_S (nBase + 2) (.len X0)
          (.eq (.add (.add (.var (nBase + 2)) (.var (nBase + 1))) .one) (.var nBase)) body_d dT
          (fun ρS hall => by
            obtain ⟨hs_ev, hs_lt_L, hL_ev, _⟩ := hS_inv ρS hall
            have hd_ev : evalTermPure ρS dT = B_S.toNumEnv ρS nBase - (B_S.toNumEnv ρS (nBase + 1) + 1) := by
              dsimp only [dT]; rw [evalTermPure_bitLenTerm]
              change bitLen (evalPV1Pure shrFunc _) = _
              rw [evalPV1Pure_shrFunc, vec2_zero, vec2_one, bitLen_div_two_pow]
              change bitLen (evalTermPure ρS (rsuvCarrier B_S (.var nBase))) -
                evalTermPure ρS (rsuvSuccTerm sTerm) = _
              rw [bitLen_eval_rsuvCarrier, evalTermPure_rsuvSuccTerm, hs_ev]; rfl
            have hL_le_N : B_S.toNumEnv ρS nBase ≤ (B_S.toStrEnv ρS X0).length := by
              rw [hL_ev]; exact bitLen_binWordToNat_le _
            rw [hd_ev]; dsimp only [NumTerm.eval, NumTerm.evalLen]
            refine ⟨by omega, ?_, fun y _ hy => ?_⟩
            · simp only [satSigmaB0, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2),
                updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2)]; omega
            · simp only [satSigmaB0, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
                updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2),
                updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2)] at hy; omega)
        let B_d := setNumBind B_S (nBase + 2) (shlCarrierTerm (rsuvCarrier B_S (.len X0)) dT)
        have hBd_d : ∀ ρS : Fin cS → Nat, (∀ g ∈ Γ_S, evalSigma0b ρS g = true) →
            B_d.toNumEnv ρS (nBase + 2) = evalTermPure ρS dT := fun ρS hall => by
          obtain ⟨hs_ev, hs_lt_L, hL_ev, _⟩ := hS_inv ρS hall
          rw [(setNumBind_envs B_S (nBase + 2) _ ρS).1, updateEnv_same,
            bitLen_evalTermPure_shlCarrierTerm, bitLen_eval_rsuvCarrier]
          have hd_le : evalTermPure ρS dT ≤ (B_S.toStrEnv ρS X0).length := by
            dsimp only [dT]; rw [evalTermPure_bitLenTerm]
            change bitLen (evalPV1Pure shrFunc _) ≤ _
            rw [evalPV1Pure_shrFunc, vec2_zero, vec2_one, bitLen_div_two_pow]
            change bitLen (evalTermPure ρS (rsuvCarrier B_S (.var nBase))) -
              evalTermPure ρS (rsuvSuccTerm sTerm) ≤ _
            rw [bitLen_eval_rsuvCarrier]
            have hL_le : B_S.toNumEnv ρS nBase ≤ (B_S.toStrEnv ρS X0).length := by
              rw [hL_ev]; exact bitLen_binWordToNat_le _
            dsimp [NumTerm.eval, NumTerm.evalLen]; omega
          exact Nat.min_eq_left hd_le
        -- 2. Collapse Ccur := sBase + 3
        let u_C := padBinCodeTerm (halfTerm (B_d.strC X0))
          (.app shrFunc (vec2 (stripSentinelTerm (B_d.strC X0)) dT))
        have hC_iff := s12_exStr_s0_iff hΓ_S B_d (sBase + 3) (.len X0)
          (.bAll (nBase + 3) (.len X0) (.iff (.mem (.var (nBase + 3)) (sBase + 3))
            (.mem (.add (.var (nBase + 2)) (.var (nBase + 3))) X0))) body_C u_C
          (fun ρS hall => by
            have hd_eq := hBd_d ρS hall
            have hu1 := evalTermPure_padBinCodeTerm_pos ρS (halfTerm (B_d.strC X0))
              (.app shrFunc (vec2 (stripSentinelTerm (B_d.strC X0)) dT))
            have hulen : bitLen (evalTermPure ρS u_C / 2) = (B_d.toStrEnv ρS X0).length := by
              dsimp only [u_C]; rw [bitLen_half_eval_padBinCodeTerm]
              exact (length_decodeWordRSUV _).symm
            have hudec : decodeWordRSUV (evalTermPure ρS u_C) =
                padBinWord (B_d.toStrEnv ρS X0).length
                  (binWordToNat (B_d.toStrEnv ρS X0) / 2 ^ (B_d.toNumEnv ρS (nBase + 2))) := by
              dsimp only [u_C]; rw [decodeWordRSUV_eval_padBinCodeTerm]
              have hlen_eq : bitLen (evalTermPure ρS (halfTerm (B_d.strC X0))) = (B_d.toStrEnv ρS X0).length :=
                (length_decodeWordRSUV _).symm
              have hsh_eq : evalTermPure ρS (.app shrFunc (vec2 (stripSentinelTerm (B_d.strC X0)) dT)) =
                  binWordToNat (B_d.toStrEnv ρS X0) / 2 ^ (B_d.toNumEnv ρS (nBase + 2)) := by
                change evalPV1Pure shrFunc _ = _
                rw [evalPV1Pure_shrFunc, vec2_zero, vec2_one]
                change evalTermPure ρS (stripSentinelTerm (B_d.strC X0)) / 2 ^ evalTermPure ρS dT = _
                rw [evalTermPure_stripSentinelTerm_any, hd_eq]; rfl
              rw [hlen_eq, hsh_eq]
            have hXC_ne : X0 ≠ sBase + 3 := Nat.ne_of_lt (by dsimp [X0]; have := hin 0; omega)
            refine ⟨hu1, hulen, ?_, fun w hw hsat => ?_⟩
            · rw [hudec]
              simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
                NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hXC_ne,
                updateEnv_ne _ _ (by omega : nBase + 2 ≠ nBase + 3), updateEnv_same]
              intro j hj
              dsimp [padBinWord]
              rw [lookup_tab, decide_eq_true hj, Bool.true_and, testBit_div_two_pow, testBit_binWordToNat]
            · rw [hudec]
              simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
                NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ hXC_ne,
                updateEnv_ne _ _ (by omega : nBase + 2 ≠ nBase + 3), updateEnv_same] at hsat hw
              rw [← tab_lookup_self w, hw]; refine tab_congr _ _ _ fun j hj => ?_
              rw [hsat j hj, testBit_div_two_pow, testBit_binWordToNat])
        let B_C := setStrBind B_d (sBase + 3) u_C
        -- 3. Collapse Pprev := sBase + 4
        let cN1_S := s1Term (halfTerm (B_S.strC X0))
        have hP_iff := s12_exStr_rowCopy_iff hΓ_S B_C (nBase + 3) (sBase + 4) sBase tW (.var (nBase + 1)) body_P
          cN1_S sTerm (by omega) (by omega) htW_mv
          (fun ρS wR => by
            rw [htW_ev B_C ρS (B_C.toNumEnv ρS) (updateEnv (B_C.toStrEnv ρS) (sBase + 4) wR)
              (fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega))]),
              htW_ev B_C ρS (B_C.toNumEnv ρS) (B_C.toStrEnv ρS) (fun _ => rfl)])
          (fun _ _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_ne _ _ (by omega))
          (fun ρS hall => by
            obtain ⟨hs_ev, hs_lt_L, hL_ev, hTab_len⟩ := hS_inv ρS hall
            have hL_le_N : B_S.toNumEnv ρS nBase ≤ (B_S.toStrEnv ρS X0).length := by
              rw [hL_ev]; exact bitLen_binWordToNat_le _
            have hT_eq : B_C.strC sBase = B_S.strC sBase := by
              dsimp [B_C, B_d, setStrBind, setNumBind]; rw [ite_ne_nat (by omega)]
            have htW_eq : tW.eval (B_C.toNumEnv ρS) (B_C.toStrEnv ρS) =
                tW.eval (B_S.toNumEnv ρS) (B_S.toStrEnv ρS) := by
              rw [htW_ev B_C ρS _ _ (fun _ => rfl), htW_ev B_S ρS _ _ (fun _ => rfl)]
              refine congrArg (fun x => pLRN.eval x + 1) (sumInputLens_congr inVars _ _ _ _ fun i => ?_)
              dsimp [B_C, B_d, RSUVBind.toStrEnv, setStrBind, setNumBind]
              rw [ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega))]
            have hs_BC : B_C.toNumEnv ρS (nBase + 1) = B_S.toNumEnv ρS (nBase + 1) := by
              rw [(setStrBind_envs B_d _ _ ρS).1, (setNumBind_envs B_S _ _ ρS).1, updateEnv_ne _ _ (by omega)]
            have hcN1_len : bitLen (evalTermPure ρS cN1_S) = (B_S.toStrEnv ρS X0).length + 1 := by
              change bitLen (2 * (evalTermPure ρS (B_S.strC X0) / 2) + 1) = _
              rw [bitLen_s1]; exact congrArg (· + 1) (length_decodeWordRSUV _).symm
            refine ⟨by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [hs_BC]; exact hs_ev,
              by rw [hcN1_len, hs_ev]; omega, by rw [hT_eq, htW_eq]; exact hTab_len⟩)
        let B_P := setStrBind B_C (sBase + 4) (rowCodeTerm (B_C.strC sBase) cN1_S (rsuvCarrier B_C tW) sTerm)
        -- 4. Collapse Rnext := sBase + 5
        have hR_iff := s12_exStr_rowCopy_iff hΓ_S B_P (nBase + 3) (sBase + 5) sBase tW
          (.add (.var (nBase + 1)) .one) body_R cN1_S (rsuvSuccTerm sTerm)
          (by omega) (by omega) htW_mv
          (fun ρS wR => by
            rw [htW_ev B_P ρS (B_P.toNumEnv ρS) (updateEnv (B_P.toStrEnv ρS) (sBase + 5) wR)
              (fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega))]),
              htW_ev B_P ρS (B_P.toNumEnv ρS) (B_P.toStrEnv ρS) (fun _ => rfl)])
          (fun _ _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])
          (fun ρS hall => by
            obtain ⟨hs_ev, hs_lt_L, hL_ev, hTab_len⟩ := hS_inv ρS hall
            have hL_le_N : B_S.toNumEnv ρS nBase ≤ (B_S.toStrEnv ρS X0).length := by
              rw [hL_ev]; exact bitLen_binWordToNat_le _
            have hT_eq : B_P.strC sBase = B_S.strC sBase := by
              dsimp [B_P, B_C, B_d, setStrBind, setNumBind]; rw [ite_ne_nat (by omega), ite_ne_nat (by omega)]
            have htW_eq : tW.eval (B_P.toNumEnv ρS) (B_P.toStrEnv ρS) =
                tW.eval (B_S.toNumEnv ρS) (B_S.toStrEnv ρS) := by
              rw [htW_ev B_P ρS _ _ (fun _ => rfl), htW_ev B_S ρS _ _ (fun _ => rfl)]
              refine congrArg (fun x => pLRN.eval x + 1) (sumInputLens_congr inVars _ _ _ _ fun i => ?_)
              dsimp [B_P, B_C, B_d, RSUVBind.toStrEnv, setStrBind, setNumBind]
              rw [ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega)),
                ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega))]
            have hs_BP : B_P.toNumEnv ρS (nBase + 1) = B_S.toNumEnv ρS (nBase + 1) := by
              rw [(setStrBind_envs B_C _ _ ρS).1, (setStrBind_envs B_d _ _ ρS).1,
                (setNumBind_envs B_S _ _ ρS).1, updateEnv_ne _ _ (by omega)]
            have hcN1_len : bitLen (evalTermPure ρS cN1_S) = (B_S.toStrEnv ρS X0).length + 1 := by
              change bitLen (2 * (evalTermPure ρS (B_S.strC X0) / 2) + 1) = _
              rw [bitLen_s1]; exact congrArg (· + 1) (length_decodeWordRSUV _).symm
            refine ⟨by rw [evalTermPure_rsuvSuccTerm]; dsimp [NumTerm.eval, NumTerm.evalLen]; rw [hs_BP, hs_ev],
              by rw [evalTermPure_rsuvSuccTerm, hcN1_len, hs_ev]; omega,
              by rw [hT_eq, htW_eq]; exact hTab_len⟩)
        let B_R := setStrBind B_P (sBase + 5)
          (rowCodeTerm (B_P.strC sBase) cN1_S (rsuvCarrier B_P tW) (rsuvSuccTerm sTerm))
        -- 5. Collapse Bval := sBase + 6
        let inBnd : Fin (k + 1) → Nat := Fin.cases (sBase + 3) restVars
        let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
        have hBnd_iff := s12_exStr_pv1_iff hΓ_S B_R bound inBnd (sBase + 6) nRec sRec tBndW body_B
          (fun idx => by dsimp only [inBnd, restVars]; cases idx using Fin.cases with
            | zero => simp only [Fin.cases_zero]; omega
            | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega)
          (fun hg' B'' => ih_bnd hg' B'' inBnd (sBase + 6) nRec sRec (by dsimp [nRec]; omega)
            (fun idx => by dsimp only [inBnd, restVars, sRec]; cases idx using Fin.cases with
              | zero => simp only [Fin.cases_zero]; omega
              | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega) (by dsimp [sRec]; omega))
          (fun ρS _ => by
            dsimp only [tBndW]; rw [eval_polyBoundNumTerm]
            refine Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily bound _) ((lenPoly bound).eval_mono ?_)
            have hC_len : (B_R.toStrEnv ρS (sBase + 3)).length = (B_R.toStrEnv ρS X0).length := by
              dsimp [B_R, B_P, B_C, B_d, RSUVBind.toStrEnv, setStrBind, setNumBind]
              rw [ite_ne_nat (by omega), ite_ne_nat (by omega), ite_eq_nat _,
                ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega)),
                ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega)),
                ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega))]
              dsimp [u_C, B_d, setNumBind]
              rw [decodeWordRSUV_eval_padBinCodeTerm, length_padBinWord]; exact (length_decodeWordRSUV _).symm
            have hmbl : maxBitLen (fun idx => binWordToNat (B_R.toStrEnv ρS (inBnd idx))) ≤
                (sumInputLens inVars).eval (B_R.toNumEnv ρS) (B_R.toStrEnv ρS) := by
              have hle := maxBitLen_le_sumInputLens inVars (B_R.toNumEnv ρS) (B_R.toStrEnv ρS)
              have hfn : (fun idx => binWordToNat (B_R.toStrEnv ρS (inBnd idx))) =
                  consEnv (binWordToNat (B_R.toStrEnv ρS (sBase + 3)))
                    (tailEnv (fun i => binWordToNat (B_R.toStrEnv ρS (inVars i)))) := by
                funext idx; cases idx using Fin.cases <;> rfl
              rw [hfn, maxBitLen_consEnv]
              refine Nat.max_le.mpr ⟨?_, Nat.le_trans (maxBitLen_tailEnv_le _) hle⟩
              exact Nat.le_trans (bitLen_binWordToNat_le _)
                (by rw [hC_len]; dsimp [X0, sumInputLens, NumTerm.eval, NumTerm.evalLen]; omega)
            change maxBitLen _ ≤ tM.eval (B_R.toNumEnv ρS) (B_R.toStrEnv ρS) + 1
            exact Nat.le_succ_of_le hmbl)
        let B_B := setStrBind B_R (sBase + 6)
          (padBinCodeTerm (rsuvCarrier B_R tBndW) (.app bound (fun i => stripSentinelTerm (B_R.strC (inBnd i)))))
        -- 6. Collapse Sraw := sBase + 7 in both branches
        let inSt : Fin (k + 2) → Nat := Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars)
        have hSt_branch : ∀ (b : Bool) (G_br : BussForm cS) (hG_br : IsSigma0b G_br = true),
            let st := if b then step1 else step0
            let tStW := polyBoundNumTerm (lenPoly st) (.add (.add tM tW) .one)
            let B_St := setStrBind B_B (sBase + 7)
              (padBinCodeTerm (rsuvCarrier B_B tStW) (.app st (fun i => stripSentinelTerm (B_B.strC (inSt i)))))
            S12Iff (G_br :: Γ_S)
              (rsuvToSingle B_B (.exStr (sBase + 7) tStW
                (.and (pv1FuncEval st inSt (sBase + 7) nRec sRec)
                  (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))))))
              (rsuvToSingle0 B_St (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))) := by
          intro b G_br hG_br st tStW B_St
          have hΓ_br : ∀ g ∈ G_br :: Γ_S, IsSigma0b g = true := fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m'; exact hG_br; exact hΓ_S g m'
          refine s12_exStr_pv1_iff hΓ_br B_B st inSt (sBase + 7) nRec sRec tStW _
            (fun idx => by dsimp only [inSt, restVars]; cases idx using Fin.cases with
              | zero => simp only [Fin.cases_zero]; omega
              | succ idx' => cases idx' using Fin.cases with
                | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
                | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega)
            (fun hg' B'' => by
              cases b
              · exact ih_st0 hg' B'' inSt (sBase + 7) nRec sRec (by dsimp [nRec]; omega)
                  (fun idx => by dsimp only [inSt, restVars, sRec]; cases idx using Fin.cases with
                    | zero => simp only [Fin.cases_zero]; omega
                    | succ idx' => cases idx' using Fin.cases with
                      | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
                      | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega) (by dsimp [sRec]; omega)
              · exact ih_st1 hg' B'' inSt (sBase + 7) nRec sRec (by dsimp [nRec]; omega)
                  (fun idx => by dsimp only [inSt, restVars, sRec]; cases idx using Fin.cases with
                    | zero => simp only [Fin.cases_zero]; omega
                    | succ idx' => cases idx' using Fin.cases with
                      | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
                      | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega) (by dsimp [sRec]; omega))
            (fun ρS _ => by
              dsimp only [tStW]; rw [eval_polyBoundNumTerm]
              refine Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily st _) ((lenPoly st).eval_mono ?_)
              have hC_len : (B_B.toStrEnv ρS (sBase + 3)).length = (B_B.toStrEnv ρS X0).length := by
                dsimp [B_B, B_R, B_P, B_C, B_d, RSUVBind.toStrEnv, setStrBind, setNumBind]
                rw [ite_ne_nat (by omega), ite_ne_nat (by omega), ite_ne_nat (by omega), ite_eq_nat _,
                  ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega)),
                  ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega)),
                  ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega)),
                  ite_ne_nat (Nat.ne_of_lt (by have := hin 0; omega))]
                dsimp [u_C, B_d, setNumBind]
                rw [decodeWordRSUV_eval_padBinCodeTerm, length_padBinWord]; exact (length_decodeWordRSUV _).symm
              have hP_len : (B_B.toStrEnv ρS (sBase + 4)).length =
                  tW.eval (B_B.toNumEnv ρS) (B_B.toStrEnv ρS) := by
                dsimp [B_B, B_R, B_P, B_C, RSUVBind.toStrEnv, setStrBind]
                rw [ite_ne_nat (by omega), ite_ne_nat (by omega), ite_eq_nat _, length_decodeWordRSUV]
                dsimp only [rowCodeTerm]
                rw [evalTermPure_packSigma0bTerm ρS _ _ rfl, bitLen_half_encodeStrNat, bitLen_eval_rsuvCarrier]
                change tW.eval (B_C.toNumEnv ρS) (B_C.toStrEnv ρS) =
                  tW.eval (B_B.toNumEnv ρS) (B_B.toStrEnv ρS)
                rw [htW_ev B_C ρS (B_C.toNumEnv ρS) (B_C.toStrEnv ρS) (fun _ => rfl),
                  htW_ev B_B ρS (B_B.toNumEnv ρS) (B_B.toStrEnv ρS) (fun _ => rfl)]
                refine congrArg (fun x => pLRN.eval x + 1)
                  (sumInputLens_congr inVars (B_C.toNumEnv ρS) (B_B.toNumEnv ρS)
                    (B_C.toStrEnv ρS) (B_B.toStrEnv ρS) fun i => ?_)
                dsimp [B_B, B_R, B_P, RSUVBind.toStrEnv, setStrBind]
                rw [ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega)),
                  ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega)),
                  ite_ne_nat (Nat.ne_of_lt (by have := hin i; omega))]
              have hmbl : maxBitLen (fun idx => binWordToNat (B_B.toStrEnv ρS (inSt idx))) ≤
                  tM.eval (B_B.toNumEnv ρS) (B_B.toStrEnv ρS) +
                    tW.eval (B_B.toNumEnv ρS) (B_B.toStrEnv ρS) + 1 := by
                have hle := maxBitLen_le_sumInputLens inVars (B_B.toNumEnv ρS) (B_B.toStrEnv ρS)
                have hfn : (fun idx => binWordToNat (B_B.toStrEnv ρS (inSt idx))) =
                    consEnv (binWordToNat (B_B.toStrEnv ρS (sBase + 3)))
                      (consEnv (binWordToNat (B_B.toStrEnv ρS (sBase + 4)))
                        (tailEnv (fun i => binWordToNat (B_B.toStrEnv ρS (inVars i))))) := by
                  funext idx; cases idx using Fin.cases with
                  | zero => rfl
                  | succ idx' => cases idx' using Fin.cases <;> rfl
                rw [hfn, maxBitLen_consEnv, maxBitLen_consEnv]
                refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩
                · exact Nat.le_trans (bitLen_binWordToNat_le _)
                    (by rw [hC_len]; dsimp [X0, tM, sumInputLens, NumTerm.eval, NumTerm.evalLen]; omega)
                · exact Nat.le_trans (bitLen_binWordToNat_le _) (by rw [hP_len]; omega)
                · exact Nat.le_trans (maxBitLen_tailEnv_le _)
                    (Nat.le_trans hle (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
              exact hmbl)
        have hOr_iff := S12Iff.guardedDisj
          (hSt_branch false (rsuvToSingle0 B_B (.neg (.mem (.var (nBase + 2)) X0))) (isSigma0b_rsuvToSingle0 _ _))
          (hSt_branch true (rsuvToSingle0 B_B (.mem (.var (nBase + 2)) X0)) (isSigma0b_rsuvToSingle0 _ _))
        refine ⟨_, ?_, S12Iff.trans hd_iff
          (S12Iff.trans hC_iff (S12Iff.trans hP_iff (S12Iff.trans hR_iff (S12Iff.trans hBnd_iff hOr_iff))))⟩
        dsimp only [IsSigma0b]
        simp only [isSigma0b_rsuvToSingle0]; rfl
      -- Assemble `hP2` via `S12Iff.rsuvBAll`
      let B_S0 := B_T.pushNum (nBase + 1) (rsuvCarrier B_T (.var nBase))
      let Γ_S0 : List (BussForm (ctx + 2)) :=
        .le (rsuvSuccTerm (.var 0)) (bitLenTerm ((rsuvCarrier B_T (.var nBase)).rename Fin.succ)) ::
          Γ_T.map (·.rename Fin.succ)
      have hΓ_S0 : ∀ g ∈ Γ_S0, IsSigma0b g = true := fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m'
        · rfl
        · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ_T γ mγ
      obtain ⟨S0_Step, hS0_Step, hStep_iff⟩ := hP2_inner hΓ_S0 B_S0 (.var 0) (fun ρS hall => by
        let s := ρS 0; let ρ' : Fin (ctx + 1) → Nat := fun i => ρS i.succ
        have hr : ρS = consEnv s ρ' := by funext i; cases i using Fin.cases <;> rfl
        have hΓ_T_ev : ∀ g ∈ Γ_T, evalSigma0b ρ' g = true := fun g mg => by
          have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
          rwa [hr, evalSigma0b_rename] at hm
        obtain ⟨hTab_len, hL_ev⟩ := hBT_tab ρ' hΓ_T_ev
        have hslt := (evalSigma0b_iff_sat ρS rfl).mp (hall _ List.mem_cons_self)
        rw [hr, Sat, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm,
          evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hslt
        have hs_lt_L : s < B_T.toNumEnv ρ' nBase := hslt
        have hle_cb : s ≤ bitLen (evalTermPure ρ' (rsuvCarrier B_T (.var nBase))) :=
          Nat.le_of_lt (by rwa [bitLen_eval_rsuvCarrier])
        rw [hr, (B_T.pushNum_envs ρ' (nBase + 1) s _ hle_cb).1, (B_T.pushNum_envs ρ' (nBase + 1) s _ hle_cb).2]
        have hBs_eq : evalTermPure (consEnv s ρ') (B_S0.strC sBase) = evalTermPure ρ' (B_T.strC sBase) := by
          dsimp [B_S0, RSUVBind.pushNum]; exact evalTermPure_rename_succ _ _ _
        have hBX_eq : evalTermPure (consEnv s ρ') (B_S0.strC X0) = evalTermPure ρ' (B_T.strC X0) := by
          dsimp [B_S0, RSUVBind.pushNum]; exact evalTermPure_rename_succ _ _ _
        refine ⟨by rw [updateEnv_same]; rfl, ?_, ?_, ?_⟩
        · rw [updateEnv_same, updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1)]; exact hs_lt_L
        · rw [updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1)]; exact hL_ev
        · have hcN1_eq : evalTermPure (consEnv s ρ') (s1Term (halfTerm (B_S0.strC X0))) =
              evalTermPure ρ' (s1Term (halfTerm (B_T.strC X0))) := by
            change 2 * (evalTermPure (consEnv s ρ') (B_S0.strC X0) / 2) + 1 = _
            rw [hBX_eq]; rfl
          have htW_eq : tW.eval (updateEnv (B_T.toNumEnv ρ') (nBase + 1) s) (B_T.toStrEnv ρ') =
              tW.eval (B_T.toNumEnv ρ') (B_T.toStrEnv ρ') :=
            eval_update_fresh (nBase + 1) s _ _ tW (by rw [htW_mv]; omega)
          rw [hBs_eq, hcN1_eq, htW_eq]; exact hTab_len)
      have hP2 : S12Iff Γ_T
          (rsuvToSingle B_T (lrnStepBodyForm X0 sBase tM tW (lenPoly bound) (lenPoly step0) (lenPoly step1)
            nBase sBase
            (pv1FuncEval bound (Fin.cases (sBase + 3) restVars) (sBase + 6) nRec sRec)
            (pv1FuncEval step0 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars)) (sBase + 7) nRec sRec)
            (pv1FuncEval step1 (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars)) (sBase + 7) nRec sRec)))
          (.allSharp (rsuvCarrier B_T (.var nBase))
            (.impl (.le (rsuvSuccTerm (.var 0)) (bitLenTerm ((rsuvCarrier B_T (.var nBase)).rename Fin.succ)))
              S0_Step)) := by
        dsimp only [lrnStepBodyForm, rsuvToSingle]
        refine S12Iff.allSharp (rsuvCarrier B_T (.var nBase)) ?_
        have himp : ∀ (G X Y : BussForm (ctx + 2)),
            FullS12ProofAx S12RsuvAx
              (X :: G :: .le (.var 0) (bitLenTerm ((rsuvCarrier B_T (.var nBase)).rename Fin.succ)) ::
                Γ_T.map (·.rename Fin.succ)) [Y] →
            FullS12ProofAx S12RsuvAx
              (.impl G X :: .le (.var 0) (bitLenTerm ((rsuvCarrier B_T (.var nBase)).rename Fin.succ)) ::
                Γ_T.map (·.rename Fin.succ)) [.impl G Y] := fun G X Y hp =>
          .implR (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)) (fun _ m => m)
            (.implL (.ax List.mem_cons_self List.mem_cons_self) hp))
        have hm : ∀ (G : BussForm (ctx + 2)),
            ∀ g ∈ G :: Γ_T.map (·.rename Fin.succ),
              g ∈ G :: .le (.var 0) (bitLenTerm ((rsuvCarrier B_T (.var nBase)).rename Fin.succ)) ::
                Γ_T.map (·.rename Fin.succ) := fun _ g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')
        exact ⟨himp _ _ _ (hStep_iff.mono (hm _)).1, himp _ _ _ (hStep_iff.mono (hm _)).2⟩
      -- Part 3 of `tabForm`: final row `L`
      let B_rL := setStrBind B_T (sBase + 2)
        (rowCodeTerm (B_T.strC sBase) cN1_T (rsuvCarrier B_T tW) (LT.rename Fin.succ))
      have hP3 : S12Iff Γ_T
          (rsuvToSingle B_T (.exStr (sBase + 2) tW
            (.and (.s0 (lrnRowCopyForm (nBase + 3) (sBase + 2) sBase tW (.var nBase)))
              (.s0 (binEqForm outVar (sBase + 2) (nBase + 4))))))
          (rsuvToSingle0 B_rL (binEqForm outVar (sBase + 2) (nBase + 4))) :=
        s12_exStr_rowCopy_iff hΓ_T B_T (nBase + 3) (sBase + 2) sBase tW (.var nBase) _ cN1_T
          (LT.rename Fin.succ) (by omega) (by omega) htW_mv
          (fun env' wR => by
            rw [htW_ev B_T env' (B_T.toNumEnv env') (updateEnv (B_T.toStrEnv env') (sBase + 2) wR)
              (fun i => by rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega))]),
              htW_ev B_T env' (B_T.toNumEnv env') (B_T.toStrEnv env') (fun _ => rfl)])
          (fun _ _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_ne _ _ (by omega))
          (fun ρ' hall => by
            obtain ⟨hTab_len, hL_ev⟩ := hBT_tab ρ' hall
            let yT := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv yT env := by funext i; cases i using Fin.cases <;> rfl
            have hBX : B_T.toStrEnv ρ' X0 = B.toStrEnv env X0 := by
              rw [hr, (B₁.pushStr_envs env sBase yT).2, updateEnv_ne _ _ (Nat.ne_of_lt (hin 0))]; rfl
            have hLT_ev : evalTermPure ρ' (LT.rename Fin.succ) = B_T.toNumEnv ρ' nBase := by
              rw [hr, evalTermPure_rename_succ]; dsimp [LT]
              rw [evalTermPure_bitLenTerm, evalTermPure_stripSentinelTerm_any]
              rw [← hr, hL_ev, hBX]; rfl
            have hcN1_ev : bitLen (evalTermPure ρ' cN1_T) = (B.toStrEnv env X0).length + 1 := by
              dsimp [cN1_T]; change bitLen (2 * (evalTermPure ρ' (B_T.strC X0) / 2) + 1) = _
              rw [bitLen_s1]
              have hlenX : bitLen (evalTermPure ρ' (B_T.strC X0) / 2) = (B_T.toStrEnv ρ' X0).length :=
                (length_decodeWordRSUV _).symm
              rw [hlenX, hBX]
            have hL_le : B_T.toNumEnv ρ' nBase ≤ (B.toStrEnv env X0).length := by
              rw [hL_ev, hBX]; exact bitLen_binWordToNat_le _
            exact ⟨hLT_ev, by rw [hLT_ev, hcN1_ev]; omega, hTab_len⟩)
      -- Combine Parts 1, 2, 3 into `S0_Tab` (`IsSigma0b = true`)
      let S0_Tab : BussForm (ctx + 1) :=
        .conj (qfPV1Eq B_r0 base restVars (sBase + 1))
          (.conj (.allSharp (rsuvCarrier B_T (.var nBase))
              (.impl (.le (rsuvSuccTerm (.var 0)) (bitLenTerm ((rsuvCarrier B_T (.var nBase)).rename Fin.succ)))
                S0_Step))
            (rsuvToSingle0 B_rL (binEqForm outVar (sBase + 2) (nBase + 4))))
      have hS0_Tab_s0 : IsSigma0b S0_Tab = true := by
        dsimp only [S0_Tab, IsSigma0b]; rw [hS0_Step, isSigma0b_rsuvToSingle0]; rfl
      have hTab_iff : S12Iff Γ_T (rsuvToSingle B_T tabForm) S0_Tab :=
        S12Iff.conj hP1 (S12Iff.conj hP2 hP3)
      have hEx_iff : S12Iff Γ₀
          (rsuvToSingle B₁ (.exStr sBase tTab tabForm))
          (.exB (rsuvSmashTerm twoPV1Term (s1Term ctTab)) (.conj guardTab S0_Tab)) := by
        dsimp only [rsuvToSingle]
        refine S12Iff.exB (rsuvSmashTerm twoPV1Term (s1Term ctTab)) ?_
        have hc : ∀ (X Y : BussForm (ctx + 1)),
            FullS12ProofAx S12RsuvAx (X :: Γ_T) [Y] →
            FullS12ProofAx S12RsuvAx
              (.conj guardTab X :: .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ctTab)).rename Fin.succ) ::
                Γ₀.map (·.rename Fin.succ))
              [.conj guardTab Y] := fun X Y hp =>
          .conjL (.conjR (.ax List.mem_cons_self List.mem_cons_self)
            (.weaken (fun g mg => by
                rcases List.mem_cons.mp mg with rfl | mg1
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · rcases List.mem_cons.mp mg1 with rfl | mg2
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2))
              (fun _ m => m) hp))
        exact ⟨hc _ _ hTab_iff.1, hc _ _ hTab_iff.2⟩
      -- Step 3: Equivalence between `.exB ... (.conj guardTab S0_Tab)` and `qfPV1Eq B f_lrn inVars outVar`
      have hFin_iff : S12Iff Γ₀
          (.exB (rsuvSmashTerm twoPV1Term (s1Term ctTab)) (.conj guardTab S0_Tab))
          (qfPV1Eq B f_lrn inVars outVar) := by
        constructor
        · -- Forward: `.exBL` then pure `Σ₀ᵇ` validity via `S12Iff.sat_iff` + `pv1FuncEval_sat_iff`!
          refine .exBL (.weaken (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | m1
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
            (fun _ m => m) (.conjL ?_))
          refine s12Rsuv_s0_1 (fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · rfl
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · exact hS0_Tab_s0
                · rcases List.mem_cons.mp mg2 with rfl | mg3
                  · rfl
                  · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp mg3; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
            (by rw [isSigma0b_rename]; rfl) fun ρ' hall => ?_
          let yT := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv yT env := by funext i; cases i using Fin.cases <;> rfl
          have hΓ_T_ev : ∀ g ∈ Γ_T, evalSigma0b ρ' g = true := fun g mg => by
            rcases List.mem_cons.mp mg with rfl | mg1
            · exact hall _ List.mem_cons_self
            · rcases List.mem_cons.mp mg1 with rfl | mg2
              · exact hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · exact hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mg2)))
          have hS0_sat := (evalSigma0b_iff_sat ρ' hS0_Tab_s0).mp
            (hall S0_Tab (List.mem_cons_of_mem _ List.mem_cons_self))
          have htab_sat := (hTab_iff.sat_iff hΓ_T ρ' hΓ_T_ev).mpr hS0_sat
          rw [hr, rsuvToSingle_sat_iff, (B₁.pushStr_envs env sBase yT).1,
            (B₁.pushStr_envs env sBase yT).2] at htab_sat
          have hgd_sat := (evalSigma0b_iff_sat ρ' rfl).mp (hall guardTab List.mem_cons_self)
          rw [hr] at hgd_sat
          have hh0 : evalTermPure (consEnv yT env) (halfTerm (.var 0)) = yT / 2 := rfl
          have hw_len : (decodeWordRSUV yT).length = tTab.eval (B₁.toNumEnv env) (B₁.toStrEnv env) := by
            rw [length_decodeWordRSUV]
            have hl := hgd_sat.2
            rwa [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
              evalTermPure_rename_succ, bitLen_eval_rsuvCarrier] at hl
          have hpv1 : SOSat (B.toNumEnv env) (B.toStrEnv env) (pv1FuncEval f_lrn inVars outVar nBase sBase) := by
            dsimp only [f_lrn, pv1FuncEval, SOSat]
            refine ⟨bitLen (binWordToNat (B.toStrEnv env X0)),
              Nat.lt_succ_of_le (bitLen_binWordToNat_le _), ?_, decodeWordRSUV yT, ?_, ?_⟩
            · rw [sat_isBinBitLenForm _ _ X0 (.var nBase) (nBase + 4) (by dsimp [NumTerm.maxVar]; omega),
                decide_eq_true_eq]
              simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same]
            · have hnum_eq : B₁.toNumEnv env =
                  updateEnv (B.toNumEnv env) nBase (bitLen (binWordToNat (B.toStrEnv env X0))) := by
                have h := hB₁_L env
                rw [(setNumBind_envs B nBase _ env).1] at h ⊢
                rw [updateEnv_same] at h; rw [h]
              rwa [← hnum_eq]
            · have hnum_eq : B₁.toNumEnv env =
                  updateEnv (B.toNumEnv env) nBase (bitLen (binWordToNat (B.toStrEnv env X0))) := by
                have h := hB₁_L env
                rw [(setNumBind_envs B nBase _ env).1] at h ⊢
                rw [updateEnv_same] at h; rw [h]
              rwa [← hnum_eq]
          have hqf := (pv1FuncEval_sat_iff f_lrn inVars outVar nBase sBase _ _ (by omega) hin hout).mp hpv1
          rw [hr, evalSigma0b_rename]
          exact (evalSigma0b_iff_sat env rfl).mpr ((sat_qfPV1Eq env B f_lrn inVars outVar).mpr hqf)
        · -- Backward: instantiate `.exBR` with `u_Tab := lrnTableCodeTerm`!
          let inTerms : Fin (k + 1) → PV1Term false ctx := fun i => stripSentinelTerm (B.strC (inVars i))
          let u_Tab := lrnTableCodeTerm f_lrn (halfTerm (B.strC X0)) (rsuvCarrier B₁ tW) ctTab inTerms
          have hu_spec : ∀ env : Fin ctx → Nat,
              let N := (B.toStrEnv env X0).length
              let W := tW.eval (B₁.toNumEnv env) (B₁.toStrEnv env)
              let x0 := binWordToNat (B.toStrEnv env X0)
              let L := bitLen x0
              let rest := fun i : Fin k => binWordToNat (B.toStrEnv env (inVars i.succ))
              1 ≤ evalTermPure env u_Tab ∧
              bitLen (evalTermPure env u_Tab / 2) = (N + 1) * W ∧
              decodeWordRSUV (evalTermPure env u_Tab) =
                tab ((N + 1) * W) (fun idx =>
                  (evalPV1Pure f_lrn (consEnv (x0 / 2 ^ (L - idx / W)) rest)).testBit (idx % W)) := fun env => by
            have hcX0 : bitLen (evalTermPure env (halfTerm (B.strC X0))) = (B.toStrEnv env X0).length :=
              (length_decodeWordRSUV _).symm
            have hctW : bitLen (evalTermPure env (rsuvCarrier B₁ tW)) =
                tW.eval (B₁.toNumEnv env) (B₁.toStrEnv env) := bitLen_eval_rsuvCarrier B₁ env tW
            have hctTab : bitLen (evalTermPure env ctTab) =
                ((B.toStrEnv env X0).length + 1) * tW.eval (B₁.toNumEnv env) (B₁.toStrEnv env) :=
              bitLen_eval_rsuvCarrier B₁ env tTab
            have hin0 : evalTermPure env (inTerms 0) = binWordToNat (B.toStrEnv env X0) :=
              evalTermPure_stripSentinelTerm_any env _
            have hdec := decodeWordRSUV_eval_lrnTableCodeTerm env f_lrn (halfTerm (B.strC X0))
              (rsuvCarrier B₁ tW) ctTab inTerms
              (by rw [hin0, hcX0]; exact bitLen_binWordToNat_le _)
              (by rw [hctTab, hcX0, hctW])
            dsimp only [u_Tab]
            have hrest : (fun i : Fin k => evalTermPure env (inTerms i.succ)) =
                (fun i : Fin k => binWordToNat (B.toStrEnv env (inVars i.succ))) :=
              funext fun i => evalTermPure_stripSentinelTerm_any env _
            simpa only [hcX0, hctW, hin0, hrest] using hdec
          have hbd : FullS12ProofAx S12RsuvAx (qfPV1Eq B f_lrn inVars outVar :: Γ₀)
              [.le u_Tab (rsuvSmashTerm twoPV1Term (s1Term ctTab)),
               .exB (rsuvSmashTerm twoPV1Term (s1Term ctTab)) (.conj guardTab S0_Tab)] := by
            refine s12Rsuv_s0_1 (fun g mg => by rcases List.mem_cons.mp mg with rfl | m'; rfl; exact hΓ₀ g m')
              rfl fun env _ => ?_
            obtain ⟨hpos, hlen, _⟩ := hu_spec env
            rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSmashTerm,
              ← encodeWordRSUV_decodeWordRSUV hpos]
            exact encodeWordRSUV_le_smash_two_s1 _ _
              (by rw [length_decodeWordRSUV, hlen]; exact (bitLen_eval_rsuvCarrier B₁ env tTab).symm)
          have hbody : FullS12ProofAx S12RsuvAx (qfPV1Eq B f_lrn inVars outVar :: Γ₀)
              [((BussForm.conj guardTab S0_Tab).subst (substOne u_Tab)),
               .exB (rsuvSmashTerm twoPV1Term (s1Term ctTab)) (.conj guardTab S0_Tab)] := by
            have hs0_sub : IsSigma0b ((BussForm.conj guardTab S0_Tab).subst (substOne u_Tab)) = true := by
              rw [isSigma0b_subst]; dsimp [IsSigma0b]; exact hS0_Tab_s0
            refine s12Rsuv_s0_1 (fun g mg => by rcases List.mem_cons.mp mg with rfl | m'; rfl; exact hΓ₀ g m')
              hs0_sub fun env hall => ?_
            have hΓ₀_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true :=
              fun g mg => hall g (List.mem_cons_of_mem _ mg)
            have hqf := (sat_qfPV1Eq env B f_lrn inVars outVar).mp
              ((evalSigma0b_iff_sat env rfl).mp (hall _ List.mem_cons_self))
            obtain ⟨hpos, hlen, hdec⟩ := hu_spec env
            let yT := evalTermPure env u_Tab
            apply (evalSigma0b_iff_sat env hs0_sub).mpr
            rw [sat_subst]
            have hc_env : (fun i => evalTermPure env (substOne u_Tab i)) = consEnv yT env := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hc_env]
            have hgd_sat : Sat (consEnv yT env) guardTab := by
              refine ⟨hpos, ?_⟩
              have hh0 : evalTermPure (consEnv yT env) (halfTerm (.var 0)) = yT / 2 := rfl
              rw [Sat, evalTermPure_bitLenTerm, hh0, evalTermPure_bitLenTerm,
                evalTermPure_rename_succ, bitLen_eval_rsuvCarrier]
              exact hlen
            refine ⟨hgd_sat, ?_⟩
            have hΓ_T_ev : ∀ g ∈ Γ_T, evalSigma0b (consEnv yT env) g = true := fun g mg => by
              rcases List.mem_cons.mp mg with rfl | mg1
              · exact (evalSigma0b_iff_sat _ rfl).mpr hgd_sat
              · rcases List.mem_cons.mp mg1 with rfl | mg2
                · rw [evalSigma0b, decide_eq_true_eq, evalTermPure_rename_succ, evalTermPure_rsuvSmashTerm]
                  dsimp only [yT]; rw [← encodeWordRSUV_decodeWordRSUV hpos]
                  exact encodeWordRSUV_le_smash_two_s1 _ _
                    (by rw [length_decodeWordRSUV, hlen]; exact (bitLen_eval_rsuvCarrier B₁ env tTab).symm)
                · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp mg2
                  rw [evalSigma0b_rename]; exact hΓ₀_ev γ mγ
            apply (hTab_iff.sat_iff hΓ_T (consEnv yT env) hΓ_T_ev).mp
            have hB₁_str : B₁.toStrEnv env = B.toStrEnv env := (setNumBind_envs B nBase _ env).2
            rw [rsuvToSingle_sat_iff, (B₁.pushStr_envs env sBase yT).1, (B₁.pushStr_envs env sBase yT).2, hB₁_str]
            let N := (B.toStrEnv env X0).length
            let W := tW.eval (B₁.toNumEnv env) (B₁.toStrEnv env)
            let x0 := binWordToNat (B.toStrEnv env X0)
            let L := bitLen x0
            let rest := fun i : Fin k => binWordToNat (B.toStrEnv env (inVars i.succ))
            let pref := fun s => evalPV1Pure f_lrn (consEnv (x0 / 2 ^ (L - s)) rest)
            let wT := decodeWordRSUV yT
            have hwT_eq : wT = tab ((N + 1) * W) (fun idx => (pref (idx / W)).testBit (idx % W)) := hdec
            have hM_ge : maxBitLen (fun i => binWordToNat (B.toStrEnv env (inVars i))) ≤
                tM.eval (B₁.toNumEnv env) (B₁.toStrEnv env) :=
              maxBitLen_le_sumInputLens inVars (B₁.toNumEnv env) (B.toStrEnv env)
            have hW_eq : W = pLRN.eval (tM.eval (B₁.toNumEnv env) (B.toStrEnv env)) + 1 := by
              rw [← hB₁_str]; exact htW_ev B₁ env (B₁.toNumEnv env) (B₁.toStrEnv env) (fun _ => rfl)
            have hpref_len : ∀ s : Nat, bitLen (pref s) ≤ W := fun s => by
              rw [hW_eq]
              have hxs_s : maxBitLen (consEnv (x0 / 2 ^ (L - s)) rest) ≤
                  tM.eval (B₁.toNumEnv env) (B.toStrEnv env) := by
                rw [maxBitLen_consEnv]
                refine Nat.max_le.mpr ⟨?_, Nat.le_trans
                  (maxBitLen_tailEnv_le (fun i => binWordToNat (B.toStrEnv env (inVars i)))) hM_ge⟩
                rw [bitLen_div_two_pow]
                exact Nat.le_trans (Nat.sub_le _ _)
                  (Nat.le_trans (bitLen_le_maxBitLen (fun i => binWordToNat (B.toStrEnv env (inVars i))) 0) hM_ge)
              exact Nat.le_succ_of_le (Nat.le_trans
                (pv1_rel_poly_bitLen defaultOracleFamily f_lrn _) (pLRN.eval_mono hxs_s))
            have hrow_wT : ∀ s ≤ N, binWordToNat (extractRow wT W s) = pref s := fun s hsN => by
              rw [hwT_eq]; unfold binWordToNat; dsimp only [extractRow]
              rw [tab_length, ← sumPow2Bits_testBit_eq_of_lt W (pref s)
                (bitLen_le_iff_lt_two_pow.mp (hpref_len s))]
              refine sumPow2Bits_congr fun j hjW => ?_
              have hlt_idx : s * W + j < (N + 1) * W := by
                have h1 : (s + 1) * W ≤ (N + 1) * W := Nat.mul_le_mul_right W (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              rw [lookup_tab, decide_eq_true hjW, Bool.true_and,
                lookup_tab, decide_eq_true hlt_idx, Bool.true_and]
              obtain ⟨hd, hm⟩ := div_mod_row_col (r := s) hjW; rw [hd, hm]
            have hpref0 : pref 0 = evalPV1Pure base rest := by
              dsimp only [pref, f_lrn]
              rw [Nat.sub_zero, Nat.div_eq_of_lt (lt_two_pow_bitLen x0),
                evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv,
                PNP.PV1BoundedArithmetic.evalLRN.eq_def]
            have hprefL : pref L = evalPV1Pure f_lrn (fun i => binWordToNat (B.toStrEnv env (inVars i))) := by
              dsimp only [pref]; rw [Nat.sub_self, Nat.pow_zero, Nat.div_one]
              congr 1; funext i; cases i using Fin.cases <;> rfl
            let σT := updateEnv (B.toStrEnv env) sBase wT
            change SOSat (B₁.toNumEnv env) σT tabForm
            have hin_T : ∀ i, σT (inVars i) = B.toStrEnv env (inVars i) :=
              fun i => updateEnv_ne _ _ (Nat.ne_of_lt (hin i))
            have htW_σT : tW.eval (B₁.toNumEnv env) σT = W := by
              rw [htW_ev B₁ env (B₁.toNumEnv env) σT (fun i => by rw [hin_T i, hB₁_str]), hB₁_str, ← hW_eq]
            dsimp only [tabForm, lrnTableBodyForm]
            refine ⟨?_, ?_, ?_⟩
            · -- Row 0
              rw [soSat_exStr_rowCopy (R := sBase + 1) (T := sBase) (vj := nBase + 3) (W := W)
                (by omega) (by omega) htW_mv htW_σT
                (fun wR => by
                  rw [htW_ev B₁ env (B₁.toNumEnv env) (updateEnv σT (sBase + 1) wR) (fun i => by
                    rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_T i, hB₁_str]),
                    hB₁_str, ← hW_eq])
                (fun _ _ => rfl)]
              rw [show σT sBase = wT from updateEnv_same _ _ _,
                show NumTerm.zero.eval (B₁.toNumEnv env) σT = 0 from rfl,
                pv1FuncEval_sat_iff base restVars (sBase + 1) nRec sRec _ _ (by dsimp [nRec]; omega)
                  (fun j => by dsimp [restVars, sRec]; have := hin j.succ; omega) (by dsimp [sRec]; omega),
                updateEnv_same, hrow_wT 0 (Nat.zero_le N), hpref0]
              congr 1; funext j
              dsimp only [restVars]
              rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin j.succ; omega)), hin_T j.succ]
            · -- Step rows `0 ≤ s < L`
              dsimp only [lrnStepBodyForm]
              change ∀ s < (NumTerm.var nBase).eval (B₁.toNumEnv env) σT, _
              rw [show (NumTerm.var nBase).eval (B₁.toNumEnv env) σT = L from hB₁_L env]
              intro s hsL
              let d := L - 1 - s; let cur := x0 / 2 ^ d
              let ρ₂ := updateEnv (B₁.toNumEnv env) (nBase + 1) s
              have hL_le_N : L ≤ N := bitLen_binWordToNat_le _
              have hd_lt_N : d < (NumTerm.len X0).eval ρ₂ σT := by
                change d < (σT X0).length
                rw [hin_T 0]; change d < N; dsimp only [d]; omega
              refine ⟨d, hd_lt_N, ?_, ?_⟩
              · change satSigmaB0 (updateEnv ρ₂ (nBase + 2) d) σT _ = true
                simp only [satSigmaB0, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen, ρ₂,
                  updateEnv_same, updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2),
                  updateEnv_ne _ _ (by omega : nBase ≠ nBase + 2),
                  updateEnv_ne _ _ (by omega : nBase ≠ nBase + 1), hB₁_L env]
                change d + s + 1 = L; dsimp only [d]; omega
              · let ρ₃ := updateEnv ρ₂ (nBase + 2) d
                change SOSat ρ₃ σT _
                have hρ₃_d : ρ₃ (nBase + 2) = d := updateEnv_same _ _ _
                have hρ₃_s : ρ₃ (nBase + 1) = s := by
                  dsimp [ρ₃, ρ₂]; rw [updateEnv_ne _ _ (by omega : nBase + 1 ≠ nBase + 2), updateEnv_same]
                rw [soSat_exStr_shiftX0 (Ccur := sBase + 3) (X0 := X0) (vd := nBase + 2) (vj := nBase + 3)
                  (Nat.ne_of_lt (by have := hin 0; omega)) (by omega), hin_T 0, hρ₃_d]
                let σC := updateEnv σT (sBase + 3) (padBinWord N cur)
                change SOSat ρ₃ σC _
                have hin_C : ∀ i, σC (inVars i) = B.toStrEnv env (inVars i) := fun i => by
                  dsimp [σC]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_T i]
                rw [soSat_exStr_rowCopy (R := sBase + 4) (T := sBase) (vj := nBase + 3) (W := W)
                  (by omega) (by omega) htW_mv
                  (by rw [htW_ev B₁ env ρ₃ σC fun i => by rw [hin_C i, hB₁_str], hB₁_str, ← hW_eq])
                  (fun wR => by
                    rw [htW_ev B₁ env ρ₃ (updateEnv σC (sBase + 4) wR) (fun i => by
                      rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_C i, hB₁_str]),
                      hB₁_str, ← hW_eq])
                  (fun _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_ne _ _ (by omega))]
                rw [show σC sBase = wT by dsimp [σC, σT]; rw [updateEnv_ne _ _ (by omega), updateEnv_same],
                  show (NumTerm.var (nBase + 1)).eval ρ₃ σC = s from hρ₃_s]
                let σP := updateEnv σC (sBase + 4) (extractRow wT W s)
                change SOSat ρ₃ σP _
                have hin_P : ∀ i, σP (inVars i) = B.toStrEnv env (inVars i) := fun i => by
                  dsimp [σP]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_C i]
                rw [soSat_exStr_rowCopy (R := sBase + 5) (T := sBase) (vj := nBase + 3) (W := W)
                  (by omega) (by omega) htW_mv
                  (by rw [htW_ev B₁ env ρ₃ σP fun i => by rw [hin_P i, hB₁_str], hB₁_str, ← hW_eq])
                  (fun wR => by
                    rw [htW_ev B₁ env ρ₃ (updateEnv σP (sBase + 5) wR) (fun i => by
                      rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_P i, hB₁_str]),
                      hB₁_str, ← hW_eq])
                  (fun _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; rw [updateEnv_ne _ _ (by omega)])]
                rw [show σP sBase = wT by
                    dsimp [σP, σC, σT]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same],
                  show (NumTerm.add (.var (nBase + 1)) .one).eval ρ₃ σP = s + 1 by
                    dsimp [NumTerm.eval, NumTerm.evalLen]; rw [hρ₃_s]]
                let σR := updateEnv σP (sBase + 5) (extractRow wT W (s + 1))
                change SOSat ρ₃ σR _
                have hin_R : ∀ i, σR (inVars i) = B.toStrEnv env (inVars i) := fun i => by
                  dsimp [σR]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_P i]
                have hC_R : binWordToNat (σR (sBase + 3)) = cur := by
                  dsimp [σR, σP, σC]; rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), updateEnv_same]
                  exact binWordToNat_padBinWord
                    (by rw [bitLen_div_two_pow]; exact Nat.le_trans (Nat.sub_le _ _) hL_le_N)
                have hP_R : binWordToNat (σR (sBase + 4)) = pref s := by
                  dsimp [σR, σP]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]; exact hrow_wT s (by omega)
                let V_bnd := evalPV1Pure bound (consEnv cur rest)
                let tBndW := polyBoundNumTerm (lenPoly bound) (.add tM .one)
                have hVbnd_len : bitLen V_bnd ≤ tBndW.eval ρ₃ σR := by
                  dsimp [tBndW]; rw [eval_polyBoundNumTerm]
                  have htM_R : (NumTerm.add tM .one).eval ρ₃ σR =
                      tM.eval (B₁.toNumEnv env) (B.toStrEnv env) + 1 :=
                    congrArg (· + 1) (sumInputLens_congr inVars _ _ _ _ fun i => by rw [hin_R i])
                  rw [htM_R]
                  refine Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily bound _) ((lenPoly bound).eval_mono ?_)
                  rw [maxBitLen_consEnv]
                  have hrest_le : maxBitLen rest ≤ tM.eval (B₁.toNumEnv env) (B.toStrEnv env) :=
                    Nat.le_trans (maxBitLen_tailEnv_le (fun i => binWordToNat (B.toStrEnv env (inVars i)))) hM_ge
                  refine Nat.max_le.mpr ⟨?_, by omega⟩
                  have : bitLen cur ≤ tM.eval (B₁.toNumEnv env) (B.toStrEnv env) := by
                    dsimp [cur]; rw [bitLen_div_two_pow]
                    exact Nat.le_trans (Nat.sub_le _ _)
                      (Nat.le_trans (bitLen_le_maxBitLen (fun i => binWordToNat (B.toStrEnv env (inVars i))) 0) hM_ge)
                  omega
                refine ⟨padBinWord (tBndW.eval ρ₃ σR) V_bnd, length_padBinWord _ _, ?_, ?_⟩
                · rw [pv1FuncEval_sat_iff bound _ (sBase + 6) nRec sRec _ _ (by dsimp [nRec]; omega)
                    (fun idx => by dsimp only [restVars, sRec]; cases idx using Fin.cases with
                      | zero => simp only [Fin.cases_zero]; omega
                      | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega)
                    (by dsimp [sRec]; omega),
                    updateEnv_same, binWordToNat_padBinWord hVbnd_len]
                  dsimp only [V_bnd]
                  congr 1; funext idx; cases idx using Fin.cases with
                  | zero => simp only [consEnv, Fin.cases_zero]; rw [updateEnv_ne _ _ (by omega), hC_R]
                  | succ j =>
                      simp only [consEnv, Fin.cases_succ, restVars]
                      rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin j.succ; omega)), hin_R j.succ]
                · let σB := updateEnv σR (sBase + 6) (padBinWord (tBndW.eval ρ₃ σR) V_bnd)
                  change SOSat ρ₃ σB _
                  have hin_B : ∀ i, σB (inVars i) = B.toStrEnv env (inVars i) := fun i => by
                    dsimp [σB]; rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_R i]
                  have hmem_d : satSigmaB0 ρ₃ σB (.mem (.var (nBase + 2)) X0) = x0.testBit d := by
                    dsimp [satSigmaB0, NumTerm.eval, NumTerm.evalLen]; rw [hin_B 0, hρ₃_d, ← testBit_binWordToNat]
                  have hstep_eq : pref (s + 1) =
                      min (if x0.testBit d then evalPV1Pure step1 (consEnv cur (consEnv (pref s) rest))
                           else evalPV1Pure step0 (consEnv cur (consEnv (pref s) rest))) V_bnd :=
                    lrn_prefix_step (evalPV1Pure base rest)
                      (fun c p => evalPV1Pure step0 (consEnv c (consEnv p rest)))
                      (fun c p => evalPV1Pure step1 (consEnv c (consEnv p rest)))
                      (fun c => evalPV1Pure bound (consEnv c rest)) x0 s hsL
                  have hbr : ∀ (b : Bool), x0.testBit d = b →
                      let st := if b then step1 else step0
                      let tStW := polyBoundNumTerm (lenPoly st) (.add (.add tM tW) .one)
                      SOSat ρ₃ σB (.exStr (sBase + 7) tStW
                        (.and (pv1FuncEval st (Fin.cases (sBase + 3) (Fin.cases (sBase + 4) restVars))
                            (sBase + 7) nRec sRec)
                          (.s0 (binMinForm (sBase + 7) (sBase + 6) (sBase + 5) (nBase + 4))))) := fun b hb => by
                    intro st tStW
                    let V_st := evalPV1Pure st (consEnv cur (consEnv (pref s) rest))
                    have hVst_len : bitLen V_st ≤ tStW.eval ρ₃ σB := by
                      dsimp [tStW]; rw [eval_polyBoundNumTerm]
                      have hMW : (NumTerm.add (.add tM tW) .one).eval ρ₃ σB =
                          tM.eval (B₁.toNumEnv env) (B.toStrEnv env) + W + 1 := by
                        change tM.eval ρ₃ σB + tW.eval ρ₃ σB + 1 = _
                        rw [sumInputLens_congr inVars ρ₃ (B₁.toNumEnv env) σB (B.toStrEnv env)
                            (fun i => by rw [hin_B i]),
                          htW_ev B₁ env ρ₃ σB (fun i => by rw [hin_B i, hB₁_str]), hB₁_str, ← hW_eq]
                      rw [hMW]
                      refine Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily st _) ((lenPoly st).eval_mono ?_)
                      rw [maxBitLen_consEnv, maxBitLen_consEnv]
                      have hcur_le : bitLen cur ≤ tM.eval (B₁.toNumEnv env) (B.toStrEnv env) := by
                        dsimp [cur]; rw [bitLen_div_two_pow]
                        refine Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans ?_ hM_ge)
                        exact bitLen_le_maxBitLen (fun i => binWordToNat (B.toStrEnv env (inVars i))) 0
                      have hp_le := hpref_len s
                      have hr_le : maxBitLen rest ≤ tM.eval (B₁.toNumEnv env) (B.toStrEnv env) :=
                        Nat.le_trans (maxBitLen_tailEnv_le (fun i => binWordToNat (B.toStrEnv env (inVars i)))) hM_ge
                      exact Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
                    refine ⟨padBinWord (tStW.eval ρ₃ σB) V_st, length_padBinWord _ _, ?_, ?_⟩
                    · rw [pv1FuncEval_sat_iff st _ (sBase + 7) nRec sRec _ _ (by dsimp [nRec]; omega)
                        (fun idx => by dsimp only [restVars, sRec]; cases idx using Fin.cases with
                          | zero => simp only [Fin.cases_zero]; omega
                          | succ idx' => cases idx' using Fin.cases with
                            | zero => simp only [Fin.cases_succ, Fin.cases_zero]; omega
                            | succ j => simp only [Fin.cases_succ]; have := hin j.succ; omega)
                        (by dsimp [sRec]; omega),
                        updateEnv_same, binWordToNat_padBinWord hVst_len]
                      dsimp only [V_st]
                      congr 1; funext idx; cases idx using Fin.cases with
                      | zero =>
                          simp only [consEnv, Fin.cases_zero]; dsimp [σB]
                          rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), hC_R]
                      | succ idx' => cases idx' using Fin.cases with
                        | zero =>
                            simp only [consEnv, Fin.cases_succ, Fin.cases_zero]; dsimp [σB]
                            rw [updateEnv_ne _ _ (by omega), updateEnv_ne _ _ (by omega), hP_R]
                        | succ j =>
                            simp only [consEnv, Fin.cases_succ, restVars]
                            rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin j.succ; omega)), hin_B j.succ]
                    · dsimp only [SOSat]
                      rw [sat_binMinForm_eq, decide_eq_true_eq,
                        updateEnv_ne _ _ (by omega : sBase + 5 ≠ sBase + 7),
                        updateEnv_ne _ _ (by omega : sBase + 6 ≠ sBase + 7), updateEnv_same,
                        binWordToNat_padBinWord hVst_len]
                      have h5 : binWordToNat (σB (sBase + 5)) = pref (s + 1) := by
                        dsimp [σB, σR]; rw [updateEnv_ne _ _ (by omega), updateEnv_same]
                        exact hrow_wT (s + 1) (by omega)
                      have h6 : binWordToNat (σB (sBase + 6)) = V_bnd := by
                        dsimp [σB]; rw [updateEnv_same]; exact binWordToNat_padBinWord hVbnd_len
                      rw [h5, h6, hstep_eq, hb]
                      cases b <;> rfl
                  cases htd : x0.testBit d with
                  | false =>
                      exact Or.inl ⟨by
                        change (!satSigmaB0 ρ₃ σB (.mem (.var (nBase + 2)) X0)) = true
                        rw [hmem_d, htd]; rfl, hbr false htd⟩
                  | true =>
                      exact Or.inr ⟨by
                        change satSigmaB0 ρ₃ σB (.mem (.var (nBase + 2)) X0) = true
                        rw [hmem_d, htd], hbr true htd⟩
            · -- Final row `L`
              rw [soSat_exStr_rowCopy (R := sBase + 2) (T := sBase) (vj := nBase + 3) (W := W)
                (by omega) (by omega) htW_mv htW_σT
                (fun wR => by
                  rw [htW_ev B₁ env (B₁.toNumEnv env) (updateEnv σT (sBase + 2) wR) (fun i => by
                    rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hin i; omega)), hin_T i, hB₁_str]),
                    hB₁_str, ← hW_eq])
                (fun _ _ => by dsimp [NumTerm.eval, NumTerm.evalLen]; exact updateEnv_ne _ _ (by omega))]
              rw [show σT sBase = wT from updateEnv_same _ _ _,
                show (NumTerm.var nBase).eval (B₁.toNumEnv env) σT = L from hB₁_L env]
              dsimp only [SOSat]
              rw [sat_binEqForm, decide_eq_true_eq, updateEnv_same,
                updateEnv_ne _ _ (Nat.ne_of_lt (by omega : outVar < sBase + 2)),
                show σT outVar = B.toStrEnv env outVar from updateEnv_ne _ _ (Nat.ne_of_lt hout),
                hrow_wT L (bitLen_binWordToNat_le _), hprefL]
              exact hqf
          exact .weaken (fun _ m => m)
            (fun d md => by
              rcases List.mem_cons.mp md with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_self
                · exact False.elim (List.not_mem_nil m2))
            (FullS12ProofAx.exBR u_Tab hbd hbody)
      exact S12Iff.trans hStep1 (S12Iff.trans hEx_iff hFin_iff)
  | oracleF hb | oracleG hb => cases hb

/-- Collapse `bindPV1Term t sMap Z nBase sNext body` in `FullS12ProofAx S12RsuvAx`. -/
theorem s12_bindPV1Term_iff {ctx c : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (B : RSUVBind ctx)
    (t : PV1Term false c) (sMap : Fin c → Nat) (Z nBase sNext : Nat) (body : SOForm)
    (hpos : 0 < nBase) (hsMap : ∀ i : Fin c, sMap i < Z) (hZ : Z < sNext) :
    let tL := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
    let u_Z := padBinCodeTerm (rsuvCarrier B tL)
      (.app t.toFunc (fun i => stripSentinelTerm (B.strC (sMap i))))
    S12Iff Γ₀ (rsuvToSingle B (bindPV1Term t sMap Z nBase sNext body))
      (rsuvToSingle (setStrBind B Z u_Z) body) :=
  s12_exStr_pv1_iff hΓ₀ B t.toFunc sMap Z nBase sNext _ body
    (fun i => Nat.ne_of_lt (hsMap i))
    (fun hg' B' => s12_pv1FuncEval_iff t.toFunc hg' B' sMap Z nBase sNext hpos
      (fun i => Nat.lt_trans (hsMap i) hZ) hZ)
    (fun env _ => by
      rw [eval_polyBoundNumTerm]
      exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily t.toFunc _)
        ((lenPoly t.toFunc).eval_mono (maxBitLen_le_sumInputLens sMap _ _)))

/-! ## Section 2: `rsuvBussAux` Collapse and Single-Sorted RSUV Round-Trip in `S¹₂` -/

private theorem evalTermPure_subst_eq {c₁ c₂ : Nat} (env : Fin c₂ → Nat)
    (σ : Fin c₁ → PV1Term false c₂) :
    ∀ t : PV1Term false c₁, evalTermPure env (t.subst σ) = evalTermPure (fun i => evalTermPure env (σ i)) t
  | .var _ => rfl
  | .app f args => congrArg (evalPV1 defaultOracleFamily f)
      (funext fun j => evalTermPure_subst_eq env σ (args j))

/-- `PV₁` term packing the canonical `(L + 1) × L` binary counter table `counterTableWord |cL|`. -/
def counterTableCodeTerm {c : Nat} (cL ctTabC : PV1Term false c) : PV1Term false c :=
  let cL_1 := cL.rename Fin.succ
  let cL_2 := cL_1.rename Fin.succ
  let cL_3 := cL_2.rename Fin.succ
  let cL1_3 := ((s1Term cL).rename Fin.succ |>.rename Fin.succ).rename Fin.succ
  packSigma0bTerm ctTabC
    (.exSharp cL_1 (.exSharp cL_2
      (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm cL_3))
        (.conj (.eq (.var 2) (rowColIdxTerm cL1_3 cL_3 (.var 1) (.var 0)))
          (.eq (bitTestTerm (.var 1) (.var 0)) oneTerm)))))

/-- Semantic decoding law for `counterTableCodeTerm`: decodes to `counterTableWord |cL|`. -/
theorem decodeWordRSUV_eval_counterTableCodeTerm {c : Nat} (env : Fin c → Nat)
    (cL ctTabC : PV1Term false c)
    (hTab : bitLen (evalTermPure env ctTabC) =
      (bitLen (evalTermPure env cL) + 1) * bitLen (evalTermPure env cL)) :
    let L := bitLen (evalTermPure env cL)
    1 ≤ evalTermPure env (counterTableCodeTerm cL ctTabC) ∧
    bitLen (evalTermPure env (counterTableCodeTerm cL ctTabC) / 2) = (L + 1) * L ∧
    decodeWordRSUV (evalTermPure env (counterTableCodeTerm cL ctTabC)) = counterTableWord L := by
  intro L
  dsimp only [counterTableCodeTerm]
  rw [evalTermPure_packSigma0bTerm env ctTabC _ rfl]
  refine ⟨encodeStrNat_pos _ _, (bitLen_half_encodeStrNat _ _).trans hTab, ?_⟩
  unfold decodeWordRSUV counterTableWord
  rw [bitLen_half_encodeStrNat, hTab]
  refine tab_congr ((L + 1) * L) _ _ fun idx hidx => ?_
  rw [testBit_encodeStrNat_lt _ hidx]
  have hL_pos : 0 < L := by
    cases hL : L with
    | zero => exfalso; have h0 : idx < (0 + 1) * 0 := hL ▸ hidx; exact Nat.not_lt_zero _ h0
    | succ m => exact Nat.succ_pos m
  have hq_le_L : idx / L ≤ L := by
    rcases Nat.lt_or_ge (idx / L) (L + 1) with hlt | hge
    · exact Nat.lt_succ_iff.mp hlt
    · exfalso
      have hm : (L + 1) * L ≤ (idx / L) * L := Nat.mul_le_mul_right L hge
      have hdiv : L * (idx / L) + idx % L = idx := Nat.div_add_mod idx L
      rw [Nat.mul_comm] at hdiv
      exact Nat.not_lt_of_ge (Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdiv))) hidx
  have hr_lt_L : idx % L < L := Nat.mod_lt idx hL_pos
  apply Bool.eq_iff_iff.mpr
  rw [evalSigma0b_iff_sat (consEnv idx env) rfl]
  dsimp only [Sat]
  simp only [evalTermPure_bitLenTerm, evalTermPure_rename_succ]
  constructor
  · rintro ⟨r, hrL, j, _, hjlt, hrc, htb⟩
    let env3 := consEnv j (consEnv r (consEnv idx env))
    have hv0 : evalTermPure env3 (.var 0) = j := rfl
    have hv1 : evalTermPure env3 (.var 1) = r := rfl
    have hv2 : evalTermPure env3 (.var 2) = idx := rfl
    have h1 : evalTermPure env3 oneTerm = 1 := rfl
    rw [evalTermPure_rsuvSuccTerm, hv0] at hjlt
    have hjL : j < L := hjlt
    have hcL1_ev : bitLen (evalTermPure env3 (((s1Term cL).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)) =
        L + 1 := by simp only [env3, evalTermPure_rename_succ]; exact bitLen_s1 _
    have hcL_ev : bitLen (evalTermPure env3 (((cL.rename Fin.succ).rename Fin.succ).rename Fin.succ)) = L := by
      simp only [env3, evalTermPure_rename_succ]; rfl
    rw [hv2, evalTermPure_rowColIdxTerm env3 _ _ _ _
      (by rw [hv1, hcL1_ev]; omega) (by rw [hv0, hcL_ev]; omega), hv1, hv0, hcL_ev] at hrc
    rw [h1, bitTestTerm_eq_one_iff_testBit, hv1, hv0] at htb
    subst hrc
    obtain ⟨hd, hm⟩ := div_mod_row_col hjL
    rwa [hd, hm]
  · intro htb
    let r := idx / L; let j := idx % L
    refine ⟨r, hq_le_L, j, Nat.le_of_lt hr_lt_L, ?_, ?_, ?_⟩
    · rw [evalTermPure_rsuvSuccTerm]; exact hr_lt_L
    · let env3 := consEnv j (consEnv r (consEnv idx env))
      have hv0 : evalTermPure env3 (.var 0) = j := rfl
      have hv1 : evalTermPure env3 (.var 1) = r := rfl
      have hv2 : evalTermPure env3 (.var 2) = idx := rfl
      have hcL1_ev : bitLen (evalTermPure env3 (((s1Term cL).rename Fin.succ |>.rename Fin.succ).rename Fin.succ)) =
          L + 1 := by simp only [env3, evalTermPure_rename_succ]; exact bitLen_s1 _
      have hcL_ev : bitLen (evalTermPure env3 (((cL.rename Fin.succ).rename Fin.succ).rename Fin.succ)) = L := by
        simp only [env3, evalTermPure_rename_succ]; rfl
      rw [hv2, evalTermPure_rowColIdxTerm env3 _ _ _ _
        (by rw [hv1, hcL1_ev]; omega) (by rw [hv0, hcL_ev]; omega), hv1, hv0, hcL_ev]
      have hd := Nat.div_add_mod idx L; dsimp only [r, j]; rw [Nat.mul_comm] at hd; omega
    · let env3 := consEnv j (consEnv r (consEnv idx env))
      have hv0 : evalTermPure env3 (.var 0) = j := rfl
      have hv1 : evalTermPure env3 (.var 1) = r := rfl
      have h1 : evalTermPure env3 oneTerm = 1 := rfl
      rw [h1, bitTestTerm_eq_one_iff_testBit, hv1, hv0]; exact htb

/-- Collapse `bindNumToBinForm yVar Z C Xnew nBase body` in `FullS12ProofAx S12RsuvAx`. -/
theorem s12_bindNumToBinForm_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (B : RSUVBind ctx)
    (yVar Z C Xnew nBase : Nat) (body : SOForm)
    (hy : yVar < nBase) (hZC : Z ≠ C) (hZX : Z ≠ Xnew) (hCX : C ≠ Xnew)
    (hy_le : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      B.toNumEnv env yVar ≤ (B.toStrEnv env Z).length + 1) :
    let tL := NumTerm.add (.len Z) .one
    let cL := rsuvCarrier B tL
    let ctTabC := rsuvCarrier B (.mul (.add tL .one) tL)
    let u_C := counterTableCodeTerm cL ctTabC
    let u_X := padBinCodeTerm cL (bitLenTerm (B.numC yVar))
    S12Iff Γ₀ (rsuvToSingle B (bindNumToBinForm yVar Z C Xnew nBase body))
      (rsuvToSingle (setStrBind (setStrBind B C u_C) Xnew u_X) body) := by
  intro tL cL ctTabC u_C u_X
  dsimp only [bindNumToBinForm]
  have hStepC := s12_exStr_s0_iff hΓ₀ B C (.mul (.add tL .one) tL) (isCounterTableForm C Z nBase)
    (.exStr Xnew tL (.and (.s0 (.bAll nBase tL
      (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) tL) (.var nBase)) C)))) body)) u_C
    (fun env _ => by
      let L := (B.toStrEnv env Z).length + 1
      have hcL_len : bitLen (evalTermPure env cL) = L := bitLen_eval_rsuvCarrier B env tL
      have hTab_len : bitLen (evalTermPure env ctTabC) = (L + 1) * L :=
        bitLen_eval_rsuvCarrier B env (.mul (.add tL .one) tL)
      obtain ⟨hpos, hlen, hdec⟩ := decodeWordRSUV_eval_counterTableCodeTerm env cL ctTabC
        (by rw [hTab_len, hcL_len])
      rw [hcL_len] at hlen hdec
      obtain ⟨_, hsat, huniq⟩ := counterTableWord_spec (B.toNumEnv env) (B.toStrEnv env) C Z nBase hZC
      refine ⟨hpos, hlen, by rwa [hdec], fun w hw hsat_w => ?_⟩
      rw [hdec]; dsimp only [counterTableWord]
      have hbits := huniq w hw hsat_w
      rw [← tab_lookup_self w, hw]; refine tab_congr ((L + 1) * L) _ _ fun idx hidx => ?_
      have hL_pos : 0 < L := by
        cases hL : L with
        | zero => exfalso; have h0 : idx < (0 + 1) * 0 := hL ▸ hidx; exact Nat.not_lt_zero _ h0
        | succ m => exact Nat.succ_pos m
      have hq_le : idx / L ≤ L := by
        rcases Nat.lt_or_ge (idx / L) (L + 1) with hlt | hge
        · exact Nat.lt_succ_iff.mp hlt
        · exfalso
          have hm : (L + 1) * L ≤ (idx / L) * L := Nat.mul_le_mul_right L hge
          have hdiv : L * (idx / L) + idx % L = idx := Nat.div_add_mod idx L
          rw [Nat.mul_comm] at hdiv
          exact Nat.not_lt_of_ge (Nat.le_trans hm (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hdiv))) hidx
      have hdiv_eq : (idx / L) * L + idx % L = idx := by
        have h := Nat.div_add_mod idx L; rw [Nat.mul_comm] at h; exact h
      rw [← hdiv_eq, hbits (idx / L) hq_le (idx % L) (Nat.mod_lt idx hL_pos), hdiv_eq])
  let B₁ := setStrBind B C u_C
  have hStepX := s12_exStr_s0_iff hΓ₀ B₁ Xnew tL
    (.bAll nBase tL (.iff (.mem (.var nBase) Xnew) (.mem (.add (.mul (.var yVar) tL) (.var nBase)) C))) body u_X
    (fun env hall => by
      let L := (B.toStrEnv env Z).length + 1
      let y := B.toNumEnv env yVar
      have hyL : y ≤ L := hy_le env hall
      have hcL_len : bitLen (evalTermPure env cL) = L := bitLen_eval_rsuvCarrier B env tL
      have hTab_len : bitLen (evalTermPure env ctTabC) = (L + 1) * L :=
        bitLen_eval_rsuvCarrier B env (.mul (.add tL .one) tL)
      obtain ⟨_, _, hdecC⟩ := decodeWordRSUV_eval_counterTableCodeTerm env cL ctTabC (by rw [hTab_len, hcL_len])
      rw [hcL_len] at hdecC
      have hB₁_Z : (B₁.toStrEnv env Z).length + 1 = L := by
        rw [(setStrBind_envs B C u_C env).2, updateEnv_ne _ _ hZC]
      have hB₁_C : B₁.toStrEnv env C = counterTableWord L := by
        rw [(setStrBind_envs B C u_C env).2, updateEnv_same]; exact hdecC
      have hposX := evalTermPure_padBinCodeTerm_pos env cL (bitLenTerm (B.numC yVar))
      have hlenX : bitLen (evalTermPure env u_X / 2) = tL.eval (B₁.toNumEnv env) (B₁.toStrEnv env) := by
        dsimp only [u_X]; rw [bitLen_half_eval_padBinCodeTerm, hcL_len]; exact hB₁_Z.symm
      have hdecX : decodeWordRSUV (evalTermPure env u_X) = padBinWord L y := by
        dsimp only [u_X]; rw [decodeWordRSUV_eval_padBinCodeTerm, hcL_len, evalTermPure_bitLenTerm]; rfl
      have hy_ne : yVar ≠ nBase := Nat.ne_of_lt hy
      have hB₁_y : B₁.toNumEnv env yVar = y := rfl
      refine ⟨hposX, hlenX, ?_, fun w hw hcp => ?_⟩
      · rw [hdecX]
        simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, tL, updateEnv_ne _ _ hZX, updateEnv_ne _ _ hCX,
          updateEnv_ne _ _ hy_ne, updateEnv_same, hB₁_Z, hB₁_C, hB₁_y]
        intro j hj
        have hlt_rc : y * L + j < (L + 1) * L := row_col_lt hyL hj
        obtain ⟨hd, hm⟩ := div_mod_row_col (r := y) hj
        dsimp only [padBinWord, counterTableWord]
        rw [lookup_tab, decide_eq_true hj, Bool.true_and,
          lookup_tab, decide_eq_true hlt_rc, Bool.true_and, hd, hm]
      · rw [hdecX]
        simp only [satSigmaB0, List.all_eq_true, List.mem_range, satSigmaB0_iff, beq_iff_eq,
          NumTerm.eval, NumTerm.evalLen, tL, updateEnv_ne _ _ hZX, updateEnv_ne _ _ hCX,
          updateEnv_ne _ _ hy_ne, updateEnv_same, hB₁_Z, hB₁_C, hB₁_y] at hcp hw
        rw [← tab_lookup_self w, hw]; refine tab_congr L _ _ fun j hj => ?_
        rw [hcp j hj]
        have hlt_rc : y * L + j < (L + 1) * L := row_col_lt hyL hj
        obtain ⟨hd, hm⟩ := div_mod_row_col (r := y) hj
        dsimp only [counterTableWord]
        rw [lookup_tab, decide_eq_true hlt_rc, Bool.true_and, hd, hm])
  exact S12Iff.trans hStepC hStepX

private theorem bussForm_substOne_var0_rename {ctx : Nat} (A : BussForm (ctx + 1)) :
    (A.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = A := by
  rw [bussForm_subst_rename]
  exact (congrArg (fun σ => A.subst σ) (funext fun j => by cases j using Fin.cases <;> rfl)).trans
    (bussForm_subst_var A)

private theorem succCarrier_lt_to_le {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (cB t_sub : PV1Term false ctx)
    (hcB : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalTermPure env cB) = bitLen (evalTermPure env t_sub) + 1) :
    FullS12ProofAx S12RsuvAx
      (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
      [.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ))] :=
  s12Rsuv_s0_1 (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · rfl
      · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
    rfl fun ρ' hall => by
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
      rwa [hr, evalSigma0b_rename] at hm
    have hlt := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
    rw [hr, Sat, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ,
      hcB env hΓ_ev] at hlt
    rw [hr, evalSigma0b, decide_eq_true_eq, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
    exact Nat.le_of_lt_succ hlt

private theorem succCarrier_le_to_lt {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (cB t_sub : PV1Term false ctx)
    (hcB : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalTermPure env cB) = bitLen (evalTermPure env t_sub) + 1) :
    FullS12ProofAx S12RsuvAx
      (.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
      [.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ))] :=
  s12Rsuv_s0_1 (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · rfl
      · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
    rfl fun ρ' hall => by
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
      rwa [hr, evalSigma0b_rename] at hm
    have hle := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
    rw [hr, Sat, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hle
    rw [hr, evalSigma0b, decide_eq_true_eq, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm,
      evalTermPure_rename_succ, hcB env hΓ_ev]
    exact Nat.succ_le_succ hle

private theorem succCarrier_le_to_le {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (cB t_sub : PV1Term false ctx)
    (hcB : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalTermPure env cB) = bitLen (evalTermPure env t_sub) + 1) :
    FullS12ProofAx S12RsuvAx
      (.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
      [.le (.var 0) (bitLenTerm (cB.rename Fin.succ))] :=
  s12Rsuv_s0_1 (fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · rfl
      · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ)
    rfl fun ρ' hall => by
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
      rwa [hr, evalSigma0b_rename] at hm
    have hle := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
    rw [hr, Sat, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hle
    rw [hr, evalSigma0b, decide_eq_true_eq, evalTermPure_bitLenTerm,
      evalTermPure_rename_succ, hcB env hΓ_ev]
    exact Nat.le_succ_of_le hle

private theorem list_swap2 {α : Type*} {a b : α} {Γ : List α} :
    ∀ g ∈ b :: a :: Γ, g ∈ a :: b :: Γ := fun g mg => by
  rcases List.mem_cons.mp mg with rfl | m1
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.mp m1 with rfl | m2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)

private theorem list_dup_pair {α : Type*} {a : α} : ∀ x, x ∈ [a, a] → x ∈ [a] :=
  fun _ md => (List.mem_cons.mp md).elim (fun e => e ▸ List.mem_cons_self)
    (fun m' => (List.mem_cons.mp m').elim (fun e => e ▸ List.mem_cons_self)
      (fun m'' => False.elim (List.not_mem_nil m'')))

private theorem s12_exSharp_succCarrier_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (cB t_sub : PV1Term false ctx) (F A : BussForm (ctx + 1))
    (hcB : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalTermPure env cB) = bitLen (evalTermPure env t_sub) + 1)
    (hFA : S12Iff (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) F A) :
    S12Iff Γ₀ (.exSharp cB (.conj (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ))) F))
      (.exSharp t_sub A) := by
  let G_lt : BussForm (ctx + 1) := .le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ))
  constructor
  · refine .exSharpL (.weaken list_swap2 (fun _ m => m) (.conjL ?_))
    have hbd : FullS12ProofAx S12RsuvAx
        (G_lt :: F :: .le (.var 0) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
        [.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)),
         (BussForm.exSharp t_sub A).rename Fin.succ] :=
      fullS12_wknR1 (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')))
        (fun _ m => m) (succCarrier_lt_to_le hΓ₀ cB t_sub hcB))
    have hbody : FullS12ProofAx S12RsuvAx
        (G_lt :: F :: .le (.var 0) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
        [(A.rename (liftRen Fin.succ)).subst (substOne (.var 0)),
         (BussForm.exSharp t_sub A).rename Fin.succ] := by
      rw [bussForm_substOne_var0_rename]
      exact fullS12_wknR1 (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)))
        (fun _ m => m) hFA.1)
    exact .weaken (fun _ m => m) list_dup_pair (FullS12ProofAx.exSharpR (.var 0) hbd hbody)
  · refine .exSharpL ?_
    have hG_pf := succCarrier_le_to_lt hΓ₀ cB t_sub hcB
    have wknA : ∀ {X : BussForm (ctx + 1)},
        ∀ g ∈ X :: Γ₀.map (·.rename Fin.succ), g ∈ X :: A :: Γ₀.map (·.rename Fin.succ) := fun g mg => by
      rcases List.mem_cons.mp mg with rfl | m'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')
    have hbd : FullS12ProofAx S12RsuvAx
        (.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)) :: A :: Γ₀.map (·.rename Fin.succ))
        [.le (.var 0) (bitLenTerm (cB.rename Fin.succ)),
         (BussForm.exSharp cB (.conj G_lt F)).rename Fin.succ] :=
      fullS12_wknR1 (.weaken wknA (fun _ m => m) (succCarrier_le_to_le hΓ₀ cB t_sub hcB))
    have hF_pf : FullS12ProofAx S12RsuvAx
        (.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)) :: A :: Γ₀.map (·.rename Fin.succ)) [F] :=
      fullS12_cut1L G_lt (.weaken wknA (fun _ m => m) hG_pf)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)))
          (fun _ m => m) hFA.2)
    have hbody : FullS12ProofAx S12RsuvAx
        (.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)) :: A :: Γ₀.map (·.rename Fin.succ))
        [((BussForm.conj G_lt F).rename (liftRen Fin.succ)).subst (substOne (.var 0)),
         (BussForm.exSharp cB (.conj G_lt F)).rename Fin.succ] := by
      rw [bussForm_substOne_var0_rename]
      exact fullS12_wknR1 (.conjR (.weaken wknA (fun _ m => m) hG_pf) hF_pf)
    exact .weaken (fun _ m => m) list_dup_pair (FullS12ProofAx.exSharpR (.var 0) hbd hbody)

private theorem s12_allSharp_succCarrier_iff {ctx : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (cB t_sub : PV1Term false ctx) (F A : BussForm (ctx + 1))
    (hcB : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalTermPure env cB) = bitLen (evalTermPure env t_sub) + 1)
    (hFA : S12Iff (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)) F A) :
    S12Iff Γ₀ (.allSharp cB (.impl (.le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ))) F))
      (.allSharp t_sub A) := by
  let G_lt : BussForm (ctx + 1) := .le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ))
  constructor
  · refine .allSharpR (.weaken list_swap2 (fun _ m => m) ?_)
    have hbd : FullS12ProofAx S12RsuvAx
        (.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
        [.le (.var 0) (bitLenTerm (cB.rename Fin.succ)), A] :=
      fullS12_wknR1 (succCarrier_le_to_le hΓ₀ cB t_sub hcB)
    have hG_pf := succCarrier_le_to_lt hΓ₀ cB t_sub hcB
    refine FullS12ProofAx.allSharpL (.var 0) hbd ?_
    rw [bussForm_substOne_var0_rename]
    exact .implL (fullS12_wknR1 hG_pf)
      (fullS12_cut1L G_lt (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) hG_pf)
        (.weaken (fun g mg => by
            rcases List.mem_cons.mp mg with rfl | m1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)))
          (fun _ m => m) hFA.1))
  · refine .allSharpR (.implR (.weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp m2 with rfl | m3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m3)))
      (fun _ m => m) ?_))
    have hbd : FullS12ProofAx S12RsuvAx
        (G_lt :: .le (.var 0) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ))
        [.le (.var 0) (bitLenTerm (t_sub.rename Fin.succ)), F] :=
      fullS12_wknR1 (.weaken (fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')) (fun _ m => m)
        (succCarrier_lt_to_le hΓ₀ cB t_sub hcB))
    refine FullS12ProofAx.allSharpL (.var 0) hbd ?_
    rw [bussForm_substOne_var0_rename]
    exact .weaken (fun g mg => by
        rcases List.mem_cons.mp mg with rfl | m1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2)))
      (fun _ m => m) hFA.2

private theorem padBinTermBound_spec {ctx c : Nat} {Γ₀ : List (BussForm ctx)}
    (B : RSUVBind ctx) (t : PV1Term false c) (sMap : Fin c → Nat) (sBase : Nat)
    (σ_B : Fin c → PV1Term false ctx)
    (hinv : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      ∀ i : Fin c, binWordToNat (B.toStrEnv env (sMap i)) = evalTermPure env (σ_B i))
    (env : Fin ctx → Nat) (hall : ∀ g ∈ Γ₀, evalSigma0b env g = true) :
    let u_Zt := padBinCodeTerm (rsuvCarrier B (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)))
      (.app t.toFunc (fun i => stripSentinelTerm (B.strC (sMap i))))
    let B₁ := setStrBind B sBase u_Zt
    binWordToNat (B₁.toStrEnv env sBase) = evalTermPure env (t.subst σ_B) ∧
    bitLen (evalTermPure env (t.subst σ_B)) ≤ (B₁.toStrEnv env sBase).length := by
  intro u_Zt B₁
  have hval_eq : evalTermPure env (.app t.toFunc (fun i => stripSentinelTerm (B.strC (sMap i)))) =
      evalTermPure env (t.subst σ_B) := by
    rw [evalTermPure_subst_eq, ← evalPV1Pure_termToFunc _ t]
    exact congrArg (evalPV1Pure t.toFunc) (funext fun i =>
      (evalTermPure_stripSentinelTerm_any env _).trans (hinv env hall i))
  have hLt_ge : bitLen (evalTermPure env (t.subst σ_B)) ≤
      bitLen (evalTermPure env (rsuvCarrier B (polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)))) := by
    rw [bitLen_eval_rsuvCarrier, eval_polyBoundNumTerm, ← hval_eq]
    have hfn : (fun j => evalTerm defaultOracleFamily env (stripSentinelTerm (B.strC (sMap j)))) =
        (fun j => binWordToNat (B.toStrEnv env (sMap j))) :=
      funext fun j => evalTermPure_stripSentinelTerm_any env _
    change bitLen (evalPV1Pure t.toFunc
      (fun j => evalTerm defaultOracleFamily env (stripSentinelTerm (B.strC (sMap j))))) ≤ _
    rw [hfn]
    exact Nat.le_trans (pv1_rel_poly_bitLen defaultOracleFamily t.toFunc _)
      ((lenPoly t.toFunc).eval_mono (maxBitLen_le_sumInputLens sMap _ _))
  rw [(setStrBind_envs B sBase u_Zt env).2, updateEnv_same]
  dsimp only [u_Zt]; rw [decodeWordRSUV_eval_padBinCodeTerm, hval_eq, length_padBinWord]
  exact ⟨binWordToNat_padBinWord hLt_ge, hLt_ge⟩

private theorem s12_rsuvAtomAux_iff {ctx c : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (B : RSUVBind ctx)
    (pol isLe : Bool) (t₁ t₂ : PV1Term false c) (sMap : Fin c → Nat) (nBase sBase : Nat)
    (σ_B : Fin c → PV1Term false ctx)
    (hpos : 0 < nBase) (hsMap : ∀ i : Fin c, sMap i < sBase)
    (hinv : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      ∀ i : Fin c, binWordToNat (B.toStrEnv env (sMap i)) = evalTermPure env (σ_B i)) :
    let baseAtom : BussForm ctx :=
      if isLe then .le (t₁.subst σ_B) (t₂.subst σ_B) else .eq (t₁.subst σ_B) (t₂.subst σ_B)
    S12Iff Γ₀ (rsuvToSingle B (rsuvAtomAux pol isLe t₁ t₂ sMap nBase sBase))
      (if pol then baseAtom else .neg baseAtom) := by
  intro baseAtom
  dsimp only [rsuvAtomAux]
  let atomSO := if isLe then binLeForm sBase (sBase + 1) nBase else binEqForm sBase (sBase + 1) nBase
  have h1 := s12_bindPV1Term_iff hΓ₀ B t₁ sMap sBase nBase (sBase + 2)
    (bindPV1Term t₂ sMap (sBase + 1) nBase (sBase + 2) (.s0 (if pol then atomSO else .neg atomSO)))
    hpos hsMap (by omega)
  let B₁ := setStrBind B sBase
    (padBinCodeTerm (rsuvCarrier B (polyBoundNumTerm (lenPoly t₁.toFunc) (sumInputLens sMap)))
      (.app t₁.toFunc (fun i => stripSentinelTerm (B.strC (sMap i)))))
  have h2 := s12_bindPV1Term_iff hΓ₀ B₁ t₂ sMap (sBase + 1) nBase (sBase + 2)
    (.s0 (if pol then atomSO else .neg atomSO)) hpos (fun i => by have := hsMap i; omega) (by omega)
  let B₂ := setStrBind B₁ (sBase + 1)
    (padBinCodeTerm (rsuvCarrier B₁ (polyBoundNumTerm (lenPoly t₂.toFunc) (sumInputLens sMap)))
      (.app t₂.toFunc (fun i => stripSentinelTerm (B₁.strC (sMap i)))))
  have h12 : S12Iff Γ₀ (rsuvToSingle B (rsuvAtomAux pol isLe t₁ t₂ sMap nBase sBase))
      (rsuvToSingle0 B₂ (if pol then atomSO else .neg atomSO)) := S12Iff.trans h1 h2
  refine S12Iff.trans h12 (S12Iff.ofSigma0b hΓ₀ (isSigma0b_rsuvToSingle0 B₂ _)
    (by cases pol <;> cases isLe <;> rfl) fun env hall => ?_)
  have hatom : SOSat (B.toNumEnv env) (B.toStrEnv env) (rsuvAtomAux pol isLe t₁ t₂ sMap nBase sBase) ↔
      (if isLe then decide (evalTermPure (fun i => binWordToNat (B.toStrEnv env (sMap i))) t₁ ≤
          evalTermPure (fun i => binWordToNat (B.toStrEnv env (sMap i))) t₂)
       else decide (evalTermPure (fun i => binWordToNat (B.toStrEnv env (sMap i))) t₁ =
          evalTermPure (fun i => binWordToNat (B.toStrEnv env (sMap i))) t₂)) = pol :=
    rsuvAtomAux_eval_iff pol isLe t₁ t₂ sMap nBase sBase (B.toNumEnv env) (B.toStrEnv env) hpos hsMap
  rw [← h12.sat_iff hΓ₀ env hall, rsuvToSingle_sat_iff, hatom]
  have henv_eq : (fun i => binWordToNat (B.toStrEnv env (sMap i))) = (fun i => evalTermPure env (σ_B i)) :=
    funext (hinv env hall)
  rw [henv_eq, ← evalTermPure_subst_eq env σ_B t₁, ← evalTermPure_subst_eq env σ_B t₂]
  dsimp only [baseAtom]
  cases isLe <;> cases pol <;>
    simp only [↓reduceIte, Bool.false_eq_true, Sat, decide_eq_true_eq, decide_eq_false_iff_not]

private theorem s12_rsuvQuantSharpAux_iff {ctx c : Nat} {Γ₀ : List (BussForm ctx)}
    (hΓ₀ : ∀ g ∈ Γ₀, IsSigma0b g = true) (B : RSUVBind ctx)
    (useEx : Bool) (t : PV1Term false c) (sMap : Fin c → Nat) (nBase sBase : Nat)
    (body : SOForm) (A : BussForm (ctx + 1)) (σ_B : Fin c → PV1Term false ctx)
    (hsMap : ∀ i : Fin c, sMap i < sBase)
    (hinv : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      ∀ i : Fin c, binWordToNat (B.toStrEnv env (sMap i)) = evalTermPure env (σ_B i))
    (hbody : ∀ {Γ' : List (BussForm (ctx + 1))}, (∀ g ∈ Γ', IsSigma0b g = true) →
      ∀ (B' : RSUVBind (ctx + 1)),
      (∀ ρ' : Fin (ctx + 1) → Nat, (∀ g ∈ Γ', evalSigma0b ρ' g = true) →
        ∀ k : Fin (c + 1), binWordToNat (B'.toStrEnv ρ' (Fin.cases (sBase + 2) sMap k)) =
          evalTermPure ρ' (liftSubst σ_B k)) →
      S12Iff Γ' (rsuvToSingle B' body) A) :
    S12Iff Γ₀ (rsuvToSingle B (rsuvQuantSharpAux useEx t sMap nBase sBase body))
      (if useEx then .exSharp (t.subst σ_B) A else .allSharp (t.subst σ_B) A) := by
  dsimp only [rsuvQuantSharpAux]
  let inner := bindNumToBinForm (nBase + 1) sBase (sBase + 1) (sBase + 2) (nBase + 2) body
  let qForm := if useEx then SOForm.bEx (nBase + 1) (.add (.var nBase) .one) inner
               else SOForm.bAll (nBase + 1) (.add (.var nBase) .one) inner
  have h1 := s12_bindPV1Term_iff hΓ₀ B t sMap sBase (nBase + 2) (sBase + 3)
    (.bEx nBase (.add (.len sBase) .one) (.and (.s0 (isBinBitLenForm sBase (.var nBase) (nBase + 2))) qForm))
    (by omega) hsMap (by omega)
  let tLt := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
  let u_Zt := padBinCodeTerm (rsuvCarrier B tLt) (.app t.toFunc (fun i => stripSentinelTerm (B.strC (sMap i))))
  let B₁ := setStrBind B sBase u_Zt
  let t_sub := t.subst σ_B
  have hB₁_Zt := padBinTermBound_spec B t sMap sBase σ_B hinv
  have h2 := s12_bEx_s0_iff hΓ₀ B₁ nBase (.add (.len sBase) .one)
    (isBinBitLenForm sBase (.var nBase) (nBase + 2)) qForm (bitLenTerm t_sub)
    (fun env hall => by
      obtain ⟨hZt_val, hZt_len⟩ := hB₁_Zt env hall
      rw [evalTermPure_bitLenTerm]; dsimp only [NumTerm.eval, NumTerm.evalLen]
      refine ⟨Nat.lt_succ_of_le hZt_len, ?_, fun y _ hy => ?_⟩
      · rw [sat_isBinBitLenForm _ _ sBase (.var nBase) (nBase + 2) (by dsimp [NumTerm.maxVar]; omega),
          decide_eq_true_eq, hZt_val]
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, t_sub]
      · rw [sat_isBinBitLenForm _ _ sBase (.var nBase) (nBase + 2) (by dsimp [NumTerm.maxVar]; omega),
          decide_eq_true_eq, hZt_val] at hy
        simpa only [NumTerm.eval, NumTerm.evalLen, updateEnv_same, t_sub] using hy)
  let B₂ := setNumBind B₁ nBase (shlCarrierTerm (rsuvCarrier B₁ (.add (.len sBase) .one)) (bitLenTerm t_sub))
  have hB₂_vK : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      B₂.toNumEnv env nBase = bitLen (evalTermPure env t_sub) := fun env hall => by
    obtain ⟨_, hZt_len⟩ := hB₁_Zt env hall
    rw [(setNumBind_envs B₁ nBase _ env).1, updateEnv_same, bitLen_evalTermPure_shlCarrierTerm,
      bitLen_eval_rsuvCarrier, evalTermPure_bitLenTerm]
    dsimp only [NumTerm.eval, NumTerm.evalLen]
    exact Nat.min_eq_left (Nat.le_trans hZt_len (Nat.le_succ _))
  -- Step 3: Collapse `inner` under `B₃ := B₂.pushNum (nBase + 1) cB`
  let cB := rsuvCarrier B₂ (.add (.var nBase) .one)
  have hcB_len : ∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
      bitLen (evalTermPure env cB) = bitLen (evalTermPure env t_sub) + 1 := fun env hall => by
    dsimp only [cB]; rw [bitLen_eval_rsuvCarrier]; dsimp only [NumTerm.eval, NumTerm.evalLen]
    rw [hB₂_vK env hall]
  let B₃ := B₂.pushNum (nBase + 1) cB
  let Γ_sh : List (BussForm (ctx + 1)) :=
    .le (rsuvSuccTerm (.var 0)) (bitLenTerm (cB.rename Fin.succ)) :: Γ₀.map (·.rename Fin.succ)
  have hΓ_sh : ∀ g ∈ Γ_sh, IsSigma0b g = true := fun g mg => by
    rcases List.mem_cons.mp mg with rfl | m'
    · rfl
    · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
  have h3_inner : S12Iff Γ_sh (rsuvToSingle B₃ inner) A := by
    have hbin := s12_bindNumToBinForm_iff hΓ_sh B₃ (nBase + 1) sBase (sBase + 1) (sBase + 2) (nBase + 2) body
      (by omega) (by omega) (by omega) (by omega)
      (fun ρ' hall => by
        let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
        have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
        have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
          have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
          rwa [hr, evalSigma0b_rename] at hm
        have hlt := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
        rw [hr, Sat, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hlt
        have hy_cb : y ≤ bitLen (evalTermPure env cB) := Nat.le_of_lt hlt
        rw [hcB_len env hΓ_ev] at hlt
        rw [hr, (B₂.pushNum_envs env (nBase + 1) y cB hy_cb).1,
          (B₂.pushNum_envs env (nBase + 1) y cB hy_cb).2, updateEnv_same, (setNumBind_envs B₁ nBase _ env).2]
        exact Nat.le_trans (Nat.le_of_lt_succ hlt) (Nat.le_succ_of_le (hB₁_Zt env hΓ_ev).2))
    refine S12Iff.trans hbin (hbody hΓ_sh _ fun ρ' hall k => ?_)
    let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
    have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
    have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
      have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
      rwa [hr, evalSigma0b_rename] at hm
    have hlt := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
    rw [hr, Sat, evalTermPure_rsuvSuccTerm, evalTermPure_bitLenTerm, evalTermPure_rename_succ] at hlt
    have hy_cb : y ≤ bitLen (evalTermPure env cB) := Nat.le_of_lt hlt
    rw [hcB_len env hΓ_ev] at hlt
    cases k using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, liftSubst]
        rw [(setStrBind_envs _ (sBase + 2) _ ρ').2, updateEnv_same, decodeWordRSUV_eval_padBinCodeTerm,
          bitLen_eval_rsuvCarrier, evalTermPure_bitLenTerm]
        change binWordToNat (padBinWord ((B₃.toStrEnv ρ' sBase).length + 1) (B₃.toNumEnv ρ' (nBase + 1))) = _
        have hy_ev : B₃.toNumEnv ρ' (nBase + 1) = y := by
          rw [hr, (B₂.pushNum_envs env (nBase + 1) y cB hy_cb).1, updateEnv_same]
        have hs_len : y ≤ (B₃.toStrEnv ρ' sBase).length + 1 := by
          rw [hr, (B₂.pushNum_envs env (nBase + 1) y cB hy_cb).2, (setNumBind_envs B₁ nBase _ env).2]
          exact Nat.le_trans (Nat.le_of_lt_succ hlt) (Nat.le_succ_of_le (hB₁_Zt env hΓ_ev).2)
        rw [hy_ev, binWordToNat_padBinWord (Nat.le_trans (bitLen_le_self y) hs_len), hr]; rfl
    | succ i =>
        simp only [Fin.cases_succ, liftSubst]
        rw [(setStrBind_envs _ (sBase + 2) _ ρ').2, updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)),
          (setStrBind_envs _ (sBase + 1) _ ρ').2, updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)),
          hr, (B₂.pushNum_envs env (nBase + 1) y cB hy_cb).2, (setNumBind_envs B₁ nBase _ env).2,
          (setStrBind_envs B sBase u_Zt env).2, updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i)),
          evalTermPure_rename_succ]
        exact hinv env hΓ_ev i
  cases useEx with
  | true =>
      simp only [qForm, ↓reduceIte] at h1 h2 ⊢
      exact S12Iff.trans h1 (S12Iff.trans h2 (s12_exSharp_succCarrier_iff hΓ₀ cB t_sub _ A hcB_len h3_inner))
  | false =>
      simp only [qForm, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact S12Iff.trans h1 (S12Iff.trans h2 (s12_allSharp_succCarrier_iff hΓ₀ cB t_sub _ A hcB_len h3_inner))

private theorem isSigma0b_pol_subst {c ctx : Nat} {φ : BussForm c} (hφ : IsSigma0b φ = true)
    (pol : Bool) (σ : Fin c → PV1Term false ctx) :
    IsSigma0b (if pol then φ.subst σ else .neg (φ.subst σ)) = true := by
  cases pol <;> simp [IsSigma0b, isSigma0b_subst, hφ]

/-- **Sharply Bounded `rsuvBussAux` Collapse in `S¹₂` (`s12_rsuvBussAux_sigma0b_iff`):**
Every `Σ₀ᵇ` formula `φ` (`IsSigma0b φ = true`) at polarity `pol` collapses in `FullS12ProofAx S12RsuvAx`
to `φ.subst σ_B` (`pol = true`) or `.neg (φ.subst σ_B)` (`pol = false`). -/
theorem s12_rsuvBussAux_sigma0b_iff {c : Nat} (φ : BussForm c) (hφ : IsSigma0b φ = true) :
    ∀ {ctx : Nat} {Γ₀ : List (BussForm ctx)} (_ : ∀ g ∈ Γ₀, IsSigma0b g = true)
      (B : RSUVBind ctx) (pol : Bool) (sMap : Fin c → Nat) (nBase sBase : Nat)
      (σ_B : Fin c → PV1Term false ctx),
      0 < nBase → (∀ i : Fin c, sMap i < sBase) →
      (∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
        ∀ i : Fin c, binWordToNat (B.toStrEnv env (sMap i)) = evalTermPure env (σ_B i)) →
      S12Iff Γ₀ (rsuvToSingle B (rsuvBussAux pol sMap nBase sBase φ))
        (if pol then φ.subst σ_B else .neg (φ.subst σ_B)) := by
  induction φ with
  | bot | top =>
      intro ctx Γ₀ hΓ₀ B pol _ _ _ _ _ _ _
      exact S12Iff.ofSigma0b hΓ₀ (isSigma0b_rsuvToSingle0 B _) (by cases pol <;> rfl) fun env _ => by
        cases pol <;> simp [rsuvBussAux, rsuvToSingle_sat_iff, SOSat, satSigmaB0, BussForm.subst, Sat]
  | eq t₁ t₂ =>
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      exact s12_rsuvAtomAux_iff hΓ₀ B pol false t₁ t₂ sMap nBase sBase σ_B hpos hsMap hinv
  | le t₁ t₂ =>
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      exact s12_rsuvAtomAux_iff hΓ₀ B pol true t₁ t₂ sMap nBase sBase σ_B hpos hsMap hinv
  | neg ψ ih =>
      dsimp only [IsSigma0b] at hφ
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      refine S12Iff.trans (ih hφ hΓ₀ B (!pol) sMap nBase sBase σ_B hpos hsMap hinv)
        (S12Iff.ofSigma0b hΓ₀ (isSigma0b_pol_subst hφ (!pol) σ_B)
          (isSigma0b_pol_subst (φ := .neg ψ) hφ pol σ_B) fun env _ => ?_)
      cases pol <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, BussForm.subst,
        ← evalBussForm_iff_sat, evalBussForm]
      cases evalBussForm env (ψ.subst σ_B) <;> decide
  | conj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma0b, Bool.and_eq_true] at hφ
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      have h1 := ih1 hφ.1 hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      have h2 := ih2 hφ.2 hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      cases pol with
      | true => exact S12Iff.conj h1 h2
      | false =>
          refine S12Iff.trans (S12Iff.disj h1 h2) (S12Iff.ofSigma0b hΓ₀
            (by simp [IsSigma0b, isSigma0b_subst, hφ.1, hφ.2])
            (isSigma0b_pol_subst (by simp [IsSigma0b, hφ.1, hφ.2]) false σ_B) fun env _ => ?_)
          simp only [Bool.false_eq_true, ↓reduceIte, BussForm.subst, ← evalBussForm_iff_sat, evalBussForm]
          cases evalBussForm env (ψ₁.subst σ_B) <;> cases evalBussForm env (ψ₂.subst σ_B) <;> decide
  | disj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma0b, Bool.and_eq_true] at hφ
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      have h1 := ih1 hφ.1 hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      have h2 := ih2 hφ.2 hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      cases pol with
      | true => exact S12Iff.disj h1 h2
      | false =>
          refine S12Iff.trans (S12Iff.conj h1 h2) (S12Iff.ofSigma0b hΓ₀
            (by simp [IsSigma0b, isSigma0b_subst, hφ.1, hφ.2])
            (isSigma0b_pol_subst (by simp [IsSigma0b, hφ.1, hφ.2]) false σ_B) fun env _ => ?_)
          simp only [Bool.false_eq_true, ↓reduceIte, BussForm.subst, ← evalBussForm_iff_sat, evalBussForm]
          cases evalBussForm env (ψ₁.subst σ_B) <;> cases evalBussForm env (ψ₂.subst σ_B) <;> decide
  | impl ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma0b, Bool.and_eq_true] at hφ
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      have h1 := ih1 hφ.1 hΓ₀ B (!pol) sMap nBase sBase σ_B hpos hsMap hinv
      have h2 := ih2 hφ.2 hΓ₀ B pol sMap nBase sBase σ_B hpos hsMap hinv
      cases pol with
      | true =>
          refine S12Iff.trans (S12Iff.disj h1 h2) (S12Iff.ofSigma0b hΓ₀
            (by simp [IsSigma0b, isSigma0b_subst, hφ.1, hφ.2])
            (isSigma0b_pol_subst (by simp [IsSigma0b, hφ.1, hφ.2]) true σ_B) fun env _ => ?_)
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, BussForm.subst,
            ← evalBussForm_iff_sat, evalBussForm]
      | false =>
          refine S12Iff.trans (S12Iff.conj h1 h2) (S12Iff.ofSigma0b hΓ₀
            (by simp [IsSigma0b, isSigma0b_subst, hφ.1, hφ.2])
            (isSigma0b_pol_subst (by simp [IsSigma0b, hφ.1, hφ.2]) false σ_B) fun env _ => ?_)
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, BussForm.subst,
            ← evalBussForm_iff_sat, evalBussForm]
          cases evalBussForm env (ψ₁.subst σ_B) <;> cases evalBussForm env (ψ₂.subst σ_B) <;> decide
  | @exSharp c' t ψ ih =>
      dsimp only [IsSigma0b] at hφ
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B _ hsMap hinv
      have hsh := s12_rsuvQuantSharpAux_iff hΓ₀ B pol t sMap nBase sBase _
        (if pol then ψ.subst (liftSubst σ_B) else .neg (ψ.subst (liftSubst σ_B))) σ_B hsMap hinv
        (fun hΓ' B' hinv' => ih hφ hΓ' B' pol (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3)
          (liftSubst σ_B) (by omega) (Fin.cases (by dsimp; omega) (fun i => by dsimp; have := hsMap i; omega)) hinv')
      cases pol with
      | true => exact hsh
      | false =>
          refine S12Iff.trans hsh (S12Iff.ofSigma0b hΓ₀
            (by dsimp [IsSigma0b]; exact isSigma0b_pol_subst hφ false (liftSubst σ_B))
            (by dsimp [IsSigma0b, BussForm.subst]; rw [isSigma0b_subst]; exact hφ) fun env _ => ?_)
          simp only [Bool.false_eq_true, ↓reduceIte, BussForm.subst, ← evalBussForm_iff_sat, evalBussForm,
            List.all_eq_true, List.any_eq_false, List.mem_range, Bool.not_eq_true', Bool.not_eq_true]
  | @allSharp c' t ψ ih =>
      dsimp only [IsSigma0b] at hφ
      intro ctx Γ₀ hΓ₀ B pol sMap nBase sBase σ_B _ hsMap hinv
      have hsh := s12_rsuvQuantSharpAux_iff hΓ₀ B (!pol) t sMap nBase sBase _
        (if pol then ψ.subst (liftSubst σ_B) else .neg (ψ.subst (liftSubst σ_B))) σ_B hsMap hinv
        (fun hΓ' B' hinv' => ih hφ hΓ' B' pol (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3)
          (liftSubst σ_B) (by omega) (Fin.cases (by dsimp; omega) (fun i => by dsimp; have := hsMap i; omega)) hinv')
      cases pol with
      | true => exact hsh
      | false =>
          refine S12Iff.trans hsh (S12Iff.ofSigma0b hΓ₀
            (by dsimp [IsSigma0b]; exact isSigma0b_pol_subst hφ false (liftSubst σ_B))
            (by dsimp [IsSigma0b, BussForm.subst]; rw [isSigma0b_subst]; exact hφ) fun env _ => ?_)
          simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, BussForm.subst, ← evalBussForm_iff_sat,
            evalBussForm, List.any_eq_true, list_all_eq_false_iff, List.mem_range, Bool.not_eq_true']
  | exB _ _ => cases hφ
  | allB _ _ => cases hφ

private theorem s12_disj_neg_iff_impl {ctx : Nat} {Γ₀ : List (BussForm ctx)} (A B : BussForm ctx) :
    S12Iff Γ₀ (.disj (.neg A) B) (.impl A B) :=
  ⟨.disjL (.implR (.weaken list_swap2 (fun _ m => m) (.negL (.ax List.mem_cons_self List.mem_cons_self))))
      (.implR (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)),
   .implL (.weaken (fun _ m => m) list_swap2
        (.disjR (.negR (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))))
      (.disjR (.ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

/-- **`Σ₁ᵇ` `rsuvBussAux` Collapse in `S¹₂` (`s12_rsuvBussAux_sigma1b_iff`):**
Every `Σ₁ᵇ` formula `φ` (`IsSigma1b φ = true`) at positive polarity (`pol = true`) collapses in
`FullS12ProofAx S12RsuvAx` to `φ.subst σ_B`. -/
theorem s12_rsuvBussAux_sigma1b_iff {c : Nat} (φ : BussForm c) (hφ : IsSigma1b φ = true) :
    ∀ {ctx : Nat} {Γ₀ : List (BussForm ctx)} (_ : ∀ g ∈ Γ₀, IsSigma0b g = true)
      (B : RSUVBind ctx) (sMap : Fin c → Nat) (nBase sBase : Nat)
      (σ_B : Fin c → PV1Term false ctx),
      0 < nBase → (∀ i : Fin c, sMap i < sBase) →
      (∀ env : Fin ctx → Nat, (∀ g ∈ Γ₀, evalSigma0b env g = true) →
        ∀ i : Fin c, binWordToNat (B.toStrEnv env (sMap i)) = evalTermPure env (σ_B i)) →
      S12Iff Γ₀ (rsuvToSingle B (rsuvBussAux true sMap nBase sBase φ)) (φ.subst σ_B) := by
  induction φ with
  | bot | top | eq _ _ | le _ _ =>
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv
      exact s12_rsuvBussAux_sigma0b_iff _ rfl hΓ₀ B true sMap nBase sBase σ_B hpos hsMap hinv
  | neg ψ _ =>
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv
      exact s12_rsuvBussAux_sigma0b_iff ψ hφ hΓ₀ B false sMap nBase sBase σ_B hpos hsMap hinv
  | conj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma1b, Bool.and_eq_true] at hφ
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv
      exact S12Iff.conj (ih1 hφ.1 hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv)
        (ih2 hφ.2 hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv)
  | disj ψ₁ ψ₂ ih1 ih2 =>
      simp only [IsSigma1b, Bool.and_eq_true] at hφ
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv
      exact S12Iff.disj (ih1 hφ.1 hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv)
        (ih2 hφ.2 hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv)
  | impl ψ₁ ψ₂ _ ih2 =>
      simp only [IsSigma1b, Bool.and_eq_true] at hφ
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv
      exact S12Iff.trans
        (S12Iff.disj (s12_rsuvBussAux_sigma0b_iff ψ₁ hφ.1 hΓ₀ B false sMap nBase sBase σ_B hpos hsMap hinv)
          (ih2 hφ.2 hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv))
        (s12_disj_neg_iff_impl _ _)
  | @exSharp c' t ψ ih =>
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B _ hsMap hinv
      exact s12_rsuvQuantSharpAux_iff hΓ₀ B true t sMap nBase sBase _ (ψ.subst (liftSubst σ_B)) σ_B hsMap hinv
        (fun hΓ' B' hinv' => ih hφ hΓ' B' (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3)
          (liftSubst σ_B) (by omega) (fun k => by cases k using Fin.cases with
            | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega) hinv')
  | @allSharp c' t ψ ih =>
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B _ hsMap hinv
      exact s12_rsuvQuantSharpAux_iff hΓ₀ B false t sMap nBase sBase _ (ψ.subst (liftSubst σ_B)) σ_B hsMap hinv
        (fun hΓ' B' hinv' => ih hφ hΓ' B' (Fin.cases (sBase + 2) sMap) (nBase + 2) (sBase + 3)
          (liftSubst σ_B) (by omega) (fun k => by cases k using Fin.cases with
            | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega) hinv')
  | @exB c' t ψ ih =>
      intro ctx Γ₀ hΓ₀ B sMap nBase sBase σ_B hpos hsMap hinv
      dsimp only [rsuvBussAux, rsuvQuantBAux, ↓reduceIte, BussForm.subst]
      let sub := rsuvBussAux true (Fin.cases (sBase + 1) sMap) nBase (sBase + 2) ψ
      have h1 := s12_bindPV1Term_iff hΓ₀ B t sMap sBase nBase (sBase + 2)
        (.exStr (sBase + 1) (.len sBase) (.and (.s0 (binLeForm (sBase + 1) sBase nBase)) sub))
        hpos hsMap (by omega)
      let tLt := polyBoundNumTerm (lenPoly t.toFunc) (sumInputLens sMap)
      let u_Zt := padBinCodeTerm (rsuvCarrier B tLt) (.app t.toFunc (fun i => stripSentinelTerm (B.strC (sMap i))))
      let B₁ := setStrBind B sBase u_Zt
      let t_sub := t.subst σ_B
      have hB₁_Zt := padBinTermBound_spec B t sMap sBase σ_B hinv
      refine S12Iff.trans h1 ⟨?_, ?_⟩
      · -- Forward: `.exBL` on `y_code`, instantiate `.exBR` with `val := stripSentinelTerm (.var 0)`
        let ct := rsuvCarrier B₁ (.len sBase)
        let guardX : BussForm (ctx + 1) :=
          .conj (.le oneTerm (.var 0)) (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))
        let leX := rsuvToSingle0 (B₁.pushStr (sBase + 1)) (binLeForm (sBase + 1) sBase nBase)
        let Γ_f : List (BussForm (ctx + 1)) :=
          leX :: guardX :: .le (.var 0) ((rsuvSmashTerm twoPV1Term (s1Term ct)).rename Fin.succ) ::
            Γ₀.map (·.rename Fin.succ)
        have hΓ_f : ∀ g ∈ Γ_f, IsSigma0b g = true := fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m1
          · exact isSigma0b_rsuvToSingle0 _ _
          · rcases List.mem_cons.mp m1 with rfl | m2
            · rfl
            · rcases List.mem_cons.mp m2 with rfl | m3
              · rfl
              · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m3; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
        let val : PV1Term false (ctx + 1) := stripSentinelTerm (.var 0)
        let σ_f : Fin (c' + 1) → PV1Term false (ctx + 1) := Fin.cases val (fun i => (σ_B i).rename Fin.succ)
        have hih_f := (ih hφ hΓ_f (B₁.pushStr (sBase + 1)) (Fin.cases (sBase + 1) sMap) nBase (sBase + 2)
          σ_f hpos (fun k => by cases k using Fin.cases with
            | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega)
          (fun ρ' hall k => by
            let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
            have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
              have hm := hall (g.rename Fin.succ)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))))
              rwa [hr, evalSigma0b_rename] at hm
            rw [hr, (B₁.pushStr_envs env (sBase + 1) y).2]
            cases k using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, σ_f, val]
                rw [updateEnv_same, evalTermPure_stripSentinelTerm_any]; rfl
            | succ i =>
                simp only [Fin.cases_succ, σ_f]
                rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)),
                  (setStrBind_envs B sBase u_Zt env).2, updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i)),
                  evalTermPure_rename_succ]
                exact hinv env hΓ_ev i)).1
        have hsub_f : ((ψ.subst (liftSubst σ_B)).rename (liftRen Fin.succ)).subst (substOne val) =
            ψ.subst σ_f := by
          rw [bussForm_subst_rename, bussForm_subst_comp]
          congr 1; funext k; cases k using Fin.cases with
          | zero => rfl
          | succ i =>
              dsimp only [liftSubst, σ_f, Fin.cases_succ]
              rw [pv1Term_subst_rename, ← pv1Term_subst_of_rename]; rfl
        have hbd_f : FullS12ProofAx S12RsuvAx (rsuvToSingle (B₁.pushStr (sBase + 1)) sub :: Γ_f)
            [.le val (t_sub.rename Fin.succ),
             (BussForm.exB t_sub (ψ.subst (liftSubst σ_B))).rename Fin.succ] :=
          .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
            (s12Rsuv_s0_1 hΓ_f rfl fun ρ' hall => by
              let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
              have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
              have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
                have hm := hall (g.rename Fin.succ)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))))
                rwa [hr, evalSigma0b_rename] at hm
              have hle_ev := (evalSigma0b_iff_sat ρ' (isSigma0b_rsuvToSingle0 _ _)).mp (hall leX List.mem_cons_self)
              rw [hr, rsuvToSingle0_sat_iff, (B₁.pushStr_envs env (sBase + 1) y).2, sat_binLeForm,
                decide_eq_true_eq, updateEnv_same, updateEnv_ne _ _ (by omega : sBase ≠ sBase + 1),
                (hB₁_Zt env hΓ_ev).1] at hle_ev
              rw [hr, evalSigma0b, decide_eq_true_eq, evalTermPure_rename_succ]
              dsimp only [val]; rw [evalTermPure_stripSentinelTerm_any]; exact hle_ev)
        have hbody_f : FullS12ProofAx S12RsuvAx (rsuvToSingle (B₁.pushStr (sBase + 1)) sub :: Γ_f)
            [((ψ.subst (liftSubst σ_B)).rename (liftRen Fin.succ)).subst (substOne val),
             (BussForm.exB t_sub (ψ.subst (liftSubst σ_B))).rename Fin.succ] := by
          rw [hsub_f]; exact fullS12_wknR1 hih_f
        refine .exBL (.weaken list_swap2 (fun _ m => m) (.conjL (.weaken list_swap2 (fun _ m => m) (.conjL ?_))))
        exact .weaken list_swap2 list_dup_pair (FullS12ProofAx.exBR val hbd_f hbody_f)
      · -- Backward: `.exBL` on `y ≤ t_sub`, instantiate `.exBR` with `u_w := padBinCodeTerm ct' (.var 0)`
        let ct := rsuvCarrier B₁ (.len sBase)
        let ct' := ct.rename Fin.succ
        let u_w : PV1Term false (ctx + 1) := padBinCodeTerm ct' (.var 0)
        let Γ_b : List (BussForm (ctx + 1)) :=
          .le (.var 0) (t_sub.rename Fin.succ) :: Γ₀.map (·.rename Fin.succ)
        have hΓ_b : ∀ g ∈ Γ_b, IsSigma0b g = true := fun g mg => by
          rcases List.mem_cons.mp mg with rfl | m'
          · rfl
          · obtain ⟨γ, mγ, rfl⟩ := List.mem_map.mp m'; rw [isSigma0b_rename]; exact hΓ₀ γ mγ
        let B_b := setStrBind (B₁.rename Fin.succ) (sBase + 1) u_w
        have hih_b := (ih hφ hΓ_b B_b (Fin.cases (sBase + 1) sMap) nBase (sBase + 2)
          (liftSubst σ_B) hpos (fun k => by cases k using Fin.cases with
            | zero => dsimp; omega | succ i => dsimp; have := hsMap i; omega)
          (fun ρ' hall k => by
            let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
            have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
            have hcons_s : (fun i : Fin ctx => consEnv y env i.succ) = env := funext fun _ => rfl
            have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
              have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
              rwa [hr, evalSigma0b_rename] at hm
            have hy_le := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
            rw [hr, Sat, evalTermPure_rename_succ] at hy_le
            have hy_bl : bitLen y ≤ (B₁.toStrEnv env sBase).length :=
              Nat.le_trans (bitLen_mono hy_le) (hB₁_Zt env hΓ_ev).2
            rw [(setStrBind_envs (B₁.rename Fin.succ) (sBase + 1) u_w ρ').2]
            cases k using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, liftSubst, u_w, ct']
                rw [updateEnv_same, decodeWordRSUV_eval_padBinCodeTerm, hr,
                  evalTermPure_rename_succ, bitLen_eval_rsuvCarrier]
                dsimp only [NumTerm.eval, NumTerm.evalLen]
                exact binWordToNat_padBinWord hy_bl
            | succ i =>
                simp only [Fin.cases_succ, liftSubst]
                rw [updateEnv_ne _ _ (Nat.ne_of_lt (by have := hsMap i; omega)),
                  hr, (rsuvBind_toEnvs_rename' Fin.succ B₁ (consEnv y env)).2, hcons_s,
                  (setStrBind_envs B sBase u_Zt env).2, updateEnv_ne _ _ (Nat.ne_of_lt (hsMap i)),
                  evalTermPure_rename_succ]
                exact hinv env hΓ_ev i)).2
        let guardX : BussForm (ctx + 1) :=
          .conj (.le oneTerm (.var 0)) (.eq (bitLenTerm (halfTerm (.var 0))) (bitLenTerm (ct.rename Fin.succ)))
        let fullBody : BussForm (ctx + 1) :=
          .conj guardX (.conj (rsuvToSingle0 (B₁.pushStr (sBase + 1)) (binLeForm (sBase + 1) sBase nBase))
            (rsuvToSingle (B₁.pushStr (sBase + 1)) sub))
        have hB_push : ((B₁.pushStr (sBase + 1)).rename (liftRen Fin.succ)).subst (substOne u_w) = B_b := by
          dsimp only [B_b]
          cases B₁ with | mk nC sC =>
          dsimp only [RSUVBind.pushStr, RSUVBind.rename, RSUVBind.subst, setStrBind]
          congr 1
          · funext z
            rw [pv1Term_rename_comp, pv1Term_subst_rename, ← pv1Term_subst_of_rename]; rfl
          · funext W
            rcases Decidable.em (W = sBase + 1) with hW | hW
            · simp only [hW, ↓reduceIte]; rfl
            · simp only [hW, ↓reduceIte]
              rw [pv1Term_rename_comp, pv1Term_subst_rename, ← pv1Term_subst_of_rename]; rfl
        have hsub_b : (fullBody.rename (liftRen Fin.succ)).subst (substOne u_w) =
            .conj ((guardX.rename (liftRen Fin.succ)).subst (substOne u_w))
              (.conj (rsuvToSingle0 B_b (binLeForm (sBase + 1) sBase nBase))
                (rsuvToSingle B_b sub)) := by
          dsimp only [fullBody, BussForm.rename, BussForm.subst]
          rw [rsuvToSingle0_rename, rsuvToSingle0_subst, rsuvToSingle_rename, rsuvToSingle_subst, hB_push]
        have hbd_b : FullS12ProofAx S12RsuvAx (ψ.subst (liftSubst σ_B) :: Γ_b)
            [.le u_w ((rsuvSmashTerm twoPV1Term (s1Term ct)).rename Fin.succ),
             (rsuvToSingle B₁ (.exStr (sBase + 1) (.len sBase)
               (.and (.s0 (binLeForm (sBase + 1) sBase nBase)) sub))).rename Fin.succ] :=
          .weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m)
            (s12Rsuv_s0_1 hΓ_b rfl fun ρ' _ => by
              let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
              have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
              have hpos_u := evalTermPure_padBinCodeTerm_pos ρ' ct' (.var 0)
              rw [evalSigma0b, decide_eq_true_eq, hr, evalTermPure_rename_succ, evalTermPure_rsuvSmashTerm, ← hr,
                ← encodeWordRSUV_decodeWordRSUV hpos_u]
              exact encodeWordRSUV_le_smash_two_s1 _ _
                (by dsimp only [u_w, ct']; rw [length_decodeWordRSUV, bitLen_half_eval_padBinCodeTerm,
                  hr, evalTermPure_rename_succ]; rfl))
        have hgd_b : FullS12ProofAx S12RsuvAx Γ_b
            [.conj ((guardX.rename (liftRen Fin.succ)).subst (substOne u_w))
              (rsuvToSingle0 B_b (binLeForm (sBase + 1) sBase nBase))] := by
          have hs0_g : IsSigma0b (.conj ((guardX.rename (liftRen Fin.succ)).subst (substOne u_w))
              (rsuvToSingle0 B_b (binLeForm (sBase + 1) sBase nBase))) = true := by
            dsimp only [IsSigma0b]; rw [isSigma0b_subst, isSigma0b_rename, isSigma0b_rsuvToSingle0]; rfl
          refine s12Rsuv_s0_1 hΓ_b hs0_g fun ρ' hall => ?_
          let y := ρ' 0; let env : Fin ctx → Nat := fun i => ρ' i.succ
          have hr : ρ' = consEnv y env := by funext i; cases i using Fin.cases <;> rfl
          have hcons_s : (fun i : Fin ctx => consEnv y env i.succ) = env := funext fun _ => rfl
          have hΓ_ev : ∀ g ∈ Γ₀, evalSigma0b env g = true := fun g mg => by
            have hm := hall (g.rename Fin.succ) (List.mem_cons_of_mem _ (List.mem_map_of_mem mg))
            rwa [hr, evalSigma0b_rename] at hm
          have hy_le := (evalSigma0b_iff_sat ρ' rfl).mp (hall _ List.mem_cons_self)
          rw [hr, Sat, evalTermPure_rename_succ] at hy_le
          have hy_bl : bitLen y ≤ (B₁.toStrEnv env sBase).length :=
            Nat.le_trans (bitLen_mono hy_le) (hB₁_Zt env hΓ_ev).2
          apply (evalSigma0b_iff_sat ρ' hs0_g).mpr
          refine ⟨?_, ?_⟩
          · rw [sat_subst, sat_rename]
            have hρ'' : (fun i => evalTermPure ρ' (substOne u_w (liftRen Fin.succ i))) =
                consEnv (evalTermPure ρ' u_w) env := by
              funext i; cases i using Fin.cases with
              | zero => rfl
              | succ j => rw [hr]; rfl
            rw [hρ'']
            refine ⟨evalTermPure_padBinCodeTerm_pos ρ' ct' (.var 0), ?_⟩
            have hh : evalTermPure (consEnv (evalTermPure ρ' u_w) env) (halfTerm (.var 0)) =
                evalTermPure ρ' u_w / 2 := rfl
            rw [Sat, evalTermPure_bitLenTerm, hh, evalTermPure_bitLenTerm, evalTermPure_rename_succ]
            dsimp only [u_w, ct']
            rw [bitLen_half_eval_padBinCodeTerm, hr, evalTermPure_rename_succ]
          · rw [rsuvToSingle0_sat_iff, (setStrBind_envs (B₁.rename Fin.succ) (sBase + 1) u_w ρ').2,
              sat_binLeForm, decide_eq_true_eq, updateEnv_same,
              updateEnv_ne _ _ (by omega : sBase ≠ sBase + 1)]
            have hy_w : binWordToNat (decodeWordRSUV (evalTermPure ρ' u_w)) = y := by
              dsimp only [u_w, ct']
              rw [decodeWordRSUV_eval_padBinCodeTerm, hr, evalTermPure_rename_succ, bitLen_eval_rsuvCarrier]
              dsimp only [NumTerm.eval, NumTerm.evalLen]
              exact binWordToNat_padBinWord hy_bl
            have hZ_w : binWordToNat ((B₁.rename Fin.succ).toStrEnv ρ' sBase) = evalTermPure env t_sub := by
              rw [hr, (rsuvBind_toEnvs_rename' Fin.succ B₁ (consEnv y env)).2, hcons_s]
              exact (hB₁_Zt env hΓ_ev).1
            rw [hy_w, hZ_w]; exact hy_le
        have hbody_b : FullS12ProofAx S12RsuvAx (ψ.subst (liftSubst σ_B) :: Γ_b)
            [(fullBody.rename (liftRen Fin.succ)).subst (substOne u_w),
             (rsuvToSingle B₁ (.exStr (sBase + 1) (.len sBase)
               (.and (.s0 (binLeForm (sBase + 1) sBase nBase)) sub))).rename Fin.succ] := by
          rw [hsub_b]
          exact fullS12_wknR1 (fullS12_cut1L _
            (.weaken (fun _ m => List.mem_cons_of_mem _ m) (fun _ m => m) hgd_b)
            (.conjL (.conjR (.ax List.mem_cons_self List.mem_cons_self)
              (.conjR (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
                (.weaken (fun g mg => by
                    rcases List.mem_cons.mp mg with rfl | m'
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')))
                  (fun _ m => m) hih_b)))))
        exact .exBL (.weaken list_swap2 list_dup_pair (FullS12ProofAx.exBR u_w hbd_b hbody_b))
  | allB _ _ => cases hφ

/-- **Provable Single-Sorted RSUV Round-Trip Equivalence in `S¹₂` (`s12_roundTrip_iff`):**
For every `Σ₁ᵇ` formula `ψ : BussForm ctx` (`IsSigma1b ψ = true`), `FullS12ProofAx S12RsuvAx`
proves `rsuvRoundTripSingleSorted ψ ⊣⊢ ψ`. -/
theorem s12_roundTrip_iff {ctx : Nat} (ψ : BussForm ctx) (hψ : IsSigma1b ψ = true) :
    S12Iff [] (rsuvRoundTripSingleSorted ψ) ψ := by
  let σ_enc : Fin (0 + ctx) → PV1Term false ctx :=
    fun j => concatSentinelTerm (.var ⟨j.val, by omega⟩)
  dsimp only [rsuvRoundTripSingleSorted, rsuvToTwoSorted]
  rw [rsuvToSingle_subst]
  have h := s12_rsuvBussAux_sigma1b_iff ψ hψ (fun _ m => False.elim (List.not_mem_nil m))
    ((stdRSUVBind 0 ctx).subst σ_enc) Fin.val 1 ctx PV1Term.var
    Nat.zero_lt_one (fun i => i.isLt) fun env _ i => by
      dsimp only [RSUVBind.toStrEnv, RSUVBind.subst, stdRSUVBind]
      simp only [i.isLt, ↓reduceDIte, Nat.zero_add]
      dsimp only [PV1Term.subst]
      have hev : evalTermPure env (σ_enc ⟨i.val, by omega⟩) =
          evalTermPure env (concatSentinelTerm (.var i)) := rfl
      rw [hev, decodeWordRSUV_eval_concatSentinelTerm]
      exact binWordToNat_natToBinWord (env i)
  rwa [bussForm_subst_var] at h

end PNP.RSUVIsomorphism
