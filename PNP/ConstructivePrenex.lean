import PNP.BoundedTranslation
import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex
import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding
/-! Constructive `𝚺ᴬ₁` / `𝚷ᴬ₁` witness-collection normalizer and choice-free
recursive Gödel quoter (`#58` Part 1). Computational `def`s avoid `Classical.choice`. -/
namespace PNP.ConstructivePrenex
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic PNP.BoundedTranslation
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private def unBShiftTerm? {n : Nat} : Semiterm ℒₒᵣ Empty (n + 1) → Option (Semiterm ℒₒᵣ Empty n)
  | .bvar ⟨0, _⟩ => none | .bvar ⟨i + 1, h⟩ => some #⟨i, Nat.lt_of_succ_lt_succ h⟩
  | .fvar x => Empty.elim x
  | .func f v =>
    let w := fun i => unBShiftTerm? (v i)
    match f, w with
    | .zero, _ => some (.func .zero ![]) | .one, _ => some (.func .one ![])
    | .add, w => (w 0).bind fun t₀ => (w 1).map fun t₁ => .func .add ![t₀, t₁]
    | .mul, w => (w 0).bind fun t₀ => (w 1).map fun t₁ => .func .mul ![t₀, t₁]

private theorem unBShiftTerm?_bShift {n : Nat} (t : Semiterm ℒₒᵣ Empty n) : unBShiftTerm? (Rew.bShift t) = some t := by
  induction t with
  | bvar _ => rfl | fvar x => exact x.elim
  | func f v ih => rw [Rew.func]; cases f with
    | zero | one => exact congrArg (some ∘ Semiterm.func _) (Matrix.empty_eq v).symm
    | add | mul =>
      change (unBShiftTerm? (Rew.bShift (v 0))).bind (fun a => (unBShiftTerm? (Rew.bShift (v 1))).map fun b => Semiterm.func _ ![a, b]) = _
      rw [ih 0, ih 1]; exact congrArg (some ∘ Semiterm.func _) (Matrix.fun_eq_vec_two v).symm

private def swap01 {n : Nat} : Rew ℒₒᵣ Empty (n + 2) Empty (n + 2) :=
  Rew.subst (#1 :> #0 :> fun i => #(i.succ.succ))

/-- Constructive `𝚺ᴬ₁` witness-collection matrix: `#0` is an upward-monotone bound on witnesses. -/
def collectSigma1 : {n : Nat} → Semiformula ℒₒᵣ Empty n → Semiformula ℒₒᵣ Empty (n + 1)
  | _, .verum => ⊤ | _, .falsum => ⊥
  | _, .rel r v => .rel r fun i => Rew.bShift (v i) | _, .nrel r v => .nrel r fun i => Rew.bShift (v i)
  | _, .and φ ψ => collectSigma1 φ ⋏ collectSigma1 ψ | _, .or φ ψ => collectSigma1 φ ⋎ collectSigma1 ψ
  | _, .exs φ => (swap01 ▹ collectSigma1 φ).bexsLT #0
  | _, .all (.or (.nrel .lt v) ψ) =>
    match v 0, unBShiftTerm? (v 1) with
    | .bvar z, some t => if z.val == 0 then (swap01 ▹ collectSigma1 ψ).ballLT (Rew.bShift t) else ⊥
    | _, _ => ⊥
  | _, .all _ => ⊥

/-- Constructive `𝚷ᴬ₁` witness-collection matrix via De Morgan duality. -/
def collectPi1 {n : Nat} (φ : Semiformula ℒₒᵣ Empty n) : Semiformula ℒₒᵣ Empty (n + 1) :=
  ∼(collectSigma1 (∼φ))

open Semiformula in
private theorem collectSigma1_ballLT {n : Nat} (t : Semiterm ℒₒᵣ Empty n) (ψ : Semiformula ℒₒᵣ Empty (n + 1)) :
    collectSigma1 (ψ.ballLT t) = (swap01 ▹ collectSigma1 ψ).ballLT (Rew.bShift t) := by
  have h : ψ.ballLT t = .all (.or (.nrel .lt ![#0, Rew.bShift t]) ψ) := by simp only [ballLT, ball_eq, imp_eq, Operator.lt_def]; rfl
  rw [h]; (conv_lhs => whnf); simp only [Matrix.cons_val_zero, Matrix.cons_val_one, unBShiftTerm?_bShift]; rfl

open Semiformula in
private theorem eval_swap01 {V : Type*} [ORingStructure V] {n : Nat} (θ : Semiformula ℒₒᵣ Empty (n + 2)) (x w : V) (e : Fin n → V) :
    (swap01 ▹ θ).Eval (x :> w :> e) Empty.elim ↔ θ.Eval (w :> x :> e) Empty.elim := by
  rw [eval_rew]; refine iff_of_eq (congrArg₂ (Eval · · θ) ?_ (funext fun x => x.elim))
  funext i; cases i using Fin.cases with | zero => rfl | succ i => cases i using Fin.cases <;> rfl

private theorem collectSigma1_closed {n : Nat} {φ : Semiformula ℒₒᵣ Empty n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : ℬ[<, ℒₒᵣ].Closure (collectSigma1 φ) := by
  refine Bounding.Hierarchy.sigma₁_induction (ℬ := ℬ[<, ℒₒᵣ]) (P := fun _ ψ => ℬ[<, ℒₒᵣ].Closure (collectSigma1 ψ))
    (fun _ => .verum _) (fun _ => .falsum _) (fun _ _ r _ => .rel r _) (fun _ _ r _ => .nrel r _)
    (fun _ _ _ _ _ => .and) (fun _ _ _ _ _ => .or)
    (fun R hR _ t ψ _ ih => by rcases hR with rfl; change ℬ[<, ℒₒᵣ].Closure (collectSigma1 (ψ.ballLT t)); rw [collectSigma1_ballLT]; exact .ball rfl (Rew.bShift_positive _) (ih.rew _))
    (fun _ _ _ ih => .bexs rfl (Rew.bShift_positive #0) (ih.rew swap01))
    (fun R hR _ _ => by rcases hR with rfl; rw [Semiformula.Operator.lt_def]; exact .rel _ _) n φ hφ

private theorem bounded_of_closure {m : Nat} {A : Semiformula ℒₒᵣ Empty m} (h : ℬ[<, ℒₒᵣ].Closure A) : Bounded A := by
  induction h with
  | verum | falsum | rel | nrel => exact .matrix (by simp)
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂ | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball hR ht _ ih => rcases hR with rfl; obtain ⟨_, rfl⟩ := Rew.positive_iff.mp ht; exact .ball ih
  | bexs hR ht _ ih => rcases hR with rfl; obtain ⟨_, rfl⟩ := Rew.positive_iff.mp ht; exact .bex ih

open Semiformula LogicalConnective in
private theorem collectSigma1_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : Nat}
    {φ : Semiformula ℒₒᵣ Empty n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    (∀ (e : Fin n → V) {w w' : V}, w ≤ w' → (collectSigma1 φ).Eval (w :> e) Empty.elim → (collectSigma1 φ).Eval (w' :> e) Empty.elim) ∧
    (∀ e : Fin n → V, φ.Eval e Empty.elim ↔ ∃ w : V, (collectSigma1 φ).Eval (w :> e) Empty.elim) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗜𝚺₁) inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗕𝚷 0 := models_CollectionOnPrenexHierarchy_of_lt (h := (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗕𝚺 1)) Nat.zero_lt_one
  let P m (ψ : Semiformula ℒₒᵣ Empty m) :=
    (∀ e {w w' : V}, w ≤ w' → (collectSigma1 ψ).Eval (w :> e) Empty.elim → (collectSigma1 ψ).Eval (w' :> e) Empty.elim) ∧
    (∀ e, ψ.Eval e Empty.elim ↔ ∃ w : V, (collectSigma1 ψ).Eval (w :> e) Empty.elim)
  have atom {m} {ψ : Semiformula ℒₒᵣ Empty m} (heq : collectSigma1 ψ = Rew.bShift ▹ ψ) : P m ψ :=
    ⟨fun _ {_ _} _ h => by simpa [heq, eval_bShift] using h, fun _ => by simp [heq, eval_bShift]⟩
  refine Bounding.Hierarchy.sigma₁_induction (ℬ := ℬ[<, ℒₒᵣ]) (P := P)
    (fun _ => atom rfl) (fun _ => atom rfl) (fun _ _ _ _ => atom rfl) (fun _ _ _ _ => atom rfl)
    (fun _ φ ψ _ _ ih₁ ih₂ => ⟨fun e {_ _} hle h => ⟨ih₁.1 e hle h.1, ih₂.1 e hle h.2⟩, fun e => by
      simp only [show collectSigma1 (φ ⋏ ψ) = collectSigma1 φ ⋏ collectSigma1 ψ from rfl, HomClass.map_and, Prop.and_eq, ih₁.2 e, ih₂.2 e]
      constructor
      · rintro ⟨⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩; exact ⟨max w₁ w₂, ih₁.1 e (le_max_left _ _) h₁, ih₂.1 e (le_max_right _ _) h₂⟩
      · rintro ⟨w, h₁, h₂⟩; exact ⟨⟨w, h₁⟩, ⟨w, h₂⟩⟩⟩)
    (fun _ φ ψ _ _ ih₁ ih₂ => ⟨fun e {_ _} hle h => h.imp (ih₁.1 e hle) (ih₂.1 e hle), fun e => by
      simp only [show collectSigma1 (φ ⋎ ψ) = collectSigma1 φ ⋎ collectSigma1 ψ from rfl, HomClass.map_or, Prop.or_eq, ih₁.2 e, ih₂.2 e, exists_or]⟩)
    (fun R hR _ t ψ hψ ih => ?_) (fun _ ψ _ ih => ?_)
    (fun R hR _ _ => by rcases hR with rfl; rw [Operator.lt_def]; exact atom rfl) n φ hφ
  · rcases hR with rfl; change P _ (ψ.ballLT t); dsimp only [P]
    simp only [collectSigma1_ballLT, eval_ballLT, Semiterm.val_bShift, eval_swap01]
    refine ⟨fun e {_ _} hle h x hx => ih.1 (x :> e) hle (h x hx), fun e => ⟨fun h => ?_, by rintro ⟨w, hw⟩ x hx; exact (ih.2 (x :> e)).mpr ⟨w, hw x hx⟩⟩⟩
    obtain ⟨b, hb⟩ := CollectionOnPrenexHierarchy.collection 𝚷 0
      (.of_prenexHierarchy (Bounding.PrenexHierarchy.zero_iff_bounded.mpr (collectSigma1_closed hψ)) e Empty.elim)
      (t.val e Empty.elim) fun x hx => (ih.2 (x :> e)).mp (h x hx)
    exact ⟨b, fun x hx => (hb x hx).elim fun y hy => ih.1 (x :> e) (le_of_lt hy.1) hy.2⟩
  · dsimp only [P]
    simp only [show collectSigma1 (∃¹ ψ) = (swap01 ▹ collectSigma1 ψ).bexsLT #0 from rfl, eval_ex, eval_bexsLT, eval_swap01, Semiterm.val_bvar, Matrix.cons_val_zero]
    constructor
    · rintro e _ _ hle ⟨x, hx, hψ⟩; exact ⟨x, lt_of_lt_of_le hx hle, ih.1 (x :> e) hle hψ⟩
    · intro e; constructor
      · rintro ⟨x, hx⟩; obtain ⟨v, hv⟩ := (ih.2 (x :> e)).mp hx
        exact ⟨max (x + 1) v, x, lt_of_lt_of_le (lt_add_one x) (le_max_left _ _), ih.1 (x :> e) (le_max_right _ _) hv⟩
      · rintro ⟨w, x, _, hv⟩; exact ⟨x, (ih.2 (x :> e)).mpr ⟨w, hv⟩⟩

section Collect
variable {n : Nat} {φ : Semiformula ℒₒᵣ Empty n}
theorem collectSigma1_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : Bounded (collectSigma1 φ) := bounded_of_closure (collectSigma1_closed hφ)
theorem collectSigma1_provable_iSigma1 (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : 𝗜𝚺₁ ⊢ ∀¹* (φ 🡘 ∃¹ (collectSigma1 φ)) :=
  provable_iff_of_models_iff.{0} fun _ _ _ e => by simpa [Semiformula.Evalb, Semiformula.eval_ex] using (collectSigma1_eval hφ).2 e
theorem collectSigma1_provable (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) : Peano ⊢ ∀¹* (φ 🡘 ∃¹ (collectSigma1 φ)) :=
  Entailment.WeakerThan.pbl (collectSigma1_provable_iSigma1 hφ)
theorem collectPi1_bounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 φ) : Bounded (collectPi1 φ) := (collectSigma1_bounded hφ.neg).neg
theorem collectPi1_prenexBounded (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 φ) : PrenexBounded (∀¹ (collectPi1 φ)) := .universal (.matrix (collectPi1_bounded hφ))
theorem collectPi1_provable_iSigma1 (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 φ) : 𝗜𝚺₁ ⊢ ∀¹* (φ 🡘 ∀¹ (collectPi1 φ)) :=
  provable_iff_of_models_iff.{0} fun _ _ _ e => by
    simpa [Semiformula.Evalb, collectPi1, not_forall] using not_iff_not.mpr ((collectSigma1_eval hφ.neg).2 e)
theorem collectPi1_provable (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 φ) : Peano ⊢ ∀¹* (φ 🡘 ∀¹ (collectPi1 φ)) :=
  Entailment.WeakerThan.pbl (collectPi1_provable_iSigma1 hφ)
end Collect
theorem collectPi1_provable_one {φ : ArithmeticSemisentence 1}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 φ) : Peano ⊢ ∀¹ (φ 🡘 ∀¹ (collectPi1 φ)) := collectPi1_provable hφ

private def vec2Nat (a b : Nat) : Nat := Nat.pair a (Nat.pair b 0 + 1) + 1
private def atomNat (tag rk a b : Nat) : Nat := Nat.pair tag (Nat.pair 2 (Nat.pair rk (vec2Nat a b))) + 1

/-- Direct choice-free recursive Gödel encoder for closed `ℒₒᵣ` semiterms. -/
def quoteSemitermNat {n : Nat} : Semiterm ℒₒᵣ Empty n → Nat
  | .bvar z => Nat.pair 0 z.val + 1 | .fvar x => Empty.elim x
  | .func f v =>
    let w := fun i => quoteSemitermNat (v i)
    match f, w with
    | .zero, _ => Nat.pair 2 (Nat.pair 0 (Nat.pair 0 0)) + 1 | .one, _ => Nat.pair 2 (Nat.pair 0 (Nat.pair 1 0)) + 1
    | .add, w => Nat.pair 2 (Nat.pair 2 (Nat.pair 0 (vec2Nat (w 0) (w 1)))) + 1
    | .mul, w => Nat.pair 2 (Nat.pair 2 (Nat.pair 1 (vec2Nat (w 0) (w 1)))) + 1

/-- Direct choice-free recursive Gödel encoder for closed `ℒₒᵣ` semiformulas. -/
def quoteSemiformulaNat : {n : Nat} → Semiformula ℒₒᵣ Empty n → Nat
  | _, .rel .eq v => atomNat 0 0 (quoteSemitermNat (v 0)) (quoteSemitermNat (v 1))
  | _, .rel .lt v => atomNat 0 1 (quoteSemitermNat (v 0)) (quoteSemitermNat (v 1))
  | _, .nrel .eq v => atomNat 1 0 (quoteSemitermNat (v 0)) (quoteSemitermNat (v 1))
  | _, .nrel .lt v => atomNat 1 1 (quoteSemitermNat (v 0)) (quoteSemitermNat (v 1))
  | _, .verum => Nat.pair 2 0 + 1 | _, .falsum => Nat.pair 3 0 + 1
  | _, .and φ ψ => Nat.pair 4 (Nat.pair (quoteSemiformulaNat φ) (quoteSemiformulaNat ψ)) + 1
  | _, .or φ ψ => Nat.pair 5 (Nat.pair (quoteSemiformulaNat φ) (quoteSemiformulaNat ψ)) + 1
  | _, .all φ => Nat.pair 6 (quoteSemiformulaNat φ) + 1 | _, .exs φ => Nat.pair 7 (quoteSemiformulaNat φ) + 1

private theorem vecToNat_two (v : Fin 2 → Nat) : Matrix.vecToNat v = vec2Nat (v 0) (v 1) := by rw [Matrix.fun_eq_vec_two v]; rfl
theorem quoteSemitermNat_eq_encode {n : Nat} (t : Semiterm ℒₒᵣ Empty n) : quoteSemitermNat t = Encodable.encode t := by
  induction t with
  | bvar _ => rfl | fvar x => exact x.elim
  | func f _ ih => cases f with | zero | one => rfl | add | mul => simp only [Semiterm.encode_eq_toNat, Semiterm.toNat, vecToNat_two]; simp only [← Semiterm.encode_eq_toNat, ← ih]; rfl
open Semiformula in
theorem quoteSemiformulaNat_eq_encode {n : Nat} (σ : Semiformula ℒₒᵣ Empty n) : quoteSemiformulaNat σ = Encodable.encode σ := by
  induction σ using rec' with
  | hverum | hfalsum => rfl
  | hrel r _ => cases r <;> simp only [encode_rel, vecToNat_two, ← quoteSemitermNat_eq_encode] <;> rfl
  | hnrel r _ => cases r <;> simp only [encode_nrel, vecToNat_two, ← quoteSemitermNat_eq_encode] <;> rfl
  | hand _ _ i₁ i₂ => simp only [encode_and, ← encode_eq_toNat, ← i₁, ← i₂]; rfl
  | hor _ _ i₁ i₂ => simp only [encode_or, ← encode_eq_toNat, ← i₁, ← i₂]; rfl
  | hall _ i => simp only [encode_all, ← encode_eq_toNat, ← i]; rfl
  | hexs _ i => simp only [encode_ex, ← encode_eq_toNat, ← i]; rfl
theorem quoteSemiformulaNat_eq_quote {n : Nat} (σ : Semiformula ℒₒᵣ Empty n) : quoteSemiformulaNat σ = (⌜σ⌝ : Nat) :=
  (quoteSemiformulaNat_eq_encode σ).trans (Sentence.quote_eq_encode_nat σ).symm

end PNP.ConstructivePrenex
