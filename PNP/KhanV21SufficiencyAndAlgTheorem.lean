/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KhanV21CoveringNecessityTheorem

/-!
# Algorithm 1 and the Main Theorem (Khan and Vaidya 2021)

The sufficiency half of the main theorem of:
- Muhammad Samir Khan and Nitin H. Vaidya, *"Byzantine Consensus with Local Multicast
  Channels"*, DISC 2021, LIPIcs **209**, Art. 26, `doi:10.4230/LIPIcs.DISC.2021.26`; full version
  *"Byzantine Consensus in Directed Hypergraphs"*, `arXiv:2109.01205v1`.

## Main Contents

1. **Hyperwalks** (`HWalk`, `pnodes`) and flood records (`recv`, `FloodOK`).
2. **One phase of Algorithm 1** (`stepD`, `stepEnd`): Step (d) works inside the induced split
   hypergraph `G'_v[S ∪ Φ']` and only for `v ∈ S`. The published Step (d) partitions the whole
   split hypergraph, which `Z_v ∪ N_v` does not cover, and is not guarded by `v ∈ S`.
3. **Lemmas 7.7 and 7.8** for one phase (`phase_validity`, `phase_agreement`).
4. **Algorithm 1 as a protocol** (`algo`), **Theorem 7.9** (`algo_solves`), and **Theorem 3.1**
   (`consensusSolvable_iff_lcrHyper`).
-/

set_option autoImplicit false

namespace PNP.KhanV21SufficiencyAndAlgTheorem

open PNP.KhanV21HypergraphModelCore PNP.KhanV21CoveringNecessityTheorem

/-! ## Hyperwalks -/

section Hyperwalks

variable {W E : Type} [DecidableEq W] [Fintype W] [DecidableEq E] [Fintype E]

/-- The channel list `q = [e₁, …, e_k]` is a hyperwalk that ends at `v` in `H`: the sender of each
channel receives the previous channel, and `v` receives the last channel. The empty list is the
trivial hyperwalk at `v`. -/
def HWalk (H : DHyp W E) (q : List E) (v : W) : Prop :=
  q.IsChain (fun e e' => H.head e' ∈ H.tail e) ∧ ∀ e ∈ q.getLast?, v ∈ H.tail e

/-- The nodes `head e₁, …, head e_k, v` that the hyperwalk `q` ending at `v` passes through. -/
def pnodes (H : DHyp W E) (q : List E) (v : W) : List W :=
  q.map H.head ++ [v]

omit [DecidableEq W] [Fintype W] [DecidableEq E] [Fintype E] in
/-- Every walk of the underlying digraph of `H` comes from a hyperwalk with the same nodes. -/
theorem exists_hwalk_of_chain (H : DHyp W E) (p : List W) (v : W) (hc : (p ++ [v]).IsChain H.Adj) :
    ∃ q, HWalk H q v ∧ pnodes H q v = p ++ [v] := by
  induction p with
  | nil => exact ⟨[], ⟨List.IsChain.nil, by simp⟩, by simp [pnodes]⟩
  | cons x p ih =>
    have hc' : (p ++ [v]).IsChain H.Adj := by simpa using hc.tail
    obtain ⟨q, ⟨hqc, hql⟩, hqn⟩ := ih hc'
    have hmap : q.map H.head = p := by simpa [pnodes] using hqn
    cases q with
    | nil =>
      simp only [List.map_nil] at hmap
      subst hmap
      obtain ⟨e, he, hev⟩ := List.isChain_pair.1 (by simpa using hc)
      exact ⟨[e], ⟨List.IsChain.singleton e, by simpa using hev⟩, by simp [pnodes, he]⟩
    | cons e' q =>
      simp only [List.map_cons] at hmap
      subst hmap
      have hc2 : H.Adj x (H.head e') := by
        simp only [List.cons_append] at hc
        exact (List.isChain_cons_cons.1 hc).1
      obtain ⟨e, he, hee⟩ := hc2
      refine ⟨e :: e' :: q, ⟨List.IsChain.cons_cons hee hqc, ?_⟩, by simp [pnodes, he]⟩
      intro e0 he0
      exact hql e0 (by simpa [List.getLast?_cons_cons] using he0)

omit [DecidableEq W] [Fintype W] [DecidableEq E] [Fintype E] in
/-- The node list of a hyperwalk has one more entry than the channel list. -/
theorem length_pnodes (H : DHyp W E) (q : List E) (v : W) :
    (pnodes H q v).length = q.length + 1 := by
  simp [pnodes]

omit [DecidableEq E] [Fintype E] in
/-- A hyperwalk whose nodes are distinct has fewer channels than there are nodes. -/
theorem length_lt_of_nodup (H : DHyp W E) (q : List E) (v : W) (h : (pnodes H q v).Nodup) :
    q.length + 1 ≤ Fintype.card W := by
  have h1 := List.toFinset_card_of_nodup h
  have h2 := Finset.card_le_univ (pnodes H q v).toFinset
  rw [h1, length_pnodes] at h2
  exact h2

omit [DecidableEq W] [Fintype W] [DecidableEq E] [Fintype E] in
/-- The first node of a hyperwalk exists. -/
theorem exists_head_pnodes (H : DHyp W E) (q : List E) (v : W) :
    ∃ w, (pnodes H q v).head? = some w := by
  cases q <;> simp [pnodes]

omit [Fintype W] [Fintype E] in
/-- Every fan of node lists of the underlying digraph of `H` comes from a set of hyperwalks with
the same node lists. -/
theorem exists_hwalks_of_fan (H : DHyp W E) (M A : Finset W) (v : W) (P : Finset (List W))
    (hP : IsFan H.Adj M A v P) :
    ∃ Q : Finset (List E), Q.image (fun q => pnodes H q v) = P ∧ ∀ q ∈ Q, HWalk H q v := by
  classical
  have hex : ∀ p ∈ P, ∃ q, HWalk H q v ∧ pnodes H q v = p := by
    intro p hp
    obtain ⟨⟨hne, -, hch⟩, -, -, hpv⟩ := hP.1 p hp
    have hlast : p.getLast hne = v := by
      rw [List.getLast?_eq_some_getLast hne] at hpv
      exact Option.some.inj hpv
    have hsplit : p.dropLast ++ [v] = p := by
      rw [← hlast]; exact List.dropLast_concat_getLast hne
    obtain ⟨q, hq, hqn⟩ := exists_hwalk_of_chain H p.dropLast v (by rw [hsplit]; exact hch)
    exact ⟨q, hq, hqn.trans hsplit⟩
  let ch : List W → List E := fun p =>
    if h : ∃ q, HWalk H q v ∧ pnodes H q v = p then Classical.choose h else []
  have hch : ∀ p ∈ P, HWalk H (ch p) v ∧ pnodes H (ch p) v = p := by
    intro p hp
    simp only [ch, dite_eq_left (hex p hp)]
    exact Classical.choose_spec (hex p hp)
  refine ⟨P.image ch, ?_, ?_⟩
  · rw [Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := P)]
    exact Finset.image_congr fun p hp => (hch p hp).2
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    exact (hch p hp).1

omit [Fintype W] in
/-- Every list that meets `A` has a suffix that starts in `A` and meets `A` nowhere else. -/
theorem exists_suffix_last_mem (A : Finset W) :
    ∀ p : List W, (∃ x ∈ p, x ∈ A) →
      ∃ l p', l ++ p' = p ∧ (∃ a ∈ A, p'.head? = some a) ∧ ∀ x ∈ p'.tail, x ∉ A
  | [], h => by simp at h
  | x :: rest, h => by
    by_cases hr : ∃ y ∈ rest, y ∈ A
    · obtain ⟨l, p', hl, hp', ht⟩ := exists_suffix_last_mem A rest hr
      exact ⟨x :: l, p', by simp [hl], hp', ht⟩
    · refine ⟨[], x :: rest, rfl, ⟨x, ?_, rfl⟩, ?_⟩
      · obtain ⟨y, hy, hyA⟩ := h
        rcases List.mem_cons.1 hy with rfl | hy'
        · exact hyA
        · exact absurd ⟨y, hy', hyA⟩ hr
      · intro y hy hyA
        exact hr ⟨y, hy, hyA⟩

omit [Fintype W] in
/-- A fan path can be shortened to a suffix that is still a fan path and that meets the source
set `A` only at its first node. -/
theorem trim_fanPath (adj : W → W → Prop) (M A : Finset W) (v : W) (p : List W)
    (hp : IsFanPath adj M A v p) :
    ∃ p', (∀ x ∈ p', x ∈ p) ∧ IsFanPath adj M A v p' ∧ ∀ x ∈ p'.tail, x ∉ A := by
  obtain ⟨⟨_, hnd, hch⟩, hM, ⟨a, ha, hpa⟩, hpv⟩ := hp
  obtain ⟨l, p', rfl, ⟨b, hb, hpb⟩, ht⟩ :=
    exists_suffix_last_mem A _ ⟨a, List.mem_of_mem_head? hpa, ha⟩
  have hne' : p' ≠ [] := by
    rintro rfl
    simp at hpb
  refine ⟨p', fun x hx => List.mem_append_right _ hx,
    ⟨⟨hne', (List.nodup_append.1 hnd).2.1, hch.right_of_append⟩,
      fun x hx => hM x (List.mem_append_right _ hx), ⟨b, hb, hpb⟩, ?_⟩, ht⟩
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (mt List.getLast?_eq_none_iff.1 hne')
  rw [List.getLast?_append, hz] at hpv
  rw [hz]
  simpa using hpv

omit [Fintype W] in
/-- Trimming every path of a fan to its last visit of `A` gives a fan of the same size whose
paths meet `A` only at their first node. -/
theorem trim_fan (adj : W → W → Prop) (M A : Finset W) (v : W) (hvA : v ∉ A)
    (P : Finset (List W)) (hP : IsFan adj M A v P) :
    ∃ P', IsFan adj M A v P' ∧ P'.card = P.card ∧ ∀ p ∈ P', ∀ x ∈ p.tail, x ∉ A := by
  classical
  let tr : List W → List W := fun p =>
    if h : ∃ p', (∀ x ∈ p', x ∈ p) ∧ IsFanPath adj M A v p' ∧ ∀ x ∈ p'.tail, x ∉ A then
      Classical.choose h else p
  have htr : ∀ p ∈ P, (∀ x ∈ tr p, x ∈ p) ∧ IsFanPath adj M A v (tr p) ∧
      ∀ x ∈ (tr p).tail, x ∉ A := by
    intro p hp
    have h := trim_fanPath adj M A v p (hP.1 p hp)
    simp only [tr, dite_eq_left h]
    exact Classical.choose_spec h
  have hinj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, tr p₁ = tr p₂ → p₁ = p₂ := by
    intro p₁ h₁ p₂ h₂ heq
    by_contra hne
    obtain ⟨-, ⟨⟨hne₁, -, -⟩, -, ⟨a, ha, hpa⟩, -⟩, -⟩ := htr p₁ h₁
    have ha₁ : a ∈ p₁ := (htr p₁ h₁).1 a (List.mem_of_mem_head? hpa)
    have ha₂ : a ∈ p₂ := (htr p₂ h₂).1 a (by rw [← heq]; exact List.mem_of_mem_head? hpa)
    have := hP.2 p₁ h₁ p₂ h₂ hne a ha₁ ha₂
    subst this
    exact hvA ha
  refine ⟨P.image tr, ⟨?_, ?_⟩, Finset.card_image_of_injOn fun p₁ h₁ p₂ h₂ => hinj p₁ h₁ p₂ h₂,
    ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (htr p hp).2.1
  · intro p' hp' q' hq' hne x hx hx'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    have hpq : p ≠ q := fun h => hne (by rw [h])
    exact hP.2 p hp q hq hpq x ((htr p hp).1 x hx) ((htr q hq).1 x hx')
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (htr p hp).2.2

omit [DecidableEq W] [Fintype W] [DecidableEq E] [Fintype E] in
/-- A hyperwalk can be extended at its start by a channel that its first node receives. -/
theorem hwalk_cons (H : DHyp W E) (e : E) (q : List E) (v : W) (hq : HWalk H q v)
    (hs : ∀ s, (pnodes H q v).head? = some s → s ∈ H.tail e) : HWalk H (e :: q) v := by
  obtain ⟨hc, hl⟩ := hq
  cases q with
  | nil =>
    refine ⟨List.IsChain.singleton e, ?_⟩
    intro e0 he0
    simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at he0
    subst he0
    exact hs v (by simp [pnodes])
  | cons e' q =>
    refine ⟨List.IsChain.cons_cons (hs _ (by simp [pnodes])) hc, ?_⟩
    intro e0 he0
    exact hl e0 (by simpa [List.getLast?_cons_cons] using he0)

end Hyperwalks

/-! ## Algorithm 1 -/

section Algorithm

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- A flood message: a table that gives, for each channel list `p`, the value that the sender
received along `p` (and its own flood value at `p = []`). -/
abbrev Msg (E : Type) : Type := List E → Bool

/-- The value received along the channel list `q` in a flood of `D` rounds that starts at round
offset `r0`, by a node with own flood value `g` whose inbox at offset `r` is `H r`. The last channel
`e` of `q = p ++ [e]` was heard at offset `r0 + |p|`, and its message is read at entry `p`. Missing
messages and lists longer than `D` read as `true`. -/
def recv (D r0 : ℕ) (g : Bool) (H : ℕ → E → Option (Msg E)) (q : List E) : Bool :=
  match q.reverse with
  | [] => g
  | e :: p =>
    if p.length < D then ((H (r0 + p.length) e).map (fun m => m p.reverse)).getD true else true

open Classical in
/-- Step (c), channel assignment of `v` for candidate faulty set `F`: channel `e` goes to the copy
`0` of its sender iff `v` received `0` along some hyperwalk that starts with `e`, continues inside
the source component `S` of `G - F`, and ends at `v`. -/
noncomputable def assignV (G : DHyp V E) (D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool)
    (e : E) : Bool :=
  !(decide (∃ rest : List E, HWalk G (e :: rest) v ∧ (∀ e' ∈ rest, G.head e' ∈ G.source F) ∧
    (e :: rest).length ≤ D ∧ rec (e :: rest) = false))

/-- The split hypergraph `G'_v` built by `v` in Step (c). -/
noncomputable def splitV (G : DHyp V E) (D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool) :
    DHyp (V × Bool) E :=
  G.split F (assignV G D F v rec)

/-- The node set `S ∪ Φ'` of the induced split hypergraph `H'_v`, where `Φ = Γ(F, S)`. -/
noncomputable def uSet (G : DHyp V E) (F : Finset V) : Finset (V × Bool) :=
  (G.source F).image (fun u => (u, false)) ∪ (inNb G.Adj F (G.source F)) ×ˢ Finset.univ

/-- The copies `Φ'` of the faulty candidates inside `uSet`. -/
noncomputable def fpSet (G : DHyp V E) (F : Finset V) : Finset (V × Bool) :=
  uSet G F ∩ DHyp.splitF F F

open Classical in
/-- Step (c), the set `Z_v`: the copies `u⁰` of `u ∈ Φ`, and the nodes `u ∈ S` from which `v`
received `0` along some hyperwalk inside `S` (for `u = v`, its own value). -/
noncomputable def zSet (G : DHyp V E) (D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool) :
    Finset (V × Bool) :=
  (inNb G.Adj F (G.source F)).image (fun u => (u, false)) ∪
    ((G.source F).filter (fun u => ∃ q, HWalk G q v ∧ (pnodes G q v).head? = some u ∧
      (∀ x ∈ pnodes G q v, x ∈ G.source F) ∧ q.length ≤ D ∧ rec q = false)).image
      (fun u => (u, false))

/-- Step (d), the test of `v`: whether `Z_v` propagates to `N_v - Φ'` in `H'_v - (N_v ∩ Φ')`, where
`N_v = (S ∪ Φ') - Z_v`. -/
def testD (G : DHyp V E) (f D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool) : Prop :=
  Propagates (splitV G D F v rec).Adj f
    (uSet G F \ ((uSet G F \ zSet G D F v rec) ∩ fpSet G F)) (zSet G D F v rec)
    ((uSet G F \ zSet G D F v rec) \ fpSet G F)

/-- Step (d), the update test of `v`: `v` received `lab` along the channel lists of a fan of at
least `f + 1` hyperwalks of `H'_v - (B ∩ Φ')` from `A` to `v` that share only `v`. -/
def fanD (G : DHyp V E) (f D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool)
    (A B : Finset (V × Bool)) (lab : Bool) : Prop :=
  ∃ Q : Finset (List E), (∀ q ∈ Q, HWalk G q v ∧ q.length ≤ D ∧ rec q = lab) ∧
    IsFan (splitV G D F v rec).Adj (uSet G F \ (B ∩ fpSet G F)) A (v, false)
      (Q.image (fun q => pnodes (splitV G D F v rec) q (v, false))) ∧
    f + 1 ≤ (Q.image (fun q => pnodes (splitV G D F v rec) q (v, false))).card

open Classical in
/-- Steps (c) and (d) of Algorithm 1 for node `v`, own value `g` and flood record `rec`, with the
repair that works inside `H'_v = G'_v[S ∪ Φ']` and only for `v ∈ S`. If `Z_v` propagates, the
label is `0` and `v` adopts it when it hears `0` along a fan from `Z_v`; otherwise the label is `1`
and `v` adopts it when it hears `1` along a fan from `N_v`. -/
noncomputable def stepD (G : DHyp V E) (f D : ℕ) (F : Finset V) (v : V) (g : Bool)
    (rec : List E → Bool) : Bool :=
  if v ∈ G.source F then
    if testD G f D F v rec then
      (if fanD G f D F v rec (zSet G D F v rec) (uSet G F \ zSet G D F v rec) false then false
        else g)
    else
      (if fanD G f D F v rec (uSet G F \ zSet G D F v rec) (zSet G D F v rec) true then true
        else g)
  else g

/-- Step (f), the update test of `v ∉ S ∪ F`: `v` received `b` along the channel lists of a fan of
at least `f + 1` hyperwalks of `G - F` from `S` to `v` that share only `v`. -/
def fanF (G : DHyp V E) (f D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool) (b : Bool) :
    Prop :=
  ∃ Q : Finset (List E), (∀ q ∈ Q, HWalk G q v ∧ q.length ≤ D ∧ rec q = b) ∧
    IsFan G.Adj (Finset.univ \ F) (G.source F) v (Q.image (fun q => pnodes G q v)) ∧
    f + 1 ≤ (Q.image (fun q => pnodes G q v)).card

open Classical in
/-- The end-of-phase value of `v`: the Step (d) value `gm` inside `S`, the old value `g` inside `F`,
and the Step (f) update elsewhere, driven by the record `rec` of the second flood. -/
noncomputable def stepEnd (G : DHyp V E) (f D : ℕ) (F : Finset V) (v : V) (g gm : Bool)
    (rec : List E → Bool) : Bool :=
  if v ∈ G.source F then gm
  else if v ∈ F then g
  else if fanF G f D F v rec false then false
  else if fanF G f D F v rec true then true
  else g

/-- The flood guarantee for one flood with non-faulty values `g`, faulty set `Fs` and records
`rec`: a non-faulty node hears its own value on the trivial hyperwalk, and along any hyperwalk of
length at most `D` whose internal nodes are non-faulty it hears the value of a non-faulty source,
or the value `c e` that a faulty source put on the first channel `e`. -/
def FloodOK (G : DHyp V E) (D : ℕ) (Fs : Finset V) (g : V → Bool) (c : E → Bool)
    (rec : V → List E → Bool) : Prop :=
  ∀ v, v ∉ Fs → rec v [] = g v ∧
    ∀ e rest, HWalk G (e :: rest) v → (∀ e' ∈ rest, G.head e' ∉ Fs) → (e :: rest).length ≤ D →
      rec v (e :: rest) = if G.head e ∈ Fs then c e else g (G.head e)

omit [DecidableEq E] [Fintype E] in
/-- A hyperwalk of `G` ending at `v` is a hyperwalk of every split of `G`, ending at `(v, false)`. -/
theorem hwalk_split (G : DHyp V E) (X : Finset V) (a : E → Bool) (q : List E) (v : V)
    (h : HWalk G q v) : HWalk (G.split X a) q (v, false) := by
  obtain ⟨hc, hl⟩ := h
  refine ⟨hc.imp ?_, ?_⟩
  · intro e e' hee'
    simp only [DHyp.split, DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hee'⟩
    by_cases hx : G.head e' ∈ X <;> simp [hx]
  · intro e he
    simp only [DHyp.split, DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by simp, hl e he⟩

omit [DecidableEq E] [Fintype E] in
/-- A hyperwalk of a split of `G` ending at `(v, false)` is a hyperwalk of `G` ending at `v`. -/
theorem hwalk_of_split (G : DHyp V E) (X : Finset V) (a : E → Bool) (q : List E) (v : V)
    (h : HWalk (G.split X a) q (v, false)) : HWalk G q v := by
  obtain ⟨hc, hl⟩ := h
  refine ⟨hc.imp ?_, ?_⟩
  · intro e e' hee'
    simp only [DHyp.split, Finset.mem_filter] at hee'
    exact hee'.2
  · intro e he
    have := hl e he
    simp only [DHyp.split, Finset.mem_filter] at this
    exact this.2

omit [DecidableEq E] [Fintype E] in
/-- The nodes of a hyperwalk in a split of `G` project to its nodes in `G`. -/
theorem pnodes_split_map (G : DHyp V E) (X : Finset V) (a : E → Bool) (q : List E) (v : V) :
    (pnodes (G.split X a) q (v, false)).map Prod.fst = pnodes G q v := by
  simp [pnodes, DHyp.split, Function.comp_def]

omit [Fintype V] [DecidableEq E] [Fintype E] in
/-- Along a hyperwalk with only non-faulty nodes, a flood record holds the value of its first
node. -/
theorem flood_clean (G : DHyp V E) (D : ℕ) (Fs : Finset V) (g : V → Bool) (c : E → Bool)
    (rec : V → List E → Bool) (h : FloodOK G D Fs g c rec) (v : V) (hv : v ∉ Fs) (q : List E)
    (hq : HWalk G q v) (hlen : q.length ≤ D) (hcl : ∀ x ∈ pnodes G q v, x ∉ Fs) (w : V)
    (hw : (pnodes G q v).head? = some w) : rec v q = g w := by
  cases q with
  | nil =>
    simp only [pnodes, List.map_nil, List.nil_append, List.head?_cons, Option.some.injEq] at hw
    subst hw
    exact (h v hv).1
  | cons e rest =>
    simp only [pnodes, List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at hw
    have hhe : G.head e ∉ Fs := hcl _ (by simp [pnodes])
    have hrest : ∀ e' ∈ rest, G.head e' ∉ Fs := fun e' he' =>
      hcl _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ he')))
    rw [(h v hv).2 e rest hq hrest hlen, ite_eq_right hhe, hw]

omit [Fintype V] in
/-- Pigeonhole for fans: if a projection `π` is injective on the node set `M` of a fan with at
least `f + 1` paths, and the terminal projects outside `Fs` with `|Fs| ≤ f`, then some path of the
fan projects entirely outside `Fs`. -/
theorem fan_clean_path {W : Type} [DecidableEq W] (adj : W → W → Prop) (M A : Finset W) (v0 : W)
    (P : Finset (List W)) (hP : IsFan adj M A v0 P) (f : ℕ) (hcard : f + 1 ≤ P.card)
    (π : W → V) (hπ : ∀ x ∈ M, ∀ y ∈ M, π x = π y → x = y) (Fs : Finset V) (hFs : Fs.card ≤ f)
    (hv0 : π v0 ∉ Fs) : ∃ p ∈ P, ∀ x ∈ p, π x ∉ Fs := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_not] at hcon
  let sel : List W → W := fun p => if h : ∃ x ∈ p, π x ∈ Fs then Classical.choose h else v0
  have hsel : ∀ p ∈ P, sel p ∈ p ∧ π (sel p) ∈ Fs := by
    intro p hp
    obtain ⟨x, hx, hxF⟩ := hcon p hp
    have h : ∃ x ∈ p, π x ∈ Fs := ⟨x, hx, hxF⟩
    simp only [sel, dite_eq_left h]
    exact Classical.choose_spec h
  have hle : P.card ≤ Fs.card := by
    refine Finset.card_le_card_of_injOn (fun p => π (sel p)) (fun p hp => (hsel p hp).2) ?_
    intro p hp q hq hpq
    by_contra hne
    have hpM := (hP.1 p hp).2.1 _ (hsel p hp).1
    have hqM := (hP.1 q hq).2.1 _ (hsel q hq).1
    have hs := hπ _ hpM _ hqM hpq
    have hq' : sel p ∈ q := by rw [hs]; exact (hsel q hq).1
    have := hP.2 p hp q hq hne _ (hsel p hp).1 hq'
    exact hv0 (this ▸ (hsel p hp).2)
  omega

omit [DecidableEq E] in
/-- Membership in `uSet`: unsplit nodes of `S`, and both copies of the nodes of `Φ = Γ(F, S)`. -/
theorem mem_uSet (G : DHyp V E) (F : Finset V) (a : V) (b : Bool) :
    (a, b) ∈ uSet G F ↔ (a ∈ G.source F ∧ b = false) ∨ a ∈ inNb G.Adj F (G.source F) := by
  simp only [uSet, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    and_true, Prod.mk.injEq]
  constructor
  · rintro (⟨x, hx, rfl, rfl⟩ | h)
    · exact Or.inl ⟨hx, rfl⟩
    · exact Or.inr h
  · rintro (⟨hx, rfl⟩ | h)
    · exact Or.inl ⟨a, hx, rfl, rfl⟩
    · exact Or.inr h

omit [DecidableEq E] in
/-- The node set of the Step (d) fans meets every node of `G` at most once, when the removed set
is `N_v` or `Z_v`: exactly one copy of each node of `Φ` survives. -/
theorem fst_injOn_uSet (G : DHyp V E) (D : ℕ) (F : Finset V) (v : V) (rec : List E → Bool)
    (B : Finset (V × Bool))
    (hB : B = uSet G F \ zSet G D F v rec ∨ B = zSet G D F v rec) :
    ∀ x ∈ uSet G F \ (B ∩ fpSet G F), ∀ y ∈ uSet G F \ (B ∩ fpSet G F), x.1 = y.1 → x = y := by
  rintro ⟨a, b⟩ hx ⟨a', b'⟩ hy hab
  simp only at hab
  subst hab
  by_cases hbb : b = b'
  · rw [hbb]
  · exfalso
    have hT : (a, true) ∈ uSet G F \ (B ∩ fpSet G F) := by
      cases b <;> cases b' <;> simp_all
    have hF : (a, false) ∈ uSet G F \ (B ∩ fpSet G F) := by
      cases b <;> cases b' <;> simp_all
    have hΦ : a ∈ inNb G.Adj F (G.source F) := by
      rcases (mem_uSet G F a true).1 (Finset.mem_sdiff.1 hT).1 with ⟨-, h⟩ | h
      · exact absurd h (by decide)
      · exact h
    have haF : a ∈ F := (mem_inNb.1 hΦ).1
    have hfp : ∀ c, (a, c) ∈ fpSet G F := by
      intro c
      refine Finset.mem_inter.2 ⟨(mem_uSet G F a c).2 (Or.inr hΦ), ?_⟩
      simp [DHyp.splitF, DHyp.splitNodes, haF]
    have hzF : (a, false) ∈ zSet G D F v rec := by
      simp only [zSet, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨a, hΦ, rfl⟩
    have hzT : (a, true) ∉ zSet G D F v rec := by
      simp [zSet]
    rcases hB with rfl | rfl
    · apply (Finset.mem_sdiff.1 hT).2
      refine Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hT).1, hzT⟩, hfp true⟩
    · exact (Finset.mem_sdiff.1 hF).2 (Finset.mem_inter.2 ⟨hzF, hfp false⟩)

omit [DecidableEq E] in
/-- A Step (d) fan certifies its label: the label is the start value of some non-faulty node. -/
theorem fanD_valid (G : DHyp V E) (f D : ℕ) (Fs F : Finset V) (hFs : Fs.card ≤ f)
    (g : V → Bool) (c : E → Bool) (rec : V → List E → Bool) (h : FloodOK G D Fs g c rec)
    (v : V) (hv : v ∉ Fs) (A B : Finset (V × Bool)) (lab : Bool)
    (hB : B = uSet G F \ zSet G D F v (rec v) ∨ B = zSet G D F v (rec v))
    (hfan : fanD G f D F v (rec v) A B lab) : ∃ w, w ∉ Fs ∧ lab = g w := by
  obtain ⟨Q, hQ, hfanQ, hcard⟩ := hfan
  obtain ⟨p, hp, hpcl⟩ := fan_clean_path _ _ _ _ _ hfanQ f hcard Prod.fst
    (fst_injOn_uSet G D F v (rec v) B hB) Fs hFs hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hqw, hql, hqr⟩ := hQ q hq
  have hcl : ∀ x ∈ pnodes G q v, x ∉ Fs := by
    intro x hx
    rw [← pnodes_split_map G F (assignV G D F v (rec v)) q v] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hpcl y hy
  obtain ⟨w, hw⟩ := exists_head_pnodes G q v
  exact ⟨w, hcl w (List.mem_of_mem_head? hw),
    hqr.symm.trans (flood_clean G D Fs g c rec h v hv q hqw hql hcl w hw)⟩

omit [DecidableEq E] [Fintype E] in
/-- A Step (f) fan certifies its value: it is the value of some non-faulty node. -/
theorem fanF_valid (G : DHyp V E) (f D : ℕ) (Fs F : Finset V) (hFs : Fs.card ≤ f)
    (g : V → Bool) (c : E → Bool) (rec : V → List E → Bool) (h : FloodOK G D Fs g c rec)
    (v : V) (hv : v ∉ Fs) (b : Bool) (hfan : fanF G f D F v (rec v) b) :
    ∃ w, w ∉ Fs ∧ b = g w := by
  obtain ⟨Q, hQ, hfanQ, hcard⟩ := hfan
  obtain ⟨p, hp, hpcl⟩ := fan_clean_path _ _ _ _ _ hfanQ f hcard id
    (fun x _ y _ hxy => hxy) Fs hFs hv
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hqw, hql, hqr⟩ := hQ q hq
  obtain ⟨w, hw⟩ := exists_head_pnodes G q v
  exact ⟨w, hpcl w (List.mem_of_mem_head? hw),
    hqr.symm.trans (flood_clean G D Fs g c rec h v hv q hqw hql hpcl w hw)⟩

omit [DecidableEq E] in
/-- **Lemma 7.7, Step (d).** The Step (d) value of a non-faulty node is the start value of some
non-faulty node. -/
theorem stepD_valid (G : DHyp V E) (f D : ℕ) (Fs F : Finset V) (hFs : Fs.card ≤ f)
    (g : V → Bool) (c : E → Bool) (rec : V → List E → Bool) (h : FloodOK G D Fs g c rec)
    (v : V) (hv : v ∉ Fs) : ∃ w, w ∉ Fs ∧ stepD G f D F v (g v) (rec v) = g w := by
  unfold stepD
  split_ifs with h1 h2 h3 h4
  · obtain ⟨w, hw, hw'⟩ := fanD_valid G f D Fs F hFs g c rec h v hv _ _ false (Or.inl rfl) h3
    exact ⟨w, hw, hw'⟩
  · exact ⟨v, hv, rfl⟩
  · obtain ⟨w, hw, hw'⟩ := fanD_valid G f D Fs F hFs g c rec h v hv _ _ true (Or.inr rfl) h4
    exact ⟨w, hw, hw'⟩
  · exact ⟨v, hv, rfl⟩
  · exact ⟨v, hv, rfl⟩

omit [DecidableEq E] in
/-- Two nodes of the source component `S` of `G - F` are joined by a hyperwalk inside `S` whose
nodes are distinct (Lemma 7.4, and the paths that Step (c) looks for). -/
theorem source_hwalk (G : DHyp V E) (f : ℕ) (F : Finset V) (hF : F.card ≤ f)
    (h : DLCR G.Adj Finset.univ F f) {s u : V} (hs : s ∈ G.source F) (hu : u ∈ G.source F) :
    ∃ q, HWalk G q u ∧ (pnodes G q u).head? = some s ∧ (∀ x ∈ pnodes G q u, x ∈ G.source F) ∧
      q.length + 1 ≤ Fintype.card V := by
  classical
  have hr := G.source_reach f F hF h hs hu
  obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
  have hS : ∀ x ∈ s :: l, x ∈ G.source F :=
    List.IsChain.backwards_induction (fun x => x ∈ G.source F) (s :: l) hch
      (fun x y hxy hy => DHyp.mem_source_of_adj hy hxy.1 hxy.2.2)
      (fun _ => by rw [hlast]; exact hu)
  obtain ⟨p, ⟨hpne, hpnd, hpch⟩, hph, hpl, hpsub⟩ := exists_path_of_walk G.Adj (s :: l)
    (List.cons_ne_nil _ _) (hch.imp fun x y hxy => hxy.2.2)
  have hpl' : p.getLast hpne = u := by
    have h1 : (s :: l).getLast? = some u := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast]
    rw [← hpl, List.getLast?_eq_some_getLast hpne] at h1
    exact Option.some.inj h1
  have hsplit : p.dropLast ++ [u] = p := by
    rw [← hpl']
    exact List.dropLast_concat_getLast hpne
  obtain ⟨q, hq, hqn⟩ := exists_hwalk_of_chain G p.dropLast u (by rw [hsplit]; exact hpch)
  rw [hsplit] at hqn
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [hqn, hph]
    rfl
  · intro x hx
    rw [hqn] at hx
    exact hS x (hpsub x hx)
  · exact length_lt_of_nodup G q u (by rw [hqn]; exact hpnd)

open Classical in
/-- The common channel assignment of the non-faulty nodes of `S` in the phase whose candidate set
is the actual faulty set (Lemma E.2): a channel whose receivers meet `S` goes to the copy named by
the value `c e` that its faulty sender put on it, and every other channel goes to copy `1`. -/
noncomputable def aStar (G : DHyp V E) (F : Finset V) (c : E → Bool) (e : E) : Bool :=
  if ∃ s ∈ G.source F, s ∈ G.tail e then c e else true

/-- The common set `Z` of Lemma E.3: the copies `u⁰` of `u ∈ Φ`, and the nodes of `S` that start
the phase with value `0`. -/
noncomputable def zStar (G : DHyp V E) (F : Finset V) (g : V → Bool) : Finset (V × Bool) :=
  (inNb G.Adj F (G.source F)).image (fun u => (u, false)) ∪
    ((G.source F).filter (fun u => g u = false)).image (fun u => (u, false))

omit [DecidableEq E] in
/-- Membership in `zStar`. -/
theorem mem_zStar (G : DHyp V E) (F : Finset V) (g : V → Bool) (a : V) (b : Bool) :
    (a, b) ∈ zStar G F g ↔
      b = false ∧ (a ∈ inNb G.Adj F (G.source F) ∨ (a ∈ G.source F ∧ g a = false)) := by
  simp only [zStar, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, hu, rfl, rfl⟩)
    · exact ⟨rfl, Or.inl hu⟩
    · exact ⟨rfl, Or.inr hu⟩
  · rintro ⟨rfl, hu | hu⟩
    · exact Or.inl ⟨a, hu, rfl, rfl⟩
    · exact Or.inr ⟨a, hu, rfl, rfl⟩

omit [DecidableEq E] [Fintype E] in
/-- Splits whose assignments agree on the channels of split senders are equal. -/
theorem split_congr (G : DHyp V E) (X : Finset V) (a a' : E → Bool)
    (h : ∀ e, G.head e ∈ X → a e = a' e) : G.split X a = G.split X a' := by
  unfold DHyp.split
  congr 1
  funext e
  by_cases hx : G.head e ∈ X
  · rw [ite_eq_left hx, ite_eq_left hx, h e hx]
  · rw [ite_eq_right hx, ite_eq_right hx]

omit [DecidableEq E] in
/-- **Lemma E.2.** In the phase whose candidate set is the actual faulty set, every non-faulty node
of `S` assigns every channel of a faulty sender as `aStar` does. -/
theorem assignV_eq (G : DHyp V E) (f D : ℕ) (hD : 2 * Fintype.card V ≤ D) (hG : G.LCRHyper f)
    (Fs : Finset V) (hFs : Fs.card ≤ f) (g : V → Bool) (c : E → Bool)
    (recB : V → List E → Bool) (hB : FloodOK G D Fs g c recB) (w : V) (hw : w ∈ G.source Fs)
    (e : E) (he : G.head e ∈ Fs) : assignV G D Fs w (recB w) e = aStar G Fs c e := by
  classical
  have hdlcr := G.dlcr_of_lcrWith f Fs (hG Fs hFs)
  have hwF : w ∉ Fs := (DHyp.mem_source.1 hw).1
  have key : (∃ rest : List E, HWalk G (e :: rest) w ∧ (∀ e' ∈ rest, G.head e' ∈ G.source Fs) ∧
      (e :: rest).length ≤ D ∧ recB w (e :: rest) = false) ↔
      (∃ s ∈ G.source Fs, s ∈ G.tail e) ∧ c e = false := by
    constructor
    · rintro ⟨rest, hwk, hrest, hlen, hrec⟩
      have hval := (hB w hwF).2 e rest hwk
        (fun e' he' => (DHyp.mem_source.1 (hrest e' he')).1) hlen
      rw [hrec, ite_eq_left he] at hval
      refine ⟨?_, hval.symm⟩
      cases rest with
      | nil => exact ⟨w, hw, hwk.2 e (by simp)⟩
      | cons e' rest =>
        exact ⟨G.head e', hrest e' (by simp), (List.isChain_cons_cons.1 hwk.1).1⟩
    · rintro ⟨⟨s, hs, hse⟩, hce⟩
      obtain ⟨q, hq, hqh, hqS, hql⟩ := source_hwalk G f Fs hFs hdlcr hs hw
      have hwk : HWalk G (e :: q) w :=
        hwalk_cons G e q w hq (fun s' hs' => (Option.some.inj (hqh.symm.trans hs')) ▸ hse)
      have hrest : ∀ e' ∈ q, G.head e' ∈ G.source Fs := fun e' he' =>
        hqS _ (List.mem_append_left _ (List.mem_map_of_mem he'))
      have hlen : (e :: q).length ≤ D := by
        simp only [List.length_cons]
        omega
      refine ⟨q, hwk, hrest, hlen, ?_⟩
      rw [(hB w hwF).2 e q hwk (fun e' he' => (DHyp.mem_source.1 (hrest e' he')).1) hlen,
        ite_eq_left he, hce]
  unfold assignV aStar
  by_cases h1 : ∃ s ∈ G.source Fs, s ∈ G.tail e
  · rw [ite_eq_left h1]
    by_cases h2 : c e = false
    · rw [decide_eq_true (key.2 ⟨h1, h2⟩), h2]
      rfl
    · rw [decide_eq_false (fun h => h2 (key.1 h).2)]
      cases hce : c e
      · exact absurd hce h2
      · rfl
  · rw [ite_eq_right h1, decide_eq_false (fun h => h1 (key.1 h).1)]
    rfl

omit [DecidableEq E] in
/-- **Lemma E.3.** In the phase whose candidate set is the actual faulty set, every non-faulty node
of `S` computes the set `Z_v = zStar`. -/
theorem zSet_eq (G : DHyp V E) (f D : ℕ) (hD : 2 * Fintype.card V ≤ D) (hG : G.LCRHyper f)
    (Fs : Finset V) (hFs : Fs.card ≤ f) (g : V → Bool) (c : E → Bool)
    (recB : V → List E → Bool) (hB : FloodOK G D Fs g c recB) (w : V) (hw : w ∈ G.source Fs) :
    zSet G D Fs w (recB w) = zStar G Fs g := by
  classical
  have hdlcr := G.dlcr_of_lcrWith f Fs (hG Fs hFs)
  have hwF : w ∉ Fs := (DHyp.mem_source.1 hw).1
  have key : ∀ x ∈ G.source Fs, (∃ q, HWalk G q w ∧ (pnodes G q w).head? = some x ∧
      (∀ y ∈ pnodes G q w, y ∈ G.source Fs) ∧ q.length ≤ D ∧ recB w q = false) ↔
      g x = false := by
    intro x hx
    constructor
    · rintro ⟨q, hq, hqh, hqS, hql, hrec⟩
      rw [← hrec, flood_clean G D Fs g c recB hB w hwF q hq hql
        (fun y hy => (DHyp.mem_source.1 (hqS y hy)).1) x hqh]
    · intro hx'
      obtain ⟨q, hq, hqh, hqS, hql⟩ := source_hwalk G f Fs hFs hdlcr hx hw
      have hql' : q.length ≤ D := by omega
      refine ⟨q, hq, hqh, hqS, hql', ?_⟩
      rw [flood_clean G D Fs g c recB hB w hwF q hq hql'
        (fun y hy => (DHyp.mem_source.1 (hqS y hy)).1) x hqh, hx']
  ext ⟨x, b⟩
  rw [mem_zStar]
  simp only [zSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro (⟨u, hu, rfl, rfl⟩ | ⟨u, ⟨hu, hq⟩, rfl, rfl⟩)
    · exact ⟨rfl, Or.inl hu⟩
    · exact ⟨rfl, Or.inr ⟨hu, (key u hu).1 hq⟩⟩
  · rintro ⟨rfl, hu | ⟨hu, hg⟩⟩
    · exact Or.inl ⟨x, hu, rfl, rfl⟩
    · exact Or.inr ⟨x, ⟨hu, (key x hu).2 hg⟩, rfl, rfl⟩

omit [DecidableEq E] in
/-- **Lemma 7.5 for `H'`.** Condition LCR-hyper gives the propagation condition on the induced
split hypergraph `G'[S ∪ Φ']`, for every assignment: no node outside `S ∪ Φ'` has an
out-neighbour in `S`, since `S` is a source component of `G - F`. -/
theorem dab_uSet (G : DHyp V E) (f : ℕ) (hG : G.LCRHyper f) (Fs : Finset V) (hFs : Fs.card ≤ f)
    (a : E → Bool) : DAB (G.split Fs a).Adj (uSet G Fs) (fpSet G Fs) f := by
  classical
  have h1 := hG Fs hFs Fs (Finset.Subset.refl _) a
  have hsub : uSet G Fs ⊆ DHyp.splitNodes Fs := by
    rintro ⟨x, b⟩ hx
    simp only [DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases (mem_uSet G Fs x b).1 hx with ⟨-, rfl⟩ | h
    · exact Or.inl rfl
    · exact Or.inr (mem_inNb.1 h).1
  refine dab_of_dlcr _ _ _ f (dlcr_restrict _ h1 hsub ?_)
  rintro ⟨y, yb⟩ hy hyU ⟨x, xb⟩ hxU hxF ⟨e, he, hxe⟩
  simp only [DHyp.split, Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  simp only [DHyp.split, Finset.mem_filter] at hxe
  have hxS : x ∈ G.source Fs ∧ xb = false := by
    rcases (mem_uSet G Fs x xb).1 hxU with h | h
    · exact h
    · exfalso
      apply hxF
      simp [DHyp.splitF, DHyp.splitNodes, (mem_inNb.1 h).1]
  obtain ⟨hxS, rfl⟩ := hxS
  have hadj : G.Adj (G.head e) x := ⟨e, rfl, hxe.2⟩
  by_cases hyF : G.head e ∈ Fs
  · exact hyU ((mem_uSet G Fs _ _).2 (Or.inr (mem_inNb.2 ⟨hyF, x, hxS, hadj⟩)))
  · have hyS := DHyp.mem_source_of_adj hxS hyF hadj
    have hyb : yb = false := by
      simp only [DHyp.splitNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rcases hy with h | h
      · exact h
      · exact absurd h hyF
    subst hyb
    exact hyU ((mem_uSet G Fs _ _).2 (Or.inl ⟨hyS, rfl⟩))

/-- **Lemma 7.8, fan construction.** In the phase whose candidate set is the actual faulty set,
let `A` be one side of the common partition of `S ∪ Φ'`, all of whose nodes carry the label
`lab`. A fan of `f + 1` paths from `A` to `(w, 0)` inside `H' - (B ∩ Φ')` gives `w` the label
`lab` along `f + 1` hyperwalks: after trimming each path at its last node in `A`, its internal
nodes lie in `S`, and its first channel carries `lab`. -/
theorem fan_of_fan (G : DHyp V E) (f D : ℕ) (hD : 2 * Fintype.card V ≤ D) (Fs : Finset V)
    (g : V → Bool) (c : E → Bool) (recB : V → List E → Bool) (hB : FloodOK G D Fs g c recB)
    (A B : Finset (V × Bool)) (lab : Bool) (hcov : ∀ x ∈ uSet G Fs, x ∉ A → x ∈ B)
    (hAnf : ∀ a b, (a, b) ∈ A → a ∉ Fs → g a = lab)
    (hAf : ∀ a b, (a, b) ∈ A → a ∈ Fs → b = lab)
    (w : V) (hw : w ∈ G.source Fs) (hwA : (w, false) ∉ A) (P : Finset (List (V × Bool)))
    (hP : IsFan (G.split Fs (aStar G Fs c)).Adj (uSet G Fs \ (B ∩ fpSet G Fs)) A (w, false) P)
    (hcard : f + 1 ≤ P.card) :
    ∃ Q : Finset (List E), (∀ q ∈ Q, HWalk G q w ∧ q.length ≤ D ∧ recB w q = lab) ∧
      IsFan (G.split Fs (aStar G Fs c)).Adj (uSet G Fs \ (B ∩ fpSet G Fs)) A (w, false)
        (Q.image (fun q => pnodes (G.split Fs (aStar G Fs c)) q (w, false))) ∧
      f + 1 ≤ (Q.image (fun q => pnodes (G.split Fs (aStar G Fs c)) q (w, false))).card := by
  classical
  set H' := G.split Fs (aStar G Fs c) with hH'
  set M := uSet G Fs \ (B ∩ fpSet G Fs) with hM
  have hwF : w ∉ Fs := (DHyp.mem_source.1 hw).1
  obtain ⟨P', hP', hcard', htail⟩ := trim_fan H'.Adj M A (w, false) hwA P hP
  obtain ⟨Q, hQP, hQw⟩ := exists_hwalks_of_fan H' M A (w, false) P' hP'
  have hint : ∀ x ∈ M, x ∉ A → x.1 ∈ G.source Fs := by
    rintro ⟨x, xb⟩ hxM hxA
    obtain ⟨hxU, hxBF⟩ := Finset.mem_sdiff.1 hxM
    have hxB := hcov _ hxU hxA
    rcases (mem_uSet G Fs x xb).1 hxU with ⟨h, -⟩ | h
    · exact h
    · exfalso
      apply hxBF
      refine Finset.mem_inter.2 ⟨hxB, Finset.mem_inter.2 ⟨hxU, ?_⟩⟩
      simp [DHyp.splitF, DHyp.splitNodes, (mem_inNb.1 h).1]
  refine ⟨Q, ?_, by rw [hQP]; exact hP', by rw [hQP, hcard']; exact hcard⟩
  intro q hq
  have hpq : pnodes H' q (w, false) ∈ P' := by
    rw [← hQP]
    exact Finset.mem_image_of_mem _ hq
  obtain ⟨⟨_, hnd, _⟩, hpM, ⟨a0, ha0, hph⟩, -⟩ := hP'.1 _ hpq
  have htl := htail _ hpq
  have hwk : HWalk G q w := hwalk_of_split G Fs _ q w (hQw q hq)
  have hlen : q.length ≤ D := by
    have := length_lt_of_nodup H' q (w, false) hnd
    simp only [Fintype.card_prod, Fintype.card_bool] at this
    omega
  refine ⟨hwk, hlen, ?_⟩
  cases q with
  | nil =>
    exfalso
    simp only [pnodes, List.map_nil, List.nil_append, List.head?_cons, Option.some.injEq] at hph
    exact hwA (hph ▸ ha0)
  | cons e rest =>
    have he0 : H'.head e = a0 := by simpa [pnodes] using hph
    have hrest : ∀ e' ∈ rest, G.head e' ∈ G.source Fs := by
      intro e' he'
      have hmem : H'.head e' ∈ (pnodes H' (e :: rest) (w, false)).tail := by
        simp only [pnodes, List.map_cons, List.cons_append, List.tail_cons]
        exact List.mem_append_left _ (List.mem_map_of_mem he')
      have := hint _ (hpM _ (List.mem_of_mem_tail hmem)) (htl _ hmem)
      simpa [hH', DHyp.split] using this
    rw [(hB w hwF).2 e rest hwk (fun e' he' => (DHyp.mem_source.1 (hrest e' he')).1) hlen]
    by_cases hhe : G.head e ∈ Fs
    · rw [ite_eq_left hhe]
      have hab : H'.head e = (G.head e, aStar G Fs c e) := by simp [hH', DHyp.split, hhe]
      have hmemA : (G.head e, aStar G Fs c e) ∈ A := by
        rw [← hab, he0]
        exact ha0
      have hlab : aStar G Fs c e = lab := hAf _ _ hmemA hhe
      have hS : ∃ s ∈ G.source Fs, s ∈ G.tail e := by
        cases rest with
        | nil => exact ⟨w, hw, hwk.2 e (by simp)⟩
        | cons e' rest' =>
          exact ⟨G.head e', hrest e' (by simp), (List.isChain_cons_cons.1 hwk.1).1⟩
      unfold aStar at hlab
      rw [ite_eq_left hS] at hlab
      exact hlab
    · rw [ite_eq_right hhe]
      have hab : H'.head e = (G.head e, false) := by simp [hH', DHyp.split, hhe]
      have hmemA : (G.head e, false) ∈ A := by
        rw [← hab, he0]
        exact ha0
      exact hAnf _ _ hmemA hhe

/-- **Lemma 7.8, Step (d).** In the phase whose candidate set is the actual faulty set, all
non-faulty nodes of `S` end Step (d) with the same value. -/
theorem stepD_agree (G : DHyp V E) (f D : ℕ) (hD : 2 * Fintype.card V ≤ D) (hG : G.LCRHyper f)
    (Fs : Finset V) (hFs : Fs.card ≤ f) (g : V → Bool) (c : E → Bool)
    (recB : V → List E → Bool) (hB : FloodOK G D Fs g c recB) :
    ∃ τ, ∀ w ∈ G.source Fs, stepD G f D Fs w (g w) (recB w) = τ := by
  classical
  set H' := G.split Fs (aStar G Fs c) with hH'
  set U := uSet G Fs with hU
  set Fp := fpSet G Fs with hFp
  set Z := zStar G Fs g with hZ
  have hZU : Z ⊆ U := by
    rintro ⟨x, b⟩ hx
    obtain ⟨rfl, hx | ⟨hx, -⟩⟩ := (mem_zStar G Fs g x b).1 hx
    · exact (mem_uSet G Fs x false).2 (Or.inr hx)
    · exact (mem_uSet G Fs x false).2 (Or.inl ⟨hx, rfl⟩)
  have hsplit : ∀ w ∈ G.source Fs, splitV G D Fs w (recB w) = H' := fun w hw =>
    split_congr G Fs _ _ (fun e he => assignV_eq G f D hD hG Fs hFs g c recB hB w hw e he)
  have hzs : ∀ w ∈ G.source Fs, zSet G D Fs w (recB w) = Z := fun w hw =>
    zSet_eq G f D hD hG Fs hFs g c recB hB w hw
  refine ⟨if Propagates H'.Adj f (U \ ((U \ Z) ∩ Fp)) Z ((U \ Z) \ Fp) then false else true, ?_⟩
  intro w hw
  have hwF : w ∉ Fs := (DHyp.mem_source.1 hw).1
  have hwΦ : w ∉ inNb G.Adj Fs (G.source Fs) := fun h => hwF (mem_inNb.1 h).1
  have hwU : (w, false) ∈ U := (mem_uSet G Fs w false).2 (Or.inl ⟨hw, rfl⟩)
  have hwFp : (w, false) ∉ Fp := by
    intro h
    have := (Finset.mem_inter.1 h).2
    simp only [DHyp.splitF, Finset.mem_filter] at this
    exact hwF this.2
  have hwZ : (w, false) ∈ Z ↔ g w = false := by
    rw [hZ, mem_zStar]
    constructor
    · rintro ⟨-, h | ⟨-, h⟩⟩
      · exact absurd h hwΦ
      · exact h
    · intro h
      exact ⟨rfl, Or.inr ⟨hw, h⟩⟩
  unfold stepD testD fanD
  rw [ite_eq_left hw, hsplit w hw, hzs w hw]
  by_cases ht : Propagates H'.Adj f (U \ ((U \ Z) ∩ Fp)) Z ((U \ Z) \ Fp)
  · rw [ite_eq_left ht, ite_eq_left ht]
    by_cases hgw : g w = false
    · split_ifs
      · rfl
      · exact hgw
    · have hwB : (w, false) ∈ (U \ Z) \ Fp :=
        Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hwU, fun h => hgw (hwZ.1 h)⟩, hwFp⟩
      obtain ⟨P, hP, hcard⟩ := ht _ hwB
      refine ite_eq_left (fan_of_fan G f D hD Fs g c recB hB Z (U \ Z) false
        (fun x hx hxZ => Finset.mem_sdiff.2 ⟨hx, hxZ⟩) ?_ ?_ w hw (fun h => hgw (hwZ.1 h)) P hP
        hcard)
      · intro a b hab haF
        obtain ⟨-, h | ⟨-, h⟩⟩ := (mem_zStar G Fs g a b).1 hab
        · exact absurd (mem_inNb.1 h).1 haF
        · exact h
      · intro a b hab _
        exact ((mem_zStar G Fs g a b).1 hab).1
  · rw [ite_eq_right ht, ite_eq_right ht]
    have hdab := dab_uSet G f hG Fs hFs (aStar G Fs c) Z (U \ Z)
      ⟨Finset.union_sdiff_of_subset hZU, Finset.disjoint_sdiff⟩
    have hprop : Propagates H'.Adj f (U \ (Z ∩ Fp)) (U \ Z) (Z \ Fp) := hdab.resolve_left ht
    by_cases hgw : g w = true
    · split_ifs
      · rfl
      · exact hgw
    · have hgw' : g w = false := by simpa using hgw
      have hwZ' : (w, false) ∈ Z \ Fp := Finset.mem_sdiff.2 ⟨hwZ.2 hgw', hwFp⟩
      obtain ⟨P, hP, hcard⟩ := hprop _ hwZ'
      refine ite_eq_left (fan_of_fan G f D hD Fs g c recB hB (U \ Z) Z true
        (fun x hx hxA => by_contra fun hxZ => hxA (Finset.mem_sdiff.2 ⟨hx, hxZ⟩)) ?_ ?_ w hw
        (fun h => (Finset.mem_sdiff.1 h).2 (hwZ.2 hgw')) P hP hcard)
      · intro a b hab haF
        obtain ⟨haU, haZ⟩ := Finset.mem_sdiff.1 hab
        rcases (mem_uSet G Fs a b).1 haU with ⟨haS, rfl⟩ | h
        · cases hga : g a
          · exact absurd ((mem_zStar G Fs g a false).2 ⟨rfl, Or.inr ⟨haS, hga⟩⟩) haZ
          · rfl
        · exact absurd (mem_inNb.1 h).1 haF
      · intro a b hab haF
        obtain ⟨haU, haZ⟩ := Finset.mem_sdiff.1 hab
        rcases (mem_uSet G Fs a b).1 haU with ⟨haS, -⟩ | h
        · exact absurd haF (DHyp.mem_source.1 haS).1
        · cases b
          · exact absurd ((mem_zStar G Fs g a false).2 ⟨rfl, Or.inl h⟩) haZ
          · rfl

/-- **Lemma 7.8, Step (f).** In the phase whose candidate set is the actual faulty set, if all
non-faulty nodes of `S` flood `τ` in the second flood, then every non-faulty node outside `S`
ends the phase with `τ` (by Lemma 7.6, `S` propagates to it in `G - F`). -/
theorem stepEnd_agree_out (G : DHyp V E) (f D : ℕ) (hD : 2 * Fintype.card V ≤ D)
    (hG : G.LCRHyper f) (Fs : Finset V) (hFs : Fs.card ≤ f) (gm : V → Bool) (c' : E → Bool)
    (recE : V → List E → Bool) (hE : FloodOK G D Fs gm c' recE) (τ : Bool)
    (hτ : ∀ w ∈ G.source Fs, gm w = τ) (g0 gm0 : Bool) (v : V) (hv : v ∉ Fs)
    (hvS : v ∉ G.source Fs) : stepEnd G f D Fs v g0 gm0 (recE v) = τ := by
  classical
  have hdlcr := G.dlcr_of_lcrWith f Fs (hG Fs hFs)
  have hcarry : ∀ q, HWalk G q v → q.length ≤ D → (∀ x ∈ pnodes G q v, x ∉ Fs) →
      (∀ s, (pnodes G q v).head? = some s → s ∈ G.source Fs) → recE v q = τ := by
    intro q hq hl hcl hs
    obtain ⟨s, hs'⟩ := exists_head_pnodes G q v
    rw [flood_clean G D Fs gm c' recE hE v hv q hq hl hcl s hs']
    exact hτ s (hs s hs')
  have hfan_to : ∀ b, fanF G f D Fs v (recE v) b → b = τ := by
    rintro b ⟨Q, hQ, hfanQ, hcard⟩
    obtain ⟨p, hp⟩ : (Q.image (fun q => pnodes G q v)).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hqw, hql, hqr⟩ := hQ q hq
    obtain ⟨-, hpM, ⟨a, ha, hpa⟩, -⟩ := hfanQ.1 _ hp
    rw [← hqr]
    exact hcarry q hqw hql (fun x hx => (Finset.mem_sdiff.1 (hpM x hx)).2)
      (fun s hs => (Option.some.inj (hpa.symm.trans hs)) ▸ ha)
  have hfan_ex : fanF G f D Fs v (recE v) τ := by
    obtain ⟨P, hP, hcard⟩ := G.source_propagates f Fs hFs hdlcr v (by simp [hv, hvS])
    obtain ⟨Q, hQP, hQw⟩ := exists_hwalks_of_fan G _ _ v P hP
    refine ⟨Q, ?_, by rw [hQP]; exact hP, by rw [hQP]; exact hcard⟩
    intro q hq
    have hpq : pnodes G q v ∈ P := by
      rw [← hQP]
      exact Finset.mem_image_of_mem _ hq
    obtain ⟨⟨_, hnd, _⟩, hpM, ⟨a, ha, hpa⟩, -⟩ := hP.1 _ hpq
    have hl : q.length ≤ D := by
      have := length_lt_of_nodup G q v hnd
      omega
    exact ⟨hQw q hq, hl, hcarry q (hQw q hq) hl (fun x hx => (Finset.mem_sdiff.1 (hpM x hx)).2)
      (fun s hs => (Option.some.inj (hpa.symm.trans hs)) ▸ ha)⟩
  unfold stepEnd
  rw [ite_eq_right hvS, ite_eq_right hv]
  cases hτb : τ
  · rw [hτb] at hfan_ex
    rw [ite_eq_left hfan_ex]
  · rw [hτb] at hfan_ex
    have hnf : ¬ fanF G f D Fs v (recE v) false := fun h => by
      have := hfan_to false h
      rw [hτb] at this
      exact Bool.false_ne_true this
    rw [ite_eq_right hnf, ite_eq_left hfan_ex]

omit [DecidableEq E] in
/-- **Lemma 7.7 (one phase).** At the end of a phase, every non-faulty node holds the start value of
some non-faulty node. -/
theorem phase_validity (G : DHyp V E) (f D : ℕ) (Fs F : Finset V) (hFs : Fs.card ≤ f)
    (g : V → Bool) (c c' : E → Bool) (recB recE : V → List E → Bool)
    (hB : FloodOK G D Fs g c recB)
    (hE : FloodOK G D Fs (fun u => stepD G f D F u (g u) (recB u)) c' recE)
    (v : V) (hv : v ∉ Fs) :
    ∃ w, w ∉ Fs ∧ stepEnd G f D F v (g v) (stepD G f D F v (g v) (recB v)) (recE v) = g w := by
  have hD' := stepD_valid G f D Fs F hFs g c recB hB
  unfold stepEnd
  split_ifs with h1 h2 h3 h4
  · exact hD' v hv
  · exact ⟨v, hv, rfl⟩
  · obtain ⟨w, hw, hwe⟩ := fanF_valid G f D Fs F hFs _ c' recE hE v hv false h3
    obtain ⟨w', hw', h'⟩ := hD' w hw
    exact ⟨w', hw', hwe.trans h'⟩
  · obtain ⟨w, hw, hwe⟩ := fanF_valid G f D Fs F hFs _ c' recE hE v hv true h4
    obtain ⟨w', hw', h'⟩ := hD' w hw
    exact ⟨w', hw', hwe.trans h'⟩
  · exact ⟨v, hv, rfl⟩

/-- **Lemma 7.8 (one phase).** In the phase whose candidate set is the actual faulty set, all
non-faulty nodes end with the same value. -/
theorem phase_agreement (G : DHyp V E) (f D : ℕ) (hD : 2 * Fintype.card V ≤ D)
    (hG : G.LCRHyper f) (Fs : Finset V) (hFs : Fs.card ≤ f)
    (g : V → Bool) (c c' : E → Bool) (recB recE : V → List E → Bool)
    (hB : FloodOK G D Fs g c recB)
    (hE : FloodOK G D Fs (fun u => stepD G f D Fs u (g u) (recB u)) c' recE)
    (u v : V) (hu : u ∉ Fs) (hv : v ∉ Fs) :
    stepEnd G f D Fs u (g u) (stepD G f D Fs u (g u) (recB u)) (recE u) =
      stepEnd G f D Fs v (g v) (stepD G f D Fs v (g v) (recB v)) (recE v) := by
  classical
  obtain ⟨τ, hτ⟩ := stepD_agree G f D hD hG Fs hFs g c recB hB
  have hend : ∀ w, w ∉ Fs →
      stepEnd G f D Fs w (g w) (stepD G f D Fs w (g w) (recB w)) (recE w) = τ := by
    intro w hw
    by_cases hwS : w ∈ G.source Fs
    · unfold stepEnd
      rw [ite_eq_left hwS]
      exact hτ w hwS
    · exact stepEnd_agree_out G f D hD hG Fs hFs _ c' recE hE τ hτ (g w) _ w hw hwS
  rw [hend u hu, hend v hv]

end Algorithm

/-! ## The protocol -/

section Protocol

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The flood length `D = 2|V| + 1`, longer than every hyperwalk whose split nodes are distinct. -/
def floodLen (V : Type) [Fintype V] : ℕ := 2 * Fintype.card V + 1

/-- The candidate faulty sets (all sets of at most `f` nodes) in a fixed order, one per phase. -/
noncomputable def phases (V : Type) [Fintype V] [DecidableEq V] (f : ℕ) : List (Finset V) :=
  ((Finset.univ : Finset (Finset V)).filter (fun F => F.card ≤ f)).toList

/-- The local state of a node running Algorithm 1. A phase has two floods of `D` rounds each. -/
structure AState (E : Type) where
  -- The current phase.
  ph : ℕ
  -- The round offset within the current phase, below `2D`.
  off : ℕ
  -- The value `γ` at the start of the current phase.
  gam : Bool
  -- The value of `γ` after Step (d) of the current phase (meaningful once `off ≥ D`).
  mid : Bool
  -- The inboxes received at offsets below `off` in the current phase.
  hist : ℕ → E → Option (Msg E)

/-- The Step (d) value of `v` in phase `k` (unchanged after the last candidate set). -/
noncomputable def midAt (G : DHyp V E) (f : ℕ) (v : V) (k : ℕ) (g : Bool) (rec : List E → Bool) :
    Bool :=
  match (phases V f)[k]? with
  | some F => stepD G f (floodLen V) F v g rec
  | none => g

/-- The end-of-phase value of `v` in phase `k` (unchanged after the last candidate set). -/
noncomputable def endAt (G : DHyp V E) (f : ℕ) (v : V) (k : ℕ) (g gm : Bool)
    (rec : List E → Bool) : Bool :=
  match (phases V f)[k]? with
  | some F => stepEnd G f (floodLen V) F v g gm rec
  | none => g

/-- **Algorithm 1** as a `Protocol`. In the first `D` rounds of phase `k` every node floods its
start value `γ`, and in the last `D` rounds its Step (d) value. A flood message is the table
`recv D r0 g hist` of everything received so far in this flood. Step (d) runs when the first flood
ends and the end-of-phase update when the second one ends. A node decides its `γ` once all
candidate sets have been handled. -/
noncomputable def algo (G : DHyp V E) (f : ℕ) : Protocol V E (AState E) (Msg E) where
  init _ b := ⟨0, 0, b, b, fun _ _ => none⟩
  send _ s :=
    if s.off < floodLen V then recv (floodLen V) 0 s.gam s.hist
    else recv (floodLen V) (floodLen V) s.mid s.hist
  trans v s ib :=
    if s.off + 1 = floodLen V then
      ⟨s.ph, s.off + 1, s.gam,
        midAt G f v s.ph s.gam
          (recv (floodLen V) 0 s.gam (fun r => if r = s.off then ib else s.hist r)),
        fun r => if r = s.off then ib else s.hist r⟩
    else if s.off + 1 = 2 * floodLen V then
      ⟨s.ph + 1, 0,
        endAt G f v s.ph s.gam s.mid
          (recv (floodLen V) (floodLen V) s.mid (fun r => if r = s.off then ib else s.hist r)),
        s.mid, fun _ _ => none⟩
    else ⟨s.ph, s.off + 1, s.gam, s.mid, fun r => if r = s.off then ib else s.hist r⟩
  output _ s := if (phases V f).length ≤ s.ph then some s.gam else none

/-! ### Flood records -/

omit [DecidableEq E] [Fintype E] in
/-- On a nonempty channel list `p ++ [e]`, `recv` reads the message heard on `e` at offset
`r0 + |p|` at entry `p`. -/
theorem recv_snoc (D r0 : ℕ) (g : Bool) (H : ℕ → E → Option (Msg E)) (p : List E) (e : E) :
    recv D r0 g H (p ++ [e]) =
      if p.length < D then ((H (r0 + p.length) e).map (fun m => m p)).getD true else true := by
  unfold recv
  rw [List.reverse_append]
  simp

omit [DecidableEq E] [Fintype E] in
/-- `recv` on `q` only reads the inboxes at offsets `r0 + i` with `i < |q|` and `i < D`. -/
theorem recv_congr (D r0 : ℕ) (g : Bool) (H H' : ℕ → E → Option (Msg E)) (q : List E)
    (h : ∀ i, i < q.length → i < D → H (r0 + i) = H' (r0 + i)) :
    recv D r0 g H q = recv D r0 g H' q := by
  rcases List.eq_nil_or_concat q with rfl | ⟨p, e, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at h ⊢
    rw [recv_snoc, recv_snoc]
    by_cases hp : p.length < D
    · rw [h p.length (by simp) hp]
    · simp only [hp, ite_false]

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] in
/-- Dropping the last channel `e` of a hyperwalk that ends at `v` leaves a hyperwalk that ends at
the sender of `e`, and `v` receives `e`. -/
theorem hwalk_dropLast {G : DHyp V E} {p : List E} {e : E} {v : V} (h : HWalk G (p ++ [e]) v) :
    HWalk G p (G.head e) ∧ v ∈ G.tail e := by
  obtain ⟨hc, hl⟩ := h
  rw [List.isChain_append] at hc
  exact ⟨⟨hc.1, fun e' he' => hc.2.2 e' he' e (by simp)⟩, hl e (by simp)⟩

omit [Fintype V] [DecidableEq E] [Fintype E] in
/-- **The flood lemma, abstractly.** Suppose that a faulty sender's message on `e` at offset `r0`
has entry `c e` at `[]`, and that a non-faulty sender `u` sends at offset `r0 + i` a table that
agrees with its own record `recv D r0 (g u) (H u)` on channel lists of length `i`. Then the
records `recv D r0 (g v) (H v)` satisfy the flood guarantee. -/
theorem floodOK_of (G : DHyp V E) (D r0 : ℕ) (Fs : Finset V) (g : V → Bool) (c : E → Bool)
    (H : V → ℕ → E → Option (Msg E))
    (hF : ∀ v e, v ∈ G.tail e → G.head e ∈ Fs → ∃ m, H v r0 e = some m ∧ m [] = c e)
    (hN : ∀ v e i, v ∈ G.tail e → G.head e ∉ Fs → i < D → ∃ m, H v (r0 + i) e = some m ∧
      ∀ p : List E, p.length = i → m p = recv D r0 (g (G.head e)) (H (G.head e)) p) :
    FloodOK G D Fs g c (fun v => recv D r0 (g v) (H v)) := by
  intro v hv
  refine ⟨rfl, fun e rest => ?_⟩
  dsimp only
  induction rest using List.reverseRecOn generalizing v with
  | nil =>
    intro hw _ hlen
    have hve : v ∈ G.tail e := hw.2 e (by simp)
    have hD : 0 < D := by simp at hlen; omega
    show recv D r0 (g v) (H v) ([] ++ [e]) = _
    rw [recv_snoc, ite_eq_left (by simpa using hD)]
    simp only [List.length_nil, Nat.add_zero]
    by_cases hh : G.head e ∈ Fs
    · obtain ⟨m, hm, hmc⟩ := hF v e hve hh
      rw [ite_eq_left hh, hm]
      simpa using hmc
    · obtain ⟨m, hm, hmp⟩ := hN v e 0 hve hh hD
      rw [ite_eq_right hh]
      rw [Nat.add_zero] at hm
      rw [hm]
      simp [hmp [] rfl, recv]
  | append_singleton rest e2 ih =>
    intro hw hint hlen
    have hq : e :: (rest ++ [e2]) = (e :: rest) ++ [e2] := rfl
    rw [hq] at hw hlen ⊢
    obtain ⟨hw', hve⟩ := hwalk_dropLast hw
    have hh2 : G.head e2 ∉ Fs := hint e2 (by simp)
    have hlt : (e :: rest).length < D := by simp only [List.length_append,
      List.length_cons, List.length_nil] at hlen ⊢; omega
    obtain ⟨m, hm, hmp⟩ := hN v e2 _ hve hh2 hlt
    rw [recv_snoc, ite_eq_left hlt, hm]
    simp only [Option.map_some, Option.getD_some]
    rw [hmp _ rfl]
    exact ih (G.head e2) hh2 hw' (fun e' he' => hint e' (by simp [he']))
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)

/-! ### Executions of Algorithm 1 -/

section Exec

variable (G : DHyp V E) (f : ℕ) (Fs : Finset V) (adv : ℕ → E → Msg E) (x : V → Bool)

/-- The inbox that `v` gets in round `t` of the execution of Algorithm 1 with faulty set `Fs`,
adversary `adv` and inputs `x`. -/
noncomputable def aib (t : ℕ) (v : V) : E → Option (Msg E) :=
  Protocol.inbox G v (fun e => if G.head e ∈ Fs then adv t e
    else (algo G f).send e ((algo G f).run G Fs adv x t (G.head e)))

omit [DecidableEq E] in
/-- One round of the execution. -/
theorem run_succ (t : ℕ) (v : V) : (algo G f).run G Fs adv x (t + 1) v =
    (algo G f).trans v ((algo G f).run G Fs adv x t v) (aib G f Fs adv x t v) := rfl

/-- The value `γ` of `v` at the start of phase `k`. -/
noncomputable def gamK (k : ℕ) (v : V) : Bool :=
  ((algo G f).run G Fs adv x (2 * floodLen V * k) v).gam

/-- The inboxes of `v` in phase `k`, indexed by round offset. -/
noncomputable def hK (k : ℕ) (v : V) : ℕ → E → Option (Msg E) :=
  fun r => aib G f Fs adv x (2 * floodLen V * k + r) v

/-- The record of the first flood of phase `k` at `v`. -/
noncomputable def recBK (k : ℕ) (v : V) : List E → Bool :=
  recv (floodLen V) 0 (gamK G f Fs adv x k v) (hK G f Fs adv x k v)

/-- The Step (d) value of `v` in phase `k`. -/
noncomputable def midK (k : ℕ) (v : V) : Bool :=
  midAt G f v k (gamK G f Fs adv x k v) (recBK G f Fs adv x k v)

/-- The record of the second flood of phase `k` at `v`. -/
noncomputable def recEK (k : ℕ) (v : V) : List E → Bool :=
  recv (floodLen V) (floodLen V) (midK G f Fs adv x k v) (hK G f Fs adv x k v)

/-- The state of `v` at offset `j` of phase `k`: the phase and offset counters are right, `γ` is
the phase start value, the Step (d) value is set once the first flood is over, and the history
holds the inboxes received so far in this phase. -/
def PhaseInv (k j : ℕ) (v : V) (s : AState E) : Prop :=
  s.ph = k ∧ s.off = j ∧ s.gam = gamK G f Fs adv x k v ∧
    (floodLen V ≤ j → s.mid = midK G f Fs adv x k v) ∧
    ∀ r, r < j → s.hist r = hK G f Fs adv x k v r

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- The flood length is positive. -/
theorem floodLen_pos : 0 < floodLen V := by
  unfold floodLen
  omega

omit [DecidableEq E] in
/-- The decision of a node running Algorithm 1. -/
theorem algo_output (v : V) (s : AState E) :
    (algo G f).output v s = if (phases V f).length ≤ s.ph then some s.gam else none := rfl

omit [DecidableEq E] in
/-- **Run lemma within a phase.** If every node starts phase `k` with the right counters, the
phase invariant holds at every offset of phase `k`. -/
theorem phaseInv_of_start (k : ℕ)
    (h : ∀ v, ((algo G f).run G Fs adv x (2 * floodLen V * k) v).ph = k ∧
      ((algo G f).run G Fs adv x (2 * floodLen V * k) v).off = 0) :
    ∀ j, j < 2 * floodLen V → ∀ v,
      PhaseInv G f Fs adv x k j v ((algo G f).run G Fs adv x (2 * floodLen V * k + j) v) := by
  have hD1 := floodLen_pos (V := V)
  intro j
  induction j with
  | zero =>
    intro _ v
    exact ⟨(h v).1, (h v).2, rfl, fun hD => absurd hD (by omega),
      fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj v
    obtain ⟨hph, hoff, hgam, hmid, hhist⟩ := ih (by omega) v
    have hh : ∀ r, r < j + 1 → (fun r => if r = j then aib G f Fs adv x (2 * floodLen V * k + j) v
        else ((algo G f).run G Fs adv x (2 * floodLen V * k + j) v).hist r) r =
        hK G f Fs adv x k v r := by
      intro r hr
      by_cases hrj : r = j
      · subst hrj
        simp [hK]
      · simp only [hrj, ite_false]
        exact hhist r (by omega)
    rw [← Nat.add_assoc, run_succ]
    generalize (algo G f).run G Fs adv x (2 * floodLen V * k + j) v = s at *
    simp only [algo]
    rw [hoff]
    by_cases h1 : j + 1 = floodLen V
    · rw [ite_eq_left h1]
      refine ⟨hph, rfl, hgam, fun _ => ?_, hh⟩
      show midAt G f v s.ph s.gam _ = _
      rw [hph, hgam]
      unfold midK recBK
      congr 1
      funext q
      exact recv_congr _ _ _ _ _ q fun i _ hi => hh (0 + i) (by omega)
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
      exact ⟨hph, rfl, hgam, fun hD => hmid (by omega), hh⟩

omit [DecidableEq E] in
/-- Every node starts every phase with the right counters (and the run lemma holds in it). -/
theorem phase_start (k : ℕ) (v : V) :
    ((algo G f).run G Fs adv x (2 * floodLen V * k) v).ph = k ∧
      ((algo G f).run G Fs adv x (2 * floodLen V * k) v).off = 0 := by
  have hD1 := floodLen_pos (V := V)
  induction k generalizing v with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨hph, hoff, -, -, -⟩ :=
      phaseInv_of_start G f Fs adv x k ih (2 * floodLen V - 1) (by omega) v
    have ht : 2 * floodLen V * (k + 1) = 2 * floodLen V * k + (2 * floodLen V - 1) + 1 := by
      rw [Nat.mul_succ]
      omega
    rw [ht, run_succ]
    generalize (algo G f).run G Fs adv x (2 * floodLen V * k + (2 * floodLen V - 1)) v = s
      at hph hoff
    simp only [algo]
    rw [hoff, ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨by rw [hph], rfl⟩

omit [DecidableEq E] in
/-- **Run lemma.** The phase invariant holds at every offset of every phase. -/
theorem phaseInv (k j : ℕ) (hj : j < 2 * floodLen V) (v : V) :
    PhaseInv G f Fs adv x k j v ((algo G f).run G Fs adv x (2 * floodLen V * k + j) v) :=
  phaseInv_of_start G f Fs adv x k (phase_start G f Fs adv x k) j hj v

omit [DecidableEq E] in
/-- The start value of phase `k + 1` is the end-of-phase value of phase `k`. -/
theorem gamK_succ (k : ℕ) (v : V) :
    gamK G f Fs adv x (k + 1) v =
      endAt G f v k (gamK G f Fs adv x k v) (midK G f Fs adv x k v) (recEK G f Fs adv x k v) := by
  have hD1 := floodLen_pos (V := V)
  obtain ⟨hph, hoff, hgam, hmid, hhist⟩ :=
    phaseInv G f Fs adv x k (2 * floodLen V - 1) (by omega) v
  have hh : ∀ r, r < 2 * floodLen V → (fun r => if r = 2 * floodLen V - 1 then
      aib G f Fs adv x (2 * floodLen V * k + (2 * floodLen V - 1)) v
      else ((algo G f).run G Fs adv x (2 * floodLen V * k + (2 * floodLen V - 1)) v).hist r) r =
      hK G f Fs adv x k v r := by
    intro r hr
    by_cases hrj : r = 2 * floodLen V - 1
    · subst hrj
      simp [hK]
    · simp only [hrj, ite_false]
      exact hhist r (by omega)
  have ht : 2 * floodLen V * (k + 1) = 2 * floodLen V * k + (2 * floodLen V - 1) + 1 := by
    rw [Nat.mul_succ]
    omega
  unfold gamK
  rw [ht, run_succ]
  generalize (algo G f).run G Fs adv x (2 * floodLen V * k + (2 * floodLen V - 1)) v = s
    at hph hoff hgam hmid hhist hh
  simp only [algo]
  rw [hoff, ite_eq_right (by omega), ite_eq_left (by omega)]
  show endAt G f v s.ph s.gam s.mid _ = _
  rw [hph, hgam, hmid (by omega)]
  unfold recEK
  congr 1
  funext q
  exact recv_congr _ _ _ _ _ q fun i _ hi => hh (floodLen V + i) (by omega)

omit [DecidableEq E] in
/-- **Flood lemma, first flood.** The first flood of phase `k` satisfies the flood guarantee for
the phase start values. -/
theorem floodB (k : ℕ) :
    FloodOK G (floodLen V) Fs (gamK G f Fs adv x k)
      (fun e => adv (2 * floodLen V * k) e []) (recBK G f Fs adv x k) := by
  refine floodOK_of G (floodLen V) 0 Fs (gamK G f Fs adv x k) _ (hK G f Fs adv x k) ?_ ?_
  · intro v e hve hh
    exact ⟨adv (2 * floodLen V * k) e, by simp [hK, aib, Protocol.inbox, hve, hh], rfl⟩
  · intro v e i hve hh hi
    refine ⟨(algo G f).send e ((algo G f).run G Fs adv x (2 * floodLen V * k + (0 + i))
      (G.head e)), by simp [hK, aib, Protocol.inbox, hve, hh], fun p hp => ?_⟩
    obtain ⟨-, hoff, hgam, -, hhist⟩ :=
      phaseInv G f Fs adv x k (0 + i) (by omega) (G.head e)
    generalize (algo G f).run G Fs adv x (2 * floodLen V * k + (0 + i)) (G.head e) = s
      at hoff hgam hhist
    show (if s.off < floodLen V then recv (floodLen V) 0 s.gam s.hist
      else recv (floodLen V) (floodLen V) s.mid s.hist) p = _
    rw [ite_eq_left (by omega), hgam]
    exact recv_congr _ _ _ _ _ p fun i' hi' _ => hhist (0 + i') (by omega)

omit [DecidableEq E] in
/-- **Flood lemma, second flood.** The second flood of phase `k` satisfies the flood guarantee for
the Step (d) values. -/
theorem floodE (k : ℕ) :
    FloodOK G (floodLen V) Fs (midK G f Fs adv x k)
      (fun e => adv (2 * floodLen V * k + floodLen V) e []) (recEK G f Fs adv x k) := by
  refine floodOK_of G (floodLen V) (floodLen V) Fs (midK G f Fs adv x k) _ (hK G f Fs adv x k)
    ?_ ?_
  · intro v e hve hh
    exact ⟨adv (2 * floodLen V * k + floodLen V) e,
      by simp [hK, aib, Protocol.inbox, hve, hh], rfl⟩
  · intro v e i hve hh hi
    refine ⟨(algo G f).send e ((algo G f).run G Fs adv x
      (2 * floodLen V * k + (floodLen V + i)) (G.head e)),
      by simp [hK, aib, Protocol.inbox, hve, hh], fun p hp => ?_⟩
    obtain ⟨-, hoff, -, hmid, hhist⟩ :=
      phaseInv G f Fs adv x k (floodLen V + i) (by omega) (G.head e)
    generalize (algo G f).run G Fs adv x (2 * floodLen V * k + (floodLen V + i)) (G.head e) = s
      at hoff hmid hhist
    show (if s.off < floodLen V then recv (floodLen V) 0 s.gam s.hist
      else recv (floodLen V) (floodLen V) s.mid s.hist) p = _
    rw [ite_eq_right (by omega), hmid (by omega)]
    exact recv_congr _ _ _ _ _ p fun i' hi' _ => hhist (floodLen V + i') (by omega)

omit [DecidableEq E] in
/-- In a phase with candidate set `F`, the Step (d) values are given by `stepD`. -/
theorem midK_eq (k : ℕ) (F : Finset V) (hk : (phases V f)[k]? = some F) :
    midK G f Fs adv x k =
      fun u => stepD G f (floodLen V) F u (gamK G f Fs adv x k u) (recBK G f Fs adv x k u) := by
  funext u
  simp only [midK, midAt, hk]

omit [DecidableEq E] in
/-- **Lemma 7.7 across a phase.** Every non-faulty start value of phase `k + 1` is a non-faulty
start value of phase `k`. -/
theorem gamK_valid_step (hFs : Fs.card ≤ f) (k : ℕ) (v : V) (hv : v ∉ Fs) :
    ∃ w, w ∉ Fs ∧ gamK G f Fs adv x (k + 1) v = gamK G f Fs adv x k w := by
  rw [gamK_succ]
  cases hk : (phases V f)[k]? with
  | none => exact ⟨v, hv, by simp only [endAt, hk]⟩
  | some F =>
    have hm := midK_eq G f Fs adv x k F hk
    have hE := floodE G f Fs adv x k
    rw [hm] at hE
    obtain ⟨w, hw, h⟩ := phase_validity G f (floodLen V) Fs F hFs (gamK G f Fs adv x k) _ _
      (recBK G f Fs adv x k) (recEK G f Fs adv x k) (floodB G f Fs adv x k) hE v hv
    refine ⟨w, hw, ?_⟩
    simp only [endAt, hk]
    rw [congrFun hm v]
    exact h

omit [DecidableEq E] in
/-- **Validity invariant.** Every non-faulty start value of every phase is a non-faulty input. -/
theorem gamK_valid (hFs : Fs.card ≤ f) (k : ℕ) (v : V) (hv : v ∉ Fs) :
    ∃ w, w ∉ Fs ∧ gamK G f Fs adv x k v = x w := by
  induction k generalizing v with
  | zero => exact ⟨v, hv, rfl⟩
  | succ k ih =>
    obtain ⟨w, hw, h⟩ := gamK_valid_step G f Fs adv x hFs k v hv
    obtain ⟨w', hw', h'⟩ := ih w hw
    exact ⟨w', hw', h.trans h'⟩

/-- **Agreement invariant.** Under LCR-hyper, there is a phase index below the number of phases
after which all non-faulty start values, in all later phases, are equal. -/
theorem gamK_agree (hG : G.LCRHyper f) (hFs : Fs.card ≤ f) :
    ∃ k0, k0 < (phases V f).length ∧ ∀ k k', k0 + 1 ≤ k → k0 + 1 ≤ k' → ∀ u, u ∉ Fs → ∀ v,
      v ∉ Fs → gamK G f Fs adv x k u = gamK G f Fs adv x k' v := by
  have hmem : Fs ∈ phases V f := by simp [phases, hFs]
  obtain ⟨k0, hk0, hget⟩ := List.getElem_of_mem hmem
  have hk : (phases V f)[k0]? = some Fs := by rw [List.getElem?_eq_getElem hk0, hget]
  have hD : 2 * Fintype.card V ≤ floodLen V := by
    unfold floodLen
    omega
  have h0 : ∀ u, u ∉ Fs → ∀ v, v ∉ Fs →
      gamK G f Fs adv x (k0 + 1) u = gamK G f Fs adv x (k0 + 1) v := by
    intro u hu v hv
    have hm := midK_eq G f Fs adv x k0 Fs hk
    have hE := floodE G f Fs adv x k0
    rw [hm] at hE
    have h := phase_agreement G f (floodLen V) hD hG Fs hFs (gamK G f Fs adv x k0) _ _
      (recBK G f Fs adv x k0) (recEK G f Fs adv x k0) (floodB G f Fs adv x k0) hE u v hu hv
    rw [gamK_succ, gamK_succ]
    simp only [endAt, hk]
    rw [congrFun hm u, congrFun hm v]
    exact h
  have hn : ∀ n, ∀ u, u ∉ Fs → ∀ v, v ∉ Fs →
      gamK G f Fs adv x (k0 + 1 + n) u = gamK G f Fs adv x (k0 + 1) v := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro u hu v hv
      obtain ⟨w, hw, h⟩ := gamK_valid_step G f Fs adv x hFs (k0 + 1 + n) u hu
      rw [← Nat.add_assoc, h]
      exact ih w hw v hv
  refine ⟨k0, hk0, fun k k' hk hk' u hu v hv => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [hn n u hu v hv, hn n' v hv v hv]

omit [DecidableEq E] in
/-- A decision of a node at any time is its start value of some phase at or after the last
candidate set. -/
theorem output_eq (t : ℕ) (v : V) (b : Bool)
    (h : (algo G f).output v ((algo G f).run G Fs adv x t v) = some b) :
    ∃ k, (phases V f).length ≤ k ∧ b = gamK G f Fs adv x k v := by
  have hD1 := floodLen_pos (V := V)
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 2 * floodLen V ∧ t = 2 * floodLen V * k + j :=
    ⟨t / (2 * floodLen V), t % (2 * floodLen V), Nat.mod_lt _ (by omega),
      (Nat.div_add_mod _ _).symm⟩
  obtain ⟨hph, -, hgam, -, -⟩ := phaseInv G f Fs adv x k j hj v
  rw [algo_output, hph, hgam] at h
  by_cases hle : (phases V f).length ≤ k
  · rw [ite_eq_left hle] at h
    exact ⟨k, hle, (Option.some.inj h).symm⟩
  · rw [ite_eq_right hle] at h
    exact absurd h (by simp)

omit [DecidableEq E] in
/-- Every node has decided its start value of the phase after the last candidate set. -/
theorem output_final (v : V) :
    (algo G f).output v
        ((algo G f).run G Fs adv x (2 * floodLen V * (phases V f).length) v) =
      some (gamK G f Fs adv x (phases V f).length v) := by
  obtain ⟨hph, -, hgam, -, -⟩ :=
    phaseInv G f Fs adv x (phases V f).length 0 (by have := floodLen_pos (V := V); omega) v
  rw [Nat.add_zero] at hph hgam
  rw [algo_output, hph, hgam, ite_eq_left (Nat.le_refl _)]

end Exec

/-- **Theorem 7.9 (sufficiency).** Under condition LCR-hyper, Algorithm 1 solves Byzantine
consensus tolerating `f` faults. -/
theorem algo_solves (G : DHyp V E) (f : ℕ) (hG : G.LCRHyper f) :
    (algo G f).SolvesConsensus G f := by
  intro Fs hFs adv x
  obtain ⟨k0, hk0, hag⟩ := gamK_agree G f Fs adv x hG hFs
  refine ⟨fun v _ => ⟨_, _, output_final G f Fs adv x v⟩, ?_, ?_⟩
  · intro u hu w hw t t' b b' hb hb'
    obtain ⟨k, hk, rfl⟩ := output_eq G f Fs adv x t u b hb
    obtain ⟨k', hk', rfl⟩ := output_eq G f Fs adv x t' w b' hb'
    exact hag k k' (by omega) (by omega) u hu w hw
  · intro v hv t b hb
    obtain ⟨k, -, rfl⟩ := output_eq G f Fs adv x t v b hb
    obtain ⟨w, hw, h⟩ := gamK_valid G f Fs adv x hFs k v hv
    exact ⟨w, hw, h.symm⟩

/-- **Theorem 3.1 (main theorem).** Byzantine consensus tolerating `f` faults is achievable on the
directed hypergraph `G` if and only if `G` satisfies condition LCR-hyper. -/
theorem consensusSolvable_iff_lcrHyper (G : DHyp V E) (f : ℕ) :
    ConsensusSolvable G f ↔ G.LCRHyper f :=
  ⟨lcrHyper_of_solvable G f, fun hG => ⟨_, _, algo G f, algo_solves G f hG⟩⟩

end Protocol

end PNP.KhanV21SufficiencyAndAlgTheorem
