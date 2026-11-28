import PNP.DispatchResult

/-!
Numerical capacity invariants for the fixed-footprint physical dispatcher.

These lemmas derive workspace reserve bounds from the `SelectedListDecoder` and
Cantor-unpairing inequalities (`selected_payload_lt`, `coordinate_sum_le`).
They neither allocate workspace nor treat any unproved machine operation as a
primitive action.
-/
namespace PNP.DispatchResources
open PNP.SelectedListDecoder

/-- Shared capacity consequences available from `3 * e + 2 ≤ C` before any
optional selection succeeds. -/
theorem initial_capacity (e C q : Nat) (hC : 3*e+2≤C) :
    e≤C ∧ 2*e≤C ∧ e≤C+q ∧ 2*e≤C+q := by omega

/-- After a successful outer selection `select e q = r + 1`, the reserve still
covers resetting to symbol index `a ≤ 2` and running the inner selector on `r`.
The row payload `r` may be `0`. -/
theorem outer_capacity (e q C a r : Nat) (hC : 3*e+2≤C)
    (hout : select e q=r+1) (ha : a≤2) :
    r<e ∧ 2*r≤C+q-a ∧ r+a≤C+q ∧ a≤C+q := by
  have hr := PNP.DecoderResources.selected_payload_lt e q r hout
  omega

/-- Bundle of all size and workspace-reserve obligations holding once an
instruction `j` has been selected and unpaired into `(d, o)`. -/
structure InstructionCapacity (e q C a r j d o : Nat) : Prop where
  row_lt : r<e
  raw_lt : j<r
  pair_sum_le : d+o≤j
  successor_lt : d<e
  opcode_lt : o<e
  copy_saved : e≤C
  inner_selector : 2*r≤C+q-a
  raw_unpair : 2*j+1≤C+q-a
  expanded : j+d+o≤C+q-a
  successor_field : d≤C+q
  successor_selector : 2*e≤C+q-d

/-- The dispatcher keeps total workspace capacity `C + q` fixed while rewriting
its active fields. An initial reserve `3 * e + 2 ≤ C` suffices for both raw
instruction unpairing and the subsequent successor-row selector. -/
theorem instruction_capacity (e q C a r j d o : Nat) (hC : 3*e+2≤C)
    (hout : select e q=r+1) (hin : select r a=j+1) (ha : a≤2)
    (hpair : Nat.unpair j=(d,o)) : InstructionCapacity e q C a r j d o := by
  have hr := PNP.DecoderResources.selected_payload_lt e q r hout
  have hj := PNP.DecoderResources.selected_payload_lt r a j hin
  have hsum := PNP.SquareShell.coordinate_sum_le j
  rw [PNP.SquareShell.walk_eq_unpair,hpair] at hsum
  change d+o≤j at hsum
  constructor <;> omega

/-- A successful successor-row selection `select e d = u + 1` yields `u < e`
(even when `u = 0`) and fits within the fixed `C + q` reserve. -/
theorem successor_result_capacity (e C q d u : Nat) (hC : 3*e+2≤C)
    (hd : d<e) (hnext : select e d=u+1) :
    u<e ∧ d+u≤C+q ∧ 2*e≤C+q-d := by
  have hu := PNP.DecoderResources.selected_payload_lt e d u hnext
  omega

/-- Three-field head promotion reclaims exactly its source `n` and erased tail `t`,
leaving `M - h` free cells. -/
theorem head_promotion_reserve (M n h t : Nat) (hroom : n+h+t≤M) :
    M-n-h-t+n+t=M-h := by omega

/-- The second cleanup promotion removes the temporary symbol index `a`,
leaving `M - d` free cells. -/
theorem index_cleanup_reserve (M a d : Nat) (hroom : a+d≤M) :
    M-a-d+a=M-d := by omega

/-- Splitting the remaining reserve `M - I` into `e` cells for copying the
program code plus the untouched remainder `M - I - e`. -/
theorem copy_reserve_split (M I e : Nat) (hroom : I+e≤M) :
    M-I=e+(M-I-e) := by omega

/-- Separate the unpairer's required `n + 1` cells from any remaining frame
padding; this arithmetic identity avoids scanning or allocating that padding. -/
theorem unpair_reserve_split (M I n : Nat) (hroom : 2*n+1≤M-I) :
    M-I-n=(n+1)+(M-I-n-(n+1)) := by omega

/-- Clearing a payload of size `u` returns its cells to the same `M - I`
region. -/
theorem clear_payload_reserve (M I u : Nat) (hroom : I+u≤M) :
    M-I-u+u=M-I := by omega

/-- Clearing an index of size `I ≤ M` restores the full reserve `M`. -/
theorem clear_index_reserve (M I : Nat) (hroom : I≤M) : M-I+I=M := by omega

/-- Direct cleanup reserve equations packaged from `InstructionCapacity` for
the raw promotion, index cleanup, and successor copy stages. -/
theorem cleanup_reserves (e q C a r j d o : Nat)
    (h : InstructionCapacity e q C a r j d o) :
    C+q-a-j-d-o+j+o=C+q-a-d ∧
    C+q-a-d+a=C+q-d ∧
    C+q-d=e+(C+q-d-e) := by
  have he := h.expanded
  have hs := h.successor_selector
  have hu := h.raw_unpair
  omega

end PNP.DispatchResources
