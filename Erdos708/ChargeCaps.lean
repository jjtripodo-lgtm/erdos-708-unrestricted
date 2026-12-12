module
public import Lean

@[expose] public section


set_option warningAsError true

namespace Erdos708.ChargeCaps

/-! Finite, ordinary list sums. A site assignment separately needs distinct
sites per base; the rows here contain the resulting paid exponents. -/

def capSum (t : Nat) (xs : List Nat) : Nat := (xs.map (fun e => min e t)).sum

/-- Splitting a whole prime-power charge cannot lower its capped payment. -/
theorem capSplit (a b t : Nat) : min (a + b) t ≤ min a t + min b t := by
  by_cases ha : a ≤ t
  · simp only [Nat.min_eq_left ha]
    by_cases hb : b ≤ t
    · simp only [Nat.min_eq_left hb]
      exact Nat.min_le_left _ _
    · have hbt : t ≤ b := Nat.le_of_lt (Nat.lt_of_not_ge hb)
      simp only [Nat.min_eq_right hbt]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_left _ _)
  · have hat : t ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge ha)
    simp only [Nat.min_eq_right hat]
    exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_add_right _ _)

/-- The assigned pieces for this block dominate the original block's cap. -/
theorem capSum_dom_sum (t : Nat) (pieces : List Nat) :
    min pieces.sum t ≤ capSum t pieces := by
  induction pieces with
  | nil => simp [capSum]
  | cons a rest ih =>
      simp only [List.sum_cons, capSum, List.map_cons] at *
      exact Nat.le_trans (capSplit a rest.sum t) (Nat.add_le_add_left ih _)

/-- A pending list of b whole blocks contributes at most b × t at cutoff t. -/
theorem pendingCap (t : Nat) (pending : List Nat) :
    capSum t pending ≤ pending.length * t := by
  induction pending with
  | nil => simp [capSum]
  | cons a rest ih =>
      simp only [capSum, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul] at *
      exact Nat.le_trans (Nat.add_le_add (Nat.min_le_right a t) ih)
        (Nat.le_of_eq (Nat.add_comm t (rest.length * t)))

/-- A family of assigned whole-or-split blocks pays its source cap. -/
theorem paidCap (t : Nat) (paid : List (List Nat)) :
    capSum t (paid.map List.sum) ≤ capSum t paid.flatten := by
  induction paid with
  | nil => simp [capSum]
  | cons a rest ih =>
      simp only [capSum, List.map_cons, List.sum_cons, List.flatten_cons,
        List.map_append, List.sum_append] at *
      exact Nat.add_le_add (capSum_dom_sum t a) ih

/-- The formal bridge into the exact occupied-seed repair theorem: after
the distinct paid sites dominate their assigned pieces, each unassigned
whole block costs at most one fresh site in the cap inequalities. -/
theorem capTransfer (t : Nat) (paid : List (List Nat)) (pending occupied : List Nat)
    (h : capSum t paid.flatten ≤ capSum t occupied) :
    capSum t (paid.map List.sum ++ pending) ≤ capSum t occupied + pending.length * t := by
  have h' := Nat.add_le_add (Nat.le_trans (paidCap t paid) h) (pendingCap t pending)
  simpa only [capSum, List.map_append, List.sum_append] using h'


end Erdos708.ChargeCaps
