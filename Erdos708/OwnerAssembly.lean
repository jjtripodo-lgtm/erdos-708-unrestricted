module
public import Erdos708.OwnerPayment

@[expose] public section

set_option warningAsError true
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock

namespace Layout
variable {ι : Type*} {L : Layout ι} {U : Finset ℤ} {g : ι → ℤ}


/-- Signed assembly. The ticket budget may include any independent
per-prime remainder b, e.g. one per deferred low-row block. -/
theorem cover {A : Finset ℕ} {z : ℤ} {W k : ℕ} {b : ℕ → ℕ}
    (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W) (v : L.Ready (signedSites z W))
    (h : L.guarded) (hb : L.balance A b)
    (hk : L.I.card + (∑ p ∈ primes A, b p) ≤ k) :
    ∃ X ⊆ signedSites z W, L.I.image L.site ⊆ X ∧ X.card ≤ k ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y := by
  obtain ⟨g,c⟩ := v.choose
  obtain ⟨hs,hu⟩ := c.locations h v
  obtain ⟨X,hX,hS,hc,hpay,hd⟩ := Density.joint _ _ z W hA hu
  exact ⟨X,hX,hs.trans hS,hc.trans ((c.cost_bound v h hb).trans hk),hpay,hd⟩

theorem SingleCross.cover {A : Finset ℕ} {z : ℤ} {W : ℕ} {b : ℕ → ℕ}
    (h : L.SingleCross) (hA : ∀ a ∈ A, 0 < a ∧ a ≤ W)
    (v : L.Ready (signedSites z W)) (hb : L.balance A b)
    (hk : L.I.card + (∑ p ∈ primes A, b p) ≤ 2*A.card) :
    ∃ X ⊆ signedSites z W, L.I.image L.site ⊆ X ∧ X.card ≤ 2*A.card ∧
      (∀ p ∈ primes A, Paid A X p) ∧ ((∏ a ∈ A, a : ℕ) : ℤ) ∣ ∏ y ∈ X, y :=
  Layout.cover hA v (h.guards v) hb hk

/-- If all risky placements were removed in advance, it is enough
to use the smallest owner at each site; any number of transfers is allowed. -/
theorem no_risk (v : L.Ready U) (h : ∀ i ∈ L.I, ¬ L.risk i) : L.guarded := by
  classical
  refine ⟨?_,fun _ hi hr ↦ False.elim (h _ hi hr),
    fun _ hi _ _ _ hr ↦ False.elim (h _ hi hr)⟩
  intro i hi
  let S := L.I.filter (fun j ↦ L.site j = L.site i)
  obtain ⟨j,hj,hmin⟩ := exists_min_image S L.owner ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj',he⟩ := mem_filter.mp hj
  refine ⟨j,hj',he,?_⟩
  intro k hk hx
  by_contra hn
  have hl := (v.charge j hj' _ (Nat.pos_of_ne_zero hn)).2.1
  exact not_lt.mpr (hmin k (mem_filter.mpr ⟨hk,hx.trans he⟩)) hl

end Layout
end Erdos708.Owner
