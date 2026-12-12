module
public import Erdos708.OwnerRoute

@[expose] public section

set_option warningAsError true
namespace Erdos708.Owner
open Finset Erdos708.OccupiedSeedCapRepair Erdos708.TwoReservedRows
open Erdos708.Density Erdos708.ShortBlock

namespace Layout
variable {ι : Type*} {L : Layout ι} {U : Finset ℤ} {g : ι → ℤ}


def tops (L : Layout ι) (p j : ℕ) :=
  L.I.filter (fun i ↦ L.owner i = p ∧ j ≤ L.height i)

def lower (L : Layout ι) (p j : ℕ) :=
  L.I.filter (fun i ↦ j ≤ L.layer i p)

def balance (L : Layout ι) (A : Finset ℕ) (b : ℕ → ℕ) :=
  ∀ p ∈ primes A, ∀ j ∈ layers A p, demand A (p^j) ≤
    (L.tops p j).card + (L.lower p j).card + b p

theorem Chosen.layer_count (c : L.Chosen g) (v : L.Ready U) (h : L.guarded)
    (p j : ℕ) (hj : 0 < j) :
    (L.tops p j).card + (L.lower p j).card ≤ (hits (L.I.image g) (p^j)).card +
      ((L.clash g).filter (fun i ↦ L.owner i = p)).card := by
  let R := L.tops p j
  let B := L.lower p j
  have hl : Set.InjOn L.site R := by
    intro a ha b hb he
    obtain ⟨ha,hap,_⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb,hbp,_⟩ := mem_filter.mp (mem_coe.mp hb)
    exact v.owner_inj ha hb (Prod.ext he (hap.trans hbp.symm))
  have hr : Set.InjOn g B := by
    intro a ha b hb he
    obtain ⟨ha,hap⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨hb,hbp⟩ := mem_filter.mp (mem_coe.mp hb)
    have hca := (v.charge a ha p (hj.trans_le hap)).1
    have hcb := (v.charge b hb p (hj.trans_le hbp)).1
    exact c.inj ha hb (Prod.ext he (hca.symm.trans hcb))
  have hu : R.image L.site ∪ B.image g ⊆ hits (L.I.image g) (p^j) := by
    apply union_subset
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨hi,he,hij⟩ := mem_filter.mp hi
      have hd := v.owner_paid i hi
      rw [he] at hd
      exact mem_filter.mpr ⟨(c.locations h v).1 (mem_image_of_mem _ hi),
        (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hij)).trans hd⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    obtain ⟨_,_,ha,hb⟩ := v.charge _ hi p (hj.trans_le hij)
    refine mem_filter.mpr ⟨mem_image_of_mem _ hi,
      (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hij)).trans ?_⟩
    rcases c.route i hi with he|⟨_,he⟩
    · rw [he]
      exact hb
    rw [he]
    exact ha
  have he : R.image L.site ∩ B.image g ⊆
      ((L.clash g).filter (fun i ↦ L.owner i = p)).image L.site := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨hi,hp,_⟩ := mem_filter.mp hi
    obtain ⟨k,hk,he⟩ := mem_image.mp hb
    obtain ⟨hk,hkj⟩ := mem_filter.mp hk
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr
      ⟨hi,k,hk,he,by rw [hp]; exact hj.trans_le hkj⟩,hp⟩,rfl⟩
  change R.card + B.card ≤ _
  rw [← card_image_of_injOn hl,← card_image_of_injOn hr,← card_union_add_card_inter]
  exact Nat.add_le_add (card_le_card hu) ((card_le_card he).trans card_image_le)

theorem Chosen.cost_bound (c : L.Chosen g) (v : L.Ready U) (h : L.guarded)
    {A : Finset ℕ} {b : ℕ → ℕ} (hb : L.balance A b) :
    cost A (L.I.image g) ≤ L.I.card + ∑ p ∈ primes A, b p := by
  have hl : ∀ p ∈ primes A, loss A (L.I.image g) p ≤
      ((L.clash g).filter (fun i ↦ L.owner i = p)).card + b p := by
    intro p hp
    rw [loss_le]
    intro j hj
    have := c.layer_count v h p j (mem_Icc.mp hj).1
    have := hb p hp j hj
    omega
  have hs := sum_le_sum hl
  rw [sum_add_distrib,sum_card_fiberwise_eq_card_filter] at hs
  have := card_filter_le (L.clash g) (fun i ↦ L.owner i ∈ primes A)
  have := c.refund h v
  unfold cost
  omega

end Layout
end Erdos708.Owner
