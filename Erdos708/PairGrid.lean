module
public import Erdos708.ClockCount
public import Erdos708.RoughPayment

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock
open Finset Erdos708.Double.Problem
open scoped Classical
noncomputable section


def below (y : ℝ) := (range (⌊y⌋₊+1)).filter Nat.Prime

def harmonic (y : ℝ) := ∑ r ∈ below y, (1:ℝ)/r

/-- Explicit external prime inputs. The inequalities are weak
forms of RS (1962), 3.2, 3.5, 3.17, 3.18 and 3.20 respectively. -/
structure PrimeEstimates (L : ℝ → ℝ) (B : ℝ) : Prop where
  pi_hi : ∀ y : ℝ, 1 < y → ((below y).card:ℝ) ≤ y/L y*(1+3/(2*L y))
  pi_lo : ∀ y : ℝ, 17 ≤ y → y/L y ≤ ((below y).card:ℝ)
  sum_lo : ∀ y : ℝ, 1 < y → L (L y)+B-1/(2*(L y)^2) ≤ harmonic y
  sum_hi : ∀ y : ℝ, 286 ≤ y → harmonic y ≤ L (L y)+B+1/(2*(L y)^2)
  sum_mid : ∀ y : ℝ, 1 < y → harmonic y ≤ L (L y)+B+1/(L y)^2

/-- Separated from external prime estimates for later specialization. -/
structure LogRules (L : ℝ → ℝ) : Prop where
  pos : ∀ y : ℝ, 1 < y → 0 < L y
  mono : ∀ {x y : ℝ}, 0 < x → x ≤ y → L x ≤ L y
  mul : ∀ {x y : ℝ}, 0 < x → 0 < y → L (x*y) = L x + L y
  tangent : ∀ {x y : ℝ}, 0 < x → 0 < y → L y - L x ≤ y/x - 1
  three : L 3 ≤ 11/10
  root : ∀ N : ℝ, 0 < N → ∃ y : ℝ, 0 < y ∧ y*y = N

variable {N p r : ℕ} {x y B : ℝ} {L : ℝ → ℝ}

theorem mem_below (hy : 0 ≤ y) : r ∈ below y ↔ r.Prime ∧ (r:ℝ) ≤ y := by
  simp only [below,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hy,and_comm]

theorem grid_le (hy : 0 < y) (he : y*y = N) :
    (pairProducts p N).card ≤
      ∑ r ∈ below y \ below p, (below ((N:ℝ)/r)).card := by
  let F := fun r : ℕ ↦ (below ((N:ℝ)/r)).image (fun s ↦ r*s)
  have hs : pairProducts p N ⊆ (below y \ below p).biUnion F := by
    intro b hb
    obtain ⟨hm,r,s,hr,hs,hpr,hrs,rfl⟩ := mem_filter.mp hb
    have hr0 : (0:ℝ) < r := by exact_mod_cast hr.pos
    have hlu : (r:ℝ)*s ≤ N := by exact_mod_cast (mem_Icc.mp hm).2
    have hrl : (r:ℝ) ≤ y := by
      have hlt : (r:ℝ)<s := by exact_mod_cast hrs
      by_contra! hn
      nlinarith
    refine mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨(mem_below hy.le).mpr ⟨hr,hrl⟩,?_⟩,
      mem_image.mpr ⟨s,(mem_below (by positivity)).mpr ⟨hs,?_⟩,rfl⟩⟩
    · intro h
      have := ((mem_below (by positivity)).mp h).2
      exact hpr.not_ge (by exact_mod_cast this)
    · rw [le_div_iff₀ hr0,mul_comm]
      exact hlu
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum (fun _ _ ↦ card_image_le)))

theorem grid_sum (hle : (p:ℝ) ≤ y) :
    (∑ r ∈ below y \ below p, (1:ℝ)/r) = harmonic y - harmonic p := by
  have hs : below p ⊆ below y := by
    intro q h
    obtain ⟨hq,hl⟩ := (mem_below (by positivity)).mp h
    exact (mem_below ((Nat.cast_nonneg _).trans hle)).mpr ⟨hq,hl.trans hle⟩
  exact eq_sub_of_add_eq (sum_sdiff hs)


end
end Erdos708.ProductClock

