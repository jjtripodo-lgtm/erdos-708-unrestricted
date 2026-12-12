module
public import Erdos708.FloorReal

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.PrimeTail
open Finset
noncomputable section

/-- A geometric progression may have arbitrary gaps. -/
theorem sparse (s : Finset ℕ) {p : ℕ} (hp : 2 ≤ p)
    (hs : ∀ n ∈ s, ∃ k : ℕ, n = p^k)
    (H : ℝ) (hH : 0 < H) (hh : ∀ n ∈ s, H ≤ n) :
    ∑ n ∈ s, (1:ℝ)/n ≤ p/(p-1:ℝ)/H := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 < (p:ℝ) := by linarith
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  induction s using Finset.strongInductionOn generalizing H with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · rw [he,sum_empty]
      positivity
    let m := s.min' hne
    have hm : m ∈ s := min'_mem _ _
    obtain ⟨k,hk⟩ := hs m hm
    have hnext : ∀ n ∈ s.erase m, H*p ≤ (n:ℝ) := by
      intro n hn
      obtain ⟨hnm,hn'⟩ := mem_erase.mp hn
      have hl : m < n := lt_of_le_of_ne (min'_le _ _ hn') (Ne.symm hnm)
      obtain ⟨r,hr⟩ := hs n hn'
      have hkr : k+1 ≤ r := by
        by_contra! h
        rw [hk,hr] at hl
        exact hl.not_ge (Nat.pow_le_pow_right (by omega) (by omega))
      have hmn : m*p ≤ n := by rw [hk,hr,← pow_succ];exact Nat.pow_le_pow_right (by omega) hkr
      exact (mul_le_mul_of_nonneg_right (hh m hm) hp0.le).trans (by exact_mod_cast hmn)
    rw [←add_sum_erase _ _ hm]
    refine (add_le_add (one_div_le_one_div_of_le hH (hh _ hm))
      (ih _ (erase_ssubset hm) (fun n hn ↦ hs n (mem_erase.mp hn).2)
        _ (mul_pos hH hp0) hnext)).trans ?_
    apply le_of_eq
    field_simp
    ring

def bucket (n : ℕ) := if n.minFac = 2 then 0 else n.minFac/2
def base (j : ℕ) := if j = 0 then 2 else 2*j+1

theorem base_ok {n j : ℕ} (hn : 250000 < n) (hj : bucket n = j) :
    n.minFac = base j := by
  have h := Nat.minFac_prime (by omega : n ≠ 1)
  have hh := h.two_le
  unfold bucket at hj
  unfold base
  rcases h.eq_two_or_odd with h'|h' <;> split_ifs at * <;> omega

theorem power {n j : ℕ} (hn : 250000 < n) (hj : bucket n = j)
    (ha : IsPrimePow n) (hb : ¬n.Prime) : ∃ k : ℕ, 2 ≤ k ∧ n = base j ^ k := by
  have he := base_ok hn hj
  obtain ⟨p,k,hp,hk,h⟩ := (isPrimePow_nat_iff n).mp ha
  rw [← h,hp.pow_minFac hk.ne'] at he
  refine ⟨k,?_,by rw [← he,h]⟩
  by_contra! hlt
  have h1 : k=1 := by omega
  rw [h1,pow_one] at h
  exact hb (h ▸ hp)

theorem fiber {a : ℕ → ℝ}
    (ha : ∀ n : ℕ, a n = if IsPrimePow n then Real.log n.minFac else 0)
    {s : Finset ℕ} {j : ℕ}
    (hs : ∀ n ∈ s, 250000 < n ∧ ¬n.Prime ∧ bucket n = j)
    {H : ℝ} (hH : 0 < H)
    (hh : ∀ n ∈ s, IsPrimePow n → H ≤ n) :
    ∑ n ∈ s, a n / n ≤ Real.log (base j) * (base j/(base j-1:ℝ)/H) := by
  have hp : 2 ≤ base j := by unfold base;split <;> omega
  have hl : 0 ≤ Real.log (base j) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ base j by omega))
  let u := s.filter IsPrimePow
  have hsub (n : ℕ) (hn : n ∈ u) : ∃ k : ℕ, n = base j ^ k := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    obtain ⟨h3,h4,h5⟩ := hs n h1
    obtain ⟨k,_,hk⟩ := power h3 h5 h2 h4
    exact ⟨k,hk⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sparse u hp hsub H hH
    (fun n hn ↦ hh n (mem_filter.mp hn).1 (mem_filter.mp hn).2)) hl)
  rw [mul_sum,show u = s.filter IsPrimePow from rfl,sum_filter]
  apply sum_le_sum
  intro n hn
  obtain ⟨h1,_,h2⟩ := hs n hn
  rw [ha,base_ok h1 h2]
  split <;> simp [div_eq_mul_inv]

end
end Erdos708.ProductClock.PrimeTail
