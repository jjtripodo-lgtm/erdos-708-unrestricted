module
public import Erdos708.StampBase
public import Erdos708.RampFullTrace
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Finset

/-- At most 147 proper prime powers below the top cutoff. The second
list need not be proved duplicate-free since it is an upper bound. -/
def extras : List ℕ :=
  ((List.range 501).filter fastPrime).flatMap fun p ↦
    (((List.range 17).map (fun i ↦ p^(i+2))).filter (fun q ↦ decide (q ≤ limit)))

theorem extra_size : extras.length = 147 := by decide +kernel
theorem prime_size : allPrimes.length = 22044 := by decide +kernel

def candidates := (allPrimes ++ extras).toFinset

theorem includes {n : ℕ} (hn : n ≤ limit) (h : IsPrimePow n) : n ∈ candidates := by
  rw [candidates,List.mem_toFinset,List.mem_append]
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp h
  rcases (show 1 ≤ k from hk).eq_or_lt with h|h
  · subst k
    rw [pow_one] at hn ⊢
    exact Or.inl ((exact_labels p).mpr ⟨hp,hn⟩)
  right
  have h5 : p ≤ 500 := by
    by_contra! h'
    have hsq := (Nat.pow_le_pow_left (show 501 ≤ p by omega) 2).trans
      (Nat.pow_le_pow_right hp.pos (show 2 ≤ k from h))
    exact (by decide : ¬ (501:ℕ)^2 ≤ limit) (hsq.trans hn)
  have h18 : k < 18 := by
    by_contra! he
    exact (not_le_of_gt max_power_endpoint)
      (((Nat.pow_le_pow_left hp.two_le 18).trans (Nat.pow_le_pow_right hp.pos he)).trans hn)
  refine List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    (fastPrime_iff (by omega)).mpr hp⟩,List.mem_filter.mpr ⟨?_,decide_eq_true hn⟩⟩
  exact List.mem_map.mpr ⟨k-2,List.mem_range.mpr (by omega),by simp [show k-2+2=k by omega]⟩

theorem raw {s : State} {r : Mark} (h : valid s r = true) :
    r.1.Prime ∧ 0 < r.2 ∧ s.last < value r ∧ value r ≤ limit ∧ covers s (value r-1) = true := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have hb : r.1 ≤ limit := (Nat.le_self_pow h.1.2.1.ne' _).trans h.1.2.2.2
  exact ⟨(fastPrime_iff hb).mp h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩

theorem run_facts {s t : State} {rs : List Mark} (H : run s rs = (t,true)) :
    s.size + rs.length = t.size ∧ (rs.map value).Nodup ∧
      ∀ n ∈ rs.map value, s.last < n ∧ n ≤ limit ∧ IsPrimePow n := by
  induction rs generalizing s with
  | nil =>
    change (s,true) = (t,true) at H
    simp [(Prod.mk.inj H).1]
  | cons r rs ih =>
    simp only [run,Prod.mk.injEq,Bool.and_eq_true] at H
    obtain ⟨hp,he,hq,hl,_⟩ := raw H.2.1
    obtain ⟨hs,hnd,hm⟩ := ih (s:=step s r) (Prod.ext H.1 H.2.2)
    have hx : ∀ n ∈ rs.map value, value r < n ∧ n ≤ limit ∧ IsPrimePow n := hm
    rw [List.length_cons,List.map_cons]
    refine ⟨?_,List.nodup_cons.mpr ⟨fun h ↦ (lt_irrefl _ (hx _ h).1),hnd⟩,?_⟩
    · change s.size + 1 + rs.length = t.size at hs
      omega
    intro n hn
    rcases List.mem_cons.mp hn with rfl | hh
    · exact ⟨hq,hl,(isPrimePow_nat_iff _).mpr ⟨r.1,r.2,hp,he,rfl⟩⟩
    obtain ⟨hu,hv,hw⟩ := hx n hh
    exact ⟨hq.trans hu,hv,hw⟩

theorem full {t : State} {rs : List Mark} (H : run initial rs = (t,true)) (ht : t.size = 22191)
    {n : ℕ} (hn : n ≤ limit) (hp : IsPrimePow n) : n ∈ rs.map value := by
  obtain ⟨hs,hnd,hsub⟩ := run_facts H
  have h1 : (rs.map value).toFinset ⊆ candidates := by
    intro n hm
    obtain ⟨_,hl,hp⟩ := hsub n (List.mem_toFinset.mp hm)
    exact includes hl hp
  have h2 : candidates.card ≤ (rs.map value).toFinset.card := by
    apply (List.toFinset_card_le (l:=allPrimes ++ extras)).trans
    rw [List.length_append,prime_size,extra_size,List.toFinset_card_of_nodup hnd,List.length_map]
    change 0 + rs.length = t.size at hs
    omega
  apply List.mem_toFinset.mp
  rw [eq_of_subset_of_card_le h1 h2]
  exact includes hn hp

end Erdos708.Stamps
