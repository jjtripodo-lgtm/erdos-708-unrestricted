module
public import Erdos708.RampPowersSound

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 900000
namespace Erdos708.ElementaryRamp
open Finset FloorKernels ArithmeticFunction
noncomputable section

theorem raw_stamps (h : StampLogs) {p : ℕ} (hp : 1 ≤ p) (hpl : p ≤ limit)
    (s : RawState) : Stamps s (rawStep s p).1
      (total massR p 1 18) (total massD p 1 18) := by
  let t := 64*scale
  let b : RawState := {s with
    vlo := s.vlo*(p-1)/p, vhi := ceilD (s.vhi*(p-1)) p,
    klo := s.klo+(if 600 < p then t/(1000*p) else 0),
    khi := s.khi+(if 600 < p then ceilD t (1000*p) else 0)}
  have hh := powers_sound h hp hpl b 1 18
  rw [pow_one] at hh
  exact hh

theorem page_stamps (h : StampLogs) {a : ℕ} {xs : List ℕ}
    (ok : enumerationPage a xs = true) (ha : a ≤ limit) (s : RawState) :
    Stamps s (numericalPage s xs).1
      (∑ p ∈ xs.toFinset, total massR p 1 18)
      (∑ p ∈ xs.toFinset, total massD p 1 18) := by
  induction xs generalizing s a with
  | nil => simp [Stamps,numericalPage]
  | cons p ps ih =>
    have hpr := ((enum_exact ok ha (x:=p)).mp List.mem_cons_self).2.2
    simp only [enumerationPage,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hpl : p ≤ limit := by tauto
    have hps : enumerationPage p ps = true := by tauto
    have hp : p ∉ ps.toFinset := by
      rw [List.mem_toFinset,enum_exact hps hpl]
      simp
    rw [List.toFinset_cons,sum_insert hp,sum_insert hp]
    exact (raw_stamps h hpr.pos hpl s).trans (ih hps hpl _)

theorem page_complete (h : StampLogs) {xs : List ℕ} {s : RawState}
    (ok : enumerationPage 1 xs = true)
    (hend : endAt 1 xs = 249989) (hs : (numericalPage initial xs).1 = s) :
    Stamps initial s (∑ p ∈ primeList limit, total massR p 1 18)
      (∑ p ∈ primeList limit, total massD p 1 18) := by
  have ha : 1 ≤ limit := by decide
  have he : xs.toFinset = primeList limit := by
    ext p
    rw [List.mem_toFinset,enum_exact ok ha,hend,primeList,mem_filter,mem_Icc]
    constructor
    · rintro ⟨h1,h2,hp⟩
      exact ⟨⟨hp.pos,h2.trans (by decide)⟩,hp⟩
    rintro ⟨⟨_,h2⟩,hp⟩
    exact ⟨hp.one_lt,le_of_not_gt fun hg ↦ noPrime_final hg h2 hp,hp⟩
  rw [←he,←hs]
  exact page_stamps h ok ha initial


end
end Erdos708.ElementaryRamp

