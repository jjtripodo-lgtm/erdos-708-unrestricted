module
public import Erdos708.MertensCompare
public import Erdos708.MomentIdentify

@[expose] public section

set_option warningAsError true
namespace Erdos708.ProductClock.Moment
open Finset Erdos708.FloorKernels Erdos708.Buchstab
open scoped ArithmeticFunction

theorem mertens_limit {a : ℕ → ℝ} {κ γ : ℝ} (hc : EulerValue κ) (hγ : 0 ≤ γ)
    (ha : Weights a) (C : FloorCertificate Real.log γ) (H : Elementary a Real.log) :
    MertensLimit κ := by
  have he : a = fun n => Λ n := funext ha
  subst a
  intro ε hε
  obtain ⟨y,hy⟩ := Mertens.normalized_of_floors hc hγ H.mass (fun _ => C.first_bound H) ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt y
  refine ⟨N,fun n hn => ?_⟩
  have h := hy n (hN.le.trans (by exact_mod_cast hn))
  have heq : (range (n+1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_range,mem_Icc]
    constructor
    · exact fun hp => ⟨⟨hp.2.one_le,Nat.le_of_lt_succ hp.1⟩,hp.2⟩
    · exact fun hp => ⟨Nat.lt_succ_of_le hp.1.2,hp.2⟩
  rw [density_prod,heq]
  simpa only [Nat.floor_natCast,one_div] using h

theorem identified_from_floors {a : ℕ → ℝ} {κ γ : ℝ} (hc : EulerValue κ)
    (hk : 0 < κ) (heq : Real.log κ = -γ) (hγ : 0 ≤ γ)
    (ha : Weights a) (C : FloorCertificate Real.log γ) (H : Elementary a Real.log)
    (ht : Truncation a) : Cancel.Identified a γ :=
  identify hk heq (mertens_limit hc hγ ha C H) ht

end Erdos708.ProductClock.Moment
