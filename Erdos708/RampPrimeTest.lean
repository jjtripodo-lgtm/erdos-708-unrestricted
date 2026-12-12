module
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

set_option warningAsError true
namespace Erdos708.ElementaryRamp

def factorial500 : ℕ := 1220136825991110068701238785423046926253574342803192842192413588385845373153881997605496447502203281863013616477148203584163378722078177200480785205159329285477907571939330603772960859086270429174547882424912726344305670173270769461062802310452644218878789465754777149863494367781037644274033827365397471386477878495438489595537537990423241061271326984327745715546309977202781014561081188373709531016356324432987029563896628911658974769572087926928871281780070265174507768410719624390394322536422605234945850129918571501248706961568141625359056693423813008856249246891564126775654481886506593847951775360894005745238940335798476363944905313062323749066445048824665075946735862074637925184200459369692981022263971952597190945217823331756934581508552332820762820023402626907898342451712006207714640979456116127629145951237229913340169552363850942885592018727433795173014586357570828355780158735432768888680120399882384702151467605445407663535984174430480128938313896881639487469658817504506926365338175055478128640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
theorem factorial500_eq : factorial500 = (500:ℕ).factorial := by decide +kernel

def divisorKey (n : ℕ) := if n ≤ 501 then (n-1).factorial else factorial500
def fastPrime (n : ℕ) : Bool := decide (2 ≤ n ∧ Nat.gcd n (divisorKey n) = 1)

private theorem divisorKey_eq (n : ℕ) : divisorKey n = (min 500 (n-1)).factorial := by
  unfold divisorKey
  split_ifs with hn
  · rw [min_eq_right (by omega)]
  · rw [min_eq_left (by omega),factorial500_eq]

private theorem not_dvd_fact_of_lt {p : ℕ} (hp : p.Prime) (m : ℕ) (h : m<p) :
    ¬ p ∣ m.factorial := by
  induction m with
  | zero => exact hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ]
    intro hm
    rcases hp.dvd_mul.mp hm with hd | hd
    · exact (Nat.not_le.mpr h) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    · exact ih (by omega) hd

theorem fastPrime_iff {n : ℕ} (hn : n ≤ 250000) : fastPrime n = true ↔ n.Prime := by
  rw [fastPrime, decide_eq_true_eq, divisorKey_eq]
  constructor
  · rintro ⟨h2,hg⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨h2,?_⟩
    intro d hd hsq hdv
    have h0 : 0 < d := by omega
    have h1 : d ≤ n-1 := by
      have hh := Nat.sqrt_lt_self h2
      omega
    have hs : Nat.sqrt 250000 < 501 := Nat.sqrt_lt.mpr (by decide +kernel)
    have hh : d ≤ 500 := by
      have := hsq.trans (Nat.sqrt_le_sqrt hn)
      omega
    have hdf : d ∣ (min 500 (n-1)).factorial := Nat.dvd_factorial h0 (le_min hh h1)
    have hz := Nat.dvd_gcd hdv hdf
    rw [hg] at hz
    have hle := Nat.le_of_dvd (by decide : 0 < (1:ℕ)) hz
    omega
  · intro h
    have hmin : min 500 (n-1) < n := by
      have := min_le_right 500 (n-1)
      have := h.two_le
      omega
    exact ⟨h.two_le,h.coprime_iff_not_dvd.mpr (not_dvd_fact_of_lt h _ hmin)⟩

end Erdos708.ElementaryRamp
