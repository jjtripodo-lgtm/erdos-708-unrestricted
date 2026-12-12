module
public import Erdos708.StampEnumeration
public import Erdos708.RampClockBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option warningAsError true
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Finset ArithmeticFunction
noncomputable section

def total (n : ℕ) := ∑ d ∈ Icc 1 n, vonMangoldt d / d
def center (γ : ℝ) (n : ℕ) := total n - Real.log n + γ

theorem total_step (n : ℕ) :
    total (n+1) = total n + vonMangoldt (n+1) / (n+1:ℕ) := by
  have h : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext a
    simp only [mem_insert,mem_Icc]
    omega
  rw [total,total,h,sum_insert (by simp),add_comm]

theorem prime_step (n : ℕ) :
    (n+1).primeCounting = n.primeCounting + if (n+1).Prime then 1 else 0 := by
  change Nat.count Nat.Prime ((n+1)+1) = Nat.count Nat.Prime (n+1) + if (n+1).Prime then 1 else 0
  rw [Nat.count_succ]

theorem still {a b : ℕ} (ha : a ≤ b)
    (h : ∀ n : ℕ, a < n → n ≤ b → ¬IsPrimePow n) :
    total b = total a ∧ b.primeCounting = a.primeCounting := by
  induction b, ha using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ n hn ih =>
    obtain ⟨ht,hp⟩ := ih (fun d h1 h2 ↦ h d h1 (by omega))
    have hh := h (n+1) (by omega) le_rfl
    have hnp : ¬(n+1).Prime := fun hp ↦ hh hp.prime.isPrimePow
    rw [total_step,prime_step,vonMangoldt_apply,ite_eq_right hh,ite_eq_right hnp,zero_div,add_zero,
      Nat.add_zero,ht,hp]
    exact ⟨rfl,rfl⟩

structure Invariant (s : State) : Prop where
  pos : 1 ≤ s.last
  num : s.count = s.last.primeCounting
  lo : (s.low:ℝ) ≤ scale * total s.last
  hi : (scale:ℝ) * total s.last ≤ s.high

theorem initial_ok : Invariant initial := by
  have ht : total 1 = 0 := by simp [total]
  have hp : Nat.primeCounting 1 = 0 := by decide
  constructor <;> norm_num [initial,ht,hp]

theorem Invariant.advance {s : State} {r : Mark} (I : Invariant s)
    (L : LogEnclosure Real.log) (H : valid s r = true)
    (hgap : ∀ n : ℕ, s.last < n → n < value r → ¬IsPrimePow n) :
    Invariant (step s r) := by
  obtain ⟨hp,he,hq,hl,_⟩ := raw H
  have hp' : r.1 ≤ limit := (Nat.le_self_pow he.ne' _).trans hl
  have hq' : 0 < (value r:ℝ) := by exact_mod_cast (show 0 < value r by omega)
  obtain ⟨ht,hn⟩ := still (a:=s.last) (b:=value r-1) (by omega)
    (fun n ha hb ↦ hgap n ha (by omega))
  have hd : value r - 1 + 1 = value r := by omega
  have hm : vonMangoldt (value r) = Real.log r.1 := by
    rw [value,vonMangoldt_apply_pow he.ne',vonMangoldt_apply_prime hp]
  have hc : (value r).Prime ↔ r.2 = 1 := by
    constructor
    · intro h
      exact ((Nat.Prime.pow_eq_iff h).mp (rfl : r.1^r.2 = value r)).2
    · intro h
      simpa only [value,h,pow_one] using hp
  have hx := total_step (value r-1)
  rw [hd,ht,hm] at hx
  have hy := prime_step (value r-1)
  rw [hd,hn,← I.num,if_congr hc rfl rfl] at hy
  refine ⟨show 1 ≤ value r by omega,hy.symm,?_,?_⟩
  · change ((s.low + logLo r.1/value r:ℕ):ℝ) ≤ scale * total (value r)
    rw [Nat.cast_add,hx,mul_add,←mul_div_assoc]
    exact add_le_add I.lo ((floor_le _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (L.lower _ hp.one_le hp') hq'.le))
  · change (scale:ℝ) * total (value r) ≤ ((s.high + ceilD (logHi r.1) (value r):ℕ):ℝ)
    rw [Nat.cast_add,hx,mul_add,←mul_div_assoc]
    exact add_le_add I.hi ((div_le_div_of_nonneg_right (L.upper _ hp.one_le hp') hq'.le).trans
      (ceil_ge _ _ (by omega)))

end
end Erdos708.Stamps
namespace Erdos708.Stamps
open Erdos708.ElementaryRamp Finset ArithmeticFunction
noncomputable section

def Window (γ : ℝ) (n : ℕ) : Prop :=
    |center γ n| ≤ 11/100 ∧
    (n.primeCounting:ℝ) * Real.log n ≤ 13/10*n ∧
    9/10*n ≤ (n.primeCounting:ℝ) * Real.log n

theorem Invariant.pay {s : State} {b n : ℕ} {γ : ℝ} (I : Invariant s)
    (L : LogEnclosure Real.log) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (H : covers s b = true) (hb : b ≤ limit)
    (hn : 41 ≤ n) (hl : s.last ≤ n) (hu : n ≤ b)
    (hgap : ∀ d : ℕ, s.last < d → d ≤ n → ¬IsPrimePow d) : Window γ n := by
  obtain ⟨ht,hp⟩ := still hl hgap
  have hs : 0 < (scale:ℝ) := by norm_num [scale,Erdos708.Slim.S]
  obtain ⟨hle,ha,hc,hd,he⟩ := (of_decide_eq_true H) (hn.trans hu)
  have hpos := I.pos
  have hx : (logLo s.last:ℝ) ≤ scale*Real.log n := by
    apply (L.lower _ I.pos (by omega)).trans
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hl)) hs.le
  have hy : (scale:ℝ)*Real.log n ≤ logHi b := by
    apply le_trans _ (L.upper b (by omega) hb)
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by exact_mod_cast hu)) hs.le
  have ha' : 100 * (s.high:ℝ) + 47 * scale ≤ 100 * logLo s.last := by exact_mod_cast ha
  have hc' : 100 * (logHi b:ℝ) ≤ 100*s.low + 68 * scale := by exact_mod_cast hc
  have hd' : 10 * (s.count:ℝ) * logHi b ≤ 13 * s.last * scale := by exact_mod_cast hd
  have he' : 9 * (b:ℝ) * scale ≤ 10 * s.count * logLo s.last := by exact_mod_cast he
  unfold Window center
  rw [ht,hp,←I.num,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hs
  · linarith only [I.lo,hc',hy,mul_le_mul_of_nonneg_left hg.1 hs.le]
  · linarith only [I.hi,ha',hx,mul_le_mul_of_nonneg_left hg.2 hs.le]
  · linarith only [hd',mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (α:=ℝ) s.count),
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) hs.le]
  · linarith only [he',mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) s.count),
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hs.le]

theorem locate {s t : State} {rs : List Mark} {γ : ℝ}
    (L : LogEnclosure Real.log) (hg : 57/100 ≤ γ ∧ γ ≤ 58/100)
    (I : Invariant s) (H : run s rs = (t,true)) (ht : covers t limit = true)
    (hall : ∀ d : ℕ, s.last < d → d ≤ limit → IsPrimePow d → d ∈ rs.map value)
    {n : ℕ} (hn : 41 ≤ n) (hl : s.last ≤ n) (hu : n ≤ limit) : Window γ n := by
  induction rs generalizing s with
  | nil =>
    change (s,true) = (t,true) at H
    have he := (Prod.mk.inj H).1
    subst s
    exact I.pay L hg ht le_rfl hn hl hu fun d hd hd' hp ↦
      List.not_mem_nil (hall d hd (hd'.trans hu) hp)
  | cons r rs ih =>
    simp only [run,Prod.mk.injEq,Bool.and_eq_true] at H
    obtain ⟨_,_,hq,hb,hc⟩ := raw H.2.1
    have hr : run (step s r) rs = (t,true) := Prod.ext H.1 H.2.2
    have hm := (run_facts hr).2.2
    have hgap : ∀ d : ℕ, s.last < d → d < value r → ¬IsPrimePow d := by
      intro d hd hd' hp
      rcases List.mem_cons.mp (hall d hd (hd'.le.trans hb) hp) with he|he
      · exact hd'.ne he
      · exact (not_lt.mpr hd'.le) (hm d he).1
    rcases lt_or_ge n (value r) with hf|hf
    · exact I.pay L hg hc (by omega) hn hl (by omega) fun d hd hd' ↦ hgap d hd (hd'.trans_lt hf)
    refine ih (I.advance L H.2.1 hgap) hr ?_ hf
    intro d hd hd' hp
    change value r < d at hd
    exact (List.mem_cons.mp (hall d (hq.trans hd) hd' hp)).resolve_left hd.ne'

end
end Erdos708.Stamps
