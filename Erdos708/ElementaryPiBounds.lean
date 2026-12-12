module
public import Erdos708.ElementaryPiTable
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section


set_option warningAsError true

namespace Erdos708.ElementaryPi

/-- The only analytic facts used to interpret the finite table. Both table
bounds use a dyadic 20-term atanh series with directed rounding. -/
structure LogFacts (L : ℝ → ℝ) : Prop where
  lower : ∀ n : ℕ, 5 ≤ n → n ≤ 30001 → (lowLog n:ℝ)/S ≤ L n
  upper : ∀ n : ℕ, 5 ≤ n → n ≤ 30001 → L n ≤ (highLog n:ℝ)/S
  ratio : ∀ a b : ℕ, 5 ≤ a → a ≤ b → L b / b ≤ L a / a

private theorem cut_bounds {i : ℕ} (hi : i ≤ 105) : 5 ≤ cut i ∧ cut i ≤ 30001 := by
  have mono : ∀ {a b : ℕ}, a ≤ b → b ≤ 105 → cut a ≤ cut b := by
    intro a b hab hcap
    induction b with
    | zero =>
      have he : a = 0 := by omega
      rw [he]
    | succ b ih =>
      by_cases hh : a ≤ b
      · exact (ih hh (by omega)).trans (good (show b < 105 by omega)).1.le
      · have : a = b+1 := by omega
        rw [this]
  exact ⟨cut_zero ▸ mono (Nat.zero_le i) hi, cut_last ▸ mono hi le_rfl⟩

theorem pi_upper {L : ℝ → ℝ} (H : LogFacts L) {n : ℕ}
    (hn : 5 ≤ n) (hm : n ≤ 30000) :
    (n.primeCounting:ℝ) * (L n / n) ≤ (if n < 300 then 126/100 else 122/100 : ℝ) := by
  obtain ⟨i,hi,hlo,hhi⟩ := cover hn hm
  let a := cut i
  let b := cut (i+1)
  have h := good hi
  obtain ⟨ha1,ha2⟩ := cut_bounds hi.le
  have hN0 : 0 ≤ L n := (by positivity : 0 ≤ (lowLog n:ℝ)/S).trans (H.lower n hn (by omega))
  have hpc : n.primeCounting ≤ cnt (i+1) := by
    rw [exact_count (by omega), countBefore, Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.monotone_primeCounting' (by omega)
  have hcases : (a < 300) ↔ (n < 300) := by
    constructor
    · intro ha
      have hb := h.2.2.1 ha
      omega
    · exact fun hn' ↦ lt_of_le_of_lt hlo hn'
  have hrat : L n / n ≤ ((highLog a:ℝ)/S)/(a:ℝ) :=
    (H.ratio a n ha1 hlo).trans (div_le_div_of_nonneg_right (H.upper a ha1 ha2) (by positivity))
  have hcast : (n.primeCounting:ℝ) ≤ cnt (i+1) := by exact_mod_cast hpc
  refine (mul_le_mul hcast hrat (div_nonneg hN0 (by positivity)) (by positivity)).trans ?_
  have hdS : 0 < (S:ℝ) := by norm_num [S,Erdos708.Slim.S]
  have hda : 0 < (a:ℝ) := by exact_mod_cast (by omega : 0 < a)
  by_cases hn3 : n < 300
  · have ha3 := hcases.mpr hn3
    have hh := h.2.2.2.1
    change cnt (i+1)*highLog a*100 ≤ S*a*(if a<300 then 126 else 122) at hh
    rw [ite_eq_left ha3] at hh
    have hreal : (cnt (i+1):ℝ)*highLog a*100 ≤ (S:ℝ)*a*126 := by exact_mod_cast hh
    rw [ite_eq_left hn3]
    field_simp [hdS.ne',hda.ne'] at ⊢
    linarith only [hreal]
  · have ha3 : ¬ a < 300 := fun z ↦ hn3 (hcases.mp z)
    have hh := h.2.2.2.1
    change cnt (i+1)*highLog a*100 ≤ S*a*(if a<300 then 126 else 122) at hh
    rw [ite_eq_right ha3] at hh
    have hreal : (cnt (i+1):ℝ)*highLog a*100 ≤ (S:ℝ)*a*122 := by exact_mod_cast hh
    rw [ite_eq_right hn3]
    field_simp [hdS.ne',hda.ne'] at ⊢
    linarith only [hreal]

/-- The lower bound is actually certified at the right limit n+1,
so it extends to every real argument in [27,30001). -/
theorem pi_lower {L : ℝ → ℝ} (H : LogFacts L) {n : ℕ}
    (hn : 27 ≤ n) (hm : n ≤ 30000) :
    1 ≤ (n.primeCounting:ℝ) * (L (n+1) / (n+1)) := by
  obtain ⟨i,hi,hlo,hhi⟩ := cover (by omega) hm
  let a := cut i
  let b := cut (i+1)
  have h := good hi
  obtain ⟨hb1,hb2⟩ := cut_bounds (show i+1 ≤ 105 by omega)
  have ha : 27 ≤ a := by
    by_contra! z
    have := h.2.2.2.2.2 z
    omega
  let c := cnt i + if a.Prime then 1 else 0
  have hcount_eq : c = a.primeCounting := by
    unfold c a
    rw [exact_count hi.le, countBefore, Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  have hcount : (c:ℝ) ≤ n.primeCounting := by
    exact_mod_cast hcount_eq ▸ Nat.monotone_primeCounting hlo
  have hfa : (lowLog b:ℝ)/S/(b:ℝ) ≤ L (n+1) / (n+1) := by
    refine (div_le_div_of_nonneg_right (H.lower b hb1 hb2) (by positivity)).trans ?_
    have hr := H.ratio (n+1) b (by omega) (by omega)
    push_cast at hr
    exact hr
  refine LE.le.trans ?_ (mul_le_mul hcount hfa (by positivity) (by positivity))
  have hz := h.2.2.2.2.1 ha
  have hf : fastPrime a = true ↔ a.Prime := fastPrime_iff (cut_le_last hi.le)
  change S*b ≤ (cnt i + if fastPrime a = true then 1 else 0)*lowLog b at hz
  rw [if_congr hf rfl rfl] at hz
  change S*b ≤ c*lowLog b at hz
  have hdS : 0 < (S:ℝ) := by norm_num [S,Erdos708.Slim.S]
  have hdb : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hreal : (S:ℝ)*b ≤ c*lowLog b := by exact_mod_cast hz
  field_simp [hdS.ne',hdb.ne']
  linarith only [hreal]

theorem pi_at_30000 {L : ℝ → ℝ} (H : LogFacts L) :
    (Nat.primeCounting 30000:ℝ) * (L 30000 / 30000) ≤ 1120/1000 := by
  rw [pi_30000]
  have hdS : 0 < (S:ℝ) := by norm_num [S,Erdos708.Slim.S]
  have hc := last_ratio
  rw [last_cnt] at hc
  have hreal : (1000:ℝ)*3245*highLog 30000 ≤ 1120*30000*S := by exact_mod_cast hc
  have hL := H.upper 30000 (by decide) (by decide)
  calc
    _ ≤ (3245:ℝ)*(((highLog 30000:ℝ)/S)/30000) := by
      norm_num only [Nat.cast_ofNat] at hL ⊢
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hL (by norm_num)) (by norm_num)
    _ ≤ _ := by
      field_simp [hdS.ne']
      linarith only [hreal]


end Erdos708.ElementaryPi
