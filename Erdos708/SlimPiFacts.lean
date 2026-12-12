module
public import Erdos708.SlimAllLog
public import Erdos708.ElementaryPiBounds

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryPi
open Erdos708.Slim

theorem log_facts_of_series {L : ℝ → ℝ} (H : LogSeries L)
    (hmono : StrictMonoOn L {x | 0 < x}) (hsub : ∀ {x : ℝ}, 0 < x → L x ≤ x - 1) :
    LogFacts L where
  lower := fun n hn _ => (binary_bounds H (x := n) (by omega)).1
  upper := fun n hn _ => (binary_bounds H (x := n) (by omega)).2
  ratio := fun a b ha hab => log_ratio H hmono hsub (by exact_mod_cast ha) (by exact_mod_cast hab)

end Erdos708.ElementaryPi
