module
public import Erdos708.SlimPiFacts
public import Erdos708.SlimRealLog

@[expose] public section


set_option warningAsError true
namespace Erdos708.ElementaryPi
open Erdos708.Slim

theorem actual_log_facts : LogFacts Real.log :=
  log_facts_of_series actual_series Real.strictMonoOn_log Real.log_le_sub_one_of_pos

end Erdos708.ElementaryPi
