module
public import Erdos708.DoubleColor
public import Erdos708.PDiscBase

@[expose] public section


set_option warningAsError true

namespace Erdos708.Double

theorem paired_color : PDisc.Paired primeColor := by
  intro r s hr _ hlt hc
  have hs2 : 2 < s := lt_of_le_of_lt hr.two_le hlt
  obtain ⟨hlt',hp⟩ := mem_primeCut.mp (prior_mem hs2)
  exact ⟨priorPrime s,hp,same_color_below_prior hs2 hr hlt hc,hlt',prior_opp_color hs2⟩

end Erdos708.Double
