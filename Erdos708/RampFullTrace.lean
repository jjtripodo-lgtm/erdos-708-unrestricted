module
public import Erdos708.RampBatch00
public import Erdos708.RampBatch01
public import Erdos708.RampBatch02
public import Erdos708.RampBatch03
public import Erdos708.RampBatch04
public import Erdos708.RampBatch05
public import Erdos708.RampBatch06
public import Erdos708.RampBatch07
public import Erdos708.RampBatch08
public import Erdos708.RampBatch09
public import Erdos708.RampBatch10
public import Erdos708.RampBatch11
public import Erdos708.RampBatch12
public import Erdos708.RampBatch13
public import Erdos708.RampBatch14
public import Erdos708.RampBatch15
public import Erdos708.RampBatch16
public import Erdos708.RampBatch17
public import Erdos708.RampBatch18
public import Erdos708.RampBatch19
public import Erdos708.RampBatch20
public import Erdos708.RampBatch21
public import Erdos708.RampBatch22
public import Erdos708.RampJoin

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos708.ElementaryRamp

def batches : List Batch := [batch000, batch001, batch002, batch003, batch004, batch005, batch006, batch007,
  batch008, batch009, batch010, batch011, batch012, batch013, batch014, batch015,
  batch016, batch017, batch018, batch019, batch020, batch021, batch022, batch023,
  batch024, batch025, batch026, batch027, batch028, batch029, batch030, batch031,
  batch032, batch033, batch034, batch035, batch036, batch037, batch038, batch039,
  batch040, batch041, batch042, batch043, batch044, batch045, batch046, batch047,
  batch048, batch049, batch050, batch051, batch052, batch053, batch054, batch055,
  batch056, batch057, batch058, batch059, batch060, batch061, batch062, batch063,
  batch064, batch065, batch066, batch067, batch068, batch069, batch070, batch071,
  batch072, batch073, batch074, batch075, batch076, batch077, batch078, batch079,
  batch080, batch081, batch082, batch083, batch084, batch085, batch086, batch087,
  batch088, batch089, batch090, batch091, batch092, batch093, batch094, batch095,
  batch096, batch097, batch098, batch099, batch100, batch101, batch102, batch103,
  batch104, batch105, batch106, batch107, batch108, batch109, batch110, batch111,
  batch112, batch113, batch114, batch115, batch116, batch117, batch118, batch119,
  batch120, batch121, batch122, batch123, batch124, batch125, batch126, batch127,
  batch128, batch129, batch130, batch131, batch132, batch133, batch134, batch135,
  batch136, batch137, batch138, batch139, batch140, batch141, batch142, batch143,
  batch144, batch145, batch146, batch147, batch148, batch149, batch150, batch151,
  batch152, batch153, batch154, batch155, batch156, batch157, batch158, batch159,
  batch160, batch161, batch162, batch163, batch164, batch165, batch166, batch167,
  batch168, batch169, batch170, batch171, batch172, batch173, batch174, batch175,
  batch176, batch177, batch178, batch179, batch180, batch181, batch182, batch183]

def finish : RawState := ⟨451640749193044, 451640749213074, 422202847932887, 422202847954822, 118524818979253525, 118524818979469050, 702559224613930132, 702559224618488681⟩

theorem all_checked : List.Forall Batch.checked batches := by
  unfold batches
  exact
    And.intro batch000_checked (
      And.intro batch001_checked (
      And.intro batch002_checked (
      And.intro batch003_checked (
      And.intro batch004_checked (
      And.intro batch005_checked (
      And.intro batch006_checked (
      And.intro batch007_checked (
      And.intro batch008_checked (
      And.intro batch009_checked (
      And.intro batch010_checked (
      And.intro batch011_checked (
      And.intro batch012_checked (
      And.intro batch013_checked (
      And.intro batch014_checked (
      And.intro batch015_checked (
      And.intro batch016_checked (
      And.intro batch017_checked (
      And.intro batch018_checked (
      And.intro batch019_checked (
      And.intro batch020_checked (
      And.intro batch021_checked (
      And.intro batch022_checked (
      And.intro batch023_checked (
      And.intro batch024_checked (
      And.intro batch025_checked (
      And.intro batch026_checked (
      And.intro batch027_checked (
      And.intro batch028_checked (
      And.intro batch029_checked (
      And.intro batch030_checked (
      And.intro batch031_checked (
      And.intro batch032_checked (
      And.intro batch033_checked (
      And.intro batch034_checked (
      And.intro batch035_checked (
      And.intro batch036_checked (
      And.intro batch037_checked (
      And.intro batch038_checked (
      And.intro batch039_checked (
      And.intro batch040_checked (
      And.intro batch041_checked (
      And.intro batch042_checked (
      And.intro batch043_checked (
      And.intro batch044_checked (
      And.intro batch045_checked (
      And.intro batch046_checked (
      And.intro batch047_checked (
      And.intro batch048_checked (
      And.intro batch049_checked (
      And.intro batch050_checked (
      And.intro batch051_checked (
      And.intro batch052_checked (
      And.intro batch053_checked (
      And.intro batch054_checked (
      And.intro batch055_checked (
      And.intro batch056_checked (
      And.intro batch057_checked (
      And.intro batch058_checked (
      And.intro batch059_checked (
      And.intro batch060_checked (
      And.intro batch061_checked (
      And.intro batch062_checked (
      And.intro batch063_checked (
      And.intro batch064_checked (
      And.intro batch065_checked (
      And.intro batch066_checked (
      And.intro batch067_checked (
      And.intro batch068_checked (
      And.intro batch069_checked (
      And.intro batch070_checked (
      And.intro batch071_checked (
      And.intro batch072_checked (
      And.intro batch073_checked (
      And.intro batch074_checked (
      And.intro batch075_checked (
      And.intro batch076_checked (
      And.intro batch077_checked (
      And.intro batch078_checked (
      And.intro batch079_checked (
      And.intro batch080_checked (
      And.intro batch081_checked (
      And.intro batch082_checked (
      And.intro batch083_checked (
      And.intro batch084_checked (
      And.intro batch085_checked (
      And.intro batch086_checked (
      And.intro batch087_checked (
      And.intro batch088_checked (
      And.intro batch089_checked (
      And.intro batch090_checked (
      And.intro batch091_checked (
      And.intro batch092_checked (
      And.intro batch093_checked (
      And.intro batch094_checked (
      And.intro batch095_checked (
      And.intro batch096_checked (
      And.intro batch097_checked (
      And.intro batch098_checked (
      And.intro batch099_checked (
      And.intro batch100_checked (
      And.intro batch101_checked (
      And.intro batch102_checked (
      And.intro batch103_checked (
      And.intro batch104_checked (
      And.intro batch105_checked (
      And.intro batch106_checked (
      And.intro batch107_checked (
      And.intro batch108_checked (
      And.intro batch109_checked (
      And.intro batch110_checked (
      And.intro batch111_checked (
      And.intro batch112_checked (
      And.intro batch113_checked (
      And.intro batch114_checked (
      And.intro batch115_checked (
      And.intro batch116_checked (
      And.intro batch117_checked (
      And.intro batch118_checked (
      And.intro batch119_checked (
      And.intro batch120_checked (
      And.intro batch121_checked (
      And.intro batch122_checked (
      And.intro batch123_checked (
      And.intro batch124_checked (
      And.intro batch125_checked (
      And.intro batch126_checked (
      And.intro batch127_checked (
      And.intro batch128_checked (
      And.intro batch129_checked (
      And.intro batch130_checked (
      And.intro batch131_checked (
      And.intro batch132_checked (
      And.intro batch133_checked (
      And.intro batch134_checked (
      And.intro batch135_checked (
      And.intro batch136_checked (
      And.intro batch137_checked (
      And.intro batch138_checked (
      And.intro batch139_checked (
      And.intro batch140_checked (
      And.intro batch141_checked (
      And.intro batch142_checked (
      And.intro batch143_checked (
      And.intro batch144_checked (
      And.intro batch145_checked (
      And.intro batch146_checked (
      And.intro batch147_checked (
      And.intro batch148_checked (
      And.intro batch149_checked (
      And.intro batch150_checked (
      And.intro batch151_checked (
      And.intro batch152_checked (
      And.intro batch153_checked (
      And.intro batch154_checked (
      And.intro batch155_checked (
      And.intro batch156_checked (
      And.intro batch157_checked (
      And.intro batch158_checked (
      And.intro batch159_checked (
      And.intro batch160_checked (
      And.intro batch161_checked (
      And.intro batch162_checked (
      And.intro batch163_checked (
      And.intro batch164_checked (
      And.intro batch165_checked (
      And.intro batch166_checked (
      And.intro batch167_checked (
      And.intro batch168_checked (
      And.intro batch169_checked (
      And.intro batch170_checked (
      And.intro batch171_checked (
      And.intro batch172_checked (
      And.intro batch173_checked (
      And.intro batch174_checked (
      And.intro batch175_checked (
      And.intro batch176_checked (
      And.intro batch177_checked (
      And.intro batch178_checked (
      And.intro batch179_checked (
      And.intro batch180_checked (
      And.intro batch181_checked (
      And.intro batch182_checked (
      batch183_checked)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem linked : Links 249989 finish 1 initial batches := by decide +kernel

def allPrimes := batches.flatMap Batch.primes

theorem tape_state : numericalPage initial allPrimes = (finish,true) :=
  (join all_checked linked).1

theorem exact_labels (p : ℕ) : p ∈ allPrimes ↔ p.Prime ∧ p ≤ limit := by
  have hk := (join all_checked linked).2
  have h0 : 1 ≤ limit := by decide
  have he := enum_exact hk.1 h0 (x:=p)
  rw [hk.2] at he
  change p ∈ allPrimes ↔ _ at he
  rw [he]
  constructor
  · rintro ⟨_,hn,hp⟩
    exact ⟨hp,by unfold limit; omega⟩
  · rintro ⟨hp,hn⟩
    have hb : p ≤ 249989 := by
      by_contra! hg
      exact (noPrime_final hg hn) hp
    exact ⟨hp.one_lt,hb,hp⟩

end Erdos708.ElementaryRamp
