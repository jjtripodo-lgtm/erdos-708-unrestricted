module
public import Erdos708.StampBatch00
public import Erdos708.StampBatch01
public import Erdos708.StampBatch02
public import Erdos708.StampBatch03
public import Erdos708.StampBatch04
public import Erdos708.StampBatch05
public import Erdos708.StampBlock06
public import Erdos708.StampBlock10
public import Erdos708.StampBlock14

@[expose] public section

set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Erdos708.Stamps
def chunks : List Chunk := [page000,page001,page002,page003,page004,page005,page006,page007,page008,page009,
  page010,page011,page012,page013,page014,page015,page016,page017,page018,page019,
  page020,page021,page022,page023,page024,page025,page026,page027,page028,page029,
  page030,page031,page032,page033,page034,page035,page036,page037,page038,page039,
  page040,page041,page042,page043,page044,page045,page046,page047,page048,page049,
  page050,page051,page052,page053,page054,page055,page056,page057,page058,page059,
  page060,page061,page062,page063,page064,page065,page066,page067,page068,page069,
  page070,page071,page072,page073,page074,page075,page076,page077,page078,page079,
  page080,page081,page082,page083,page084,page085,page086,page087,page088,page089,
  page090,page091,page092,page093,page094,page095,page096,page097,page098,page099,
  page100,page101,page102,page103,page104,page105,page106,page107,page108,page109,
  page110,page111,page112,page113,page114,page115,page116,page117,page118,page119,
  page120,page121,page122,page123,page124,page125,page126,page127,page128,page129,
  page130,page131,page132,page133,page134,page135,page136,page137,page138,page139,
  page140,page141,page142,page143,page144,page145,page146,page147,page148,page149,
  page150,page151,page152,page153,page154,page155,page156,page157,page158,page159,
  page160,page161,page162,page163,page164,page165,page166,page167,page168,page169,
  page170,page171,page172,page173,page174,page175,page176,page177,page178,page179,
  page180,page181,page182,page183,page184]
def stop : State := ⟨249989,22044,118524818979253525,118524818979469050,22191⟩
theorem connected : linked initial chunks stop = true := by decide +kernel
theorem checked : List.Forall Chunk.good chunks :=
  And.intro page000_ok (
  And.intro page001_ok (
  And.intro page002_ok (
  And.intro page003_ok (
  And.intro page004_ok (
  And.intro page005_ok (
  And.intro page006_ok (
  And.intro page007_ok (
  And.intro page008_ok (
  And.intro page009_ok (
  And.intro page010_ok (
  And.intro page011_ok (
  And.intro page012_ok (
  And.intro page013_ok (
  And.intro page014_ok (
  And.intro page015_ok (
  And.intro page016_ok (
  And.intro page017_ok (
  And.intro page018_ok (
  And.intro page019_ok (
  And.intro page020_ok (
  And.intro page021_ok (
  And.intro page022_ok (
  And.intro page023_ok (
  And.intro page024_ok (
  And.intro page025_ok (
  And.intro page026_ok (
  And.intro page027_ok (
  And.intro page028_ok (
  And.intro page029_ok (
  And.intro page030_ok (
  And.intro page031_ok (
  And.intro page032_ok (
  And.intro page033_ok (
  And.intro page034_ok (
  And.intro page035_ok (
  And.intro page036_ok (
  And.intro page037_ok (
  And.intro page038_ok (
  And.intro page039_ok (
  And.intro page040_ok (
  And.intro page041_ok (
  And.intro page042_ok (
  And.intro page043_ok (
  And.intro page044_ok (
  And.intro page045_ok (
  And.intro page046_ok (
  And.intro page047_ok (
  And.intro page048_ok (
  And.intro page049_ok (
  And.intro page050_ok (
  And.intro page051_ok (
  And.intro page052_ok (
  And.intro page053_ok (
  And.intro page054_ok (
  And.intro page055_ok (
  And.intro page056_ok (
  And.intro page057_ok (
  And.intro page058_ok (
  And.intro page059_ok (
  And.intro page060_ok (
  And.intro page061_ok (
  And.intro page062_ok (
  And.intro page063_ok (
  And.intro page064_ok (
  And.intro page065_ok (
  And.intro page066_ok (
  And.intro page067_ok (
  And.intro page068_ok (
  And.intro page069_ok (
  And.intro page070_ok (
  And.intro page071_ok (
  And.intro page072_ok (
  And.intro page073_ok (
  And.intro page074_ok (
  And.intro page075_ok (
  And.intro page076_ok (
  And.intro page077_ok (
  And.intro page078_ok (
  And.intro page079_ok (
  And.intro page080_ok (
  And.intro page081_ok (
  And.intro page082_ok (
  And.intro page083_ok (
  And.intro page084_ok (
  And.intro page085_ok (
  And.intro page086_ok (
  And.intro page087_ok (
  And.intro page088_ok (
  And.intro page089_ok (
  And.intro page090_ok (
  And.intro page091_ok (
  And.intro page092_ok (
  And.intro page093_ok (
  And.intro page094_ok (
  And.intro page095_ok (
  And.intro page096_ok (
  And.intro page097_ok (
  And.intro page098_ok (
  And.intro page099_ok (
  And.intro page100_ok (
  And.intro page101_ok (
  And.intro page102_ok (
  And.intro page103_ok (
  And.intro page104_ok (
  And.intro page105_ok (
  And.intro page106_ok (
  And.intro page107_ok (
  And.intro page108_ok (
  And.intro page109_ok (
  And.intro page110_ok (
  And.intro page111_ok (
  And.intro page112_ok (
  And.intro page113_ok (
  And.intro page114_ok (
  And.intro page115_ok (
  And.intro page116_ok (
  And.intro page117_ok (
  And.intro page118_ok (
  And.intro page119_ok (
  And.intro page120_ok (
  And.intro page121_ok (
  And.intro page122_ok (
  And.intro page123_ok (
  And.intro page124_ok (
  And.intro page125_ok (
  And.intro page126_ok (
  And.intro page127_ok (
  And.intro page128_ok (
  And.intro page129_ok (
  And.intro page130_ok (
  And.intro page131_ok (
  And.intro page132_ok (
  And.intro page133_ok (
  And.intro page134_ok (
  And.intro page135_ok (
  And.intro page136_ok (
  And.intro page137_ok (
  And.intro page138_ok (
  And.intro page139_ok (
  And.intro page140_ok (
  And.intro page141_ok (
  And.intro page142_ok (
  And.intro page143_ok (
  And.intro page144_ok (
  And.intro page145_ok (
  And.intro page146_ok (
  And.intro page147_ok (
  And.intro page148_ok (
  And.intro page149_ok (
  And.intro page150_ok (
  And.intro page151_ok (
  And.intro page152_ok (
  And.intro page153_ok (
  And.intro page154_ok (
  And.intro page155_ok (
  And.intro page156_ok (
  And.intro page157_ok (
  And.intro page158_ok (
  And.intro page159_ok (
  And.intro page160_ok (
  And.intro page161_ok (
  And.intro page162_ok (
  And.intro page163_ok (
  And.intro page164_ok (
  And.intro page165_ok (
  And.intro page166_ok (
  And.intro page167_ok (
  And.intro page168_ok (
  And.intro page169_ok (
  And.intro page170_ok (
  And.intro page171_ok (
  And.intro page172_ok (
  And.intro page173_ok (
  And.intro page174_ok (
  And.intro page175_ok (
  And.intro page176_ok (
  And.intro page177_ok (
  And.intro page178_ok (
  And.intro page179_ok (
  And.intro page180_ok (
  And.intro page181_ok (
  And.intro page182_ok (
  And.intro page183_ok (page184_ok))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def tape := chunks.flatMap Chunk.data
theorem trace : run initial tape = (stop,true) := chain checked connected
theorem final_cell : covers stop Erdos708.ElementaryRamp.limit = true := by decide +kernel
end Erdos708.Stamps
