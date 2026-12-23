import bandCRecDivG_stage_norun
import t37_split_reduction_t37
import chunk_t37_s1_0000
import chunk_t37_s1_0001
import chunk_t37_s1_0002
import chunk_t37_s1_0003
import chunk_t37_s1_0004
import chunk_t37_s1_0005
import chunk_t37_s1_0006
import chunk_t37_s1_0007
import chunk_t37_s1_0008
import chunk_t37_s1_0009
import chunk_t37_s1_0010
import chunk_t37_s1_0011
import chunk_t37_s1_0012
import chunk_t37_s1_0013
import chunk_t37_s1_0014
import chunk_t37_s1_0015
import chunk_t37_s1_0016
import chunk_t37_s1_0017
import chunk_t37_s1_0018
import chunk_t37_s1_0019
import chunk_t37_s1_0020
import chunk_t37_s1_0021
import chunk_t37_s1_0022
import chunk_t37_s1_0023
import chunk_t37_s1_0024
import chunk_t37_s1_0025
import chunk_t37_s1_0026
import chunk_t37_s1_0027
import chunk_t37_s1_0028
import chunk_t37_s1_0029
import chunk_t37_s1_0030
import chunk_t37_s1_0031
import chunk_t37_s1_0032
import chunk_t37_s1_0033
import chunk_t37_s1_0034
import chunk_t37_s1_0035
import chunk_t37_s1_0036
import chunk_t37_s1_0037
import chunk_t37_s1_0038
import chunk_t37_s1_0039
import chunk_t37_s1_0040
import chunk_t37_s1_0041
import chunk_t37_s1_0042
import chunk_t37_s1_0043
import chunk_t37_s1_0044
import chunk_t37_s1_0045
import chunk_t37_s1_0046
import chunk_t37_s1_0047
import chunk_t37_s1_0048
import chunk_t37_s1_0049
import chunk_t37_s1_0050
import chunk_t37_s1_0051
import chunk_t37_s1_0052
import chunk_t37_s1_0053
import chunk_t37_s1_0054
import chunk_t37_s1_0055
import chunk_t37_s1_0056
import chunk_t37_s1_0057
import chunk_t37_s1_0058
import chunk_t37_s1_0059
import chunk_t37_s1_0060
import chunk_t37_s1_0061
import chunk_t37_s1_0062
import chunk_t37_s1_0063
import chunk_t37_s1_0064
import chunk_t37_s1_0065
import chunk_t37_s1_0066
import chunk_t37_s1_0067
import chunk_t37_s1_0068
import chunk_t37_s1_0069
import chunk_t37_s1_0070
import chunk_t37_s1_0071
import chunk_t37_s1_0072
import chunk_t37_s1_0073
import chunk_t37_s1_0074
import chunk_t37_s1_0075
import chunk_t37_s1_0076
import chunk_t37_s1_0077
import chunk_t37_s1_0078
import chunk_t37_s1_0079
import chunk_t37_s1_0080
import chunk_t37_s1_0081
import chunk_t37_s1_0082
import chunk_t37_s1_0083
import chunk_t37_s1_0084
import chunk_t37_s1_0085
import chunk_t37_s1_0086
import chunk_t37_s1_0087
import chunk_t37_s1_0088
import chunk_t37_s1_0089
import chunk_t37_s1_0090
import chunk_t37_s1_0091
import chunk_t37_s1_0092
import chunk_t37_s1_0093
import chunk_t37_s1_0094
import chunk_t37_s1_0095
import chunk_t37_s1_0096
import chunk_t37_s1_0097
import chunk_t37_s1_0098
import chunk_t37_s1_0099
import chunk_t37_s1_0100

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1000000000

def cutSkel_s1 (f i prev P Q : ℕ) : Option Bool :=
  if ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0000) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0001) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0002) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0003) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0004) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0005) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0006) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0007) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0008) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0009) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0010) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0011) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0012) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0013) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0014) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0015) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0016) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0017) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0018) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0019) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0020) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0021) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0022) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0023) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0024) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0025) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0026) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0027) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0028) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0029) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0030) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0031) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0032) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0033) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0034) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0035) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0036) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0037) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0038) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0039) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0040) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0041) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0042) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0043) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0044) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0045) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0046) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0047) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0048) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0049) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0050) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0051) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0052) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0053) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0054) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0055) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0056) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0057) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0058) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0059) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0060) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0061) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0062) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0063) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0064) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0065) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0066) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0067) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0068) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0069) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0070) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0071) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0072) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0073) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0074) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0075) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0076) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0077) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0078) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0079) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0080) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0081) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0082) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0083) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0084) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0085) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0086) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0087) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0088) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0089) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0090) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0091) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0092) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0093) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0094) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0095) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0096) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0097) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0098) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0099) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0100) then some true else none

theorem route_s1 (f i prev P Q : ℕ)
    (h : ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0000) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0001) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0002) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0003) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0004) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0005) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0006) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0007) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0008) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0009) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0010) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0011) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0012) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0013) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0014) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0015) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0016) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0017) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0018) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0019) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0020) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0021) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0022) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0023) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0024) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0025) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0026) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0027) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0028) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0029) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0030) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0031) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0032) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0033) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0034) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0035) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0036) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0037) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0038) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0039) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0040) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0041) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0042) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0043) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0044) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0045) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0046) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0047) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0048) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0049) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0050) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0051) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0052) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0053) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0054) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0055) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0056) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0057) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0058) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0059) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0060) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0061) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0062) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0063) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0064) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0065) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0066) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0067) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0068) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0069) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0070) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0071) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0072) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0073) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0074) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0075) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0076) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0077) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0078) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0079) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0080) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0081) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0082) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0083) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0084) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0085) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0086) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0087) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0088) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0089) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0090) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0091) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0092) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0093) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0094) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0095) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0096) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0097) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0098) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0099) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0100)) :
    (bandCRecDivG 7 3380195 1824768 f i prev P Q).1 = true := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact chunk_t37_s1_0000_ok _ h
  · exact chunk_t37_s1_0001_ok _ h
  · exact chunk_t37_s1_0002_ok _ h
  · exact chunk_t37_s1_0003_ok _ h
  · exact chunk_t37_s1_0004_ok _ h
  · exact chunk_t37_s1_0005_ok _ h
  · exact chunk_t37_s1_0006_ok _ h
  · exact chunk_t37_s1_0007_ok _ h
  · exact chunk_t37_s1_0008_ok _ h
  · exact chunk_t37_s1_0009_ok _ h
  · exact chunk_t37_s1_0010_ok _ h
  · exact chunk_t37_s1_0011_ok _ h
  · exact chunk_t37_s1_0012_ok _ h
  · exact chunk_t37_s1_0013_ok _ h
  · exact chunk_t37_s1_0014_ok _ h
  · exact chunk_t37_s1_0015_ok _ h
  · exact chunk_t37_s1_0016_ok _ h
  · exact chunk_t37_s1_0017_ok _ h
  · exact chunk_t37_s1_0018_ok _ h
  · exact chunk_t37_s1_0019_ok _ h
  · exact chunk_t37_s1_0020_ok _ h
  · exact chunk_t37_s1_0021_ok _ h
  · exact chunk_t37_s1_0022_ok _ h
  · exact chunk_t37_s1_0023_ok _ h
  · exact chunk_t37_s1_0024_ok _ h
  · exact chunk_t37_s1_0025_ok _ h
  · exact chunk_t37_s1_0026_ok _ h
  · exact chunk_t37_s1_0027_ok _ h
  · exact chunk_t37_s1_0028_ok _ h
  · exact chunk_t37_s1_0029_ok _ h
  · exact chunk_t37_s1_0030_ok _ h
  · exact chunk_t37_s1_0031_ok _ h
  · exact chunk_t37_s1_0032_ok _ h
  · exact chunk_t37_s1_0033_ok _ h
  · exact chunk_t37_s1_0034_ok _ h
  · exact chunk_t37_s1_0035_ok _ h
  · exact chunk_t37_s1_0036_ok _ h
  · exact chunk_t37_s1_0037_ok _ h
  · exact chunk_t37_s1_0038_ok _ h
  · exact chunk_t37_s1_0039_ok _ h
  · exact chunk_t37_s1_0040_ok _ h
  · exact chunk_t37_s1_0041_ok _ h
  · exact chunk_t37_s1_0042_ok _ h
  · exact chunk_t37_s1_0043_ok _ h
  · exact chunk_t37_s1_0044_ok _ h
  · exact chunk_t37_s1_0045_ok _ h
  · exact chunk_t37_s1_0046_ok _ h
  · exact chunk_t37_s1_0047_ok _ h
  · exact chunk_t37_s1_0048_ok _ h
  · exact chunk_t37_s1_0049_ok _ h
  · exact chunk_t37_s1_0050_ok _ h
  · exact chunk_t37_s1_0051_ok _ h
  · exact chunk_t37_s1_0052_ok _ h
  · exact chunk_t37_s1_0053_ok _ h
  · exact chunk_t37_s1_0054_ok _ h
  · exact chunk_t37_s1_0055_ok _ h
  · exact chunk_t37_s1_0056_ok _ h
  · exact chunk_t37_s1_0057_ok _ h
  · exact chunk_t37_s1_0058_ok _ h
  · exact chunk_t37_s1_0059_ok _ h
  · exact chunk_t37_s1_0060_ok _ h
  · exact chunk_t37_s1_0061_ok _ h
  · exact chunk_t37_s1_0062_ok _ h
  · exact chunk_t37_s1_0063_ok _ h
  · exact chunk_t37_s1_0064_ok _ h
  · exact chunk_t37_s1_0065_ok _ h
  · exact chunk_t37_s1_0066_ok _ h
  · exact chunk_t37_s1_0067_ok _ h
  · exact chunk_t37_s1_0068_ok _ h
  · exact chunk_t37_s1_0069_ok _ h
  · exact chunk_t37_s1_0070_ok _ h
  · exact chunk_t37_s1_0071_ok _ h
  · exact chunk_t37_s1_0072_ok _ h
  · exact chunk_t37_s1_0073_ok _ h
  · exact chunk_t37_s1_0074_ok _ h
  · exact chunk_t37_s1_0075_ok _ h
  · exact chunk_t37_s1_0076_ok _ h
  · exact chunk_t37_s1_0077_ok _ h
  · exact chunk_t37_s1_0078_ok _ h
  · exact chunk_t37_s1_0079_ok _ h
  · exact chunk_t37_s1_0080_ok _ h
  · exact chunk_t37_s1_0081_ok _ h
  · exact chunk_t37_s1_0082_ok _ h
  · exact chunk_t37_s1_0083_ok _ h
  · exact chunk_t37_s1_0084_ok _ h
  · exact chunk_t37_s1_0085_ok _ h
  · exact chunk_t37_s1_0086_ok _ h
  · exact chunk_t37_s1_0087_ok _ h
  · exact chunk_t37_s1_0088_ok _ h
  · exact chunk_t37_s1_0089_ok _ h
  · exact chunk_t37_s1_0090_ok _ h
  · exact chunk_t37_s1_0091_ok _ h
  · exact chunk_t37_s1_0092_ok _ h
  · exact chunk_t37_s1_0093_ok _ h
  · exact chunk_t37_s1_0094_ok _ h
  · exact chunk_t37_s1_0095_ok _ h
  · exact chunk_t37_s1_0096_ok _ h
  · exact chunk_t37_s1_0097_ok _ h
  · exact chunk_t37_s1_0098_ok _ h
  · exact chunk_t37_s1_0099_ok _ h
  · exact chunk_t37_s1_0100_ok _ h

theorem hcut_s1 (f i prev P Q : ℕ) (b : Bool) (h : cutSkel_s1 f i prev P Q = some b) :
    (bandCRecDiv 7 3380195 1824768 f i prev P Q).1 = b := by
  by_cases hb : ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0000) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0001) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0002) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0003) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0004) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0005) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0006) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0007) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0008) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0009) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0010) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0011) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0012) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0013) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0014) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0015) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0016) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0017) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0018) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0019) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0020) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0021) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0022) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0023) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0024) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0025) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0026) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0027) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0028) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0029) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0030) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0031) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0032) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0033) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0034) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0035) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0036) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0037) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0038) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0039) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0040) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0041) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0042) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0043) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0044) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0045) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0046) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0047) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0048) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0049) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0050) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0051) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0052) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0053) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0054) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0055) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0056) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0057) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0058) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0059) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0060) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0061) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0062) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0063) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0064) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0065) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0066) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0067) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0068) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0069) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0070) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0071) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0072) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0073) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0074) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0075) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0076) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0077) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0078) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0079) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0080) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0081) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0082) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0083) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0084) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0085) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0086) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0087) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0088) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0089) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0090) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0091) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0092) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0093) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0094) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0095) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0096) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0097) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0098) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0099) ∨ ((f, i, prev, P, Q) ∈ tab_chunk_t37_s1_0100)
  · have hc : cutSkel_s1 f i prev P Q = some true := by simp [cutSkel_s1, hb]
    rw [hc] at h
    simp only [Option.some.injEq] at h
    subst h
    rw [← bandCRecDivG_eq 7 3380195 1824768 f i prev P Q]
    exact route_s1 f i prev P Q hb
  · have hc : cutSkel_s1 f i prev P Q = none := by simp [cutSkel_s1, hb]
    rw [hc] at h
    cases h

theorem hrun_s1 : (bandCRecCut cutSkel_s1 7 3380195 1824768 6 0 39 1 1).1 = true := by
  native_decide

theorem elimDiv_s1_t37 : ¬ BandCSol 7 3380195 1824768 :=
  bandC_elimDiv_via_chunks 7 3380195 1824768 (by decide) (by decide) cutSkel_s1 hcut_s1 hrun_s1
