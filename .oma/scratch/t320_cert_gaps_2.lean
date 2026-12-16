-- t320 cert batch: gap-freeness Lgap_174..260 (getD-form decide, idx range [174,260)).

import Mathlib

def L : List ℕ := [1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_174 : ∀ m ∈ Finset.Ico (L.getD 174 0 + 1) (L.getD 175 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_175 : ∀ m ∈ Finset.Ico (L.getD 175 0 + 1) (L.getD 176 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_176 : ∀ m ∈ Finset.Ico (L.getD 176 0 + 1) (L.getD 177 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_177 : ∀ m ∈ Finset.Ico (L.getD 177 0 + 1) (L.getD 178 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_178 : ∀ m ∈ Finset.Ico (L.getD 178 0 + 1) (L.getD 179 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_179 : ∀ m ∈ Finset.Ico (L.getD 179 0 + 1) (L.getD 180 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_180 : ∀ m ∈ Finset.Ico (L.getD 180 0 + 1) (L.getD 181 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_181 : ∀ m ∈ Finset.Ico (L.getD 181 0 + 1) (L.getD 182 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_182 : ∀ m ∈ Finset.Ico (L.getD 182 0 + 1) (L.getD 183 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_183 : ∀ m ∈ Finset.Ico (L.getD 183 0 + 1) (L.getD 184 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_184 : ∀ m ∈ Finset.Ico (L.getD 184 0 + 1) (L.getD 185 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_185 : ∀ m ∈ Finset.Ico (L.getD 185 0 + 1) (L.getD 186 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_186 : ∀ m ∈ Finset.Ico (L.getD 186 0 + 1) (L.getD 187 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_187 : ∀ m ∈ Finset.Ico (L.getD 187 0 + 1) (L.getD 188 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_188 : ∀ m ∈ Finset.Ico (L.getD 188 0 + 1) (L.getD 189 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_189 : ∀ m ∈ Finset.Ico (L.getD 189 0 + 1) (L.getD 190 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_190 : ∀ m ∈ Finset.Ico (L.getD 190 0 + 1) (L.getD 191 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_191 : ∀ m ∈ Finset.Ico (L.getD 191 0 + 1) (L.getD 192 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_192 : ∀ m ∈ Finset.Ico (L.getD 192 0 + 1) (L.getD 193 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_193 : ∀ m ∈ Finset.Ico (L.getD 193 0 + 1) (L.getD 194 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_194 : ∀ m ∈ Finset.Ico (L.getD 194 0 + 1) (L.getD 195 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_195 : ∀ m ∈ Finset.Ico (L.getD 195 0 + 1) (L.getD 196 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_196 : ∀ m ∈ Finset.Ico (L.getD 196 0 + 1) (L.getD 197 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_197 : ∀ m ∈ Finset.Ico (L.getD 197 0 + 1) (L.getD 198 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_198 : ∀ m ∈ Finset.Ico (L.getD 198 0 + 1) (L.getD 199 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_199 : ∀ m ∈ Finset.Ico (L.getD 199 0 + 1) (L.getD 200 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_200 : ∀ m ∈ Finset.Ico (L.getD 200 0 + 1) (L.getD 201 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_201 : ∀ m ∈ Finset.Ico (L.getD 201 0 + 1) (L.getD 202 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_202 : ∀ m ∈ Finset.Ico (L.getD 202 0 + 1) (L.getD 203 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_203 : ∀ m ∈ Finset.Ico (L.getD 203 0 + 1) (L.getD 204 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_204 : ∀ m ∈ Finset.Ico (L.getD 204 0 + 1) (L.getD 205 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_205 : ∀ m ∈ Finset.Ico (L.getD 205 0 + 1) (L.getD 206 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_206 : ∀ m ∈ Finset.Ico (L.getD 206 0 + 1) (L.getD 207 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_207 : ∀ m ∈ Finset.Ico (L.getD 207 0 + 1) (L.getD 208 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_208 : ∀ m ∈ Finset.Ico (L.getD 208 0 + 1) (L.getD 209 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_209 : ∀ m ∈ Finset.Ico (L.getD 209 0 + 1) (L.getD 210 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_210 : ∀ m ∈ Finset.Ico (L.getD 210 0 + 1) (L.getD 211 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_211 : ∀ m ∈ Finset.Ico (L.getD 211 0 + 1) (L.getD 212 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_212 : ∀ m ∈ Finset.Ico (L.getD 212 0 + 1) (L.getD 213 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_213 : ∀ m ∈ Finset.Ico (L.getD 213 0 + 1) (L.getD 214 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_214 : ∀ m ∈ Finset.Ico (L.getD 214 0 + 1) (L.getD 215 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_215 : ∀ m ∈ Finset.Ico (L.getD 215 0 + 1) (L.getD 216 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_216 : ∀ m ∈ Finset.Ico (L.getD 216 0 + 1) (L.getD 217 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_217 : ∀ m ∈ Finset.Ico (L.getD 217 0 + 1) (L.getD 218 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_218 : ∀ m ∈ Finset.Ico (L.getD 218 0 + 1) (L.getD 219 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_219 : ∀ m ∈ Finset.Ico (L.getD 219 0 + 1) (L.getD 220 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_220 : ∀ m ∈ Finset.Ico (L.getD 220 0 + 1) (L.getD 221 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_221 : ∀ m ∈ Finset.Ico (L.getD 221 0 + 1) (L.getD 222 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_222 : ∀ m ∈ Finset.Ico (L.getD 222 0 + 1) (L.getD 223 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_223 : ∀ m ∈ Finset.Ico (L.getD 223 0 + 1) (L.getD 224 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_224 : ∀ m ∈ Finset.Ico (L.getD 224 0 + 1) (L.getD 225 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_225 : ∀ m ∈ Finset.Ico (L.getD 225 0 + 1) (L.getD 226 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_226 : ∀ m ∈ Finset.Ico (L.getD 226 0 + 1) (L.getD 227 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_227 : ∀ m ∈ Finset.Ico (L.getD 227 0 + 1) (L.getD 228 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_228 : ∀ m ∈ Finset.Ico (L.getD 228 0 + 1) (L.getD 229 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_229 : ∀ m ∈ Finset.Ico (L.getD 229 0 + 1) (L.getD 230 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_230 : ∀ m ∈ Finset.Ico (L.getD 230 0 + 1) (L.getD 231 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_231 : ∀ m ∈ Finset.Ico (L.getD 231 0 + 1) (L.getD 232 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_232 : ∀ m ∈ Finset.Ico (L.getD 232 0 + 1) (L.getD 233 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_233 : ∀ m ∈ Finset.Ico (L.getD 233 0 + 1) (L.getD 234 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_234 : ∀ m ∈ Finset.Ico (L.getD 234 0 + 1) (L.getD 235 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_235 : ∀ m ∈ Finset.Ico (L.getD 235 0 + 1) (L.getD 236 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_236 : ∀ m ∈ Finset.Ico (L.getD 236 0 + 1) (L.getD 237 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_237 : ∀ m ∈ Finset.Ico (L.getD 237 0 + 1) (L.getD 238 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_238 : ∀ m ∈ Finset.Ico (L.getD 238 0 + 1) (L.getD 239 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_239 : ∀ m ∈ Finset.Ico (L.getD 239 0 + 1) (L.getD 240 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_240 : ∀ m ∈ Finset.Ico (L.getD 240 0 + 1) (L.getD 241 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_241 : ∀ m ∈ Finset.Ico (L.getD 241 0 + 1) (L.getD 242 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_242 : ∀ m ∈ Finset.Ico (L.getD 242 0 + 1) (L.getD 243 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_243 : ∀ m ∈ Finset.Ico (L.getD 243 0 + 1) (L.getD 244 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_244 : ∀ m ∈ Finset.Ico (L.getD 244 0 + 1) (L.getD 245 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_245 : ∀ m ∈ Finset.Ico (L.getD 245 0 + 1) (L.getD 246 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_246 : ∀ m ∈ Finset.Ico (L.getD 246 0 + 1) (L.getD 247 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_247 : ∀ m ∈ Finset.Ico (L.getD 247 0 + 1) (L.getD 248 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_248 : ∀ m ∈ Finset.Ico (L.getD 248 0 + 1) (L.getD 249 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_249 : ∀ m ∈ Finset.Ico (L.getD 249 0 + 1) (L.getD 250 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_250 : ∀ m ∈ Finset.Ico (L.getD 250 0 + 1) (L.getD 251 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_251 : ∀ m ∈ Finset.Ico (L.getD 251 0 + 1) (L.getD 252 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_252 : ∀ m ∈ Finset.Ico (L.getD 252 0 + 1) (L.getD 253 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_253 : ∀ m ∈ Finset.Ico (L.getD 253 0 + 1) (L.getD 254 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_254 : ∀ m ∈ Finset.Ico (L.getD 254 0 + 1) (L.getD 255 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_255 : ∀ m ∈ Finset.Ico (L.getD 255 0 + 1) (L.getD 256 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_256 : ∀ m ∈ Finset.Ico (L.getD 256 0 + 1) (L.getD 257 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_257 : ∀ m ∈ Finset.Ico (L.getD 257 0 + 1) (L.getD 258 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_258 : ∀ m ∈ Finset.Ico (L.getD 258 0 + 1) (L.getD 259 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_259 : ∀ m ∈ Finset.Ico (L.getD 259 0 + 1) (L.getD 260 0), ¬ Nat.Prime m := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem Lgap_260 : ∀ m ∈ Finset.Ico (L.getD 260 0 + 1) (L.getD 261 0), ¬ Nat.Prime m := by decide
