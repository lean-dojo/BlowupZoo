/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0024
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `288` to `295` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `288` to `295`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node0288` to `node0295`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0288_first`, `_second` to `node0295_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `288`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0288 : ℕ :=
  consChunk 288 0x800000000000000f4d8dfbc5800000000000002e0f20b8317fffffffffffffc488edd926 <|
  consChunk 288 0x7ffffffffffffff0761a590b8000000000000010b8f385b08000000000000006d69a09e4 <|
  consChunk 288 0x7ffffffffffffffd0f3547ff7ffffffffffffffe752bfe59800000000000000723819bcf <|
  consChunk 288 0x80000000000000048c7b950d7ffffffffffffff78a6c69a28000000000000008bb7c9e3f <|
  consChunk 288 0x7fffffffffffffffa2cc6c057ffffffffffffffbfb04815a8000000000000004436c2cda <|
  consChunk 288 0x8000000000000003ba9bfa2f7ffffffffffffffc944cbef78000000000000001cdf82c24 <|
  consChunk 288 0x7fffffffffffffffe24b00f87ffffffffffffff928071ec6800000000000000361ce1b99 <|
  consChunk 288 0x7fffffffffffffff55c00ad77fffffffffffffff7be3a6968000000000000004f70a726e <|
  consChunk 288 0x80000000024874f492d127618000000003fda4c004f728367fffffffffffffffad935cac <|
  consChunk 288 0x80000000008de662dbccefe0800000000037c683fec4fb4880000000003a176937b03945 <|
  consChunk 288 0x8000000000012855e5005ea48000000000104162aad06b6480000000006239840565f756 <|
  consChunk 288 0x800000000020ff71a726ba358000000000350fdddd0aa15f80000000001392890eb288e4 <|
  consChunk 288 0x800000000018b6059d94d320800000000005677cb6f859f880000000000e9bf0cc9b53e9 <|
  consChunk 288 0x8000000000066b1aadea2e7b80000000001faa47af9fe134800000000000fe3bc3ddc1f3 <|
  consChunk 288 0x80000000001c83713818719e80000000000f3323de9cd21980000000001310ebde1fc8b0 <|
  consChunk 288 0x800000000007a1043a03e38880000000000c9106642913d080000000000416fbedc1acd2 <|
  consChunk 288 0x80000000000000002272829c8000000000095a4ad1533d39800000000001fd6235582239 <|
  0x80000000000063b07fe0fa42800000000000640fc8f2f17980000000000000000276272a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `288` pass. -/
theorem node0288_first : firstCheck 288 node0288 = true := by
  cega

/-- The fields `13` to `24` of the node `288` pass. -/
theorem node0288_second : fieldsCheck 13 12 288 node0288 = true := by
  cega

/-- The stored value of the node `289`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0289 : ℕ :=
  consChunk 288 0x800000000000000ef4c6c76e800000000000002da6b439367fffffffffffffc4e9025b06 <|
  consChunk 288 0x7ffffffffffffff0a660ace38000000000000010b572c813800000000000000704e53a4d <|
  consChunk 288 0x7ffffffffffffffcd93c404c7ffffffffffffffe8f14c8698000000000000006e1872d3d <|
  consChunk 288 0x80000000000000046beef9c17ffffffffffffff7a45988258000000000000008c80b58a9 <|
  consChunk 288 0x7fffffffffffffffdddd8aa67ffffffffffffffc0433364e80000000000000040d0ca5cc <|
  consChunk 288 0x8000000000000003c82ac2ce7ffffffffffffffc7246858b8000000000000001cf6f62aa <|
  consChunk 288 0x7fffffffffffffffeae3443e7ffffffffffffff93b7188ef800000000000000367f28515 <|
  consChunk 288 0x7fffffffffffffff1974b5ce7fffffffffffffff91a3963b8000000000000004bca5249c <|
  consChunk 288 0x8000000002462d0540bf189e8000000003ffb660e07912aa7fffffffffffffff9b686a85 <|
  consChunk 288 0x80000000008f12980857428280000000003981f31773fc3980000000003831944245c8f7 <|
  consChunk 288 0x80000000000110250184b9cb80000000000f4cea2ed9cd84800000000060cf923320fcdd <|
  consChunk 288 0x8000000000205f74aa43556f800000000035dbcd5d7ec908800000000014c1202b4f2956 <|
  consChunk 288 0x8000000000189b15247e4204800000000005091356d3269580000000000e0356fd7e23c6 <|
  consChunk 288 0x800000000006baee45aa7cdb80000000002034faffdfff5f80000000000119c9f9e0a773 <|
  consChunk 288 0x80000000001c080a611baff980000000000f0ec89373c69780000000001350fbd6c978b3 <|
  consChunk 288 0x800000000007da55755d601a80000000000bb06cd2326d708000000000042b9d61a2db82 <|
  consChunk 288 0x8000000000000000228391db8000000000099eaa1b2149ae800000000002214fb20578c9 <|
  0x80000000000063f5ac680a4c800000000000645347c83c9f8000000000000000027953e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `289` pass. -/
theorem node0289_first : firstCheck 289 node0289 = true := by
  cega

/-- The fields `13` to `24` of the node `289` pass. -/
theorem node0289_second : fieldsCheck 13 12 289 node0289 = true := by
  cega

/-- The stored value of the node `290`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0290 : ℕ :=
  consChunk 288 0x800000000000000e9d8b30e5800000000000002d3e55bfcb7fffffffffffffc549e19c4f <|
  consChunk 288 0x7ffffffffffffff0d87289cf8000000000000010af673194800000000000000730c1f7c2 <|
  consChunk 288 0x7ffffffffffffffca44b34ec7ffffffffffffffea8f3eb9580000000000000069f2397ef <|
  consChunk 288 0x80000000000000044b09aa0f7ffffffffffffff7bf63c3fa8000000000000008d2fab768 <|
  consChunk 288 0x80000000000000001775443a7ffffffffffffffc0dc460508000000000000003d6f36d38 <|
  consChunk 288 0x8000000000000003d3a669727ffffffffffffffc520f6ebf8000000000000001d01ab2bf <|
  consChunk 288 0x7ffffffffffffffff3d3f52c7ffffffffffffff95146c64980000000000000036d42b971 <|
  consChunk 288 0x7ffffffffffffffede7e72237fffffffffffffffa7339bb780000000000000048151ee91 <|
  consChunk 288 0x800000000243e69e60ab42b4800000000401cd908c9d22027fffffffffffffff8a12163b <|
  consChunk 288 0x8000000000902f0ba128b57680000000003b40af24a968f580000000003655ba7cb38b6c <|
  consChunk 288 0x800000000000f9e90014a4b180000000000e631a22a5af9880000000005f5911c0fc997d <|
  consChunk 288 0x80000000001fb74de0cd12358000000000369cc2fcf537b0800000000015fb0641ef2be6 <|
  consChunk 288 0x80000000001880dbd31990a0800000000004b66a966e5a5180000000000d6add94b0b528 <|
  consChunk 288 0x8000000000070c4cb53dd98a800000000020bab663daee6480000000000141bd1d8d439b <|
  consChunk 288 0x80000000001b7bf68e2684b880000000000eeacb3feddca9800000000013868a6d66feaf <|
  consChunk 288 0x8000000000081a89ef37a89480000000000ad336916cfa578000000000044631171e69a3 <|
  consChunk 288 0x80000000000000002294d8cb800000000009e23f56645bca800000000002523162afab87 <|
  0x800000000000643bb332c32880000000000064979b3f48e98000000000000000027c7d38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `290` pass. -/
theorem node0290_first : firstCheck 290 node0290 = true := by
  cega

/-- The fields `13` to `24` of the node `290` pass. -/
theorem node0290_second : fieldsCheck 13 12 290 node0290 = true := by
  cega

/-- The stored value of the node `291`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0291 : ℕ :=
  consChunk 288 0x800000000000000e47e878c4800000000000002cd60f90217fffffffffffffc5ab8587a6 <|
  consChunk 288 0x7ffffffffffffff10c48aa778000000000000010a6cee04980000000000000075a268841 <|
  consChunk 288 0x7ffffffffffffffc706aac797ffffffffffffffec2c4f5dc80000000000000065c62a84f <|
  consChunk 288 0x800000000000000429d813227ffffffffffffff7db7db7208000000000000008dc4da453 <|
  consChunk 288 0x80000000000000004f82e8d97ffffffffffffffc17b681cd8000000000000003a134f3d9 <|
  consChunk 288 0x8000000000000003dd1214267ffffffffffffffc33ad69158000000000000001cff8121d <|
  consChunk 288 0x7ffffffffffffffffd0eea247ffffffffffffff9697376a8800000000000000371bd2817 <|
  consChunk 288 0x7ffffffffffffffea4f5d6917fffffffffffffffbc80bc2c8000000000000004452edc17 <|
  consChunk 288 0x8000000002419f36db637622800000000403e6fc2f1555d67fffffffffffffff799c64fd <|
  consChunk 288 0x8000000000913cd4e8e63dc080000000003d035b3b568423800000000034836b1f18f136 <|
  consChunk 288 0x800000000000e5ade2f68dc880000000000d8498b8593bda80000000005dd76d0327176a <|
  consChunk 288 0x80000000001f07176001d42580000000003751a98f6f58938000000000173f4c5f429ba9 <|
  consChunk 288 0x8000000000186756af4d6e4f8000000000046fd18db5385180000000000cd2c0f4e04299 <|
  consChunk 288 0x8000000000075ec53c8665f78000000000213b3d588565f8800000000001759f717a2880 <|
  consChunk 288 0x80000000001ae0251d5b0b6480000000000ec736c7088c01800000000013b15dfb982c61 <|
  consChunk 288 0x800000000008616d6f5ba768800000000009fa89e4269b8180000000000466f5ef0a8039 <|
  consChunk 288 0x800000000000000022a65b7e80000000000a2477095cf0238000000000028f82e357864f <|
  0x8000000000006482310d62c480000000000064dc601dc9c88000000000000000027fa319

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `291` pass. -/
theorem node0291_first : firstCheck 291 node0291 = true := by
  cega

/-- The fields `13` to `24` of the node `291` pass. -/
theorem node0291_second : fieldsCheck 13 12 291 node0291 = true := by
  cega

/-- The stored value of the node `292`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0292 : ℕ :=
  consChunk 288 0x800000000000000df3ae1d53800000000000002c6daaa8b57fffffffffffffc60e26e87b <|
  consChunk 288 0x7ffffffffffffff141b2393f80000000000000109bd6662c8000000000000007813de5a7 <|
  consChunk 288 0x7ffffffffffffffc3dc187357ffffffffffffffedc777a2580000000000000061972cc28 <|
  consChunk 288 0x8000000000000004085a9f5d7ffffffffffffff7f8ad8ccd8000000000000008e3edd5af <|
  consChunk 288 0x80000000000000008604f8167ffffffffffffffc220b51fc80000000000000036bd50216 <|
  consChunk 288 0x8000000000000003e47ab4307ffffffffffffffc171b406b8000000000000001cf093093 <|
  consChunk 288 0x80000000000000000683a03d7ffffffffffffff983d9246580000000000000037564434c <|
  consChunk 288 0x7ffffffffffffffe6cf86a0e7fffffffffffffffd175ad53800000000000000408625186 <|
  consChunk 288 0x80000000023f5330ec8e8db1800000000405fdc346e4d8817fffffffffffffff6a14a41c <|
  consChunk 288 0x8000000000923dde3ee9b95680000000003ecb57a4d890bf800000000032ba4bff321039 <|
  consChunk 288 0x800000000000d37e72eaf62c80000000000cb2077eee9b6f80000000005c4c8e2bb57130 <|
  consChunk 288 0x80000000001e4ec6ea952dda800000000037f914357802348000000000188ca8fc9b3f07 <|
  consChunk 288 0x8000000000184e818a2095d88000000000043596608d3d6780000000000c3b291907c88a <|
  consChunk 288 0x800000000007b1efc387c0b0800000000021b668e29c60ce800000000001b4fdaa75fd67 <|
  consChunk 288 0x80000000001a35afee5913cc80000000000ea41759bfaf06800000000013d1631145c67a <|
  consChunk 288 0x800000000008aebc78fc47fc80000000000927853d60eca88000000000048e24d0b82201 <|
  consChunk 288 0x800000000000000022b81e1580000000000a64b88872bff9800000000002d8a7846f0d41 <|
  0x80000000000064c8ac33d10180000000000065211c99091980000000000000000282c570

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `292` pass. -/
theorem node0292_first : firstCheck 292 node0292 = true := by
  cega

/-- The fields `13` to `24` of the node `292` pass. -/
theorem node0292_second : fieldsCheck 13 12 292 node0292 = true := by
  cega

/-- The stored value of the node `293`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0293 : ℕ :=
  consChunk 288 0x800000000000000da079b7c1800000000000002c04bb261c7fffffffffffffc672318331 <|
  consChunk 288 0x7ffffffffffffff1785d266f80000000000000108ecf9fe98000000000000007a65d7f1b <|
  consChunk 288 0x7ffffffffffffffc0c8e91097ffffffffffffffef5f18f6b8000000000000005d69df51a <|
  consChunk 288 0x8000000000000003e6885b5b7ffffffffffffff81708b7718000000000000008e9b14aba <|
  consChunk 288 0x8000000000000000bb0604d27ffffffffffffffc2cc75674800000000000000336ca4bf0 <|
  consChunk 288 0x8000000000000003e9f4f2117ffffffffffffffbfc4aaca78000000000000001cd52803f <|
  consChunk 288 0x8000000000000000102008437ffffffffffffff9a0507c6a8000000000000003783e0049 <|
  consChunk 288 0x7ffffffffffffffe36a787187fffffffffffffffe5fbba178000000000000003cb196750 <|
  consChunk 288 0x80000000023cfeaa8f2480198000000004080c89e00ec0897fffffffffffffff5b88b15a <|
  consChunk 288 0x800000000093346ae03da20b8000000000409a66f510f8f5800000000030fa3465e00ed6 <|
  consChunk 288 0x800000000000c36244bad15d80000000000bebee85c5f6dd80000000005aba852c7d53c2 <|
  consChunk 288 0x80000000001d8e4fa800fb31800000000038917677490e3f800000000019e19c7055dc49 <|
  consChunk 288 0x800000000018365706dcddad800000000004080c253e5e5480000000000ba438dae1b185 <|
  consChunk 288 0x800000000008056ae49ee06c8000000000222c1d24683f52800000000001ff66e4aec3e8 <|
  consChunk 288 0x8000000000197dc91b069d0c80000000000e8179f53fcf1f800000000013e69df0a8649a <|
  consChunk 288 0x80000000000902240c6fd2018000000000085b3862468185800000000004bbeea3066592 <|
  consChunk 288 0x800000000000000022ca24c280000000000aa26958d1cb8e8000000000032cebb686f884 <|
  0x800000000000650ea2de1f3580000000000065654ee26d2c80000000000000000285e429

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `293` pass. -/
theorem node0293_first : firstCheck 293 node0293 = true := by
  cega

/-- The fields `13` to `24` of the node `293` pass. -/
theorem node0293_second : fieldsCheck 13 12 293 node0293 = true := by
  cega

/-- The stored value of the node `294`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0294 : ℕ :=
  consChunk 288 0x800000000000000d4dcdb769800000000000002b9ab82d777fffffffffffffc6d82d12b4 <|
  consChunk 288 0x7ffffffffffffff1afe5aee48000000000000010802079438000000000000007c9f1c1ae <|
  consChunk 288 0x7ffffffffffffffbdd1cca607fffffffffffffff0f1462f88000000000000005943c7d2e <|
  consChunk 288 0x8000000000000003c453aafa7ffffffffffffff836ac3e978000000000000008ed643172 <|
  consChunk 288 0x8000000000000000ee971fb57ffffffffffffffc37f0dba180000000000000030204d264 <|
  consChunk 288 0x8000000000000003ed99a5397ffffffffffffffbe32832788000000000000001cad9be7a <|
  consChunk 288 0x800000000000000019d1a1797ffffffffffffff9bead3f4e80000000000000037a52990e <|
  consChunk 288 0x7ffffffffffffffe022624887ffffffffffffffff9fc0e1a80000000000000038d84cd47 <|
  consChunk 288 0x80000000023a9e5b058856f080000000040a0ea573d8232e7fffffffffffffff4e05ef12 <|
  consChunk 288 0x8000000000942289a40e9a34800000000042723b493f03af80000000002f4339b06a3afa <|
  consChunk 288 0x800000000000b55cab60285e80000000000b32af29c88a0580000000005923281766e8d0 <|
  consChunk 288 0x80000000001cc5c4aef1ddb380000000003919656d68106b80000000001b3ca2a572b6cd <|
  consChunk 288 0x8000000000181ed0c69717ab800000000003e78b5204b77780000000000b0e1d6981c5c5 <|
  consChunk 288 0x80000000000858d85051e39b8000000000229c3cc3d62a42800000000002546836e056bd <|
  consChunk 288 0x800000000018b9a7ebea5f8980000000000e5f6baf2c0e33800000000013f119caa658c8 <|
  consChunk 288 0x8000000000095b429f1d0bda800000000007969ecd2c3ea4800000000004f07b19f9f8c8 <|
  consChunk 288 0x800000000000000022dc73cb80000000000adcf1745eda1b8000000000038b87ace064ca <|
  0x8000000000006553ac59085a80000000000065a88e40015c80000000000000000288ff30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `294` pass. -/
theorem node0294_first : firstCheck 294 node0294 = true := by
  cega

/-- The fields `13` to `24` of the node `294` pass. -/
theorem node0294_second : fieldsCheck 13 12 294 node0294 = true := by
  cega

/-- The stored value of the node `295`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0295 : ℕ :=
  consChunk 288 0x800000000000000cfb2e13c0800000000000002b2f1a349d7fffffffffffffc740a022c3 <|
  consChunk 288 0x7ffffffffffffff1e7e9bade8000000000000010702d56208000000000000007ec659b02 <|
  consChunk 288 0x7ffffffffffffffbafb4ed3f7fffffffffffffff27c1e1d0800000000000000552a4dff7 <|
  consChunk 288 0x8000000000000003a1b00a2c7ffffffffffffff857b34d9b8000000000000008eed513f4 <|
  consChunk 288 0x800000000000000120c8fd5f7ffffffffffffffc438e85508000000000000002cd75b13c <|
  consChunk 288 0x8000000000000003ef8199277ffffffffffffffbcb9fffdb8000000000000001c7a44e1a <|
  consChunk 288 0x80000000000000002386a7c97ffffffffffffff9dec314de80000000000000037baad518 <|
  consChunk 288 0x7ffffffffffffffdcf95fbe480000000000000000d6123ef80000000000000034fd4ddd5 <|
  consChunk 288 0x800000000238304e762c621480000000040c0123ce4e42067fffffffffffffff41981bf7 <|
  consChunk 288 0x80000000009509950f35222580000000004454065d0d1a6680000000002d95aca248140f <|
  consChunk 288 0x800000000000a96ce1c7f48580000000000a8682081f52be80000000005787c40e36d711 <|
  consChunk 288 0x80000000001bf574abee673f8000000000398fd3a7deabad80000000001c9c67729c893f <|
  consChunk 288 0x80000000001807e7af3cfbb9800000000003d46cab49c52880000000000a791a7a2bdb6f <|
  consChunk 288 0x800000000008abd89798b381800000000023069d09d79255800000000002b385434624a2 <|
  consChunk 288 0x800000000017ea7933a4da8d80000000000e3df8f873bc0b800000000013f0d9c7970ff3 <|
  consChunk 288 0x800000000009b9aa229dcfee800000000006da9c535aa0b68000000000052be88b97b42e <|
  consChunk 288 0x800000000000000022ef0f8b80000000000b13bfb0c2f43e800000000003f3a2e81f2cf2 <|
  0x80000000000065978fbb595680000000000065eaa1c1f15b8000000000000000028c166e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `295` pass. -/
theorem node0295_first : firstCheck 295 node0295 = true := by
  cega

/-- The fields `13` to `24` of the node `295` pass. -/
theorem node0295_second : fieldsCheck 13 12 295 node0295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
