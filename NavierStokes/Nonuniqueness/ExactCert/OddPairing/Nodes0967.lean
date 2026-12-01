/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0955
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7736` to `7743` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7736` to `7743`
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

* `node7736` to `node7743`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7736_first`, `_second` to `node7743_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7736`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7736 : ℕ :=
  consChunk 288 0x800000000000007b9c7daefc800000000000007cb11638497fffffffffffff8fad074209 <|
  consChunk 288 0x800000000000005d76843df67fffffffffffff94009ef3607fffffffffffff8b59da2391 <|
  consChunk 288 0x7fffffffffffffd041d59623800000000000001748ba0f217fffffffffffffbbe4a15cc2 <|
  consChunk 288 0x800000000000000b224ae5e37fffffffffffffe9f309b9e2800000000000001f49da100d <|
  consChunk 288 0x7fffffffffffffec21d071107fffffffffffffedef29763a8000000000000013964a6f13 <|
  consChunk 288 0x7ffffffffffffff711f3836e800000000000001408c34dbc80000000000000018c30c620 <|
  consChunk 288 0x7ffffffffffffffdd7f32708800000000000000e002e72d57ffffffffffffff4b600d697 <|
  consChunk 288 0x7ffffffffffffffb0a2bfebc7fffffffffffffff135f9b4d7ffffffffffffff4f7cb19df <|
  consChunk 288 0x80000004d1bde4243f86633280000004c0dd0195923288e98000000000000000b2859598 <|
  consChunk 288 0x8000000184fdd239c7290bf2800000026776d0d39ed84e4a80000003e34e9f0af0ce1754 <|
  consChunk 288 0x800000000e1467793994f68380000000829593734a5265c080000000f4932b5c8ed4050c <|
  consChunk 288 0x80000000183111082d06c74b800000002cc762bf5624ba5c800000004ecba97f84230c7c <|
  consChunk 288 0x80000000061152efc4d02399800000000ee6f07c926a42848000000007da55b9d58d3653 <|
  consChunk 288 0x800000000c85b9dd1fd16b598000000000815dd9b186d698800000000d72235b3cc59e2b <|
  consChunk 288 0x8000000004c603dd560ae349800000000674c0114bf120a18000000001925dd847b786c2 <|
  consChunk 288 0x800000000023372d0000b97d8000000004f6a95e7fc9144e800000000071cb860274bff5 <|
  consChunk 288 0x80000000000000002301fc7980000000000e81b1b5c19d66800000000238f8e7b8a0fac9 <|
  0x8000000000089c002e5034718000000000089b863c2c11218000000000000000029aa520

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7736` pass. -/
theorem node7736_first : firstCheck 7736 node7736 = true := by
  cega

/-- The fields `13` to `24` of the node `7736` pass. -/
theorem node7736_second : fieldsCheck 13 12 7736 node7736 = true := by
  cega

/-- The stored value of the node `7737`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7737 : ℕ :=
  consChunk 288 0x8000000000000078387de6c18000000000000078ef631f5b7fffffffffffff936dc31936 <|
  consChunk 288 0x800000000000005c28df82167fffffffffffff95e1b72e3e7fffffffffffff8debff3235 <|
  consChunk 288 0x7fffffffffffffd0e4d7bd438000000000000017035e8ed67fffffffffffffbcb73c8234 <|
  consChunk 288 0x800000000000000ad1dad9e67fffffffffffffea7ae28f11800000000000001eb79c14e3 <|
  consChunk 288 0x7fffffffffffffec88a6e7c37fffffffffffffee2f8510d780000000000000131a7034e0 <|
  consChunk 288 0x7ffffffffffffff72a1bfbe58000000000000013bb99410080000000000000018a75ec27 <|
  consChunk 288 0x7ffffffffffffffde94be8ba800000000000000de840bfcd7ffffffffffffff4dc401c5d <|
  consChunk 288 0x7ffffffffffffffb211da8607fffffffffffffff1edbd8f47ffffffffffffff508d4f6b5 <|
  consChunk 288 0x80000004cbc713fc74bf1e5b80000004ba4e7edaae877df68000000000000000af5992db <|
  consChunk 288 0x80000001847578a3f403b1fe8000000265cbbee56d4d680780000003df6573b79a983cf1 <|
  consChunk 288 0x800000000e16738335c80fb58000000082a504e59049367a80000000f488f6099d0c2ca5 <|
  consChunk 288 0x80000000181bd5495b79ac3f800000002cb41f000b950bab800000004ec7c6c14f88ec34 <|
  consChunk 288 0x800000000606e457de7a7b50800000000ed5801ad42b6d848000000007d25d988e95efdb <|
  consChunk 288 0x800000000c7d760dfc2aa37b80000000007ff88e02be6801800000000d642d444c95860b <|
  consChunk 288 0x8000000004ca0b9fb8a394cc800000000675780d2920c32c80000000019356eed53341bc <|
  consChunk 288 0x800000000023d5c9f7a98b2c8000000004fdd6e8d6eef882800000000072efc0db5b44dc <|
  consChunk 288 0x800000000000000022ef0f8b80000000000eae9ff596613680000000023becc9464ab777 <|
  0x800000000008945dfed73b1d80000000000893e3c254f91a8000000000000000029a5770

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7737` pass. -/
theorem node7737_first : firstCheck 7737 node7737 = true := by
  cega

/-- The fields `13` to `24` of the node `7737` pass. -/
theorem node7737_second : fieldsCheck 13 12 7737 node7737 = true := by
  cega

/-- The stored value of the node `7738`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7738 : ℕ :=
  consChunk 288 0x8000000000000074cfb2323480000000000000752aae495b7fffffffffffff972fbaa2fe <|
  consChunk 288 0x800000000000005ad5bb07d37fffffffffffff97c94271397fffffffffffff90844a9db4 <|
  consChunk 288 0x7fffffffffffffd18929acd28000000000000016bcfe9c5e7fffffffffffffbd8d3205b7 <|
  consChunk 288 0x800000000000000a810e443e7fffffffffffffeb030d529c800000000000001e25220703 <|
  consChunk 288 0x7fffffffffffffecf154527d7fffffffffffffee707e532280000000000000129d561db7 <|
  consChunk 288 0x7ffffffffffffff743914bcf80000000000000136cb4a78d80000000000000018937ff79 <|
  consChunk 288 0x7ffffffffffffffdfaff3431800000000000000dcf278ae77ffffffffffffff5034de9f4 <|
  consChunk 288 0x7ffffffffffffffb371c8b657fffffffffffffff2af865347ffffffffffffff519f74239 <|
  consChunk 288 0x80000004c5c41755463c1e6880000004b3b6816bfae3c9718000000000000000ab9cc96a <|
  consChunk 288 0x8000000183e68a09e3470e2980000002641738ec4b422abc80000003db6fc54c15d939dc <|
  consChunk 288 0x800000000e1863de2c74fc628000000082b31ece10e406b380000000f47af457ce3462d0 <|
  consChunk 288 0x800000001806a41eb4c53a8d800000002ca0f0d6e291f804800000004ec3aa1829601e01 <|
  consChunk 288 0x8000000005fc6b719a454608800000000ec3e1a892c734408000000007ca633139b93868 <|
  consChunk 288 0x800000000c74bb75ddcfe87580000000007e9253dd72a50a800000000d55cfcf4b2de56d <|
  consChunk 288 0x8000000004cdf587442c14b1800000000675ef733b8f058a8000000001943730646618e8 <|
  consChunk 288 0x8000000000247692e17ab80b80000000050508dd8d81fd6c80000000007410e2a0146ce0 <|
  consChunk 288 0x800000000000000022dc73cb80000000000edc7808cb1e0080000000023ef2de35c71421 <|
  0x8000000000088cae2f14371d8000000000088c33a7904d918000000000000000029a008b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7738` pass. -/
theorem node7738_first : firstCheck 7738 node7738 = true := by
  cega

/-- The fields `13` to `24` of the node `7738` pass. -/
theorem node7738_second : fieldsCheck 13 12 7738 node7738 = true := by
  cega

/-- The stored value of the node `7739`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7739 : ℕ :=
  consChunk 288 0x800000000000007162d7bc03800000000000007163bc374d7fffffffffffff9af2362308 <|
  consChunk 288 0x80000000000000597d79f7d27fffffffffffff99b6c124d97fffffffffffff93221e8c55 <|
  consChunk 288 0x7fffffffffffffd22e8c10c6800000000000001675b2d9407fffffffffffffbe6639b624 <|
  consChunk 288 0x800000000000000a300a92d37fffffffffffffeb8b506de2800000000000001d92a9bfbd <|
  consChunk 288 0x7fffffffffffffed5bae6e4a7fffffffffffffeeb20ad13a80000000000000121f30dbc1 <|
  consChunk 288 0x7ffffffffffffff75e467ecf80000000000000131c2eaeb18000000000000001887088b9 <|
  consChunk 288 0x7ffffffffffffffe0d0a7b66800000000000000db4ea49f67ffffffffffffff52b1ff712 <|
  consChunk 288 0x7ffffffffffffffb4c1e72657fffffffffffffff37b7150d7ffffffffffffff52b2db39a <|
  consChunk 288 0x80000004bfb565bbdb6a54a780000004ad1579ef7c2278228000000000000000a74677b3 <|
  consChunk 288 0x8000000183512b09ccdd41f68000000262597c8b881f6d4780000003d76df6f6371ac279 <|
  consChunk 288 0x800000000e1a39bcc03186788000000082bfeb8108ad815080000000f4693a6f31075171 <|
  consChunk 288 0x8000000017f1833cb4460dc0800000002c8ddf17ee3b61d5800000004ebf5bd0c033826e <|
  consChunk 288 0x8000000005f1e8e089d4fe7a800000000eb21b8f958a8dc78000000007c26909d5fbec4f <|
  consChunk 288 0x800000000c6b8c1e25d2e25a80000000007d2b38a133a9e5800000000d47105a51618891 <|
  consChunk 288 0x8000000004d1c00c60a9372b80000000067626257df07372800000000194fe7767fe552c <|
  consChunk 288 0x80000000002519a6add8bf2980000000050c3e7f3b34eebd8000000000752ec75a27e7cb <|
  consChunk 288 0x800000000000000022ca24c280000000000f0b49cf45d7928000000002420b4c77727f4a <|
  0x80000000000884f0dd8a3b1480000000000884760a6b065a80000000000000000299a08a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7739` pass. -/
theorem node7739_first : firstCheck 7739 node7739 = true := by
  cega

/-- The fields `13` to `24` of the node `7739` pass. -/
theorem node7739_second : fieldsCheck 13 12 7739 node7739 = true := by
  cega

/-- The stored value of the node `7740`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7740 : ℕ :=
  consChunk 288 0x800000000000006df2c6459a800000000000006d9b6d30257fffffffffffff9eb46335b9 <|
  consChunk 288 0x80000000000000582092471c7fffffffffffff9ba99ef2bc7fffffffffffff95c4c6099b <|
  consChunk 288 0x7fffffffffffffd2d4b1fa7f80000000000000162d9955027fffffffffffffbf41fbb34d <|
  consChunk 288 0x8000000000000009defab8517fffffffffffffec13697a0c800000000000001d007c55f7 <|
  consChunk 288 0x7fffffffffffffedc783bfac7fffffffffffffeef41f02608000000000000011a03cf218 <|
  consChunk 288 0x7ffffffffffffff77a29cb248000000000000012ca25945680000000000000018816ea55 <|
  consChunk 288 0x7ffffffffffffffe1f6c56d6800000000000000d99956b7f7ffffffffffffff553aa78c9 <|
  consChunk 288 0x7ffffffffffffffb601780557fffffffffffffff451abcc37ffffffffffffff53c70c7ed <|
  consChunk 288 0x80000004b99b81bd2b5d836b80000004a66be3134df2f4a68000000000000000a24d2edd <|
  consChunk 288 0x8000000182b5851d7034cd5c800000026092ce87902622c780000003d36075f74e63c59c <|
  consChunk 288 0x800000000e1bf66797feeb468000000082cb763fa721b13280000000f453df4813267fe9 <|
  consChunk 288 0x8000000017dc784bfe1f7a5f800000002c7af05ee231bb13800000004ebae4396cdb08bf <|
  consChunk 288 0x8000000005e75d5e7bb528dc800000000ea0347779f5ad348000000007ba719edfe5cfed <|
  consChunk 288 0x800000000c61ea68eeb5a9eb80000000007bc35e44e994e8800000000d37f4abff2ad650 <|
  consChunk 288 0x8000000004d569cbfdf5b7638000000006761c236ade7d93800000000195acd6d6f75419 <|
  consChunk 288 0x800000000025bf3046a00b86800000000513770116108d1d8000000000764958af4c280c <|
  consChunk 288 0x800000000000000022b81e1580000000000f3b2daf9b8872800000000245364633b4f502 <|
  0x8000000000087de74760acde8000000000087d5d0b6b3b2d800000000000000002993788

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7740` pass. -/
theorem node7740_first : firstCheck 7740 node7740 = true := by
  cega

/-- The fields `13` to `24` of the node `7740` pass. -/
theorem node7740_second : fieldsCheck 13 12 7740 node7740 = true := by
  cega

/-- The stored value of the node `7741`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7741 : ℕ :=
  consChunk 288 0x800000000000006a8050dc438000000000000069d29c461e7fffffffffffffa2757482df <|
  consChunk 288 0x8000000000000056bf77780c7fffffffffffff9da14a686b7fffffffffffff986b8fcc61 <|
  consChunk 288 0x7fffffffffffffd37b50cfe78000000000000015e4cf57147fffffffffffffc020224d37 <|
  consChunk 288 0x80000000000000098e08c3577fffffffffffffec9b17bade800000000000001c6ee0ab21 <|
  consChunk 288 0x7fffffffffffffee34a332fd7fffffffffffffef36afc022800000000000001120b5fe31 <|
  consChunk 288 0x7ffffffffffffff797294858800000000000001276b754db800000000000000188224bf3 <|
  consChunk 288 0x7ffffffffffffffe32233014800000000000000d7d3518737ffffffffffffff57ce1eaed <|
  consChunk 288 0x7ffffffffffffffb72fd2f3d7fffffffffffffff532598487ffffffffffffff54db9e791 <|
  consChunk 288 0x80000004b376e3fa64ab4cba800000049fba2e6fb73b82d080000000000000009ca825cc <|
  consChunk 288 0x800000018213bcfd761f8e91800000025ec36d58e3c9480980000003cf47a6c354ee23e1 <|
  consChunk 288 0x800000000e1d9ad17f7f59c78000000082d5c777368b164080000000f43af603a8cb7686 <|
  consChunk 288 0x8000000017c787f9a860038b800000002c68299f062b4a49800000004eb6494f10ba8a9e <|
  consChunk 288 0x8000000005dcc9a5c67a0d71800000000e8e327bbee350e28000000007b27f0bed823a79 <|
  consChunk 288 0x800000000c57d8a51efe1e1e80000000007a5af817c6d312800000000d288242384ea98f <|
  consChunk 288 0x8000000004d8f149be93a7bb800000000675d173f26d48a4800000000196426a4e735e43 <|
  consChunk 288 0x800000000026676764b1543580000000051ab162f97fe626800000000077608d34803a97 <|
  consChunk 288 0x800000000000000022a65b7e80000000000f6c47d5d1196980000000024873f6e29213d2 <|
  0x80000000000876fd4722e8ae8000000000087672b512633280000000000000000298c59f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7741` pass. -/
theorem node7741_first : firstCheck 7741 node7741 = true := by
  cega

/-- The fields `13` to `24` of the node `7741` pass. -/
theorem node7741_second : fieldsCheck 13 12 7741 node7741 = true := by
  cega

/-- The stored value of the node `7742`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7742 : ℕ :=
  consChunk 288 0x80000000000000670c278537800000000000006609ff655c7fffffffffffffa634c071a8 <|
  consChunk 288 0x80000000000000555a85f7b77fffffffffffff9f9d4be8177fffffffffffff9b15e82de9 <|
  consChunk 288 0x7fffffffffffffd4222fcb1b80000000000000159b6b53b47fffffffffffffc1006b631b <|
  consChunk 288 0x80000000000000093d579e7e7fffffffffffffed22265413800000000000001bde0e52d5 <|
  consChunk 288 0x7fffffffffffffeea2e38b667fffffffffffffef79b3b2118000000000000010a0ce38c8 <|
  consChunk 288 0x7ffffffffffffff7b5378cfb800000000000001221fc80f88000000000000001888b8184 <|
  consChunk 288 0x7ffffffffffffffe452bec45800000000000000d5fd017da7ffffffffffffff5a6bcc3b1 <|
  consChunk 288 0x7ffffffffffffffb84c9337a7fffffffffffffff61d7b6917ffffffffffffff55f0769d7 <|
  consChunk 288 0x80000004ad47e876e66a9d9c800000049900b36e1412deb4800000000000000096508967 <|
  consChunk 288 0x80000001816bea125179b94d800000025ceb852b867d5ae580000003cb23d41ecd2c7fa5 <|
  consChunk 288 0x800000000e1f273cf7c9f0cf8000000082dee194753e011c80000000f41e8815ab9a440a <|
  consChunk 288 0x8000000017b2b53e5d899792800000002c558d0f76ccb90f800000004eb18ce52568f56f <|
  consChunk 288 0x8000000005d22e5b4057aeec800000000e7c1a8151dafdf68000000007aa92c962666524 <|
  consChunk 288 0x800000000c4d58abae397577800000000078f2444382dbf1800000000d18bdb5e965081e <|
  consChunk 288 0x8000000004dc54b48601918c800000000675460f559b8ae2800000000196bf26b63be028 <|
  consChunk 288 0x800000000027128d8e712f52800000000521ec525f7148668000000000787463cf0acaeb <|
  consChunk 288 0x80000000000000002294d8cb80000000000f9ec993ae16b480000000024bc47371fb70de <|
  0x8000000000087002fb3d876f8000000000086f7812861493800000000000000002984aea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7742` pass. -/
theorem node7742_first : firstCheck 7742 node7742 = true := by
  cega

/-- The fields `13` to `24` of the node `7742` pass. -/
theorem node7742_second : fieldsCheck 13 12 7742 node7742 = true := by
  cega

/-- The stored value of the node `7743`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7743 : ℕ :=
  consChunk 288 0x800000000000006396c087818000000000000062420f6d097fffffffffffffa9f1d8225b <|
  consChunk 288 0x8000000000000053f1f3a0457fffffffffffffa19d56de457fffffffffffff9dc36c9fa0 <|
  consChunk 288 0x7fffffffffffffd4c933a1ba8000000000000015517860207fffffffffffffc1e2b57089 <|
  consChunk 288 0x8000000000000008ecfe58947fffffffffffffeda873fb16800000000000001b4e23b670 <|
  consChunk 288 0x7fffffffffffffef1228fec67fffffffffffffefbd2456da800000000000001020a80b81 <|
  consChunk 288 0x7ffffffffffffff7d44f2e558000000000000011cc045de68000000000000001894e823e <|
  consChunk 288 0x7ffffffffffffffe5880e3d2800000000000000d4163f6347ffffffffffffff5d134b2c5 <|
  consChunk 288 0x7ffffffffffffffb957ba11a7fffffffffffffff712dc2837ffffffffffffff5705f9360 <|
  consChunk 288 0x80000004a70ec233bb3d27b080000004923fa3ef52b7a23380000000000000008f427fe0 <|
  consChunk 288 0x8000000180be10d1fe4de0a2800000025b0b27ea300970da80000003c6f523ea9d2c6d73 <|
  consChunk 288 0x800000000e209b06ff4853fe8000000082e6bf1cf700a96080000000f3fe91863480a050 <|
  consChunk 288 0x80000000179e0104b3a281bb800000002c4319afa8356992800000004eacabafd5fffd1e <|
  consChunk 288 0x8000000005c78bfcb85562de800000000e69efd0eb0d747c8000000007a2ad8dbe43ea7a <|
  consChunk 288 0x800000000c426b9bd5dbce6180000000007789839d91579f800000000d08aa56134d65f3 <|
  consChunk 288 0x8000000004df91bb015792f680000000067479cdc8d97e4880000000019722b63e512f3e <|
  consChunk 288 0x800000000027c0e7b05895d48000000005292616e83bfae480000000007984dc2949c39a <|
  consChunk 288 0x8000000000000000228391db80000000000fd2f06554e7c780000000024f27b09f2f18c9 <|
  0x80000000000868f87a1dce3b800000000008686d3a3e3cdc80000000000000000297c781

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7743` pass. -/
theorem node7743_first : firstCheck 7743 node7743 = true := by
  cega

/-- The fields `13` to `24` of the node `7743` pass. -/
theorem node7743_second : fieldsCheck 13 12 7743 node7743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
