/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0366
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3024` to `3031` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3024` to `3031`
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

* `node3024` to `node3031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3024_first`, `_second` to `node3031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3024`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3024 : ℕ :=
  consChunk 288 0x80000000000015d616465a3580000000000015c5c5806a3f8000000000003a1e29fc4c35 <|
  consChunk 288 0x8000000000002701bab849258000000000000a3f008ac5a07fffffffffffdc4b59b04b52 <|
  consChunk 288 0x7fffffffffffe4210b4b2a00800000000000155c0b731e198000000000001678b889ced2 <|
  consChunk 288 0x800000000000188a2f0586137fffffffffffefd4ebf82c367ffffffffffff0661f2436c2 <|
  consChunk 288 0x7fffffffffffeeeeb5ec05267ffffffffffffa1b25f076767fffffffffffe68a4841b288 <|
  consChunk 288 0x80000000000011ef3f4c3e7b800000000000040393b9846d7ffffffffffff04da4ca75d1 <|
  consChunk 288 0x8000000000000bc39b22ad5580000000000007e0a4cbbe997ffffffffffffd7733877c5d <|
  consChunk 288 0x7fffffffffffffaad6bd37d57fffffffffffee3f9cefefcb7ffffffffffffedd8260f60b <|
  consChunk 288 0x80000003343e9c8f7cf1eca1800000017e175b8067cbc6d97ffffffffffff038e3ed1446 <|
  consChunk 288 0x8000000070600c31250fe9c8800000006e7a3d2fc9b307fa8000000115dff4321bcab553 <|
  consChunk 288 0x80000000045f43668daed94f80000000265afaa0f34cf8bb800000002e56fd0ff9243f2d <|
  consChunk 288 0x800000000960d3ba0f727149800000000cca078a5146bbd08000000014091f472265487d <|
  consChunk 288 0x800000000188f03b5fd0c2d180000000051309e68678e97680000000007c1dce41cd6cfb <|
  consChunk 288 0x8000000002123160a2977b9d8000000000733d3888933f56800000000426d413e06bc0b2 <|
  consChunk 288 0x8000000001ee5b882484de0b800000000094532a5feb610280000000008b342eea8206ca <|
  consChunk 288 0x80000000002b7946f9b22b7e8000000000eeaabf68c2511b80000000009b9c6cbc892502 <|
  consChunk 288 0x8000000000001e63f95f548b80000000002686f6cb2098458000000000d21123a3a09da9 <|
  0x80000000000c4794f49a623380000000000cecea948934828000000000000004f711a699

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3024` pass. -/
theorem node3024_first : firstCheck 3024 node3024 = true := by
  cega

/-- The fields `13` to `24` of the node `3024` pass. -/
theorem node3024_second : fieldsCheck 13 12 3024 node3024 = true := by
  cega

/-- The stored value of the node `3025`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3025 : ℕ :=
  consChunk 288 0x7ffffffffffffdc3aa005a837fffffffffffeca8a3701f738000000000005c85be442fb0 <|
  consChunk 288 0x8000000000001f4ccf25bbd08000000000001b0c9be9974d7fffffffffffe965d814aa3c <|
  consChunk 288 0x7fffffffffffe974db076e4a80000000000013ea68bfed47800000000000210a0d630cad <|
  consChunk 288 0x80000000000019e227bb43127ffffffffffff4438e5cb2237fffffffffffeab0e6d9d7d5 <|
  consChunk 288 0x7ffffffffffff19b9c788f527ffffffffffffb68954c90c07fffffffffffe2255d27dec8 <|
  consChunk 288 0x80000000000013818e04d147800000000000026fccad5f117fffffffffffee3e20194b95 <|
  consChunk 288 0x8000000000000de607d019ac80000000000005acac05b6c67ffffffffffffe30d81fa2ac <|
  consChunk 288 0x8000000000000150c09c1b3a7fffffffffffecf3b49f073c7fffffffffffffd8cd597f98 <|
  consChunk 288 0x800000036f0468bd077132fb800000019db3a117ad8494f87fffffffffffef2e0910b326 <|
  consChunk 288 0x800000007827344d75f1abb8800000007583b6eae7f8fecd80000001273dd0e7555bc285 <|
  consChunk 288 0x8000000004aa2ee5c3a1107180000000291289acd4bca0dd800000003120664d9938ae81 <|
  consChunk 288 0x8000000009efd6df479639ca800000000db116908c1ca31a80000000153c116fd80f79c8 <|
  consChunk 288 0x8000000001a281e5f8060a8380000000057151de2358f1e780000000008661d0a3764327 <|
  consChunk 288 0x8000000002354139769feafe80000000007cc4b6fed7f41480000000046531f924ff0262 <|
  consChunk 288 0x80000000020c1bee70da620280000000009df8134d33f368800000000094a38b96bb41fb <|
  consChunk 288 0x80000000002f3828e6323ceb8000000000fe1c280085a4408000000000a6386e1af33c44 <|
  consChunk 288 0x8000000000001f72e63b27938000000000298c438e55e19d8000000000dfe275117bd7ff <|
  0x80000000000cade6a0726c5a80000000000d28e82b659cd1800000000000000517b6d9da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3025` pass. -/
theorem node3025_first : firstCheck 3025 node3025 = true := by
  cega

/-- The fields `13` to `24` of the node `3025` pass. -/
theorem node3025_second : fieldsCheck 13 12 3025 node3025 = true := by
  cega

/-- The stored value of the node `3026`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3026 : ℕ :=
  consChunk 288 0x7fffffffffffe1bd47adf4f97fffffffffffbcb11c2f00eb80000000000083e600fda45b <|
  consChunk 288 0x800000000000160858673e8e8000000000002e6ca85d638d7ffffffffffff8eefbfb6c76 <|
  consChunk 288 0x7fffffffffffefd6e984b57580000000000012081d35a3ff8000000000002d1b2f35cbe6 <|
  consChunk 288 0x8000000000001b2acf9191427ffffffffffff97763081cde7fffffffffffe429a4bdaed9 <|
  consChunk 288 0x7ffffffffffff4cb7c198c6b7ffffffffffffcfcdca5f0457fffffffffffdd3e424dd879 <|
  consChunk 288 0x8000000000001533360a38c9800000000000008a6cf7fb7e7fffffffffffec04ee07509f <|
  consChunk 288 0x80000000000010394877f9f1800000000000031c50770ff77fffffffffffff13e700cd1d <|
  consChunk 288 0x80000000000003324e433ef17fffffffffffeb9f5a86884a800000000000010831202cd8 <|
  consChunk 288 0x80000003b0acfd25103964c780000001c14a6785e2b513ec7fffffffffffee1a242da224 <|
  consChunk 288 0x8000000080d95d52f7196693800000007d5501e53c5096c5800000013a91df6c5f844f92 <|
  consChunk 288 0x8000000004fc87012d9349a8800000002c1d7c069729da7d8000000034357e853d576004 <|
  consChunk 288 0x800000000a8f432f3b9542a6800000000eb3189bc9467ab780000000168fffe3bfcc5dc2 <|
  consChunk 288 0x8000000001becf18fc231ffc8000000005dad38020ed4ded8000000000915be9c78b470d <|
  consChunk 288 0x80000000025c276d6448810780000000008781a4f34cf9218000000004aa5f6516881bd9 <|
  consChunk 288 0x80000000022d4d857ebe819b8000000000a8a5c1eb8df36d80000000009f0af30ed3aec6 <|
  consChunk 288 0x8000000000333a7bb4b11e1880000000010f4154e7ddf0ec8000000000b239fe151afabc <|
  consChunk 288 0x80000000000020856dc27e2180000000002cc8fbb7101f508000000000ef633dc4dc5d02 <|
  0x80000000000d162ee8fbf30c80000000000d61264beb5420800000000000000538dd59d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3026` pass. -/
theorem node3026_first : firstCheck 3026 node3026 = true := by
  cega

/-- The fields `13` to `24` of the node `3026` pass. -/
theorem node3026_second : fieldsCheck 13 12 3026 node3026 = true := by
  cega

/-- The stored value of the node `3027`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3027 : ℕ :=
  consChunk 288 0x7fffffffffffc15b5973dc487fffffffffff852bc856f068800000000000b0b4c4474e95 <|
  consChunk 288 0x8000000000000b078ebafc08800000000000449fc06f7a418000000000000b2a3e92e8e5 <|
  consChunk 288 0x7ffffffffffff764dd2500538000000000000fa6a68b0a838000000000003ad03b249dc1 <|
  consChunk 288 0x8000000000001c5dd015e4ca7fffffffffffff8402fb01d87fffffffffffdcbbdb6c4110 <|
  consChunk 288 0x7ffffffffffff88ba6017b5e7ffffffffffffee05eb1d52e7fffffffffffd7ca1a87635c <|
  consChunk 288 0x80000000000017061d8388ab7ffffffffffffe49c296cc3b7fffffffffffe9a0a517700b <|
  consChunk 288 0x80000000000012bf6523ff46800000000000002735cb4b3080000000000000259d950f94 <|
  consChunk 288 0x800000000000055480f1e2417fffffffffffea44643ce068800000000000027240efeba3 <|
  consChunk 288 0x80000003fa53a32584fad6be80000001e9762c394267fdd97fffffffffffecfdef1fd911 <|
  consChunk 288 0x800000008a9cc4da0410d87f80000000861014d37688abb68000000150323ebd846d9f1c <|
  consChunk 288 0x8000000005578006b68941e3800000002f89031785e45b418000000037a3a512be4fe56e <|
  consChunk 288 0x800000000b421111ac375f34800000000fd43cc4a3619ac480000000180ad77723bba755 <|
  consChunk 288 0x8000000001de4e7afdb362d68000000006512b6069b48c5680000000009d11b6bc9b8021 <|
  consChunk 288 0x800000000287880ba55ddf7080000000009393c90cb87c368000000004f79eef08904a1d <|
  consChunk 288 0x8000000002528d318ab63f588000000000b488b6de8aa0048000000000aa8626f1a056b6 <|
  consChunk 288 0x8000000000377c7302f81fe880000000012262974c5918408000000000bfcb74b8cafc6c <|
  consChunk 288 0x800000000000219b349bb4ac8000000000303ca72e3f1050800000000100daad96ffcfce <|
  0x80000000000d9836c75cbc2180000000000d94f82130ed4e80000000000000055a7e1c08

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3027` pass. -/
theorem node3027_first : firstCheck 3027 node3027 = true := by
  cega

/-- The fields `13` to `24` of the node `3027` pass. -/
theorem node3027_second : fieldsCheck 13 12 3027 node3027 = true := by
  cega

/-- The stored value of the node `3028`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3028 : ℕ :=
  consChunk 288 0x7fffffffffff9c3186e0e26d7fffffffffff455d96841864800000000000e36b739b3cd1 <|
  consChunk 288 0x7ffffffffffffe1b4e4999778000000000005de921337983800000000000205e6e18aa86 <|
  consChunk 288 0x800000000000003dd87874128000000000000cb6937c00778000000000004a4ea33392d8 <|
  consChunk 288 0x8000000000001d740bef745c800000000000067dc7759ff27fffffffffffd452305900dc <|
  consChunk 288 0x7ffffffffffffce9ef5ad42b800000000000011bfd631d787fffffffffffd1bdbc687110 <|
  consChunk 288 0x80000000000018fc2d7a3f4a7ffffffffffffba3846978647fffffffffffe71013f92710 <|
  consChunk 288 0x800000000000157a2e07340b7ffffffffffffcc4cbe3d5c5800000000000016b93b87919 <|
  consChunk 288 0x80000000000007bc71a9d39a7fffffffffffe8e4fabaa7c2800000000000041e0300a8e7 <|
  consChunk 288 0x800000044d4030eaa4ed311b8000000216e6e4a59da010697fffffffffffebda4afaf72a <|
  consChunk 288 0x80000000959da00190402938800000008fdcc1e34b545812800000016883895b8c518bf1 <|
  consChunk 288 0x8000000005bc8964b2731b1a800000003364469dee64fa1e800000003b7aac9b75044357 <|
  consChunk 288 0x800000000c0bb98204d05dd58000000011195395447961bf8000000019b399976f48a0c4 <|
  consChunk 288 0x8000000002018c7fbb92637d8000000006d62b9f4faf803f8000000000a98b6e80e9ff56 <|
  consChunk 288 0x8000000002b824c0d2c548228000000000a11bf6cbf9efcf80000000054e6bd47fea03bb <|
  consChunk 288 0x80000000027c9059fbd3e0ca8000000000c1d5dcbb06c26d8000000000b7339254188e82 <|
  consChunk 288 0x80000000003bf89e6ca30480800000000137d58c65edd4978000000000cf1958c9494ed1 <|
  consChunk 288 0x80000000000022b3e2c39617800000000033e610c1c485bc8000000001149a070e3d1302 <|
  0x80000000000e1d5a4c229cb280000000000dc3a50b730d5d80000000000000057c8d07a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3028` pass. -/
theorem node3028_first : firstCheck 3028 node3028 = true := by
  cega

/-- The fields `13` to `24` of the node `3028` pass. -/
theorem node3028_second : fieldsCheck 13 12 3028 node3028 = true := by
  cega

/-- The stored value of the node `3029`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3029 : ℕ :=
  consChunk 288 0x7fffffffffff71cf6c1efffd7ffffffffffefc852cd65dea8000000000011c85f7ba4c7e <|
  consChunk 288 0x7fffffffffffef125e36b1178000000000007a8e2b20149c80000000000038d53a07fde4 <|
  consChunk 288 0x8000000000000a8248b7906580000000000009279523bb0e8000000000005bbce268649a <|
  consChunk 288 0x8000000000001e659a73f8a88000000000000e79a18c9feb7fffffffffffcad693207a25 <|
  consChunk 288 0x80000000000001f495a6921380000000000003b90e59e66d7fffffffffffcb0dcbef67dc <|
  consChunk 288 0x8000000000001b174ca5d5bb7ffffffffffff88cded5cdc17fffffffffffe4524d2bca4d <|
  consChunk 288 0x800000000000186b2e0f07107ffffffffffff8ec643f20ac80000000000002ebb5e076ec <|
  consChunk 288 0x8000000000000a6f43bce0057fffffffffffe7839deecf608000000000000612e99644dc <|
  consChunk 288 0x80000004aaebe95479f7e4d1800000024a63d64981f2d5937fffffffffffeab041a99f38 <|
  consChunk 288 0x80000000a20ebe1d8f054615800000009ae971cade78dec88000000183fa8aa00512291c <|
  consChunk 288 0x80000000062d56c32fa8cc398000000037c0964c34ddc897800000003fcd2eebd4c66dd0 <|
  consChunk 288 0x800000000cf04437f493a208800000001287e01fc62f4be3800000001b92804914111920 <|
  consChunk 288 0x8000000002292e7ae1df712580000000076be02c262165098000000000b6d565c4a72a4d <|
  consChunk 288 0x8000000002eee106f2dd03768000000000b03ba5767a87178000000005b0806d761a6e72 <|
  consChunk 288 0x8000000002ac27153b52ad648000000000d0cbd05ebfdf568000000000c534690e2b1bbc <|
  consChunk 288 0x800000000040a7d3a80abcb680000000014fff1e44d5e9488000000000e051efe1c1f6de <|
  consChunk 288 0x80000000000023cf259fd63d800000000037c3367a0187a280000000012afd63f87b2ea4 <|
  0x80000000000ebd8467a84c1f80000000000dec6a2536a24680000000000000059f02adcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3029` pass. -/
theorem node3029_first : firstCheck 3029 node3029 = true := by
  cega

/-- The fields `13` to `24` of the node `3029` pass. -/
theorem node3029_second : fieldsCheck 13 12 3029 node3029 = true := by
  cega

/-- The stored value of the node `3030`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3030 : ℕ :=
  consChunk 288 0x7fffffffffff41c17fd6dd857ffffffffffea9dc9dcee4c48000000000015c8163cc6e03 <|
  consChunk 288 0x7fffffffffffddb9cc3914188000000000009ad5c58626a080000000000054daa01a5575 <|
  consChunk 288 0x8000000000001653a6bb10d780000000000004e896fb54538000000000006f42206282d0 <|
  consChunk 288 0x8000000000001f29c656db0b800000000000178ce8ee087e7fffffffffffc0326e51fb95 <|
  consChunk 288 0x80000000000007ba1d0eaf8980000000000006c14b6f31c97fffffffffffc3aed91fa055 <|
  consChunk 288 0x8000000000001d595968335b7ffffffffffff4fa84e65e517fffffffffffe166b31f8a0e <|
  consChunk 288 0x8000000000001b939cc8e5667ffffffffffff4954b2271fe80000000000004ac3cc69363 <|
  consChunk 288 0x8000000000000d72152861127fffffffffffe6232736b29f8000000000000858c8fd0e3a <|
  consChunk 288 0x8000000515064b262a02ca3c8000000284cd4a1add3a02747fffffffffffe98106fdc6b8 <|
  consChunk 288 0x80000000b02a284fbc683d2880000000a76be18752de4b4b80000001a31df5fe0727a57f <|
  consChunk 288 0x8000000006abe9ad6baa5f69800000003cb19984a613b1f28000000044b0e3202f89d21d <|
  consChunk 288 0x800000000df4557c32af6c4980000000142628c2f3be5284800000001db122d815b3d1e4 <|
  consChunk 288 0x800000000255f5d725734d0280000000081492a34d07fdca8000000000c501f0e21439a0 <|
  consChunk 288 0x80000000032cc6888009c3b28000000000c1147022b949fe80000000061fdc7f293d899a <|
  consChunk 288 0x8000000002e23e20c675ff5d8000000000e1b43f065353968000000000d4acbe81578f04 <|
  consChunk 288 0x80000000004581250b1b47c280000000016b55a610bb24058000000000f3a4afbf51a06e <|
  consChunk 288 0x80000000000024ecb20e4c8780000000003bd13d1a38923b8000000001446c6126fa0acc <|
  0x80000000000f69345be6411980000000000e0e759ea1ade88000000000000005c1d0809e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3030` pass. -/
theorem node3030_first : firstCheck 3030 node3030 = true := by
  cega

/-- The fields `13` to `24` of the node `3030` pass. -/
theorem node3030_second : fieldsCheck 13 12 3030 node3030 = true := by
  cega

/-- The stored value of the node `3031`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3031 : ℕ :=
  consChunk 288 0x7fffffffffff0b922a18ba707ffffffffffe4c9b739e6c02800000000001a3da6aac8577 <|
  consChunk 288 0x7fffffffffffc9dd5de91f01800000000000bf07a379eb3580000000000074bc388d9884 <|
  consChunk 288 0x80000000000023d429b3e3b27fffffffffffffe7de0d324c8000000000008505c3e3e643 <|
  consChunk 288 0x8000000000001fb70ffce11380000000000021cd2185a5d37fffffffffffb44ee214ea21 <|
  consChunk 288 0x8000000000000e4928784f778000000000000a3ebf1947ee7fffffffffffbb9583a21e45 <|
  consChunk 288 0x8000000000001fc422fa08157ffffffffffff0e0c63bb1c27fffffffffffde4d049e0b4b <|
  consChunk 288 0x8000000000001ef44fd44cbe7fffffffffffefb6e489e1b680000000000006b3a2647534 <|
  consChunk 288 0x80000000000010c9ecc5a9e27fffffffffffe4c6ca8539de8000000000000af7ca2a9c6e <|
  consChunk 288 0x800000058d79a394608905f980000002c71e0540a3e9232d7fffffffffffe84df91d73bf <|
  consChunk 288 0x80000000c031b84f5c2f80a480000000b5a1dd396cfe043180000001c68812f057778ca7 <|
  consChunk 288 0x80000000073a9b9c7a9c9d6780000000424d7b3e65fe2ae9800000004a3ef3d72e5216c1 <|
  consChunk 288 0x800000000f1d3b2574abf8d48000000015fb46ffba04fece80000000201a9a372e1dace3 <|
  consChunk 288 0x800000000288c35ff8feac8c8000000008d2cd91d88d99e68000000000d42bab5d40e53d <|
  consChunk 288 0x800000000373099ea09e58a38000000000d3c77e7b97cc4c80000000069ecb304b09fbf7 <|
  consChunk 288 0x80000000031fe088980ca1f18000000000f4e55427a88e0f8000000000e5c3917e18ae66 <|
  consChunk 288 0x80000000004a79e76d266d1880000000018a63266f9986fc800000000109418f4bee1fad <|
  consChunk 288 0x800000000000260c465ff9228000000000400c678133f3fe8000000001615aa64e1a0332 <|
  0x800000000010348a93b16c3880000000000e7f2cf6d654928000000000000005e4ed4ff8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3031` pass. -/
theorem node3031_first : firstCheck 3031 node3031 = true := by
  cega

/-- The fields `13` to `24` of the node `3031` pass. -/
theorem node3031_second : fieldsCheck 13 12 3031 node3031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
