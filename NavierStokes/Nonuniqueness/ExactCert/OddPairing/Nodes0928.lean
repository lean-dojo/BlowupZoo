/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0916
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7424` to `7431` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7424` to `7431`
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

* `node7424` to `node7431`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7424_first`, `_second` to `node7431_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7424`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7424 : ℕ :=
  consChunk 288 0x7ffffffffffff4aba4d111417fffffffffffefd41a52879180000000000011b129b01971 <|
  consChunk 288 0x7ffffffffffffae9824d95ea80000000000004e1eb4737c18000000000000682877c8732 <|
  consChunk 288 0x8000000000000255276b81a67ffffffffffffebca5732c1880000000000003ed2a1adea4 <|
  consChunk 288 0x7fffffffffffff02cdeb31b280000000000001fe6617b99e7ffffffffffffe1c3c902c48 <|
  consChunk 288 0x80000000000000b5c93462ce80000000000001024df8b8197ffffffffffffeb444365858 <|
  consChunk 288 0x800000000000007a45604ca37fffffffffffff53ea67a4617fffffffffffffe51662d117 <|
  consChunk 288 0x800000000000002257fff5eb7fffffffffffff0b51e2761280000000000000deaadcbed5 <|
  consChunk 288 0x8000000000000020f1f424e5800000000000001e31c9d51f800000000000009d3db9aa75 <|
  consChunk 288 0x8000000369baf35253d9f48280000003cf34f303af62b9347ffffffffffffff46c2e1a41 <|
  consChunk 288 0x8000000070d4b32149375a8380000000c1bdededcc7cd1eb80000001e6912c271a9b0554 <|
  consChunk 288 0x800000000570a943da4c5fc580000000360d08cdc690ce86800000005f7bb958121319a0 <|
  consChunk 288 0x800000000c0e469120bf51468000000012702ec8dedb150c800000001b73326710e2f9fd <|
  consChunk 288 0x800000000379bbcd16bc751f8000000005a99ca47706df8580000000035b223dc4372978 <|
  consChunk 288 0x80000000036bbf6990f89e8e80000000001a86c2cc7344c48000000003a2cf98499b60c9 <|
  consChunk 288 0x800000000248b2597341fdd58000000001d8f06b3d729d5a8000000000d261589fdf82f8 <|
  consChunk 288 0x800000000015e2b202e97c7f8000000001b6df73069dddaf800000000030fa7dd0f0c495 <|
  consChunk 288 0x800000000000000bb7d379da80000000000c19b31c1a842f8000000000cb2c0e9b9f295a <|
  0x80000000000a1d7962ada68780000000000a194de5771cef80000000000000001b0db3db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7424` pass. -/
theorem node7424_first : firstCheck 7424 node7424 = true := by
  cega

/-- The fields `13` to `24` of the node `7424` pass. -/
theorem node7424_second : fieldsCheck 13 12 7424 node7424 = true := by
  cega

/-- The stored value of the node `7425`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7425 : ℕ :=
  consChunk 288 0x7ffffffffffff4b5520854e87fffffffffffefef7953e0518000000000001187f150bc59 <|
  consChunk 288 0x7ffffffffffffaf159b2a93480000000000004dd9542b56d8000000000000680fff573f2 <|
  consChunk 288 0x8000000000000255f09149877ffffffffffffebcc9986dfa80000000000003eacc30d8f6 <|
  consChunk 288 0x7fffffffffffff0307a9a4cd80000000000001fa4d63212c7ffffffffffffe1fee5c678d <|
  consChunk 288 0x80000000000000b71ce10cec800000000000010117a07b6c7ffffffffffffeb31079ac0a <|
  consChunk 288 0x800000000000007786a3346d7fffffffffffff55c008f1257fffffffffffffe44831b0ca <|
  consChunk 288 0x80000000000000217f9d357e7fffffffffffff0d0e4edf1780000000000000dcbba7cda3 <|
  consChunk 288 0x800000000000002067a84c71800000000000001d804af13080000000000000a00df7bb72 <|
  consChunk 288 0x800000036b2e616c324c9e4d80000003d35aee379a81854d7ffffffffffffff3dfb8d1c5 <|
  consChunk 288 0x8000000071011c67885064d280000000c2929477807dc0bb80000001e8377a0f7f9645ba <|
  consChunk 288 0x800000000577b5cf0e0b0cbd800000003656648afa99ef9c800000005f971ae37e3ee23e <|
  consChunk 288 0x800000000c1494d9b9ad1282800000001265961293fc5dd6800000001b94318e94be18e3 <|
  consChunk 288 0x80000000037cf699a3b119768000000005b74f0c83878a6e80000000036182afb17d7a8e <|
  consChunk 288 0x800000000366e168845affc180000000001ab8c846b387158000000003a64cbba6852704 <|
  consChunk 288 0x80000000024d147a913074848000000001d98fbd8e488d058000000000d020f195ede7bd <|
  consChunk 288 0x800000000015e754eb87ef488000000001bd1155c6ba9f368000000000309a75ce7a9545 <|
  consChunk 288 0x800000000000000b7e173ce680000000000c21c0f49daf938000000000c93ab53cd73a17 <|
  0x80000000000a1bbd65921a7b80000000000a17a22004ca6c80000000000000001ac910c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7425` pass. -/
theorem node7425_first : firstCheck 7425 node7425 = true := by
  cega

/-- The fields `13` to `24` of the node `7425` pass. -/
theorem node7425_second : fieldsCheck 13 12 7425 node7425 = true := by
  cega

/-- The stored value of the node `7426`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7426 : ℕ :=
  consChunk 288 0x7ffffffffffff4bf3fd3cb5f7ffffffffffff00ae2b950f8800000000000115eea053ffe <|
  consChunk 288 0x7ffffffffffffaf93bb9cce980000000000004d92ac1f4f9800000000000067f42e76808 <|
  consChunk 288 0x8000000000000256a68d70a67ffffffffffffebcfb14b3d080000000000003e84c377157 <|
  consChunk 288 0x7fffffffffffff035597b79180000000000001f62b84343e7ffffffffffffe2394f014c9 <|
  consChunk 288 0x80000000000000b872edde1480000000000000ffdc6de2027ffffffffffffeb1f5428470 <|
  consChunk 288 0x8000000000000074d1f503217fffffffffffff578816d8217fffffffffffffe3894b14c2 <|
  consChunk 288 0x8000000000000020affc475e7fffffffffffff0ee3d429a880000000000000dacd2647c4 <|
  consChunk 288 0x800000000000001ff9d5e40b800000000000001cc60ecf5780000000000000a2c842b6b8 <|
  consChunk 288 0x800000036cb5dd3d45bd74f880000003d78b09149719a3ff7ffffffffffffff3613c255b <|
  consChunk 288 0x800000007130e98a0fe7693080000000c36c2dc1ef21ff5080000001e9e7465ef1c51c79 <|
  consChunk 288 0x80000000057eecc06f6951458000000036a078b608e2f92f800000005fb3a3573b27a874 <|
  consChunk 288 0x800000000c1a9a8dea60cd6780000000125b98509c48e426800000001bb6806813d9f14b <|
  consChunk 288 0x8000000003803e636d251bf58000000005c54493a04e0344800000000367d7d6a0b6dfc4 <|
  consChunk 288 0x800000000362242566edf06780000000001aeb793b764dd68000000003aa27a7c82ed234 <|
  consChunk 288 0x8000000002513a83dcdfdca68000000001da2e3c6c7b311a8000000000cddbaab5db4084 <|
  consChunk 288 0x800000000015e604d1f49a938000000001c37c7d6c6693ef8000000000303cfcf4a84967 <|
  consChunk 288 0x800000000000000b458c13e080000000000c2be2208a9ba68000000000c769ea014cdf2a <|
  0x80000000000a19f976c35b3680000000000a15ee11d54a2c80000000000000001a84f8dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7426` pass. -/
theorem node7426_first : firstCheck 7426 node7426 = true := by
  cega

/-- The fields `13` to `24` of the node `7426` pass. -/
theorem node7426_second : fieldsCheck 13 12 7426 node7426 = true := by
  cega

/-- The stored value of the node `7427`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7427 : ℕ :=
  consChunk 288 0x7ffffffffffff4c96e5264737ffffffffffff02657e2c7a280000000000011361216a71a <|
  consChunk 288 0x7ffffffffffffb0128eb7b4b80000000000004d4ab25ef93800000000000067d50200f2f <|
  consChunk 288 0x800000000000025748c6fe527ffffffffffffebd39f8535180000000000003e5aa2d4bb8 <|
  consChunk 288 0x7fffffffffffff03b774ac7980000000000001f200a98ad57ffffffffffffe273101a26b <|
  consChunk 288 0x80000000000000b9ca708db780000000000000fe9c82bdfc7ffffffffffffeb0f2d9eb7d <|
  consChunk 288 0x80000000000000722799ee227fffffffffffff5942daaeea7fffffffffffffe2d9399cf0 <|
  consChunk 288 0x800000000000001fe95c0e077fffffffffffff10d1a06f4880000000000000d8df65ec11 <|
  consChunk 288 0x800000000000001fa7b54d8f800000000000001c03f91e4680000000000000a56bfcafd5 <|
  consChunk 288 0x800000036e50f9190cef164980000003dbc4dfba0e32ffbe7ffffffffffffff2f09934ec <|
  consChunk 288 0x8000000071640ac05ac8dfd580000000c44aa7368c6abd5b80000001eba067904da897d4 <|
  consChunk 288 0x8000000005864cac29a114788000000036eb398bb0e97745800000005fd1478e6dcf05fd <|
  consChunk 288 0x800000000c2055f08cb57c5180000000125235921a3beb69800000001bda19264bef9969 <|
  consChunk 288 0x800000000383932ad8240c5b8000000005d3797feaee372c80000000036e1f97dffa50d6 <|
  consChunk 288 0x80000000035d88ef0ea625fe80000000001b1e87048c1edb8000000003ae5f7fad56f4d4 <|
  consChunk 288 0x80000000025521e53da7f3908000000001dacbc64548a7c78000000000cb93124f41a5da <|
  consChunk 288 0x800000000015defd0cbb08dc8000000001ca1f763689fac380000000002fe2733106cbe7 <|
  consChunk 288 0x800000000000000b0e2affc280000000000c37dd4610e51b8000000000c5b9efc98b9598 <|
  0x80000000000a182d1b876bc480000000000a1431426ec47680000000000000001a416bad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7427` pass. -/
theorem node7427_first : firstCheck 7427 node7427 = true := by
  cega

/-- The fields `13` to `24` of the node `7427` pass. -/
theorem node7427_second : fieldsCheck 13 12 7427 node7427 = true := by
  cega

/-- The stored value of the node `7428`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7428 : ℕ :=
  consChunk 288 0x7ffffffffffff4d3dd86c2a37ffffffffffff041da075e30800000000000110d67f0d126 <|
  consChunk 288 0x7ffffffffffffb0921b9d95e80000000000004d015e89ff4800000000000067b27844392 <|
  consChunk 288 0x8000000000000257d6b9156e7ffffffffffffebd864caeab80000000000003e2e6213482 <|
  consChunk 288 0x7fffffffffffff042cf99d0780000000000001edcd0b17fc7ffffffffffffe2ac33797f0 <|
  consChunk 288 0x80000000000000bb228b5e1e80000000000000fd57ffd3d67ffffffffffffeb0097a84e6 <|
  consChunk 288 0x800000000000006f87d61d4a7fffffffffffff5af09b6e957fffffffffffffe2378b988e <|
  consChunk 288 0x800000000000001f2bf204b57fffffffffffff12d6dc054080000000000000d6f2738145 <|
  consChunk 288 0x800000000000001f707b442b800000000000001b3ae6c19680000000000000a7f893b379 <|
  consChunk 288 0x800000036fff52df0b1d2b1980000003e008172f7f2412af7ffffffffffffff28dacf845 <|
  consChunk 288 0x80000000719a744aad01b4f780000000c52df415880fcc1180000001ed62bcd4edf38402 <|
  consChunk 288 0x80000000058dd4673c5c01878000000037369d1eb7239d7f800000005fefff34ba64d5a7 <|
  consChunk 288 0x800000000c25c5eacb63d9b28000000012496ed74898b0b4800000001bfef78180dc1eb8 <|
  consChunk 288 0x800000000386f4f4f34a55518000000005e1ea5c82f5a68e8000000003745801fb8507ab <|
  consChunk 288 0x80000000035911305900de5b80000000001b51a47925f9078000000003b2f3ac1ab5fbb6 <|
  consChunk 288 0x800000000258c852164db7ab8000000001db683d893950e08000000000c948c8f53dcf45 <|
  consChunk 288 0x800000000015d2808b92a7c38000000001d0f8c4cb034b4f80000000002f8b2c48b8612b <|
  consChunk 288 0x800000000000000ad7ed2f6c80000000000c4571d326c8f48000000000c42b07b2be157a <|
  0x80000000000a1657cd2b178b80000000000a126b2d4f6ccd800000000000000019fe68cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7428` pass. -/
theorem node7428_first : firstCheck 7428 node7428 = true := by
  cega

/-- The fields `13` to `24` of the node `7428` pass. -/
theorem node7428_second : fieldsCheck 13 12 7428 node7428 = true := by
  cega

/-- The stored value of the node `7429`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7429 : ℕ :=
  consChunk 288 0x7ffffffffffff4de8d3b081f7ffffffffffff05d6a1a478480000000000010e4ea3db5c0 <|
  consChunk 288 0x7ffffffffffffb11266898e380000000000004cb6ab5a59b8000000000000678c92a0ea3 <|
  consChunk 288 0x80000000000002585007ca417ffffffffffffebde00c755180000000000003e00047fff7 <|
  consChunk 288 0x7fffffffffffff04b5cf8ec680000000000001e990f977c77ffffffffffffe2e4c15b927 <|
  consChunk 288 0x80000000000000bc7a7832a880000000000000fc0f03733b7ffffffffffffeaf394358aa <|
  consChunk 288 0x800000000000006cf2f6ecea7fffffffffffff5c919805387fffffffffffffe1a3d928d4 <|
  consChunk 288 0x800000000000001e77e4ec537fffffffffffff14f2a21a9180000000000000d5065981e2 <|
  consChunk 288 0x800000000000001f535a6f53800000000000001a6ba840a880000000000000aa6d851c82 <|
  consChunk 288 0x8000000371c09c9a362d432780000003e45465e82a94d85e7ffffffffffffff23854d5bd <|
  consChunk 288 0x8000000071d4207d737c26e580000000c6161052b81da2ff80000001ef2e34041ad84633 <|
  consChunk 288 0x80000000059583245c7a7ca48000000037829c9d93d765b380000000600fc6cb5b7d2476 <|
  consChunk 288 0x800000000c2aea73aad01bf88000000012414693a0df7174800000001c25194f91e8d3f6 <|
  consChunk 288 0x80000000038a63cf5352eb148000000005f0942bbc5c87e180000000037a7f704976b582 <|
  consChunk 288 0x800000000354be82fd4ee8a080000000001b84846097b1b08000000003b7e3f0d3a50360 <|
  consChunk 288 0x80000000025c2bdd9377b4ab8000000001dc038bf80eb36f8000000000c6fe8b6c72a11e <|
  consChunk 288 0x800000000015c0d897cf04618000000001d806eee6e979dc80000000002f376f8f8377f9 <|
  consChunk 288 0x800000000000000aa2cbfe5d80000000000c5457b90bb87d8000000000c2bd7603209066 <|
  0x80000000000a147916d976e580000000000a109b5fc560c7800000000000000019bbefbf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7429` pass. -/
theorem node7429_first : firstCheck 7429 node7429 = true := by
  cega

/-- The fields `13` to `24` of the node `7429` pass. -/
theorem node7429_second : fieldsCheck 13 12 7429 node7429 = true := by
  cega

/-- The stored value of the node `7430`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7430 : ℕ :=
  consChunk 288 0x7ffffffffffff4e97cf0fe557ffffffffffff07908bbb71c80000000000010bc97f4cc5d <|
  consChunk 288 0x7ffffffffffffb1936ff219880000000000004c6a97841a28000000000000676356788c3 <|
  consChunk 288 0x8000000000000258b48c109d7ffffffffffffebe471f240880000000000003dcf9093981 <|
  consChunk 288 0x7fffffffffffff055189a01580000000000001e54ce6be307ffffffffffffe31cbf1f62a <|
  consChunk 288 0x80000000000000bdd18ef7bd80000000000000fac1a897407ffffffffffffeae82301d7a <|
  consChunk 288 0x800000000000006a69586e507fffffffffffff5e260412107fffffffffffffe11dc7ea2d <|
  consChunk 288 0x800000000000001dcd49b3677fffffffffffff1723fc7ad480000000000000d31b1f4479 <|
  consChunk 288 0x800000000000001f4f846a78800000000000001996fe694e80000000000000acca5f5a81 <|
  consChunk 288 0x800000037394a0a7efd4f3f880000003e8a9986a2263e1327ffffffffffffff1f071746d <|
  consChunk 288 0x8000000072111079339b317d80000000c703018a55d9fa9e80000001f102cc4763bf0120 <|
  consChunk 288 0x80000000059d587caadcf3218000000037cf34ed7e980f2c800000006030a09f9b159ee2 <|
  consChunk 288 0x800000000c2fc4c4277d1bee800000001239c0d8a3b26234800000001c4c7ea596c13763 <|
  consChunk 288 0x80000000038ddfd24601d74a8000000005ff747d41c00f7e80000000038094a00e16a438 <|
  consChunk 288 0x80000000035092b500efdb1a80000000001bb6d7ded7ada08000000003bd306ced4974f4 <|
  consChunk 288 0x80000000025f4b0c457fefc08000000001dc9da453e1b9208000000000c4b63498a12317 <|
  consChunk 288 0x800000000015aa54da7adcf98000000001df487e1cc4661d80000000002ee778fd629621 <|
  consChunk 288 0x800000000000000a6ec0f37180000000000c643f77a2b4c58000000000c17183cf4c5587 <|
  0x80000000000a1290a7c0f0b180000000000a0ec18b1406048000000000000000197a000f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7430` pass. -/
theorem node7430_first : firstCheck 7430 node7430 = true := by
  cega

/-- The fields `13` to `24` of the node `7430` pass. -/
theorem node7430_second : fieldsCheck 13 12 7430 node7430 = true := by
  cega

/-- The stored value of the node `7431`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7431 : ℕ :=
  consChunk 288 0x7ffffffffffff4f4abe1a8767ffffffffffff094b638c6a58000000000001094705b9e1d <|
  consChunk 288 0x7ffffffffffffb215347b83680000000000004c1d25bed4f80000000000006736cd3b3cb <|
  consChunk 288 0x8000000000000259045464aa7ffffffffffffebebb58ab2f80000000000003d9d1002963 <|
  consChunk 288 0x7fffffffffffff05ffa4729d80000000000001e101670ef87ffffffffffffe3542f358df <|
  consChunk 288 0x80000000000000bf274618db80000000000000f97006bec27ffffffffffffeade418936f <|
  consChunk 288 0x8000000000000067eb6614167fffffffffffff5fae07a9537fffffffffffffe0a50b6b3a <|
  consChunk 288 0x800000000000001d2c2340dc7fffffffffffff1969e357c780000000000000d130c8cfbf <|
  consChunk 288 0x800000000000001f642a20fd8000000000000018bd99cb7680000000000000af0ec1cfcf <|
  consChunk 288 0x80000003757b4079b161902c80000003ed07910f5d8f79627ffffffffffffff1b5e744a0 <|
  consChunk 288 0x8000000072514b6485fe3d2f80000000c7f4d5d34560252680000001f2e094e7420e7365 <|
  consChunk 288 0x8000000005a55462256d6b6080000000381c66772001f88a800000006052947afb52e2bf <|
  consChunk 288 0x800000000c34574bec8b6253800000001232e31fa563d684800000001c75297a98f155af <|
  consChunk 288 0x8000000003916920daccc30c80000000060e8962e9b7bc2980000000038696b26d55bac9 <|
  consChunk 288 0x80000000034c8fbf863e364c80000000001be84d5b7b110d8000000003c2d9861d232da2 <|
  consChunk 288 0x80000000026224d74882ad3d8000000001dd36821aa0f9018000000000c271b6b475f7d9 <|
  consChunk 288 0x8000000000158f4c838d36bb8000000001e6bbfbcb3dd00c80000000002e9b7b5af1fe5e <|
  consChunk 288 0x800000000000000a3bc5bfab80000000000c74d2b494182a8000000000c0477d4d3eeb94 <|
  0x80000000000a109e666e330a80000000000a0cdd97cf5bb4800000000000000019389937

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7431` pass. -/
theorem node7431_first : firstCheck 7431 node7431 = true := by
  cega

/-- The fields `13` to `24` of the node `7431` pass. -/
theorem node7431_second : fieldsCheck 13 12 7431 node7431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
