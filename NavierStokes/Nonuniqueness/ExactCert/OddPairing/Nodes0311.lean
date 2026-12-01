/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0299
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2488` to `2495` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2488` to `2495`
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

* `node2488` to `node2495`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2488_first`, `_second` to `node2495_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2488`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2488 : ℕ :=
  consChunk 288 0x7ffffffffffffffb07b98d7e7ffffffffffffff6f90831e08000000000000002d1df3829 <|
  consChunk 288 0x7ffffffffffffffd583c66d88000000000000002dc014abe8000000000000004201a93ce <|
  consChunk 288 0x800000000000000198bad67c7fffffffffffffff21aa725b8000000000000001acfcb8a1 <|
  consChunk 288 0x7fffffffffffffff997d10948000000000000000f62ed1367ffffffffffffffeef505a7b <|
  consChunk 288 0x8000000000000000a5fdf6c1800000000000000075df74b37fffffffffffffff696407ea <|
  consChunk 288 0x80000000000000002f3976497fffffffffffffff864b87c57fffffffffffffffeb9f1b35 <|
  consChunk 288 0x80000000000000001826d5637fffffffffffffff9ef79b3e8000000000000000568553e8 <|
  consChunk 288 0x80000000000000004824c41780000000000000000c6bb597800000000000000056a75bf6 <|
  consChunk 288 0x800000000011945b12f1dc6680000000004accd9945c3ec67ffffffffffffffffdc18303 <|
  consChunk 288 0x8000000000019979fc17be5d80000000000337ec8df3e08d800000000004a4cfd9626c64 <|
  consChunk 288 0x8000000000002d006b574d598000000000008b0d90a66fbb8000000000014d6ccb81b63c <|
  consChunk 288 0x8000000000002af92a22337e8000000000003919b81fbdfd800000000000786ffe1e40f9 <|
  consChunk 288 0x8000000000000a578d537892800000000000116a0253d47a8000000000000824d522f782 <|
  consChunk 288 0x8000000000000b4d2ec75b04800000000000004bd5fb6aa1800000000000139082885239 <|
  consChunk 288 0x80000000000006bf8c19ac2b8000000000000580e1f01a0480000000000001ba27015720 <|
  consChunk 288 0x800000000000002020d236e780000000000005b43720f629800000000000006f0a6b5398 <|
  consChunk 288 0x8000000000000000191ffc678000000000000001eacb10de80000000000003c0bfe700f3 <|
  0x8000000000007ddcfb0976b78000000000001db0cc541d2a80000000000000001577eab1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2488` pass. -/
theorem node2488_first : firstCheck 2488 node2488 = true := by
  cega

/-- The fields `13` to `24` of the node `2488` pass. -/
theorem node2488_second : fieldsCheck 13 12 2488 node2488 = true := by
  cega

/-- The stored value of the node `2489`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2489 : ℕ :=
  consChunk 288 0x7ffffffffffffffaf47b30f17ffffffffffffff6d6238e7d8000000000000002dd6e60d7 <|
  consChunk 288 0x7ffffffffffffffd4dd9871f8000000000000002e7202a73800000000000000430272c9b <|
  consChunk 288 0x80000000000000019f01c6c97fffffffffffffff1e3810fe8000000000000001b386afc1 <|
  consChunk 288 0x7fffffffffffffff97df0dd48000000000000000f9fb87f27ffffffffffffffeeb1dbacf <|
  consChunk 288 0x8000000000000000a8929c62800000000000000077a2bc037fffffffffffffff6712753e <|
  consChunk 288 0x80000000000000002ff8ceb17fffffffffffffff846f87f07fffffffffffffffeb5ae935 <|
  consChunk 288 0x8000000000000000187dc9637fffffffffffffff9d72368b800000000000000057cf157d <|
  consChunk 288 0x8000000000000000493e969680000000000000000c934ce2800000000000000057f87e92 <|
  consChunk 288 0x800000000011d498c699473f80000000004b4bad92305b957ffffffffffffffffdc04111 <|
  consChunk 288 0x8000000000019fbb7aea1d08800000000003446962a11838800000000004b6b456a3fdb7 <|
  consChunk 288 0x8000000000002da47e0d863b8000000000008d35a4b3003b800000000001528b69efe394 <|
  consChunk 288 0x8000000000002ba57681f5d080000000000039ff1c692d968000000000007a4e165ad974 <|
  consChunk 288 0x8000000000000a7ed3e763d480000000000011b0e53dbc4780000000000008467014bcec <|
  consChunk 288 0x8000000000000b79fd3507a7800000000000004cb8b1ebb980000000000013df9fae53f5 <|
  consChunk 288 0x80000000000006db282d49558000000000000595b16aee2480000000000001c1ae082d5c <|
  consChunk 288 0x8000000000000020749f5a0c80000000000005cac25e48f680000000000000706eac8fc4 <|
  consChunk 288 0x80000000000000001984b11c8000000000000001ec3442a080000000000003cf6a7ed680 <|
  0x8000000000007e20e479c1388000000000001dcfda20da678000000000000000158c370c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2489` pass. -/
theorem node2489_first : firstCheck 2489 node2489 = true := by
  cega

/-- The fields `13` to `24` of the node `2489` pass. -/
theorem node2489_second : fieldsCheck 13 12 2489 node2489 = true := by
  cega

/-- The stored value of the node `2490`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2490 : ℕ :=
  consChunk 288 0x7ffffffffffffffae0d80d1a7ffffffffffffff6b2a1a9ee8000000000000002e947a3af <|
  consChunk 288 0x7ffffffffffffffd43374b1e8000000000000002f28208ce8000000000000004408aae4e <|
  consChunk 288 0x8000000000000001a5751db07fffffffffffffff1ab0e0508000000000000001ba3f14ca <|
  consChunk 288 0x7fffffffffffffff963152e08000000000000000fde590e77ffffffffffffffee6c8c7f9 <|
  consChunk 288 0x8000000000000000ab3c0d548000000000000000796b9d7c7fffffffffffffff64ab48a5 <|
  consChunk 288 0x800000000000000030c37a567fffffffffffffff8286b3617fffffffffffffffeb1b282e <|
  consChunk 288 0x800000000000000018d13ec27fffffffffffffff9bdf6e2e8000000000000000591cd6bf <|
  consChunk 288 0x80000000000000004a5e532280000000000000000cb6ab9680000000000000005952795a <|
  consChunk 288 0x8000000000121624297b0a7280000000004bcb9cf7d3f9f97ffffffffffffffffdc2ec89 <|
  consChunk 288 0x800000000001a6314f832c25800000000003513fb7ce179e800000000004c914e73f12a5 <|
  consChunk 288 0x8000000000002e4d94b6c2758000000000008f74370f3bd680000000000157d5c9b37b55 <|
  consChunk 288 0x8000000000002c59a3ea39c78000000000003aef985bf3568000000000007c3fa630a238 <|
  consChunk 288 0x8000000000000aa68b2649d680000000000011fbcd17d7e8800000000000086a01fb4732 <|
  consChunk 288 0x8000000000000ba88bf263e0800000000000004d76cf1b4280000000000014328a5a3eeb <|
  consChunk 288 0x80000000000006f83ced2fb680000000000005aabacdb92480000000000001c9ef38964d <|
  consChunk 288 0x8000000000000020b362bfe180000000000005e2289057208000000000000071af0b2ddd <|
  consChunk 288 0x800000000000000019eae2878000000000000001ea8ccb5a80000000000003de7df4432c <|
  0x8000000000007e64e2da96bb8000000000001def00ea197a800000000000000015a092e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2490` pass. -/
theorem node2490_first : firstCheck 2490 node2490 = true := by
  cega

/-- The fields `13` to `24` of the node `2490` pass. -/
theorem node2490_second : fieldsCheck 13 12 2490 node2490 = true := by
  cega

/-- The stored value of the node `2491`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2491 : ℕ :=
  consChunk 288 0x7ffffffffffffffacce1e06b7ffffffffffffff68e93e3508000000000000002f559d152 <|
  consChunk 288 0x7ffffffffffffffd3863f6c78000000000000002fe17dacc800000000000000451350fba <|
  consChunk 288 0x8000000000000001ac08dcc17fffffffffffffff17194ebc8000000000000001c119244b <|
  consChunk 288 0x7fffffffffffffff94794616800000000000000101e45a4d7ffffffffffffffee25c211d <|
  consChunk 288 0x8000000000000000adf4074280000000000000007b3a773b7fffffffffffffff6235e00e <|
  consChunk 288 0x80000000000000003194af307fffffffffffffff8094725d7fffffffffffffffeadce95e <|
  consChunk 288 0x80000000000000001923cd807fffffffffffffff9a438dbc80000000000000005a6ee300 <|
  consChunk 288 0x80000000000000004b82e52280000000000000000cd86d2280000000000000005ab30047 <|
  consChunk 288 0x80000000001258c1316753b880000000004c4c928323ce297ffffffffffffffffdc764cf <|
  consChunk 288 0x800000000001accba9754fba8000000000035e5771cbf604800000000004dbd1b1cb5af9 <|
  consChunk 288 0x8000000000002efa4223d3b680000000000091c178a7ddfc8000000000015d3e57aca7cf <|
  consChunk 288 0x8000000000002d12cbf133618000000000003be708d67cb48000000000007e3dde0f9983 <|
  consChunk 288 0x8000000000000acec0e20453800000000000124924d3cb5a800000000000088ec1432c06 <|
  consChunk 288 0x8000000000000bd842dfc602800000000000004e25aeb90e8000000000001487d584981d <|
  consChunk 288 0x800000000000071637d9361280000000000005c006522fd880000000000001d298d8962d <|
  consChunk 288 0x8000000000000020e985163c80000000000005fa20e2ef1c8000000000000072e19bbbab <|
  consChunk 288 0x80000000000000001a52962a8000000000000001e7d4a6f780000000000003edde2c3ed0 <|
  0x8000000000007ea8f015ab7b8000000000001e0e3de12d5e800000000000000015b5006d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2491` pass. -/
theorem node2491_first : firstCheck 2491 node2491 = true := by
  cega

/-- The fields `13` to `24` of the node `2491` pass. -/
theorem node2491_second : fieldsCheck 13 12 2491 node2491 = true := by
  cega

/-- The stored value of the node `2492`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2492 : ℕ :=
  consChunk 288 0x7ffffffffffffffab8ae29ad7ffffffffffffff66a0f7406800000000000000301902e43 <|
  consChunk 288 0x7ffffffffffffffd2d70ccba800000000000000309cf6cbd80000000000000046212dfc2 <|
  consChunk 288 0x8000000000000001b2ae85317fffffffffffffff1376bb028000000000000001c805704e <|
  consChunk 288 0x7fffffffffffffff92bd6a2f800000000000000105ed87e77ffffffffffffffedde49ba9 <|
  consChunk 288 0x8000000000000000b0b2f9b680000000000000007d0fb92f7fffffffffffffff5fbb21d9 <|
  consChunk 288 0x80000000000000003266a5817fffffffffffffff7e9ce3137fffffffffffffffea9ca453 <|
  consChunk 288 0x8000000000000000197896517fffffffffffffff98a3c53a80000000000000005bc594ab <|
  consChunk 288 0x80000000000000004caaff7280000000000000000cfbb61180000000000000005c174c4c <|
  consChunk 288 0x8000000000129c268914cc9580000000004cce6dd4a5734a7ffffffffffffffffdcb17b3 <|
  consChunk 288 0x800000000001b37718e72c968000000000036b9313e1206c800000000004eec3816ecd2e <|
  consChunk 288 0x8000000000002fa8c293cc3d8000000000009413d357adb780000000000162b47797c4b7 <|
  consChunk 288 0x8000000000002dcd608b21ad8000000000003ce056cb7ef4800000000000804067e80753 <|
  consChunk 288 0x8000000000000af785a535598000000000001296f9270f0d80000000000008b3b687d705 <|
  consChunk 288 0x8000000000000c0867525814800000000000004eded3def080000000000014ddc1b0d693 <|
  consChunk 288 0x80000000000007346540f93d80000000000005d59dd3862180000000000001db45358c7d <|
  consChunk 288 0x800000000000002125919340800000000000061251e6299f800000000000007420c9423e <|
  consChunk 288 0x80000000000000001abbd19c8000000000000001e622951d80000000000003fd68e5c31a <|
  0x8000000000007eed0baf23138000000000001e2d90e4d5a5800000000000000015c97ff5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2492` pass. -/
theorem node2492_first : firstCheck 2492 node2492 = true := by
  cega

/-- The fields `13` to `24` of the node `2492` pass. -/
theorem node2492_second : fieldsCheck 13 12 2492 node2492 = true := by
  cega

/-- The stored value of the node `2493`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2493 : ℕ :=
  consChunk 288 0x7ffffffffffffffaa4514d967ffffffffffffff645287b3680000000000000030dd7126b <|
  consChunk 288 0x7ffffffffffffffd226e348380000000000000031597715980000000000000047311a6a4 <|
  consChunk 288 0x8000000000000001b9584d507fffffffffffffff0fce406e8000000000000001cef549af <|
  consChunk 288 0x7fffffffffffffff9103f01a800000000000000109f73c697ffffffffffffffed96e6fc5 <|
  consChunk 288 0x8000000000000000b371b13680000000000000007eebd1437fffffffffffffff5d4388c2 <|
  consChunk 288 0x80000000000000003333daaf7fffffffffffffff7ca3f0247fffffffffffffffea56fa99 <|
  consChunk 288 0x800000000000000019d295cb7fffffffffffffff970504cc80000000000000005d2144d8 <|
  consChunk 288 0x80000000000000004dd5679a80000000000000000d2385cf80000000000000005d7cb8e1 <|
  consChunk 288 0x800000000012e00df5da36ef80000000004d510ab3e3f9957ffffffffffffffffdcb9054 <|
  consChunk 288 0x800000000001ba20c7d1fee380000000000378d633254df080000000000501c45a4694fa <|
  consChunk 288 0x80000000000030575e5a7f098000000000009661fc032ce080000000000168282074de1c <|
  consChunk 288 0x8000000000002e85f091c7da8000000000003dd68fe9c370800000000000823f34c9f65d <|
  consChunk 288 0x8000000000000b20e968293780000000000012e363c58bb280000000000008d7f1a7a0cc <|
  consChunk 288 0x8000000000000c384455dd30800000000000004fba48a96d80000000000015329d7178cd <|
  consChunk 288 0x800000000000075216e2b4c280000000000005eb8ac1d92b80000000000001e3903fc492 <|
  consChunk 288 0x800000000000002174fb7f1c800000000000062a64c077e78000000000000075858caa37 <|
  consChunk 288 0x80000000000000001b269a938000000000000001e7231721800000000000040cfd12eb6f <|
  0x8000000000007f31472ca5588000000000001e4d0265b1c8800000000000000015de0b82

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2493` pass. -/
theorem node2493_first : firstCheck 2493 node2493 = true := by
  cega

/-- The fields `13` to `24` of the node `2493` pass. -/
theorem node2493_second : fieldsCheck 13 12 2493 node2493 = true := by
  cega

/-- The stored value of the node `2494`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2494 : ℕ :=
  consChunk 288 0x7ffffffffffffffa8fd9e7147ffffffffffffff61fed330d80000000000000031a205e39 <|
  consChunk 288 0x7ffffffffffffffd176801d2800000000000000321636e2e8000000000000004842421e6 <|
  consChunk 288 0x8000000000000001bffc3ace7fffffffffffffff0c238d1d8000000000000001d5de0ce1 <|
  consChunk 288 0x7fffffffffffffff8f51554480000000000000010dfa4fdc7ffffffffffffffed5027c5d <|
  consChunk 288 0x8000000000000000b62af466800000000000000080cf17c07fffffffffffffff5ad53fec <|
  consChunk 288 0x800000000000000033f849cb7fffffffffffffff7aac6ef67fffffffffffffffea097530 <|
  consChunk 288 0x80000000000000001a33fce47fffffffffffffff956ae1f880000000000000005e823afc <|
  consChunk 288 0x80000000000000004f013e2180000000000000000d520df180000000000000005ee15c61 <|
  consChunk 288 0x80000000001324446802d34280000000004dd4495a81a6717ffffffffffffffffdc701b6 <|
  consChunk 288 0x800000000001c0bab0378029800000000003860bd7ba051f80000000000514b800932d13 <|
  consChunk 288 0x8000000000003104cc89803a80000000000098a505c5efbc8000000000016d8d7320d6a1 <|
  consChunk 288 0x8000000000002f39ecec772d8000000000003ec601a951ce80000000000084344a142b84 <|
  consChunk 288 0x8000000000000b4af8616e51800000000000132cf843679c80000000000008fabf992b57 <|
  consChunk 288 0x8000000000000c675302ae978000000000000050c99e179d8000000000001585266ab441 <|
  consChunk 288 0x800000000000076ecaede5958000000000000601d42f41a980000000000001eb2e3fa735 <|
  consChunk 288 0x8000000000000021e16280d08000000000000642187828738000000000000077222b3416 <|
  consChunk 288 0x80000000000000001b92f6da8000000000000001ebe11a41800000000000041c822c4229 <|
  0x8000000000007f75cdf4c15d8000000000001e6ca73340e3800000000000000015f2944c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2494` pass. -/
theorem node2494_first : firstCheck 2494 node2494 = true := by
  cega

/-- The fields `13` to `24` of the node `2494` pass. -/
theorem node2494_second : fieldsCheck 13 12 2494 node2494 = true := by
  cega

/-- The stored value of the node `2495`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2495 : ℕ :=
  consChunk 288 0x7ffffffffffffffa7b4d4ab27ffffffffffffff5fa625e0f80000000000000032666c9f6 <|
  consChunk 288 0x7ffffffffffffffd0c62ae9680000000000000032d2ea816800000000000000495456c0b <|
  consChunk 288 0x8000000000000001c69672c17fffffffffffffff087803f48000000000000001dcbb97fc <|
  consChunk 288 0x7fffffffffffffff8da75c33800000000000000111f3f65c7ffffffffffffffed0a43ce1 <|
  consChunk 288 0x8000000000000000b8dcb854800000000000000082b9c0327fffffffffffffff5872b992 <|
  consChunk 288 0x800000000000000034b254f57fffffffffffffff78b777777fffffffffffffffe9b311f3 <|
  consChunk 288 0x80000000000000001a9db3bb7fffffffffffffff93d6c4cb80000000000000005fe8a03e <|
  consChunk 288 0x8000000000000000502e33ec80000000000000000d8834368000000000000000604479ae <|
  consChunk 288 0x80000000001368b62e48804780000000004e5815f730f4a37ffffffffffffffffdbcae91 <|
  consChunk 288 0x800000000001c73ee0e592b5800000000003932b6474ca498000000000052792930de832 <|
  consChunk 288 0x80000000000031b07fa981578000000000009ad9ff82f06b80000000000172df7f3f1d02 <|
  consChunk 288 0x8000000000002fe841bb3f808000000000003fad16bace2a800000000000861d26c177b3 <|
  consChunk 288 0x8000000000000b75b8afbda8800000000000137319b379b2800000000000091bd4a5a1c1 <|
  consChunk 288 0x8000000000000c9559f8a46b8000000000000052146a75a280000000000015d4d4d125a4 <|
  consChunk 288 0x800000000000078a4a86862180000000000006187d72f5ae80000000000001f1fe248168 <|
  consChunk 288 0x80000000000000226ec02b3a8000000000000659511f58838000000000000078fe742463 <|
  consChunk 288 0x80000000000000001c00ec578000000000000001f4c47c3e800000000000042bedf5d77a <|
  0x8000000000007fbaa4d695538000000000001e8c84de4cb3800000000000000016071680

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2495` pass. -/
theorem node2495_first : firstCheck 2495 node2495 = true := by
  cega

/-- The fields `13` to `24` of the node `2495` pass. -/
theorem node2495_second : fieldsCheck 13 12 2495 node2495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
