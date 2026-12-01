/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0817
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6632` to `6639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6632` to `6639`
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

* `node6632` to `node6639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6632_first`, `_second` to `node6639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6632 : ℕ :=
  consChunk 288 0x7fffffffffffffe2c9870d6a7fffffffffffffc8a0cc1126800000000000000b407d1a4b <|
  consChunk 288 0x7fffffffffffffefeaed2e098000000000000010d751a0a78000000000000018fa924864 <|
  consChunk 288 0x8000000000000009a59cb3917ffffffffffffffaa5c22f8c8000000000000009d27b32d8 <|
  consChunk 288 0x7ffffffffffffffd8375d3558000000000000005d18c649e7ffffffffffffff9b8e5ac39 <|
  consChunk 288 0x8000000000000003fbf8d6d28000000000000002c06817a77ffffffffffffffc9d808351 <|
  consChunk 288 0x8000000000000001052587d07ffffffffffffffd2f5a93f87fffffffffffffff8fd73b6a <|
  consChunk 288 0x800000000000000096ba6de27ffffffffffffffda5a75e848000000000000001ff734ea7 <|
  consChunk 288 0x8000000000000001b95b4e9d8000000000000000499a303f8000000000000001f99c9e6c <|
  consChunk 288 0x800000000063fba3e2f9112280000000000757597980c6c27ffffffffffffffff8a3e5e1 <|
  consChunk 288 0x8000000000091be8b76b12fb8000000000130d9c43a1bb7a800000000019ce103987e60a <|
  consChunk 288 0x800000000000d903fe7ed8578000000000032b25f7dbacd1800000000007b4c9fb6bef71 <|
  consChunk 288 0x800000000000fe7c17b33a7980000000000148b1de254eb9800000000002c8e378892571 <|
  consChunk 288 0x8000000000003c619379d32080000000000064ed17594bf28000000000003083911947b0 <|
  consChunk 288 0x80000000000041b9e38a3bba80000000000001ab604860a7800000000000747ebfd11013 <|
  consChunk 288 0x800000000000285c82bed44c8000000000002032f545606e8000000000000a37ea9af545 <|
  consChunk 288 0x80000000000000b7da10b6d98000000000002116e9af59e08000000000000266ff2b3cdc <|
  consChunk 288 0x8000000000000000acf721ec80000000000000111ecd51088000000000001647af80615f <|
  0x800000000000938900cb1ff080000000000026d5d29f297380000000000000002b6eb8a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6632` pass. -/
theorem node6632_first : firstCheck 6632 node6632 = true := by
  cega

/-- The fields `13` to `24` of the node `6632` pass. -/
theorem node6632_second : fieldsCheck 13 12 6632 node6632 = true := by
  cega

/-- The stored value of the node `6633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6633 : ℕ :=
  consChunk 288 0x7fffffffffffffe26760b8bb7fffffffffffffc7e2b8e500800000000000000b690e2aa7 <|
  consChunk 288 0x7fffffffffffffefb41adf8580000000000000110f996dd280000000000000194fd870fa <|
  consChunk 288 0x8000000000000009c6352f5e7ffffffffffffffa92c0f3b18000000000000009f2c3d2fa <|
  consChunk 288 0x7ffffffffffffffd7ae4d3e48000000000000005e52c30b27ffffffffffffff9a43285a3 <|
  consChunk 288 0x8000000000000004099dd5f18000000000000002c9d82b227ffffffffffffffc92bb36a9 <|
  consChunk 288 0x8000000000000001081ba5397ffffffffffffffd25fa304d7fffffffffffffff8e4fcde0 <|
  consChunk 288 0x800000000000000098f9fa637ffffffffffffffd9d89afa780000000000000020636e006 <|
  consChunk 288 0x8000000000000001bf52cb4c80000000000000004ab7550880000000000000020017e5ef <|
  consChunk 288 0x80000000006548082a456fd5800000000007722bb0d5d5277ffffffffffffffff8868752 <|
  consChunk 288 0x8000000000093989710e867d8000000000134c37c2bef2cd80000000001a229aa1948ef0 <|
  consChunk 288 0x800000000000dbe3e679f49b800000000003354de084e4d4800000000007cdf0fa7701a0 <|
  consChunk 288 0x80000000000101ab1020b6dc8000000000014cc5c27706f6800000000002d1dd46c60a7f <|
  consChunk 288 0x8000000000003d2c0cdf9b4d80000000000066296377efd8800000000000311fb6567a06 <|
  consChunk 288 0x800000000000428da86d7eeb80000000000001b2329e537480000000000075f6000e5c65 <|
  consChunk 288 0x80000000000028dea47b3a0f800000000000209e7b56cfc98000000000000a56795d30eb <|
  consChunk 288 0x80000000000000badd83d71480000000000021818cfb6a6a800000000000027069519f1b <|
  consChunk 288 0x8000000000000000af93e1b380000000000000119f2d82268000000000001691605575d4 <|
  0x8000000000009407bf3c26148000000000002718c482220c80000000000000002b789100

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6633` pass. -/
theorem node6633_first : firstCheck 6633 node6633 = true := by
  cega

/-- The fields `13` to `24` of the node `6633` pass. -/
theorem node6633_second : fieldsCheck 13 12 6633 node6633 = true := by
  cega

/-- The stored value of the node `6634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6634 : ℕ :=
  consChunk 288 0x7fffffffffffffe204129f107fffffffffffffc7224224a4800000000000000b92199d7e <|
  consChunk 288 0x7fffffffffffffef7ca282428000000000000011488496d08000000000000019a62719c0 <|
  consChunk 288 0x8000000000000009e72b90f37ffffffffffffffa7f8193a1800000000000000a1363476b <|
  consChunk 288 0x7ffffffffffffffd723bf3788000000000000005f902e1547ffffffffffffff98f49835c <|
  consChunk 288 0x8000000000000004176a06758000000000000002d367d1d97ffffffffffffffc87ddfeca <|
  consChunk 288 0x80000000000000010b1404707ffffffffffffffd1c7f8cdf7fffffffffffffff8cc09f40 <|
  consChunk 288 0x80000000000000009b449b727ffffffffffffffd9554ccb380000000000000020d10aa1f <|
  consChunk 288 0x8000000000000001c55d837b80000000000000004bdb50f7800000000000000206a4bd78 <|
  consChunk 288 0x8000000000669837e39ea1788000000000078d5417c399c67ffffffffffffffff866b8fd <|
  consChunk 288 0x8000000000095771b093b53a8000000000138b77f2be054180000000001a780333e02d08 <|
  consChunk 288 0x800000000000decba68ad5808000000000033f8ab3d144c2800000000007e7550a08be49 <|
  consChunk 288 0x80000000000104e01a4394de80000000000150e0cb0c7bf2800000000002daea0faa00ad <|
  consChunk 288 0x8000000000003df9169485ba80000000000067675edbd92980000000000031bcd8461947 <|
  consChunk 288 0x800000000000436334a5121280000000000001b939e7ee3a80000000000077700732b329 <|
  consChunk 288 0x8000000000002961ab903c33800000000000210b5c33dfc68000000000000a74f84e536c <|
  consChunk 288 0x80000000000000bdfbbccf5a80000000000021ed1828db76800000000000027a0ec1ffc5 <|
  consChunk 288 0x8000000000000000b23af32e800000000000001226130e8380000000000016dbd7bdc9b9 <|
  0x8000000000009486c98dab27800000000000275c18cd807580000000000000002b8288d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6634` pass. -/
theorem node6634_first : firstCheck 6634 node6634 = true := by
  cega

/-- The fields `13` to `24` of the node `6634` pass. -/
theorem node6634_second : fieldsCheck 13 12 6634 node6634 = true := by
  cega

/-- The stored value of the node `6635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6635 : ℕ :=
  consChunk 288 0x7fffffffffffffe19f6232d87fffffffffffffc65f2778bb800000000000000bbbd54b21 <|
  consChunk 288 0x7fffffffffffffef44562f39800000000000001182431ac98000000000000019fdb37820 <|
  consChunk 288 0x800000000000000a08a588a37ffffffffffffffa6bf59539800000000000000a34814a1d <|
  consChunk 288 0x7ffffffffffffffd696ab02c80000000000000060d2b3a627ffffffffffffff97a09f625 <|
  consChunk 288 0x80000000000000042570ef5d8000000000000002dd1688a07ffffffffffffffc7cd27396 <|
  consChunk 288 0x80000000000000010e1cf3ea7ffffffffffffffd12e0025a7fffffffffffffff8b32445f <|
  consChunk 288 0x80000000000000009d92cdb37ffffffffffffffd8cfb6696800000000000000214002fee <|
  consChunk 288 0x8000000000000001cb7f07ea80000000000000004cfe7f1d80000000000000020d4a54d5 <|
  consChunk 288 0x800000000067ed02ea87b882800000000007a9041c5445647ffffffffffffffff84ad729 <|
  consChunk 288 0x80000000000975d33c322b3b800000000013cbaab3a234e980000000001aceaf322a4348 <|
  consChunk 288 0x800000000000e1bf984015bc80000000000349f502b7e40d8000000000080121415c7ea7 <|
  consChunk 288 0x800000000001082452c51d0c800000000001550fd44dc73d800000000002e41f4a3ec5d0 <|
  consChunk 288 0x8000000000003ec89378db7180000000000068abfa148859800000000000325d634ef286 <|
  consChunk 288 0x800000000000443c65a9463e80000000000001c0385f312f80000000000078f14a120495 <|
  consChunk 288 0x80000000000029e75f86ab8f800000000000217985f3df998000000000000a9468edaac1 <|
  consChunk 288 0x80000000000000c1107c4a4b800000000000225a71773bc68000000000000283b0bef0c6 <|
  consChunk 288 0x8000000000000000b4ec819b8000000000000012ae01f7248000000000001727703e6108 <|
  0x80000000000095061f552478800000000000279fcfae8c5080000000000000002b8ca0bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6635` pass. -/
theorem node6635_first : firstCheck 6635 node6635 = true := by
  cega

/-- The fields `13` to `24` of the node `6635` pass. -/
theorem node6635_second : fieldsCheck 13 12 6635 node6635 = true := by
  cega

/-- The stored value of the node `6636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6636 : ℕ :=
  consChunk 288 0x7fffffffffffffe1391adff07fffffffffffffc5992e7b96800000000000000be67125f0 <|
  consChunk 288 0x7fffffffffffffef0b0cb19d8000000000000011bd000969800000000000001a56ad6c82 <|
  consChunk 288 0x800000000000000a2ac4e0c47ffffffffffffffa580ff038800000000000000a564175de <|
  consChunk 288 0x7ffffffffffffffd60624816800000000000000621bd3fb47ffffffffffffff9645696b4 <|
  consChunk 288 0x800000000000000433c413dd8000000000000002e6e3ddc67ffffffffffffffc7184848c <|
  consChunk 288 0x800000000000000111433fdf7ffffffffffffffd091204137fffffffffffffff89ac6876 <|
  consChunk 288 0x80000000000000009fddd8c17ffffffffffffffd8471915480000000000000021b05003c <|
  consChunk 288 0x8000000000000001d1ba848f80000000000000004e1a0a998000000000000002140f1e0e <|
  consChunk 288 0x8000000000694726f8ad9cb8800000000007c5660da1d0537ffffffffffffffff8389758 <|
  consChunk 288 0x80000000000994db2abe45a98000000000140d16a7d0050380000000001b26fa69ca1227 <|
  consChunk 288 0x800000000000e4c3a6fc7bd880000000000354a30c7e15a08000000000081b7c9eb81f7e <|
  consChunk 288 0x8000000000010b7ff524fc5d800000000001595e7ce7b278800000000002ed905d906c35 <|
  consChunk 288 0x8000000000003f9a6a0b1d2880000000000069fbac65f05b800000000000330384c4f199 <|
  consChunk 288 0x800000000000451aebb3045a80000000000001c6f56ca9a78000000000007a7dcd7565bc <|
  consChunk 288 0x8000000000002a715a4a1e5280000000000021e8e8ee2c698000000000000ab5b3871d83 <|
  consChunk 288 0x80000000000000c3fa835b6c80000000000022ca69c9beed800000000000028d16652152 <|
  consChunk 288 0x8000000000000000b7a8b8f88000000000000013319a116e80000000000017747b86810f <|
  0x8000000000009585cd7ee14380000000000027e3f0e11a8980000000000000002b96d10d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6636` pass. -/
theorem node6636_first : firstCheck 6636 node6636 = true := by
  cega

/-- The fields `13` to `24` of the node `6636` pass. -/
theorem node6636_second : fieldsCheck 13 12 6636 node6636 = true := by
  cega

/-- The stored value of the node `6637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6637 : ℕ :=
  consChunk 288 0x7fffffffffffffe0d118c4bf7fffffffffffffc4d02dc0f7800000000000000c120d1180 <|
  consChunk 288 0x7fffffffffffffeed0aa13728000000000000011f8d883e3800000000000001ab135c76f <|
  consChunk 288 0x800000000000000a4da05afd7ffffffffffffffa43c7b653800000000000000a78bbb298 <|
  consChunk 288 0x7ffffffffffffffd5718e167800000000000000636c91a887ffffffffffffff94e1bcb1b <|
  consChunk 288 0x8000000000000004426f3b988000000000000002f0cfa09d7ffffffffffffffc65e6d057 <|
  consChunk 288 0x8000000000000001148f63e67ffffffffffffffcff0f25767fffffffffffffff88341a92 <|
  consChunk 288 0x8000000000000000a22150837ffffffffffffffd7baf4e138000000000000002221edd95 <|
  consChunk 288 0x8000000000000001d8121d1a80000000000000004f2972de80000000000000021af76f3f <|
  consChunk 288 0x80000000006aa728c3a23ff1800000000007e2940652c7837ffffffffffffffff833c75a <|
  consChunk 288 0x800000000009b4a837dee5da8000000000144fec30525a7780000000001b8123b0863307 <|
  consChunk 288 0x800000000000e7da7a8c072f8000000000035fa3f16e410a8000000000083681ab1dcf63 <|
  consChunk 288 0x8000000000010ef89490e44d8000000000015dd4a254e4ac800000000002f74a719276e5 <|
  consChunk 288 0x800000000000406e8bac3b0f8000000000006b597c510b5180000000000033b0b2790648 <|
  consChunk 288 0x80000000000045ffec7371f680000000000001cd4a8f602c8000000000007c1847eb8443 <|
  consChunk 288 0x8000000000002b00af8e56e080000000000022597bfb6fee8000000000000ad9752bd2e3 <|
  consChunk 288 0x80000000000000c6a3388754800000000000233d8f84482d80000000000002961996a0a5 <|
  consChunk 288 0x8000000000000000ba6fc6058000000000000013acfe489680000000000017c330f5f34e <|
  0x8000000000009605e53b530080000000000028288648cf5180000000000000002ba10ff9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6637` pass. -/
theorem node6637_first : firstCheck 6637 node6637 = true := by
  cega

/-- The fields `13` to `24` of the node `6637` pass. -/
theorem node6637_second : fieldsCheck 13 12 6637 node6637 = true := by
  cega

/-- The stored value of the node `6638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6638 : ℕ :=
  consChunk 288 0x7fffffffffffffe0674fe56d7fffffffffffffc404144654800000000000000c3eb21c79 <|
  consChunk 288 0x7fffffffffffffee95255f65800000000000001235d5ad73800000000000001b0d57bc3e <|
  consChunk 288 0x800000000000000a713ee0887ffffffffffffffa2f19dd99800000000000000a9bf717fc <|
  consChunk 288 0x7ffffffffffffffd4d8ba9e680000000000000064c53a61b7ffffffffffffff93753e2c7 <|
  consChunk 288 0x80000000000000045175efd68000000000000002fada03bb7ffffffffffffffc59f59478 <|
  consChunk 288 0x80000000000000011803a4b87ffffffffffffffcf4d576ee7fffffffffffffff86caa778 <|
  consChunk 288 0x8000000000000000a45c1afb7ffffffffffffffd72b2417c8000000000000002294ddba4 <|
  consChunk 288 0x8000000000000001de8681688000000000000000502b92a1800000000000000222049618 <|
  consChunk 288 0x80000000006c0d392d8f8a358000000000080092570f1d167ffffffffffffffff83d72ce <|
  consChunk 288 0x800000000009d54426610dc3800000000014943b236fc7c180000000001bdd3f89f54c68 <|
  consChunk 288 0x800000000000eb04e67c73c28000000000036afc69f2750c8000000000085238c41751f3 <|
  consChunk 288 0x800000000001128fe576c62d8000000000016274aa59291e8000000000030151944d4a0b <|
  consChunk 288 0x8000000000004144f9b1ea2d8000000000006cc656ca0cee8000000000003465598f5136 <|
  consChunk 288 0x80000000000046ebc3677a6480000000000001d32c8ba6428000000000007dc18acaebe7 <|
  consChunk 288 0x8000000000002b95b0e284d180000000000022cb3f73fb168000000000000affddd1f7f5 <|
  consChunk 288 0x80000000000000c9041d57e180000000000023b40fb48d89800000000000029eafffa578 <|
  consChunk 288 0x8000000000000000bd41d64e80000000000000141ef3a3f48000000000001813a1dd29d0 <|
  0x80000000000096866fcf3c11800000000000286d95ba78f380000000000000002bab5846

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6638` pass. -/
theorem node6638_first : firstCheck 6638 node6638 = true := by
  cega

/-- The fields `13` to `24` of the node `6638` pass. -/
theorem node6638_second : fieldsCheck 13 12 6638 node6638 = true := by
  cega

/-- The stored value of the node `6639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6639 : ℕ :=
  consChunk 288 0x7fffffffffffffdffbce39bc7fffffffffffffc334eb9e29800000000000000c6c50a463 <|
  consChunk 288 0x7fffffffffffffee588a4b85800000000000001273eae910800000000000001b6b06fb60 <|
  consChunk 288 0x800000000000000a95961af67ffffffffffffffa1a09c5f3800000000000000abfe86dae <|
  consChunk 288 0x7ffffffffffffffd43bf7350800000000000000662556a887ffffffffffffff9200854c5 <|
  consChunk 288 0x800000000000000460d2be9c80000000000000030503aa527ffffffffffffffc4db78bb1 <|
  consChunk 288 0x80000000000000011b9b7fb47ffffffffffffffcea67ebb77fffffffffffffff856d424d <|
  consChunk 288 0x8000000000000000a690bf8f7ffffffffffffffd697e33a4800000000000000230926b78 <|
  consChunk 288 0x8000000000000001e516d23980000000000000005122ee4b80000000000000022934924b <|
  consChunk 288 0x80000000006d792c81a740768000000000081f4ea9bcfc617ffffffffffffffff853a05a <|
  consChunk 288 0x800000000009f6a1a3c057ac800000000014d9ef82778cc780000000001c3b33e8762488 <|
  consChunk 288 0x800000000000ee41bdea23bc80000000000376a5b830f0c48000000000086e964baae109 <|
  consChunk 288 0x80000000000116435a7fd334800000000001673af74239868000000000030b9fd189a540 <|
  consChunk 288 0x800000000000421dc722239c8000000000006e40d8c5bc7a8000000000003520c5a327e5 <|
  consChunk 288 0x80000000000047dded98da1e80000000000001d8ae75564b8000000000007f7852b1ec9b <|
  consChunk 288 0x8000000000002c2fdb25b89b800000000000233e3e3e44e68000000000000b28a54459dc <|
  consChunk 288 0x80000000000000cb2892aaac800000000000242dac3be50080000000000002a6ede6a4ae <|
  consChunk 288 0x8000000000000000c01f18348000000000000014894702fa8000000000001865b60f6bbb <|
  0x80000000000097075bc3627c80000000000028b315d003fb80000000000000002bb5b54c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6639` pass. -/
theorem node6639_first : firstCheck 6639 node6639 = true := by
  cega

/-- The fields `13` to `24` of the node `6639` pass. -/
theorem node6639_second : fieldsCheck 13 12 6639 node6639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
