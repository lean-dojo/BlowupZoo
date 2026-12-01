/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `24` to `31` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `24` to `31`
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

* `node0024` to `node0031`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0024_first`, `_second` to `node0031_first`, `_second`: the two tests of a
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

/-- The stored value of the node `24`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0024 : ℕ :=
  consChunk 288 0x800000000000000245c9f5b68000000000000002546b49787ffffffffffffffde02ad44f <|
  consChunk 288 0x8000000000000001f90a4d3d7ffffffffffffffdfc918b0f7ffffffffffffffde397a694 <|
  consChunk 288 0x7ffffffffffffffe254972518000000000000000a2436c547ffffffffffffffe23e2d812 <|
  consChunk 288 0x80000000000000012acb7fe07ffffffffffffffe7c7af43f8000000000000001ca20213a <|
  consChunk 288 0x7ffffffffffffffebbaf3c4b8000000000000001651ba1f980000000000000016c593723 <|
  consChunk 288 0x7ffffffffffffffe55192694800000000000000030413f747ffffffffffffffeb4c16a3f <|
  consChunk 288 0x80000000000000018340be558000000000000001322f53a18000000000000000bdb62c7a <|
  consChunk 288 0x7fffffffffffffff8d667a8280000000000000017583b00c7fffffffffffffff7e000d2f <|
  consChunk 288 0x80000000001ae8346029c8218000000000166329ccdb29a47ffffffffffffffeaadda83a <|
  consChunk 288 0x8000000000147d875ad70bf88000000000167bcf1bf6a35880000000001a2499f3a88746 <|
  consChunk 288 0x8000000000020712e6a8f55c80000000001185669deb1996800000000013b37bb6535617 <|
  consChunk 288 0x80000000000ba26056347b5d8000000000103d5ca6118c318000000000116f7f745f3488 <|
  consChunk 288 0x800000000009e62a7113f29680000000000a4a3cda8991c8800000000006e9736fe9188f <|
  consChunk 288 0x80000000000031c79f467358800000000008819d8f36f6018000000000082903aae14a17 <|
  consChunk 288 0x8000000000074b4648ddcc99800000000002cb6368a9b0ab80000000000e230687d8a861 <|
  consChunk 288 0x80000000000ad4d0c1a622ea80000000000157454ddb1b6b80000000000ba18a43521cd4 <|
  consChunk 288 0x800000000000000000c9a1d580000000000909d4deae751a8000000000010d5155f41227 <|
  0x8000000000000a9241b0ac248000000000000ab41d8f14e48000000000000000003948f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `24` pass. -/
theorem node0024_first : firstCheck 24 node0024 = true := by
  cega

/-- The fields `13` to `24` of the node `24` pass. -/
theorem node0024_second : fieldsCheck 13 12 24 node0024 = true := by
  cega

/-- The stored value of the node `25`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0025 : ℕ :=
  consChunk 288 0x800000000000000275f90c4180000000000000028610ca597ffffffffffffffdb2c4d470 <|
  consChunk 288 0x800000000000000221d77c027ffffffffffffffdd283e7bc7ffffffffffffffdb723a475 <|
  consChunk 288 0x7ffffffffffffffdffee82aa8000000000000000af22e7547ffffffffffffffdfddd5337 <|
  consChunk 288 0x80000000000000014180d29a7ffffffffffffffe5f02b4ba8000000000000001ed9b8681 <|
  consChunk 288 0x7ffffffffffffffea42e0eea800000000000000181530f5980000000000000018749ab08 <|
  consChunk 288 0x7ffffffffffffffe36384fba8000000000000000329f06bf7ffffffffffffffe9c1ff29a <|
  consChunk 288 0x80000000000000019ee65fd9800000000000000146e7badf8000000000000000cbdc4a74 <|
  consChunk 288 0x7fffffffffffffff86f1e54980000000000000018efc828a7fffffffffffffff7653af44 <|
  consChunk 288 0x80000000001d213663ede81f8000000000183f02aaf50aa87ffffffffffffffe9440ec44 <|
  consChunk 288 0x8000000000161e38d103e4d68000000000184c7945c9b9c480000000001c4803db947603 <|
  consChunk 288 0x8000000000022e006a8defe5800000000012daae517c2c018000000000153c4cf20151c7 <|
  consChunk 288 0x80000000000c6edfa9dcdcc9800000000011663262da4e85800000000012b8f0d3f30561 <|
  consChunk 288 0x80000000000aa3fb0a3ba0fe80000000000af458c6f58ab980000000000762ea61762a93 <|
  consChunk 288 0x8000000000003317505de1a8800000000009105a098f52da800000000008aa1538da4f73 <|
  consChunk 288 0x800000000007adff9e4f5a1a800000000002fab274da226280000000000f01e2dc2d49b6 <|
  consChunk 288 0x80000000000b695e1fcf55bb80000000000164e97d6d11fc80000000000c53654708144e <|
  consChunk 288 0x800000000000000000da6a7a8000000000097d622945dad7800000000001174990d0bac6 <|
  0x8000000000000ad7a0e2c9458000000000000afaf0b28f698000000000000000003ba97b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `25` pass. -/
theorem node0025_first : firstCheck 25 node0025 = true := by
  cega

/-- The fields `13` to `24` of the node `25` pass. -/
theorem node0025_second : fieldsCheck 13 12 25 node0025 = true := by
  cega

/-- The stored value of the node `26`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0026 : ℕ :=
  consChunk 288 0x8000000000000002a7ea1e6f8000000000000002b990ffc17ffffffffffffffd83a6f898 <|
  consChunk 288 0x80000000000000024bf533fd7ffffffffffffffda709401e7ffffffffffffffd891dd494 <|
  consChunk 288 0x7ffffffffffffffdd98a7e7d8000000000000000bc62467f7ffffffffffffffdd6b17190 <|
  consChunk 288 0x800000000000000158b4c3537ffffffffffffffe40e5c84d800000000000000211f9fc45 <|
  consChunk 288 0x7ffffffffffffffe8c5c592f80000000000000019e59369c8000000000000001a2aeb051 <|
  consChunk 288 0x7ffffffffffffffe16ef2e41800000000000000034d053f67ffffffffffffffe830cb931 <|
  consChunk 288 0x8000000000000001bad996ad80000000000000015ba4f0d18000000000000000da458a16 <|
  consChunk 288 0x7fffffffffffffff80b8b62c8000000000000001a88611557fffffffffffffff6edb6066 <|
  consChunk 288 0x80000000001f70117258542480000000001a2dab3f9847ca7ffffffffffffffe7db3b8d3 <|
  consChunk 288 0x800000000017cbd1b2f8219080000000001a2cf131ffe0f080000000001e7f73faf45840 <|
  consChunk 288 0x80000000000255b98a3bc66c80000000001437c9c50b8312800000000016cfd66b2db6cb <|
  consChunk 288 0x80000000000d3c3c664419158000000000129264764ec5d8800000000014081b98b0c870 <|
  consChunk 288 0x80000000000b6591555e66a180000000000b9d446e71cf39800000000007dce3550d6d79 <|
  consChunk 288 0x800000000000341e3e2bcf468000000000099e8a69694b8880000000000929334d312fad <|
  consChunk 288 0x8000000000080c52c207ffdb80000000000329ec62fa508f80000000000fdd5ace31bdaa <|
  consChunk 288 0x80000000000bf7c98f0761cd800000000001712ddc66654780000000000d019e438a7265 <|
  consChunk 288 0x800000000000000000ebd3b4800000000009ea91eaaabfe4800000000001202fefe8feb1 <|
  0x8000000000000b60c79b86e38000000000000b8621fa22788000000000000000003e09be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `26` pass. -/
theorem node0026_first : firstCheck 26 node0026 = true := by
  cega

/-- The fields `13` to `24` of the node `26` pass. -/
theorem node0026_second : fieldsCheck 13 12 26 node0026 = true := by
  cega

/-- The stored value of the node `27`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0027 : ℕ :=
  consChunk 288 0x8000000000000002db8c7d878000000000000002eedbe94b7ffffffffffffffd52dfc9cd <|
  consChunk 288 0x80000000000000027751c2fe7ffffffffffffffd7a32477f7ffffffffffffffd5996874f <|
  consChunk 288 0x7ffffffffffffffdb23139738000000000000000c9faefb27ffffffffffffffdae7139fd <|
  consChunk 288 0x80000000000000017058d74d7ffffffffffffffe2237cd96800000000000000237269e6c <|
  consChunk 288 0x7ffffffffffffffe744e8c4a8000000000000001bc24e0248000000000000001be73310f <|
  consChunk 288 0x7ffffffffffffffdf7569aff800000000000000036cc26ed7ffffffffffffffe6997ffbb <|
  consChunk 288 0x8000000000000001d703c8aa8000000000000001704f3b328000000000000000e8e9b373 <|
  consChunk 288 0x7fffffffffffffff7ac7fd778000000000000001c20637ef7fffffffffffffff67a59bad <|
  consChunk 288 0x800000000021d4c1c6233fa280000000001c2f3b00f889c87ffffffffffffffe674fe17a <|
  consChunk 288 0x80000000001985daabfb5d4180000000001c1ce1d1cc3a75800000000020cabdbd6a9ee4 <|
  consChunk 288 0x8000000000027e28a9be5e7b8000000000159c0a1b7dd2178000000000186d7d162c65d7 <|
  consChunk 288 0x80000000000e09c17a964b96800000000013c10fe49123c18000000000155c2d24270e27 <|
  consChunk 288 0x80000000000c2a870ad0077d80000000000c444d55cf483e80000000000856ef498b28a3 <|
  consChunk 288 0x80000000000034f1b841eaaa80000000000a2b92cb88a98b800000000009a5cd92f4ecce <|
  consChunk 288 0x80000000000865b78e02e4f280000000000358e2dbced0d0800000000010b45cf2cf1bf1 <|
  consChunk 288 0x80000000000c7f2be371a7448000000000017c1191859f2380000000000dab49a52f01f1 <|
  consChunk 288 0x800000000000000000fddbf080000000000a50a3ac90d9978000000000012806a9e49120 <|
  0x8000000000000be77c1224608000000000000c0e41c042da8000000000000000004069bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `27` pass. -/
theorem node0027_first : firstCheck 27 node0027 = true := by
  cega

/-- The fields `13` to `24` of the node `27` pass. -/
theorem node0027_second : fieldsCheck 13 12 27 node0027 = true := by
  cega

/-- The stored value of the node `28`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0028 : ℕ :=
  consChunk 288 0x800000000000000310ce4a87800000000000000325e03cb97ffffffffffffffd207f18eb <|
  consChunk 288 0x8000000000000002a3dabe987ffffffffffffffd4c10850f7ffffffffffffffd289f05cc <|
  consChunk 288 0x7ffffffffffffffd89f70fe68000000000000000d7e614627ffffffffffffffd852f4c27 <|
  consChunk 288 0x8000000000000001885e54f67ffffffffffffffe030cc2cf80000000000000025d0c1269 <|
  consChunk 288 0x7ffffffffffffffe5c1966f58000000000000001daacd40a8000000000000001da81c386 <|
  consChunk 288 0x7ffffffffffffffdd787a55d800000000000000038894ccb7ffffffffffffffe4fd22138 <|
  consChunk 288 0x8000000000000001f34e4d4d800000000000000184cea99c8000000000000000f7c09ff3 <|
  consChunk 288 0x7fffffffffffffff752ce5588000000000000001db62ccb57fffffffffffffff60c105b8 <|
  consChunk 288 0x8000000000244d9ccb6338fb80000000001e4245465ee1697ffffffffffffffe512f3081 <|
  consChunk 288 0x80000000001b4afa6dba20a780000000001e1ad7e86a31ba8000000000232832ff64b245 <|
  consChunk 288 0x800000000002a72898a9a03b800000000017063ec3f82f6480000000001a13ee06c70846 <|
  consChunk 288 0x80000000000ed696d5154b28800000000014f10f5fcc1785800000000016b3eebbace1ae <|
  consChunk 288 0x80000000000cf274e71908cb80000000000ce8b138b9bf1a800000000008d0939b24ec88 <|
  consChunk 288 0x80000000000035a4a64fc33680000000000ab6da1e58c58780000000000a1f4d64b798d2 <|
  consChunk 288 0x800000000008b9b3ee44fed280000000000387672ccb51d280000000001185e111342954 <|
  consChunk 288 0x80000000000cfeb146ff0a2b800000000001859adaf08abf80000000000e4f8746f46611 <|
  consChunk 288 0x80000000000000000110819480000000000aaeeb795ffa178000000000012ed6265561f3 <|
  0x8000000000000c668c8aca6a8000000000000c8ebd043cb580000000000000000042c973

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `28` pass. -/
theorem node0028_first : firstCheck 28 node0028 = true := by
  cega

/-- The fields `13` to `24` of the node `28` pass. -/
theorem node0028_second : fieldsCheck 13 12 28 node0028 = true := by
  cega

/-- The stored value of the node `29`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0029 : ℕ :=
  consChunk 288 0x8000000000000003479ef44480000000000000035e8dfc617ffffffffffffffcec937f86 <|
  consChunk 288 0x8000000000000002d17ecc677ffffffffffffffd1cb461947ffffffffffffffcf647684e <|
  consChunk 288 0x7ffffffffffffffd60ef80f88000000000000000e61d3b547ffffffffffffffd5afd5838 <|
  consChunk 288 0x8000000000000001a0b6dda97ffffffffffffffde378105180000000000000028395bc8c <|
  consChunk 288 0x7ffffffffffffffe43d13d8e8000000000000001f9e7cc4e8000000000000001f6c57bf1 <|
  consChunk 288 0x7ffffffffffffffdb79b0fbe800000000000000039fed5117ffffffffffffffe35cb4f92 <|
  consChunk 288 0x80000000000000020fa2ab2a8000000000000001990b9d9d800000000000000106c227ff <|
  consChunk 288 0x7fffffffffffffff6ff46e708000000000000001f481e6687fffffffffffffff5a3c0cdd <|
  consChunk 288 0x800000000026d843c9d0767080000000002064b44961d5dd7ffffffffffffffe3b6b2908 <|
  consChunk 288 0x80000000001d1986ab77287a80000000002024f1ca4e5a8e8000000000259587688311b9 <|
  consChunk 288 0x800000000002d08fe0e5f8a5800000000018751295f1af9280000000001bc19a5abeb2d5 <|
  consChunk 288 0x80000000000fa1e4371375678000000000162134e7a543d98000000000180e1343faa454 <|
  consChunk 288 0x80000000000dbcf328f1c32d80000000000d89b506f99396800000000009495842e46d43 <|
  consChunk 288 0x8000000000003649d53d6e5a80000000000b3fceb518d99680000000000a9524f2d65980 <|
  consChunk 288 0x80000000000907dff5c9e38a800000000003b54ac415cf6480000000001250f175aef6f9 <|
  consChunk 288 0x80000000000d759b7163193a8000000000018dd6bf8d089880000000000eed85e989db7c <|
  consChunk 288 0x80000000000000000123c2ff80000000000b04d2f62b70bb80000000000134ac7620f531 <|
  0x8000000000000cdb043a47228000000000000d049ef4fd608000000000000000004528e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `29` pass. -/
theorem node0029_first : firstCheck 29 node0029 = true := by
  cega

/-- The fields `13` to `24` of the node `29` pass. -/
theorem node0029_second : fieldsCheck 13 12 29 node0029 = true := by
  cega

/-- The stored value of the node `30`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0030 : ℕ :=
  consChunk 288 0x80000000000000037ff1abe2800000000000000398d909a67ffffffffffffffcb727e12f <|
  consChunk 288 0x8000000000000003002f51f57ffffffffffffffcec2b49227ffffffffffffffcc29c7bc6 <|
  consChunk 288 0x7ffffffffffffffd372be5438000000000000000f49ac06a7ffffffffffffffd2feab0b3 <|
  consChunk 288 0x8000000000000001b954f6ff7ffffffffffffffdc38bab958000000000000002aab0d8f7 <|
  consChunk 288 0x7ffffffffffffffe2b89543f800000000000000219cc5d798000000000000002132aa7d5 <|
  consChunk 288 0x7ffffffffffffffd97a8de8c80000000000000003b2482267ffffffffffffffe1b93612e <|
  consChunk 288 0x80000000000000022beac5a68000000000000001acef46c8800000000000000115e6060d <|
  consChunk 288 0x7fffffffffffffff6b2b27cf80000000000000020d4a130b7fffffffffffffff54248964 <|
  consChunk 288 0x80000000002973201c3fecd38000000000229523e039cbfe7ffffffffffffffe261cd508 <|
  consChunk 288 0x80000000001ef057a3671f9a80000000002239e6b8600534800000000028112df918a745 <|
  consChunk 288 0x800000000002fa404269a2cc800000000019e78bfe631bc280000000001d756723e65c71 <|
  consChunk 288 0x8000000000106afcdcf5d11c800000000017509400613d2a800000000019699eef10bf5a <|
  consChunk 288 0x80000000000e899a5282a60880000000000e26c074a1dc0e800000000009c0d8d4f6d23a <|
  consChunk 288 0x80000000000036f87446c49280000000000bc5ea07b69ae180000000000b06e15796fd96 <|
  consChunk 288 0x8000000000094fe98cb20233800000000003e2602f8291f980000000001314b336af5ebb <|
  consChunk 288 0x80000000000de3421085d6d480000000000194d957e405ee80000000000f848540a39e5d <|
  consChunk 288 0x800000000000000001379e8c80000000000b51d8e556520b800000000001399d32642729 <|
  0x8000000000000d444919d3a08000000000000d6f4d867c00800000000000000000478809

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `30` pass. -/
theorem node0030_first : firstCheck 30 node0030 = true := by
  cega

/-- The fields `13` to `24` of the node `30` pass. -/
theorem node0030_second : fieldsCheck 13 12 30 node0030 = true := by
  cega

/-- The stored value of the node `31`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0031 : ℕ :=
  consChunk 288 0x8000000000000003b9bf35078000000000000003d4bb11ce7ffffffffffffffc804189c1 <|
  consChunk 288 0x80000000000000032fe1a1597ffffffffffffffcba7e57077ffffffffffffffc8da63b5f <|
  consChunk 288 0x7ffffffffffffffd0cba93938000000000000001035a2af87ffffffffffffffd04035131 <|
  consChunk 288 0x8000000000000001d22c623b7ffffffffffffffda35788b08000000000000002d24d32ff <|
  consChunk 288 0x7ffffffffffffffe1353728680000000000000023a50dbe280000000000000022f9f45c4 <|
  consChunk 288 0x7ffffffffffffffd77c8135080000000000000003bf31ae87ffffffffffffffe0139b9bd <|
  consChunk 288 0x80000000000000024810f2908000000000000001c063f76580000000000000012523b6bc <|
  consChunk 288 0x7fffffffffffffff66dcf095800000000000000225a2768b7fffffffffffffff4e87726e <|
  consChunk 288 0x80000000002c1e4a2aad37c0800000000024d3b5ff42f8257ffffffffffffffe115ca72a <|
  consChunk 288 0x800000000020cf3ec14a43b8800000000024599f9d9695fe80000000002a9b2977c656ca <|
  consChunk 288 0x800000000003242e63adb03680000000001b5d4e619d151b80000000001f2f0c0d6ff2d1 <|
  consChunk 288 0x800000000011316fc4dd6e768000000000187ea16c78ca6a80000000001ac61853e1b7b7 <|
  consChunk 288 0x80000000000f58039ff44d2b80000000000ebf6534f6944680000000000a36ca3cffd921 <|
  consChunk 288 0x80000000000037cc29cadac880000000000c48b0d921f99a80000000000b742da4ad6cc4 <|
  consChunk 288 0x800000000009919072893dd18000000000040e7bd5a9157d800000000013d0650ba03325 <|
  consChunk 288 0x80000000000e4710046ac3838000000000019abb7edfe04980000000001013d4dc247d31 <|
  consChunk 288 0x8000000000000000014c128e80000000000b958e6a798b3a8000000000013dc05a03e70f <|
  0x8000000000000da407f2d99b8000000000000dd0757d8cad80000000000000000049e6e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `31` pass. -/
theorem node0031_first : firstCheck 31 node0031 = true := by
  cega

/-- The fields `13` to `24` of the node `31` pass. -/
theorem node0031_second : fieldsCheck 13 12 31 node0031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
