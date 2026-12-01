/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0427
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3512` to `3519` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3512` to `3519`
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

* `node3512` to `node3519`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3512_first`, `_second` to `node3519_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3512`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3512 : ℕ :=
  consChunk 288 0x800000000000080fb0a586668000000000000a8346f57d567ffffffffffff5103057c6eb <|
  consChunk 288 0x8000000000000324d014c5c67ffffffffffffc64c029377c7ffffffffffffadd6c777716 <|
  consChunk 288 0x7ffffffffffffdcfc3ecee3080000000000000f528375b157ffffffffffffd4e59807f40 <|
  consChunk 288 0x800000000000007f571f85267fffffffffffff027f6279c7800000000000016dda674d2f <|
  consChunk 288 0x7fffffffffffff2335ada5677fffffffffffff5c00a0e84480000000000000e6954f78b4 <|
  consChunk 288 0x7fffffffffffffb156eeb4d580000000000000b3af06d1077ffffffffffffff99089746c <|
  consChunk 288 0x7fffffffffffffcdb8113b648000000000000060acc562a17fffffffffffff88f9d41649 <|
  consChunk 288 0x7fffffffffffff9fe0c2daeb7fffffffffffffea51f081407fffffffffffff904693d7d8 <|
  consChunk 288 0x80000005b37afb330edafbc0800000062d9906b697f04fec7ffffffffffffff866a524cc <|
  consChunk 288 0x80000000d31abc75d71dadac800000019975f022118c10ee800000038fb2615b1d6545d7 <|
  consChunk 288 0x800000000b16d2d8fb46cb548000000063563c7f9f50937f8000000090f1a89c9e7289dd <|
  consChunk 288 0x800000000ff7e5a7f9d4953e8000000021515216e5a7b0ac800000004335e71b7102e4c3 <|
  consChunk 288 0x8000000006ec9775ab284d3e800000000ae409c36e4383f18000000004ad83c92b62931d <|
  consChunk 288 0x800000000663dd20101151b4800000000034d7c361c4f219800000000a3c346db2a64d70 <|
  consChunk 288 0x8000000002778156cf5f2483800000000276f859a12400a380000000019bc4878a2c023a <|
  consChunk 288 0x80000000004610e385de3f04800000000389c0735a8bad65800000000076f0e3235113bd <|
  consChunk 288 0x8000000000000001ae2f9c348000000000154b439770c6c98000000002610cd559d27680 <|
  0x80000000000cd867fd03c26980000000000cdd1b6756090a800000000000000008be0adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3512` pass. -/
theorem node3512_first : firstCheck 3512 node3512 = true := by
  cega

/-- The fields `13` to `24` of the node `3512` pass. -/
theorem node3512_second : fieldsCheck 13 12 3512 node3512 = true := by
  cega

/-- The stored value of the node `3513`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3513 : ℕ :=
  consChunk 288 0x8000000000000809f3125d308000000000000a77655d6e407ffffffffffff51d62465f89 <|
  consChunk 288 0x8000000000000321e0b346df7ffffffffffffc658c393c987ffffffffffffade5ae50386 <|
  consChunk 288 0x7ffffffffffffdd064cd75af80000000000000f4247817f37ffffffffffffd51313d8355 <|
  consChunk 288 0x800000000000007ec12e58447fffffffffffff0306d94a25800000000000016e781837db <|
  consChunk 288 0x7fffffffffffff24223fa1867fffffffffffff5c26ee6f1f80000000000000e4c705e1aa <|
  consChunk 288 0x7fffffffffffffb07ae8cd0680000000000000b3959bd6d47ffffffffffffff9bc799832 <|
  consChunk 288 0x7fffffffffffffcde499110d80000000000000614837d4957fffffffffffff8998522a97 <|
  consChunk 288 0x7fffffffffffffa0a704c1f27fffffffffffffe977a32fee7fffffffffffff90d61d58a7 <|
  consChunk 288 0x80000005b6be6a369d2801bf800000062ff0231b723203c47ffffffffffffff928b83249 <|
  consChunk 288 0x80000000d42e43c29c694186800000019bbd4ed5151fe70380000003935dfef346f2bda7 <|
  consChunk 288 0x800000000b1fee478353641680000000638e0f7c0ab40f0b800000009151da625c0ee65a <|
  consChunk 288 0x800000001008ef6cb1dac0d5800000002190f1c06cdde0f88000000043938ad6c88212a6 <|
  consChunk 288 0x8000000006f541699c907c15800000000adf51e5cefd65798000000004af4e4624abfe46 <|
  consChunk 288 0x800000000670ca13638825a1800000000035b3e1722a6abb800000000a4281c1c7a5189a <|
  consChunk 288 0x80000000027dfce147d5b77380000000027764d2e02f192b8000000001a1c355e9293735 <|
  consChunk 288 0x800000000047499d117fef24800000000387c9aee34fde78800000000076e6ea644c7ea4 <|
  consChunk 288 0x8000000000000001a659ef6d800000000015c43eb90c8475800000000261cbc91d4b6e81 <|
  0x80000000000cd8d220136b8380000000000cdd783c0c2161800000000000000008a9b600

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3513` pass. -/
theorem node3513_first : firstCheck 3513 node3513 = true := by
  cega

/-- The fields `13` to `24` of the node `3513` pass. -/
theorem node3513_second : fieldsCheck 13 12 3513 node3513 = true := by
  cega

/-- The stored value of the node `3514`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3514 : ℕ :=
  consChunk 288 0x8000000000000804210efcc18000000000000a6b7a6848547ffffffffffff52a9e5e4680 <|
  consChunk 288 0x800000000000031ef351c0f67ffffffffffffc665fddf9807ffffffffffffadf5de5f58f <|
  consChunk 288 0x7ffffffffffffdd114c9e4a880000000000000f31e1260ca7ffffffffffffd540e8281ad <|
  consChunk 288 0x800000000000007e309f916b7fffffffffffff0387916dc6800000000000016f0fd629f7 <|
  consChunk 288 0x7fffffffffffff251761f0e47fffffffffffff5c4f2b92b280000000000000e2fc4bc84a <|
  consChunk 288 0x7fffffffffffffafa8058f7480000000000000b3752f681a7ffffffffffffff9ee60781f <|
  consChunk 288 0x7fffffffffffffce1a3e62418000000000000061e6ee5cb57fffffffffffff8a3793d15a <|
  consChunk 288 0x7fffffffffffffa16f143ded7fffffffffffffe8a5623b987fffffffffffff915e00f3de <|
  consChunk 288 0x80000005b9f95568f8e9e9dc80000006323e156468fa44357ffffffffffffff9eeeecb53 <|
  consChunk 288 0x80000000d5429a1f935766c8800000019e04b8ee9425442a8000000397052747775989dd <|
  consChunk 288 0x800000000b28dd007b06b1618000000063c4a79e799063948000000091b207936d58e4d5 <|
  consChunk 288 0x80000000101a6716113a49028000000021d0f733a024a6958000000043f057fe487ad857 <|
  consChunk 288 0x8000000006fdedd9506d8d5f800000000ada873a51324b4c8000000004b134b5ab527928 <|
  consChunk 288 0x80000000067d9b5de883074c8000000000368f6bdf4e5828800000000a4854d7ab9bc933 <|
  consChunk 288 0x800000000284af8a12d35a02800000000277d1443c5aa4fd8000000001a7c37bd21f0444 <|
  consChunk 288 0x80000000004883348ccbf276800000000385fab3872309b8800000000076c8b01989381f <|
  consChunk 288 0x80000000000000019ea9174580000000001642ef0538cb758000000002625f20dcccf25b <|
  0x80000000000cd9320b1463c480000000000cddcaf5756c3c800000000000000008958300

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3514` pass. -/
theorem node3514_first : firstCheck 3514 node3514 = true := by
  cega

/-- The fields `13` to `24` of the node `3514` pass. -/
theorem node3514_second : fieldsCheck 13 12 3514 node3514 = true := by
  cega

/-- The stored value of the node `3515`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3515 : ℕ :=
  consChunk 288 0x80000000000007fe3a52d3338000000000000a5f85a5bfcc7ffffffffffff537e4f64029 <|
  consChunk 288 0x800000000000031c0796b26c7ffffffffffffc673b84cb5e7ffffffffffffae075c24ded <|
  consChunk 288 0x7ffffffffffffdd1d3fbb56780000000000000f21501f9ef7ffffffffffffd56f15c1ec8 <|
  consChunk 288 0x800000000000007da551e82e7fffffffffffff0401f29a71800000000000016fa12a8f94 <|
  consChunk 288 0x7fffffffffffff2614d360e87fffffffffffff5c7963370580000000000000e135422647 <|
  consChunk 288 0x7fffffffffffffaede8d752b80000000000000b34db155ac7ffffffffffffffa2624cd1b <|
  consChunk 288 0x7fffffffffffffce58bcd1768000000000000062884d88bb7fffffffffffff8ad78c0843 <|
  consChunk 288 0x7fffffffffffffa2388572677fffffffffffffe7db6630cc7fffffffffffff91de52c4be <|
  consChunk 288 0x80000005bd2b7a35437a1731800000063482a240eed903e47ffffffffffffffab8cfbb2a <|
  consChunk 288 0x80000000d657b078c2d597a580000001a04c0e681b81780e800000039aa7a16c508e8097 <|
  consChunk 288 0x800000000b319db5132c7da98000000063f9fd8eb6b25cfa80000000921227c1ba37c74e <|
  consChunk 288 0x80000000102c4b2ef4702f158000000022115ad5f2c5483d80000000444c404ee6a3d728 <|
  consChunk 288 0x8000000007069c806876919f800000000ad5abfa563fd8f98000000004b3373ab605d535 <|
  consChunk 288 0x80000000068a4e3504d1504c8000000000376a52c46e53db800000000a4dacf8be5bf554 <|
  consChunk 288 0x80000000028b986fb7533cf28000000002783dd914a951628000000001adc2521c29f7fc <|
  consChunk 288 0x800000000049bcb81a6d2e5380000000038454ebb6cec5ea8000000000769642a61edd6e <|
  consChunk 288 0x8000000000000001971c6a44800000000016c7f49bed95f5800000000262c8a5e4641292 <|
  0x80000000000cd98781846d2180000000000cde1356cd244d8000000000000000088171ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3515` pass. -/
theorem node3515_first : firstCheck 3515 node3515 = true := by
  cega

/-- The fields `13` to `24` of the node `3515` pass. -/
theorem node3515_second : fieldsCheck 13 12 3515 node3515 = true := by
  cega

/-- The stored value of the node `3516`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3516 : ℕ :=
  consChunk 288 0x80000000000007f83e589d238000000000000a5386664bcd7ffffffffffff54536a0d14d <|
  consChunk 288 0x80000000000003191cfded0d7ffffffffffffc681fc92eb97ffffffffffffae1a2f662c6 <|
  consChunk 288 0x7ffffffffffffdd2a29b5b8880000000000000f10935f7a97ffffffffffffd59d9fbbc64 <|
  consChunk 288 0x800000000000007d1f1533f07fffffffffffff04767ae3ee80000000000001702b85601b <|
  consChunk 288 0x7fffffffffffff271a61fd0f7fffffffffffff5ca5a2826280000000000000df71f50c7a <|
  consChunk 288 0x7fffffffffffffae1ece617080000000000000b31f09910e7ffffffffffffffa63b04fb8 <|
  consChunk 288 0x7fffffffffffffce9fca15f180000000000000632bb028867fffffffffffff8b7830f3a2 <|
  consChunk 288 0x7fffffffffffffa302f423907fffffffffffffe719de58687fffffffffffff9257344500 <|
  consChunk 288 0x80000005c054ab632b2bb7698000000636bda46de2d2d8b67ffffffffffffffb85e54ff2 <|
  consChunk 288 0x80000000d76d7c2a9ce4a0f380000001a293365f83b1b4be800000039e4542fa2640228c <|
  consChunk 288 0x800000000b3a2f7b9938a77280000000642e0d26da5f65df800000009272365e72253ddc <|
  consChunk 288 0x80000000103e9aedcc7901fa8000000022521636b20efee78000000044a737f2185d1dda <|
  consChunk 288 0x80000000070f4d12c60c4876800000000ad0c2efbc2b74028000000004b5562a0fef1e90 <|
  consChunk 288 0x800000000696e00722b8dab38000000000384494520ec17e800000000a528a15fc2e2fc9 <|
  consChunk 288 0x800000000292b6bd830b3177800000000278aabafdcbeb0a8000000001b3bd43913046ff <|
  consChunk 288 0x80000000004af52270a7202f800000000382d9c40a10425d8000000000764fb4a44d6f0b <|
  consChunk 288 0x80000000000000018fb3422b80000000001753ecf186a4c68000000002630a4070387163 <|
  0x80000000000cd9d2540b0a7880000000000cde5130790af38000000000000000086d81d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3516` pass. -/
theorem node3516_first : firstCheck 3516 node3516 = true := by
  cega

/-- The fields `13` to `24` of the node `3516` pass. -/
theorem node3516_second : fieldsCheck 13 12 3516 node3516 = true := by
  cega

/-- The stored value of the node `3517`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3517 : ℕ :=
  consChunk 288 0x80000000000007f22c8250948000000000000a477be07de97ffffffffffff5529408d2b0 <|
  consChunk 288 0x800000000000031632f2b8c17ffffffffffffc690d585e4c7ffffffffffffae2e6136db3 <|
  consChunk 288 0x7ffffffffffffdd380ebbfdf80000000000000effa98b68a7ffffffffffffd5cc8a0ec6b <|
  consChunk 288 0x800000000000007c9db334aa7fffffffffffff04e5b0a2258000000000000170ae4ef93e <|
  consChunk 288 0x7fffffffffffff2827e0f6417fffffffffffff5cd3f8150280000000000000ddb26785ab <|
  consChunk 288 0x7fffffffffffffad691495d780000000000000b2e91e7d087ffffffffffffffaa6ec22ba <|
  consChunk 288 0x7fffffffffffffceef1925488000000000000063d06e9e5f7fffffffffffff8c197adced <|
  consChunk 288 0x7fffffffffffffa3ce0108e57fffffffffffffe660f3ddca7fffffffffffff92c8cf7e1e <|
  consChunk 288 0x80000005c374d9ef205619b28000000638ef1562842cbd9c7ffffffffffffffc55bb0dee <|
  consChunk 288 0x80000000d883f97f5e8c0f5480000001a4da22f85ae7a08d80000003a1ddf6bf88583855 <|
  consChunk 288 0x800000000b4291ff12683e03800000006460d6f6b0d7570f8000000092d234b7548542ce <|
  consChunk 288 0x8000000010515694dc12521d80000000229324c99d15327180000000450136b2a497311e <|
  consChunk 288 0x800000000717ff3a936782ba800000000acbcfb895d545548000000004b79228bfd74996 <|
  consChunk 288 0x8000000006a34e97edb9a6b08000000000391e3d5f1c8ea4800000000a56ed03a6370e7e <|
  consChunk 288 0x80000000029a09bf291d130a8000000002791810b9ec58088000000001b9b1e3af49b936 <|
  consChunk 288 0x80000000004c2b5784157ae78000000003818ab6dcf3df16800000000075f5175ea1280d <|
  consChunk 288 0x8000000000000001886cfbe3800000000017e7704b794efb80000000026325fa48c1fe1b <|
  0x80000000000cda127b322a4d80000000000cde847ac21ed280000000000000000859b346

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3517` pass. -/
theorem node3517_first : firstCheck 3517 node3517 = true := by
  cega

/-- The fields `13` to `24` of the node `3517` pass. -/
theorem node3517_second : fieldsCheck 13 12 3517 node3517 = true := by
  cega

/-- The stored value of the node `3518`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3518 : ℕ :=
  consChunk 288 0x80000000000007ec0442601d8000000000000a3b655c1fc77ffffffffffff55ffdc8a94c <|
  consChunk 288 0x800000000000031348ed60097ffffffffffffc6a04d10f567ffffffffffffae43f9b96ea <|
  consChunk 288 0x7ffffffffffffdd46f234f4e80000000000000eee918ca107ffffffffffffd5fbd80179d <|
  consChunk 288 0x800000000000007c20f940827fffffffffffff055012cff7800000000000017128fbf61c <|
  consChunk 288 0x7fffffffffffff293d1d6d2b7fffffffffffff5d0472dff780000000000000dbf6a0b523 <|
  consChunk 288 0x7fffffffffffffacbda312f380000000000000b2abdc1d6a7ffffffffffffffaefbd1f12 <|
  consChunk 288 0x7fffffffffffffcf465d64d4800000000000006475e6f5287fffffffffffff8cbb62c039 <|
  consChunk 288 0x7fffffffffffffa4994e85777fffffffffffffe5b0cd10917fffffffffffff9333517a8c <|
  consChunk 288 0x80000005c68c17528aea05b1800000063b170f4be34b236e7ffffffffffffffd27db4c64 <|
  consChunk 288 0x80000000d99b2ca849d2653980000001a720d2d50cca338480000003a571bed8e57d98a7 <|
  consChunk 288 0x800000000b4ac58f8e08e22380000000649260c6a1f6ce038000000093322aac5bea23dd <|
  consChunk 288 0x8000000010647f953ebc74f68000000022d484310407182480000000455a386b38ad2b02 <|
  consChunk 288 0x800000000720b297c2977666800000000ac6d6dae7d6a0638000000004b9ec37b2381b68 <|
  consChunk 288 0x8000000006af980c28360e79800000000039f767e0ce327b800000000a5ad78d6cc757ee <|
  consChunk 288 0x8000000002a190e88e317f9880000000027985fdfb9d16f98000000001bf9df94cd9e0c0 <|
  consChunk 288 0x80000000004d5e23a436f0fd80000000038069502dd5fd8180000000007586799b300f64 <|
  consChunk 288 0x80000000000000018148f770800000000018830ec82bbd5a8000000002631dfe3fe56884 <|
  0x80000000000cda481b1ea1bc80000000000cdead598d0b6d8000000000000000084605cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3518` pass. -/
theorem node3518_first : firstCheck 3518 node3518 = true := by
  cega

/-- The fields `13` to `24` of the node `3518` pass. -/
theorem node3518_second : fieldsCheck 13 12 3518 node3518 = true := by
  cega

/-- The stored value of the node `3519`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3519 : ℕ :=
  consChunk 288 0x80000000000007e5c54168428000000000000a2f4259c0797ffffffffffff56d7444f719 <|
  consChunk 288 0x80000000000003105e8dc2ec7ffffffffffffc6b06a6462a7ffffffffffffae5afe14549 <|
  consChunk 288 0x7ffffffffffffdd56d57948180000000000000edd4b0f2cc7ffffffffffffd62b8abd372 <|
  consChunk 288 0x800000000000007ba8c0c16a7fffffffffffff05b60b3f0f80000000000001719b1eb9a6 <|
  consChunk 288 0x7fffffffffffff2a59d493637fffffffffffff5d3720db9c80000000000000da3eb75a6d <|
  consChunk 288 0x7fffffffffffffac1cad0c4480000000000000b2673a94717ffffffffffffffb3e00d1fc <|
  consChunk 288 0x7fffffffffffffcfa54d3c0280000000000000651b8409397fffffffffffff8d5de0b99d <|
  consChunk 288 0x7fffffffffffffa5647d89c97fffffffffffffe509900ddc7fffffffffffff9396e522ac <|
  consChunk 288 0x80000005c99a90a9c8d8c0c3800000063d35c7d62da4e82d7ffffffffffffffdfbcd4f6a <|
  consChunk 288 0x80000000dab320f5d48d514380000001a9674fca672c2bce80000003a900b1a77b5cedef <|
  consChunk 288 0x800000000b52cb0f45af9bbf8000000064c2b4fab745b20680000000939225f27e90678c <|
  consChunk 288 0x800000001078186c2219142c8000000023163404beb985d58000000045b23c93a77ff453 <|
  consChunk 288 0x80000000072966c125a2707b800000000ac1dda3c26d2d328000000004bc65a9f47eeb54 <|
  consChunk 288 0x8000000006bbbae27af8a1e280000000003ad037a9ea54d8800000000a5e4c5e32ec29c5 <|
  consChunk 288 0x8000000002a94bcf557cf96d800000000279f4a40358f13b8000000001c57f7aaf64e408 <|
  consChunk 288 0x80000000004e8c3dbcab179c80000000037f7728de40ae5380000000007503eb06a55343 <|
  consChunk 288 0x80000000000000017a4697e0800000000019274d5847adeb800000000262f4942bb61438 <|
  0x80000000000cda73b3799ec180000000000cdecc47d668ff800000000000000008327940

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3519` pass. -/
theorem node3519_first : firstCheck 3519 node3519 = true := by
  cega

/-- The fields `13` to `24` of the node `3519` pass. -/
theorem node3519_second : fieldsCheck 13 12 3519 node3519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
