/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0188
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1600` to `1607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1600` to `1607`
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

* `node1600` to `node1607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1600_first`, `_second` to `node1607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1600 : ℕ :=
  consChunk 288 0x80000000000000000d80d5e380000000000000004b7aa9d77fffffffffffffffbcc91cc1 <|
  consChunk 288 0x80000000000000000b03fb0a7ffffffffffffffff0e5f0d17fffffffffffffffeb1fdde6 <|
  consChunk 288 0x7ffffffffffffffff9b28c20800000000000000005fd69a97ffffffffffffffff75d6e11 <|
  consChunk 288 0x800000000000000003032b8e7ffffffffffffffffcd390fd8000000000000000060cec76 <|
  consChunk 288 0x7ffffffffffffffffd90d3d47ffffffffffffffffd9921a1800000000000000002f55fee <|
  consChunk 288 0x7fffffffffffffffff515210800000000000000002c6e46780000000000000000008a8ae <|
  consChunk 288 0x7fffffffffffffffff9adc6f800000000000000001a302ba7ffffffffffffffffe88e0dc <|
  consChunk 288 0x7ffffffffffffffffec26b4b7fffffffffffffffff9641737ffffffffffffffffe3de2d9 <|
  consChunk 288 0x800000000000000071c87076800000000000000068ca76187ffffffffffffffffffba854 <|
  consChunk 288 0x80000000000000003c6e6d3580000000000000004c22e785800000000000000066e6313a <|
  consChunk 288 0x80000000000000000455b11e8000000000000000246b138b800000000000000031b0296c <|
  consChunk 288 0x80000000000000000d2d21de8000000000000000150cf3ed80000000000000001cc69d8a <|
  consChunk 288 0x8000000000000000004ead23800000000000000009375f3e800000000000000004e7fb5b <|
  consChunk 288 0x8000000000000000030c97ad800000000000000000ca9820800000000000000006f4cbf9 <|
  consChunk 288 0x80000000000000000360e2548000000000000000006bae398000000000000000030b2a47 <|
  consChunk 288 0x800000000000000000a3faaf800000000000000001d5d4c48000000000000000008fa619 <|
  consChunk 288 0x800000000000000007d6cc9d80000000000000000066c8ad800000000000000000ef417d <|
  0x80000000000001ff737be65080000000000000d814bc38a08000000000000001a62d156d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1600` pass. -/
theorem node1600_first : firstCheck 1600 node1600 = true := by
  cega

/-- The fields `13` to `24` of the node `1600` pass. -/
theorem node1600_second : fieldsCheck 13 12 1600 node1600 = true := by
  cega

/-- The stored value of the node `1601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1601 : ℕ :=
  consChunk 288 0x80000000000000000d21919780000000000000004a0f52827fffffffffffffffbe0e13dd <|
  consChunk 288 0x80000000000000000ab72a2b7ffffffffffffffff14606447fffffffffffffffeb9b55a4 <|
  consChunk 288 0x7ffffffffffffffff9e62477800000000000000005da58047ffffffffffffffff79ca862 <|
  consChunk 288 0x800000000000000002eb532d7ffffffffffffffffcf2a02d800000000000000005dd4309 <|
  consChunk 288 0x7ffffffffffffffffda802b07ffffffffffffffffda2e8db800000000000000002d9b90d <|
  consChunk 288 0x7fffffffffffffffff5ddafb800000000000000002b3f5238000000000000000000e4bfd <|
  consChunk 288 0x7fffffffffffffffff9773e980000000000000000193432b7ffffffffffffffffe8eb7d3 <|
  consChunk 288 0x7ffffffffffffffffeca04797fffffffffffffffff92e2d07ffffffffffffffffe4a2e28 <|
  consChunk 288 0x80000000000000009999dcc080000000000000008b933ac27ffffffffffffffffffff907 <|
  consChunk 288 0x8000000000000000562fc91980000000000000006a71c8fa80000000000000008cc21806 <|
  consChunk 288 0x8000000000000000068dfd688000000000000000362ce41d8000000000000000488558bd <|
  consChunk 288 0x800000000000000014f037a18000000000000000210c4d3080000000000000002c4be805 <|
  consChunk 288 0x80000000000000000054e63980000000000000000ee1b640800000000000000007f38611 <|
  consChunk 288 0x80000000000000000459f3128000000000000000019efa3780000000000000000b16aafc <|
  consChunk 288 0x80000000000000000552246b80000000000000000072fb478000000000000000055ac761 <|
  consChunk 288 0x8000000000000000014b23a38000000000000000027486be800000000000000001340034 <|
  consChunk 288 0x800000000000000007b50325800000000000000000d767e08000000000000000011b6d60 <|
  0x80000000000002128abc73ff80000000000000d63d0585278000000000000001a636e445

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1601` pass. -/
theorem node1601_first : firstCheck 1601 node1601 = true := by
  cega

/-- The fields `13` to `24` of the node `1601` pass. -/
theorem node1601_second : fieldsCheck 13 12 1601 node1601 = true := by
  cega

/-- The stored value of the node `1602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1602 : ℕ :=
  consChunk 288 0x80000000000000000cdb519a800000000000000048c185257fffffffffffffffbf37a06f <|
  consChunk 288 0x80000000000000000a7e2fb27ffffffffffffffff190ee2d7fffffffffffffffebffb333 <|
  consChunk 288 0x7ffffffffffffffffa0962fa800000000000000005bda9357ffffffffffffffff7ca5c51 <|
  consChunk 288 0x800000000000000002dacc407ffffffffffffffffd061ee3800000000000000005bc0d1a <|
  consChunk 288 0x7ffffffffffffffffdb6bfc47ffffffffffffffffdacea75800000000000000002c7f947 <|
  consChunk 288 0x7fffffffffffffffff6413a6800000000000000002a5be9b80000000000000000010203d <|
  consChunk 288 0x7fffffffffffffffff976230800000000000000001894a117ffffffffffffffffe94c8fc <|
  consChunk 288 0x7ffffffffffffffffed0156c7fffffffffffffffff92df2d7ffffffffffffffffe534bb1 <|
  consChunk 288 0x80000000000000008a6a679980000000000000007c48de628000000000000000000183a2 <|
  consChunk 288 0x800000000000000051f87020800000000000000063371cfe8000000000000000807d3488 <|
  consChunk 288 0x800000000000000006854829800000000000000035b61eb880000000000000004669b2aa <|
  consChunk 288 0x800000000000000015c95f03800000000000000021f0474980000000000000002cb23275 <|
  consChunk 288 0x8000000000000000003a056b80000000000000000fa839f780000000000000000859c666 <|
  consChunk 288 0x800000000000000004226fa3800000000000000001f3d18b80000000000000000b8e348c <|
  consChunk 288 0x80000000000000000585b5fd8000000000000000004d03bd800000000000000005f10a41 <|
  consChunk 288 0x8000000000000000019058ab8000000000000000023165438000000000000000017ad82b <|
  consChunk 288 0x80000000000000000793be068000000000000000010592c1800000000000000000dd33c7 <|
  0x800000000000022a625a78c080000000000000d4614968068000000000000001a64f3fdb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1602` pass. -/
theorem node1602_first : firstCheck 1602 node1602 = true := by
  cega

/-- The fields `13` to `24` of the node `1602` pass. -/
theorem node1602_second : fieldsCheck 13 12 1602 node1602 = true := by
  cega

/-- The stored value of the node `1603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1603 : ℕ :=
  consChunk 288 0x80000000000000000cb036c0800000000000000047936d0b7fffffffffffffffc043cb6c <|
  consChunk 288 0x80000000000000000a5abbd47ffffffffffffffff1c4e09e7fffffffffffffffec4b0725 <|
  consChunk 288 0x7ffffffffffffffffa1ae23c800000000000000005a7e6047ffffffffffffffff7e509cd <|
  consChunk 288 0x800000000000000002d233f87ffffffffffffffffd0d0ded800000000000000005aa8930 <|
  consChunk 288 0x7ffffffffffffffffdbc50607ffffffffffffffffdb72eda800000000000000002c0fd0a <|
  consChunk 288 0x7fffffffffffffffff636f528000000000000000029ca7168000000000000000000dd28a <|
  consChunk 288 0x7fffffffffffffffff9af0bf80000000000000000185982b7ffffffffffffffffe9b1ae3 <|
  consChunk 288 0x7ffffffffffffffffed47c097fffffffffffffffff96818e7ffffffffffffffffe58f5c2 <|
  consChunk 288 0x800000000000000050c6b2618000000000000000478c403a800000000000000000000a2b <|
  consChunk 288 0x80000000000000003355db9280000000000000003c7512f980000000000000004c3f33a7 <|
  consChunk 288 0x8000000000000000044298a78000000000000000237de94c80000000000000002d2cfb19 <|
  consChunk 288 0x80000000000000000f0d248a80000000000000001705001380000000000000001da9eaef <|
  consChunk 288 0x80000000000000000014084a80000000000000000aec99ef800000000000000005c84e27 <|
  consChunk 288 0x8000000000000000029492e3800000000000000001839e96800000000000000007fcaea2 <|
  consChunk 288 0x800000000000000003d36e3580000000000000000018ebdd80000000000000000453ac45 <|
  consChunk 288 0x8000000000000000013b1ced80000000000000000143eb0e8000000000000000012a1012 <|
  consChunk 288 0x80000000000000000772fb57800000000000000000cb5d5f80000000000000000067f102 <|
  0x800000000000020d67e87aaa80000000000000d292f05f148000000000000001a65395af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1603` pass. -/
theorem node1603_first : firstCheck 1603 node1603 = true := by
  cega

/-- The fields `13` to `24` of the node `1603` pass. -/
theorem node1603_second : fieldsCheck 13 12 1603 node1603 = true := by
  cega

/-- The stored value of the node `1604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1604 : ℕ :=
  consChunk 288 0x80000000000000000c9ca97c800000000000000046815f317fffffffffffffffc1360ffd <|
  consChunk 288 0x80000000000000000a49f6967ffffffffffffffff1e4deeb7fffffffffffffffec808a5d <|
  consChunk 288 0x7ffffffffffffffffa1d034a800000000000000005982b197ffffffffffffffff7ef3634 <|
  consChunk 288 0x800000000000000002d0784b7ffffffffffffffffd091ed9800000000000000005a6a0b6 <|
  consChunk 288 0x7ffffffffffffffffdb9f06d7ffffffffffffffffdc1a739800000000000000002c3535f <|
  consChunk 288 0x7fffffffffffffffff5cdd5e80000000000000000298016e80000000000000000007f674 <|
  consChunk 288 0x7fffffffffffffffffa19d9180000000000000000187561d7ffffffffffffffffea1a0b0 <|
  consChunk 288 0x7ffffffffffffffffed76e997fffffffffffffffff9d48197ffffffffffffffffe5ba0b5 <|
  consChunk 288 0x80000000000000001c519443800000000000000018f251117ffffffffffffffffffbf6b2 <|
  consChunk 288 0x800000000000000013b5a56b80000000000000001640c09b80000000000000001b3b431c <|
  consChunk 288 0x800000000000000001a3334580000000000000000eb5cc2c800000000000000011c6e804 <|
  consChunk 288 0x80000000000000000658f3c48000000000000000095c9da980000000000000000ba40ac3 <|
  consChunk 288 0x800000000000000000020f21800000000000000004a0f7ea8000000000000000026147be <|
  consChunk 288 0x800000000000000000fa27ed800000000000000000abd8fb8000000000000000035b4e06 <|
  consChunk 288 0x800000000000000001a62fc88000000000000000000176f7800000000000000001dadfc9 <|
  consChunk 288 0x80000000000000000092fa48800000000000000000705fe980000000000000000084e5fd <|
  consChunk 288 0x80000000000000000752b938800000000000000000590bbc8000000000000000001c8f37 <|
  0x80000000000002005aae763880000000000000d0e5eb8abe8000000000000001a61b057c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1604` pass. -/
theorem node1604_first : firstCheck 1604 node1604 = true := by
  cega

/-- The fields `13` to `24` of the node `1604` pass. -/
theorem node1604_second : fieldsCheck 13 12 1604 node1604 = true := by
  cega

/-- The stored value of the node `1605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1605 : ℕ :=
  consChunk 288 0x80000000000000000c9838b780000000000000004582baaf7fffffffffffffffc21686b2 <|
  consChunk 288 0x80000000000000000a4530417ffffffffffffffff1f7f9617fffffffffffffffeca7d670 <|
  consChunk 288 0x7ffffffffffffffffa1559f58000000000000000058c5fff7ffffffffffffffff7eecfd2 <|
  consChunk 288 0x800000000000000002d31a577ffffffffffffffffcfe4ac2800000000000000005ab69ac <|
  consChunk 288 0x7ffffffffffffffffdb285c27ffffffffffffffffdcc3140800000000000000002cb9782 <|
  consChunk 288 0x7fffffffffffffffff528f248000000000000000029636ff7fffffffffffffffffffe229 <|
  consChunk 288 0x7fffffffffffffffffaa3aa98000000000000000018c88bd7ffffffffffffffffea83d5d <|
  consChunk 288 0x7ffffffffffffffffed96ea17fffffffffffffffffa603a67ffffffffffffffffe5c5eb1 <|
  consChunk 288 0x8000000000000000188e833c800000000000000017256daf7ffffffffffffffffff6418c <|
  consChunk 288 0x80000000000000000d6f0f2780000000000000001055524e8000000000000000161ef9f9 <|
  consChunk 288 0x800000000000000000d1a2d6800000000000000008be0be480000000000000000b0c1b86 <|
  consChunk 288 0x800000000000000002efab2280000000000000000453170d80000000000000000590ee60 <|
  consChunk 288 0x80000000000000000012d720800000000000000002055887800000000000000000f8a978 <|
  consChunk 288 0x800000000000000000a8775d8000000000000000001f92e8800000000000000001867709 <|
  consChunk 288 0x800000000000000000cff6e080000000000000000019f31480000000000000000094d74f <|
  consChunk 288 0x800000000000000000242acd800000000000000000664b21800000000000000000144918 <|
  consChunk 288 0x80000000000000000732f5ce8000000000000000000d299180000000000000000039d37c <|
  0x80000000000002031091da1680000000000000cf36e582878000000000000001a5ec0b11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1605` pass. -/
theorem node1605_first : firstCheck 1605 node1605 = true := by
  cega

/-- The fields `13` to `24` of the node `1605` pass. -/
theorem node1605_second : fieldsCheck 13 12 1605 node1605 = true := by
  cega

/-- The stored value of the node `1606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1606 : ℕ :=
  consChunk 288 0x80000000000000000c9781fb8000000000000000448bd89c7fffffffffffffffc2f01445 <|
  consChunk 288 0x80000000000000000a4364027ffffffffffffffff207b7087fffffffffffffffeccb2e95 <|
  consChunk 288 0x7ffffffffffffffffa0b6a3680000000000000000581b0317ffffffffffffffff7ebd6e1 <|
  consChunk 288 0x800000000000000002d6beb17ffffffffffffffffcf1ec66800000000000000005b242e8 <|
  consChunk 288 0x7ffffffffffffffffda9f8787ffffffffffffffffdd69efe800000000000000002d5353e <|
  consChunk 288 0x7fffffffffffffffff47790d80000000000000000295237d7ffffffffffffffffff76121 <|
  consChunk 288 0x7fffffffffffffffffb3326a8000000000000000019283b77ffffffffffffffffeaeca51 <|
  consChunk 288 0x7ffffffffffffffffedb2b9f7fffffffffffffffffaf1c507ffffffffffffffffe5ca1c3 <|
  consChunk 288 0x800000000000000048febaa8800000000000000044022a347ffffffffffffffffff0392a <|
  consChunk 288 0x800000000000000026019a2f80000000000000002fe4c912800000000000000041842e59 <|
  consChunk 288 0x8000000000000000027c9293800000000000000016c6f83880000000000000001ed1a4d6 <|
  consChunk 288 0x800000000000000007b8c37e80000000000000000c2c1f478000000000000000108c6f66 <|
  consChunk 288 0x80000000000000000038a586800000000000000005507bde800000000000000002be3719 <|
  consChunk 288 0x800000000000000001e6867a8000000000000000005383808000000000000000040cad04 <|
  consChunk 288 0x800000000000000002085a7c8000000000000000004e637e80000000000000000192f1e8 <|
  consChunk 288 0x8000000000000000004b93848000000000000000012fb0b480000000000000000035b9d4 <|
  consChunk 288 0x80000000000000000713af48800000000000000000267d39800000000000000000a89e1f <|
  0x8000000000000202f2a99b9e80000000000000cd7c65fc788000000000000001a5da4634

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1606` pass. -/
theorem node1606_first : firstCheck 1606 node1606 = true := by
  cega

/-- The fields `13` to `24` of the node `1606` pass. -/
theorem node1606_second : fieldsCheck 13 12 1606 node1606 = true := by
  cega

/-- The stored value of the node `1607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1607 : ℕ :=
  consChunk 288 0x80000000000000000c8eb49f800000000000000043909b567fffffffffffffffc3ce04f2 <|
  consChunk 288 0x80000000000000000a3b356f7ffffffffffffffff21dfb877fffffffffffffffecf53c33 <|
  consChunk 288 0x7ffffffffffffffffa06ff7b800000000000000005752ae67ffffffffffffffff7ee9973 <|
  consChunk 288 0x800000000000000002d7eb137ffffffffffffffffce99181800000000000000005b44abe <|
  consChunk 288 0x7ffffffffffffffffda456167ffffffffffffffffde0c123800000000000000002db6bc6 <|
  consChunk 288 0x7fffffffffffffffff3eab7f800000000000000002928df67ffffffffffffffffff04e9f <|
  consChunk 288 0x7fffffffffffffffffbae1258000000000000000019680aa7ffffffffffffffffeb51ffd <|
  consChunk 288 0x7ffffffffffffffffedd5c557fffffffffffffffffb6eb937ffffffffffffffffe5dea30 <|
  consChunk 288 0x8000000000000000861c9b5a80000000000000007aefbc987fffffffffffffffffeb3836 <|
  consChunk 288 0x8000000000000000497593ef80000000000000005b37585e80000000000000007a071b8d <|
  consChunk 288 0x80000000000000000546129680000000000000002d781ea480000000000000003d0a4fc6 <|
  consChunk 288 0x800000000000000010d56a1a80000000000000001a877b17800000000000000023a00502 <|
  consChunk 288 0x8000000000000000005489e180000000000000000bd87e8d800000000000000006415e36 <|
  consChunk 288 0x800000000000000003b17cdc8000000000000000011d8f79800000000000000008e2f919 <|
  consChunk 288 0x8000000000000000045373c280000000000000000073e2ca800000000000000004073817 <|
  consChunk 288 0x800000000000000000e9d68e800000000000000002284528800000000000000000ce0eec <|
  consChunk 288 0x800000000000000006f4e3e0800000000000000000903a3a8000000000000000010ea8c2 <|
  0x800000000000020a736f548c80000000000000cbb4949b048000000000000001a5ea3bc3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1607` pass. -/
theorem node1607_first : firstCheck 1607 node1607 = true := by
  cega

/-- The fields `13` to `24` of the node `1607` pass. -/
theorem node1607_second : fieldsCheck 13 12 1607 node1607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
