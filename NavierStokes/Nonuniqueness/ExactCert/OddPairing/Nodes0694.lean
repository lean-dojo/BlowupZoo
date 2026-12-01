/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0682
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5552` to `5559` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5552` to `5559`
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

* `node5552` to `node5559`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5552_first`, `_second` to `node5559_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5552`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5552 : ℕ :=
  consChunk 288 0x800000000000000031425a488000000000000000a61fc5fb7ffffffffffffffdfea1bcc3 <|
  consChunk 288 0x80000000000000001cbbf1517fffffffffffffffd15be72e7fffffffffffffffcb939add <|
  consChunk 288 0x7ffffffffffffffff0138cbb800000000000000016ec8a107fffffffffffffffe7f9455c <|
  consChunk 288 0x800000000000000008c607a37ffffffffffffffff7e75b69800000000000000012171725 <|
  consChunk 288 0x7ffffffffffffffff95ff5bd7ffffffffffffffff945e0b08000000000000000089e7802 <|
  consChunk 288 0x7ffffffffffffffffe045833800000000000000007f9c0018000000000000000003f641d <|
  consChunk 288 0x7ffffffffffffffffe8fcd85800000000000000004a097b87ffffffffffffffffc2ca71b <|
  consChunk 288 0x7ffffffffffffffffcadea547ffffffffffffffffefcdf847ffffffffffffffffaf186dd <|
  consChunk 288 0x80000000000180afe3152f8b800000000044e4844bea77077fffffffffffffffffd20cea <|
  consChunk 288 0x800000000000027d23aa92ed80000000000007c327c2ef0e800000000000141b8d7360dd <|
  consChunk 288 0x80000000000005f6d2a8419a80000000000000096cdf23658000000000000111e359b379 <|
  consChunk 288 0x8000000000000023e7c49866800000000000002625a6eb8180000000000000a98b3aac38 <|
  consChunk 288 0x800000000000000058fbbccc8000000000000002828dc285800000000000000267073ca2 <|
  consChunk 288 0x800000000000000087e76e44800000000000000109833ef580000000000000038904c6fc <|
  consChunk 288 0x800000000000000010a02c318000000000000004b542ab9780000000000000001d2ab1cb <|
  consChunk 288 0x80000000000000011a82b2f580000000000000003e986ff680000000000000047d177e6a <|
  consChunk 288 0x8000000000000000162d68138000000000000000b43c18918000000000000001b3c13566 <|
  0x800000000000747ce8c23b8b8000000000001bbf8323bf15800000000000000015a47623

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5552` pass. -/
theorem node5552_first : firstCheck 5552 node5552 = true := by
  cega

/-- The fields `13` to `24` of the node `5552` pass. -/
theorem node5552_second : fieldsCheck 13 12 5552 node5552 = true := by
  cega

/-- The stored value of the node `5553`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5553 : ℕ :=
  consChunk 288 0x800000000000000030b0eda58000000000000000a3b129697ffffffffffffffe06261030 <|
  consChunk 288 0x80000000000000001c6eee5c7fffffffffffffffd1ec9e847fffffffffffffffcc3aa925 <|
  consChunk 288 0x7ffffffffffffffff033d4948000000000000000169e737a7fffffffffffffffe837717e <|
  consChunk 288 0x800000000000000008b13e6f7ffffffffffffffff7f14631800000000000000011eafc3c <|
  consChunk 288 0x7ffffffffffffffff96a010b7ffffffffffffffff9615fb68000000000000000088f5601 <|
  consChunk 288 0x7ffffffffffffffffdffe1bb800000000000000007e3014580000000000000000036e8a1 <|
  consChunk 288 0x7ffffffffffffffffe9c1a3d8000000000000000049958d07ffffffffffffffffc3c9075 <|
  consChunk 288 0x7ffffffffffffffffcb857067fffffffffffffffff079c097ffffffffffffffffaff9764 <|
  consChunk 288 0x8000000000017e22ca28b08080000000004475ae36b71e277fffffffffffffffffcd4791 <|
  consChunk 288 0x8000000000000279d43a99c980000000000007b445950b6e80000000000013ff461a1e33 <|
  consChunk 288 0x80000000000005ed8bfbc83480000000000000093a993383800000000000010f88bbf7c1 <|
  consChunk 288 0x800000000000002394b484f68000000000000025ecbb67c380000000000000a82b9552dd <|
  consChunk 288 0x8000000000000000573765df80000000000000027b101c4d800000000000000261616380 <|
  consChunk 288 0x800000000000000086529c048000000000000001077f196080000000000000037b95a566 <|
  consChunk 288 0x80000000000000000e6ef0938000000000000004aae2cb6180000000000000001addd782 <|
  consChunk 288 0x800000000000000117c3183f80000000000000003dcc1bcc8000000000000004762447e3 <|
  consChunk 288 0x800000000000000015d52b6b8000000000000000b29902bb8000000000000001af84fd41 <|
  0x80000000000074475cd648a38000000000001ba4adb68fbe8000000000000000158e0e51

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5553` pass. -/
theorem node5553_first : firstCheck 5553 node5553 = true := by
  cega

/-- The fields `13` to `24` of the node `5553` pass. -/
theorem node5553_second : fieldsCheck 13 12 5553 node5553 = true := by
  cega

/-- The stored value of the node `5554`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5554 : ℕ :=
  consChunk 288 0x80000000000000003040a25d8000000000000000a16bc0ed7ffffffffffffffe0d72552b <|
  consChunk 288 0x80000000000000001c3baf927fffffffffffffffd26139ca7fffffffffffffffccc326a6 <|
  consChunk 288 0x7ffffffffffffffff03f24b58000000000000000165938837fffffffffffffffe85ed7e8 <|
  consChunk 288 0x800000000000000008a5dda47ffffffffffffffff7ec6e73800000000000000011d1a230 <|
  consChunk 288 0x7ffffffffffffffff9693c527ffffffffffffffff97cf4f48000000000000000088cf0c7 <|
  consChunk 288 0x7ffffffffffffffffdf36e57800000000000000007d2700980000000000000000029b25f <|
  consChunk 288 0x7ffffffffffffffffeac83838000000000000000049984327ffffffffffffffffc4ca609 <|
  consChunk 288 0x7ffffffffffffffffcc0ba477fffffffffffffffff1684907ffffffffffffffffb097e5c <|
  consChunk 288 0x8000000000017b96d0ffc3d7800000000044079790fa53837fffffffffffffffffc50452 <|
  consChunk 288 0x8000000000000276cbc044ff80000000000007a528123dca80000000000013e3ec0677f8 <|
  consChunk 288 0x80000000000005e46b34febd80000000000000090af1eb8f800000000000010d1b120ffd <|
  consChunk 288 0x80000000000000233cd9ab5e8000000000000025c12ecf1680000000000000a6bd5c3b3a <|
  consChunk 288 0x800000000000000055a7b4c6800000000000000276c210b380000000000000025dcb24cd <|
  consChunk 288 0x800000000000000085d5e7078000000000000001052a926180000000000000036dbd9f6e <|
  consChunk 288 0x80000000000000000cd210c68000000000000004a0e603b48000000000000000192e2d4d <|
  consChunk 288 0x8000000000000001156f594e80000000000000003db10a1680000000000000046e89d5ea <|
  consChunk 288 0x8000000000000000157e38978000000000000000b13da3ee8000000000000001ab7fcf09 <|
  0x8000000000007411e4f4bbeb8000000000001b89f08e91cd80000000000000001577b4d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5554` pass. -/
theorem node5554_first : firstCheck 5554 node5554 = true := by
  cega

/-- The fields `13` to `24` of the node `5554` pass. -/
theorem node5554_second : fieldsCheck 13 12 5554 node5554 = true := by
  cega

/-- The stored value of the node `5555`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5555 : ℕ :=
  consChunk 288 0x80000000000000002fdf8fff80000000000000009f3d35ef7ffffffffffffffe1497e63e <|
  consChunk 288 0x80000000000000001c1404e97fffffffffffffffd2c8b7947fffffffffffffffcd3d368b <|
  consChunk 288 0x7ffffffffffffffff041524b80000000000000001618657f7fffffffffffffffe87c0f8c <|
  consChunk 288 0x8000000000000000089e9c827ffffffffffffffff7e143e5800000000000000011c09b63 <|
  consChunk 288 0x7ffffffffffffffff963ce807ffffffffffffffff9985706800000000000000008901466 <|
  consChunk 288 0x7ffffffffffffffffde3a4ba800000000000000007c4ad4b8000000000000000001a95ec <|
  consChunk 288 0x7ffffffffffffffffebe89668000000000000000049ce56c7ffffffffffffffffc5ca960 <|
  consChunk 288 0x7ffffffffffffffffcc825d67fffffffffffffffff2716757ffffffffffffffffb118251 <|
  consChunk 288 0x800000000001790cc54ee8348000000000439a3c9d0787247fffffffffffffffffbb52ed <|
  consChunk 288 0x80000000000002740a9f5f4e8000000000000795f10889e280000000000013c967eb80f6 <|
  consChunk 288 0x80000000000005db6e2641a98000000000000008e7db3704800000000000010aabac0513 <|
  consChunk 288 0x8000000000000022e6315fd98000000000000025a81c615980000000000000a54d35a82d <|
  consChunk 288 0x80000000000000005442362f800000000000000278b5cea880000000000000025de12a95 <|
  consChunk 288 0x800000000000000086f0495d8000000000000001032ef75d80000000000000036233b732 <|
  consChunk 288 0x80000000000000000ce743958000000000000004973f506b8000000000000000199707b1 <|
  consChunk 288 0x800000000000000113f73e5d80000000000000003e6dcc34800000000000000466df4d37 <|
  consChunk 288 0x800000000000000015288ae08000000000000000b0715c2d8000000000000001a7b0353a <|
  0x80000000000073dc61325efc8000000000001b6f3d08a1448000000000000000156174de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5555` pass. -/
theorem node5555_first : firstCheck 5555 node5555 = true := by
  cega

/-- The fields `13` to `24` of the node `5555` pass. -/
theorem node5555_second : fieldsCheck 13 12 5555 node5555 = true := by
  cega

/-- The stored value of the node `5556`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5556 : ℕ :=
  consChunk 288 0x80000000000000002f795f3a80000000000000009d10aa247ffffffffffffffe1baa7255 <|
  consChunk 288 0x80000000000000001be7d0957fffffffffffffffd334204c7fffffffffffffffcdbb3341 <|
  consChunk 288 0x7ffffffffffffffff047ca9f800000000000000015d6ea157fffffffffffffffe89d65ab <|
  consChunk 288 0x800000000000000008957e707ffffffffffffffff7d95936800000000000000011ac0f08 <|
  consChunk 288 0x7ffffffffffffffff960b3507ffffffffffffffff9b333958000000000000000089091f5 <|
  consChunk 288 0x7ffffffffffffffffdd5cbbd800000000000000007b5e50e8000000000000000000cc67a <|
  consChunk 288 0x7ffffffffffffffffecf58448000000000000000049eb5717ffffffffffffffffc6c54d0 <|
  consChunk 288 0x7ffffffffffffffffccfd24f7fffffffffffffffff3679c17ffffffffffffffffb1a395f <|
  consChunk 288 0x8000000000017685ccf1bb228000000000432d93f954ff407fffffffffffffffffb28998 <|
  consChunk 288 0x80000000000002717049bb458000000000000786b72b661280000000000013af5dd22062 <|
  consChunk 288 0x80000000000005d28c4388a98000000000000008ccfb3eb180000000000001083d9da12b <|
  consChunk 288 0x800000000000002291e62dcb80000000000000259b556b7680000000000000a3dedb8244 <|
  consChunk 288 0x800000000000000052e64d6c80000000000000027f4edf86800000000000000260aade25 <|
  consChunk 288 0x800000000000000088dbf433800000000000000101bbcc6c800000000000000358b91634 <|
  consChunk 288 0x80000000000000000e42d7ac80000000000000048dc0835380000000000000001be0382e <|
  consChunk 288 0x8000000000000001134ce21180000000000000003f7923bb80000000000000045f72affb <|
  consChunk 288 0x800000000000000014d41da58000000000000000b027b5128000000000000001a3d59b2d <|
  0x80000000000073a6c6878b478000000000001b548e15d2888000000000000000154b523d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5556` pass. -/
theorem node5556_first : firstCheck 5556 node5556 = true := by
  cega

/-- The fields `13` to `24` of the node `5556` pass. -/
theorem node5556_second : fieldsCheck 13 12 5556 node5556 = true := by
  cega

/-- The stored value of the node `5557`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5557 : ℕ :=
  consChunk 288 0x80000000000000002efbb8af80000000000000009ad33e1b7ffffffffffffffe22bbc3c5 <|
  consChunk 288 0x80000000000000001ba88a7c7fffffffffffffffd3b2d0397fffffffffffffffce4daef1 <|
  consChunk 288 0x7ffffffffffffffff05ea5718000000000000000159033557fffffffffffffffe8cfbf90 <|
  consChunk 288 0x80000000000000000885211a7ffffffffffffffff7dd4d77800000000000000011894e7d <|
  consChunk 288 0x7ffffffffffffffff96635507ffffffffffffffff9cd4193800000000000000008870893 <|
  consChunk 288 0x7ffffffffffffffffdcea390800000000000000007a2a3f0800000000000000000032310 <|
  consChunk 288 0x7ffffffffffffffffedc66c48000000000000000049aa56e7ffffffffffffffffc7b6ada <|
  consChunk 288 0x7ffffffffffffffffcd8db0f7fffffffffffffffff4220177ffffffffffffffffb25f8e0 <|
  consChunk 288 0x800000000001740334e5aef7800000000042c1908b4379817fffffffffffffffffacc277 <|
  consChunk 288 0x800000000000026eca7cb21f80000000000007778bd08a168000000000001395510ee2e1 <|
  consChunk 288 0x80000000000005c9b8ff0e728000000000000008aca30d5f8000000000000105cb1d0e9e <|
  consChunk 288 0x80000000000000223d1e7cc580000000000000258ca8869580000000000000a26f316b1c <|
  consChunk 288 0x80000000000000005176d1478000000000000002854b92b38000000000000002633129d1 <|
  consChunk 288 0x80000000000000008a227c7580000000000000010071cf5a80000000000000034eb5a422 <|
  consChunk 288 0x80000000000000000f4e41438000000000000004843e3f8b80000000000000001e44991a <|
  consChunk 288 0x800000000000000112de43e680000000000000004004012b8000000000000004582c0c7f <|
  consChunk 288 0x80000000000000001480ec5a8000000000000000affcb38e80000000000000019faf8e8b <|
  0x800000000000737117b8889d8000000000001b39e51af401800000000000000015354bb7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5557` pass. -/
theorem node5557_first : firstCheck 5557 node5557 = true := by
  cega

/-- The fields `13` to `24` of the node `5557` pass. -/
theorem node5557_second : fieldsCheck 13 12 5557 node5557 = true := by
  cega

/-- The stored value of the node `5558`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5558 : ℕ :=
  consChunk 288 0x80000000000000002e5a33e18000000000000000987817cb7ffffffffffffffe29d80059 <|
  consChunk 288 0x80000000000000001b4c5e487fffffffffffffffd44f2c927fffffffffffffffceffe641 <|
  consChunk 288 0x7ffffffffffffffff08e0c9e8000000000000000154126747fffffffffffffffe91bd644 <|
  consChunk 288 0x80000000000000000869e4287ffffffffffffffff7f2f24c800000000000000011512017 <|
  consChunk 288 0x7ffffffffffffffff97894257ffffffffffffffff9e651318000000000000000086e7ade <|
  consChunk 288 0x7ffffffffffffffffdd160918000000000000000078894a07fffffffffffffffffff98af <|
  consChunk 288 0x7ffffffffffffffffee401528000000000000000048dcb897ffffffffffffffffc89c37c <|
  consChunk 288 0x7ffffffffffffffffce401687fffffffffffffffff4851517ffffffffffffffffb365545 <|
  consChunk 288 0x800000000001718644f1907f8000000000425624375cfbef7fffffffffffffffffab67fc <|
  consChunk 288 0x800000000000026bf0970e2c80000000000007688b7de49a800000000000137ada09d0ee <|
  consChunk 288 0x80000000000005c0e7c0f1f380000000000000087d0e8cbf800000000000010354a0180c <|
  consChunk 288 0x8000000000000021e5a1337a80000000000000256f57c03080000000000000a0fd87190d <|
  consChunk 288 0x80000000000000004fefd492800000000000000285c5a1c1800000000000000262ade011 <|
  consChunk 288 0x800000000000000089c35cad8000000000000000fec9e661800000000000000341ea506e <|
  consChunk 288 0x80000000000000000ea34a6e80000000000000047aae671680000000000000001edfee11 <|
  consChunk 288 0x800000000000000111f4c71d80000000000000003f9e1697800000000000000450d00ce0 <|
  consChunk 288 0x8000000000000000142ef2888000000000000000af759f4780000000000000019b406491 <|
  0x800000000000733b68ff9a798000000000001b1f4b6e8d578000000000000000151f59c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5558` pass. -/
theorem node5558_first : firstCheck 5558 node5558 = true := by
  cega

/-- The fields `13` to `24` of the node `5558` pass. -/
theorem node5558_second : fieldsCheck 13 12 5558 node5558 = true := by
  cega

/-- The stored value of the node `5559`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5559 : ℕ :=
  consChunk 288 0x80000000000000002d90ee07800000000000000095fb0be37ffffffffffffffe31033071 <|
  consChunk 288 0x80000000000000001ad038c17fffffffffffffffd50c787c7fffffffffffffffcfd56870 <|
  consChunk 288 0x7ffffffffffffffff0d8878f800000000000000014e8c63d7fffffffffffffffe984644a <|
  consChunk 288 0x80000000000000000842ab0f7ffffffffffffffff81c14a680000000000000001101417b <|
  consChunk 288 0x7ffffffffffffffff999214b7ffffffffffffffff9fe561f8000000000000000084559ed <|
  consChunk 288 0x7ffffffffffffffffddeffbd80000000000000000766fc8480000000000000000002bb40 <|
  consChunk 288 0x7ffffffffffffffffee5a542800000000000000004773ec67ffffffffffffffffc9754b3 <|
  consChunk 288 0x7ffffffffffffffffcf184407fffffffffffffffff4887907ffffffffffffffffb4bcdaa <|
  consChunk 288 0x8000000000016f100966f476800000000041eb42bae698c97fffffffffffffffffaee925 <|
  consChunk 288 0x8000000000000268d7926f918000000000000759e4f2f092800000000000135fcc24bb1c <|
  consChunk 288 0x80000000000005b80f9405a980000000000000084297c8478000000000000100eb0795bc <|
  consChunk 288 0x80000000000000218dfde7068000000000000025406ede10800000000000009f92f31946 <|
  consChunk 288 0x80000000000000004e6736b080000000000000027ff0600f80000000000000025e9564ba <|
  consChunk 288 0x800000000000000087fd79de8000000000000000fc9dd4c6800000000000000332e17fd4 <|
  consChunk 288 0x80000000000000000c4356278000000000000004712929c080000000000000001d384686 <|
  consChunk 288 0x80000000000000011031468480000000000000003e8ef53d80000000000000044960dd1f <|
  consChunk 288 0x800000000000000013de2bcc8000000000000000ae54a70a800000000000000196d99843 <|
  0x8000000000007305f60a5e638000000000001b04dc194efd800000000000000015096745

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5559` pass. -/
theorem node5559_first : firstCheck 5559 node5559 = true := by
  cega

/-- The fields `13` to `24` of the node `5559` pass. -/
theorem node5559_second : fieldsCheck 13 12 5559 node5559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
