/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0602
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4912` to `4919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4912` to `4919`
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

* `node4912` to `node4919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4912_first`, `_second` to `node4919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4912 : ℕ :=
  consChunk 288 0x7ffffffffff5d7b5345effe47fffffffffee5bd3bd8feece80000000000c51de06403f20 <|
  consChunk 288 0x7ffffffffffbbad90691580a800000000006713557f3ad0680000000000694db5f177591 <|
  consChunk 288 0x800000000002c87da37b0fbf7ffffffffffea203bc9f7537800000000003b3b9df70bb8a <|
  consChunk 288 0x7fffffffffff61772c8ae847800000000001c5b26e9f731e7ffffffffffdd6fd382c18c7 <|
  consChunk 288 0x80000000000125366f261184800000000000d6bbfc9c96c77ffffffffffec59c76919fb4 <|
  consChunk 288 0x8000000000004f15f3b0303d7ffffffffffefe66467ffb857fffffffffffd9a48ec49ab6 <|
  consChunk 288 0x8000000000002c22e84edaa37fffffffffff4df5e91852a18000000000008d90f5b36e0c <|
  consChunk 288 0x80000000000076a5a796b8a880000000000020afbe561860800000000000b46593daa17a <|
  consChunk 288 0x800000776027c2e13752b12080000034cc814baa544993d87ffffffffffffb014df60ec2 <|
  consChunk 288 0x8000000fb8e380b0950d05e08000001136e4e9bcf055b0e480000029238b492ed9a04ed8 <|
  consChunk 288 0x80000000e01e6a2ce3099b6380000004e3d3a53f90b9f82780000007a8a5c8f5d4b9df32 <|
  consChunk 288 0x800000012861b83005fe788b80000001bce9e55737d4340c800000033c8773bda5a8560d <|
  consChunk 288 0x800000004e1f8d84864151268000000086374c6fb037dee2800000004673ec7258426f3c <|
  consChunk 288 0x800000006f276aa4d8553af98000000000a64ce3695e107780000000789dfdae6da53be9 <|
  consChunk 288 0x80000000274149989fb019928000000023148f6a15e800a5800000000ab7e4c63930a94a <|
  consChunk 288 0x800000000188e347b315cd77800000003716f7907c4c4bff8000000001a670d29b2b7af7 <|
  consChunk 288 0x8000000000003b57cb31b84a8000000000371e30a17e351280000000142ef3a2bca0b972 <|
  0x80000000004af46cf393983480000000004818f702999c7580000000000000078607638c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4912` pass. -/
theorem node4912_first : firstCheck 4912 node4912 = true := by
  cega

/-- The fields `13` to `24` of the node `4912` pass. -/
theorem node4912_second : fieldsCheck 13 12 4912 node4912 = true := by
  cega

/-- The stored value of the node `4913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4913 : ℕ :=
  consChunk 288 0x7ffffffffff5b6f74151b41d7fffffffffee18be1fba0c5980000000000c8ad93fbc5e94 <|
  consChunk 288 0x7ffffffffffbae2273af954980000000000688d5669dcf37800000000006aa0d5dc9e601 <|
  consChunk 288 0x800000000002d14c923ba7e87ffffffffffe9e311b971228800000000003c1b7fa65af10 <|
  consChunk 288 0x7fffffffffff6169c9e16c25800000000001cc92e83a493d7ffffffffffdcf855054a573 <|
  consChunk 288 0x80000000000129b6c94b2c08800000000000d9158c8b328b7ffffffffffec0f885a1977c <|
  consChunk 288 0x8000000000005005a6261ce17ffffffffffefb70dcb598897fffffffffffd8305e715126 <|
  consChunk 288 0x8000000000002d89ea9ad8347fffffffffff4ade5186c4218000000000008edf51aa694b <|
  consChunk 288 0x800000000000784df93b66bb80000000000020df92998bdf800000000000b676ba25473b <|
  consChunk 288 0x80000078a18b3115ce953c4080000035b18033eff6fde7987ffffffffffffb21a41b5fbd <|
  consChunk 288 0x8000000fdc2725f73a42adc4800000114ef5172e1819de4c8000002953e3359e39cb8190 <|
  consChunk 288 0x80000000e07b0d2d92930e8280000004f0c51cf7653c90cb80000007ae5848fa89192a56 <|
  consChunk 288 0x800000012bb387f24e46213a80000001c00f87016e2e8695800000034016d59b3730ed12 <|
  consChunk 288 0x800000004e5060658e9cdb818000000087200a15dae4508d80000000459747e60e098e93 <|
  consChunk 288 0x800000006f6c4f2945784cee8000000000b107ce2837f39d800000007a4c724b2793d160 <|
  consChunk 288 0x8000000027ef150af27d81f6800000002314db351907b657800000000aa411a67cb23fac <|
  consChunk 288 0x80000000018d888c26da618880000000374be2cd8ef6b0f88000000001b556410cf7bfe8 <|
  consChunk 288 0x8000000000003ce372dd3e4c80000000003597672f8c8997800000001445f66d93b79fef <|
  0x80000000004b55198bfffe61800000000048719da32983fd80000000000000079ded48cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4913` pass. -/
theorem node4913_first : firstCheck 4913 node4913 = true := by
  cega

/-- The fields `13` to `24` of the node `4913` pass. -/
theorem node4913_second : fieldsCheck 13 12 4913 node4913 = true := by
  cega

/-- The stored value of the node `4914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4914 : ℕ :=
  consChunk 288 0x7ffffffffff59af147e2ded97fffffffffeddd178f13e88480000000000cbf9290560f54 <|
  consChunk 288 0x7ffffffffffba382e0c3cd218000000000069db3906f0c05800000000006bc34e3ac151f <|
  consChunk 288 0x800000000002d8c66ab943b77ffffffffffe9b1b5d2e62e4800000000003ce35b47b2e96 <|
  consChunk 288 0x7fffffffffff61d817180c75800000000001d2b687f48ca87ffffffffffdc8fc0735a91d <|
  consChunk 288 0x8000000000012dbf74bb5793800000000000db0333588e3e7ffffffffffebcd100502769 <|
  consChunk 288 0x80000000000050d08cf69cf47ffffffffffef8fc40476f687fffffffffffd6b6b68d6955 <|
  consChunk 288 0x8000000000002eeeba2146c27fffffffffff48050628e4a48000000000008fe3b9bdcddc <|
  consChunk 288 0x80000000000079c77207c97280000000000020fa3933bbf2800000000000b82bdea257c1 <|
  consChunk 288 0x80000079acc12d07ab0add40800000368225791f97a13e107ffffffffffffb456e17baea <|
  consChunk 288 0x8000000ff838305a7f347064800000115ec89b77622fc0bc8000002970bc77dcbfbc83a8 <|
  consChunk 288 0x80000000e061731c316c782380000004fb8b0283fe8e26d280000007b052220cddfa31ac <|
  consChunk 288 0x800000012e7dd9cd46cabc0280000001c26a30ced1e5d91780000003421738b942511a5a <|
  consChunk 288 0x800000004e5a6a97cb6660de8000000087d131ca990f1dee800000004493bc557a719f59 <|
  consChunk 288 0x800000006f78e8b4621e34db8000000000bc6160e7186912800000007bc4ac8a7df30e97 <|
  consChunk 288 0x80000000288ecfdf544dee35800000002303ba80c75da0cc800000000a8be9eb23dffd83 <|
  consChunk 288 0x800000000191362d999478fa800000003762cd34d323d9518000000001c470ecb218f135 <|
  consChunk 288 0x8000000000003e7271713097800000000033f0e42bd87cc1800000001455e77c4688696b <|
  0x80000000004ba36d1b245df8800000000048b84a76771b948000000000000007b5a06df5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4914` pass. -/
theorem node4914_first : firstCheck 4914 node4914 = true := by
  cega

/-- The fields `13` to `24` of the node `4914` pass. -/
theorem node4914_second : fieldsCheck 13 12 4914 node4914 = true := by
  cega

/-- The stored value of the node `4915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4915 : ℕ :=
  consChunk 288 0x7ffffffffff58400568363387fffffffffeda986cf78f9a480000000000cef9633c03877 <|
  consChunk 288 0x7ffffffffffb9b21abfe27fe800000000006af93f9397945800000000006cb154ab0dbcc <|
  consChunk 288 0x800000000002ded13571bdac7ffffffffffe98cfd9846bae800000000003d91125b4bdee <|
  consChunk 288 0x7fffffffffff62c826d199d1800000000001d80c4debe4707ffffffffffdc374d003608b <|
  consChunk 288 0x80000000000131451708a64e800000000000dc7d2b8767bd7ffffffffffeb9303e05e57a <|
  consChunk 288 0x80000000000051747ff0c8807ffffffffffef711b6d63d357fffffffffffd53891fbd3e8 <|
  consChunk 288 0x80000000000030501d5c9fb97fffffffffff4570a7ac1f718000000000009099262f7c9d <|
  consChunk 288 0x8000000000007b0e4291a3a280000000000020fe09ecf845800000000000b97e45536dcc <|
  consChunk 288 0x8000007a7ecf49fd32b1dc40800000373cc4b941c19de3787ffffffffffffb6c99da0951 <|
  consChunk 288 0x800000100cbb8c91dda5c57c80000011660a910495c7419c80000029795c0afa70386728 <|
  consChunk 288 0x80000000dfce5edd117f0e7d800000050406a1d11398547c80000007ae739f5172ce9b8a <|
  consChunk 288 0x8000000130b908cfd5495ba580000001c3f081a59ed1d75f80000003427a08f790487fd5 <|
  consChunk 288 0x800000004e3c7ab82d740f28800000008848187a409cf335800000004369a595d6c9aa88 <|
  consChunk 288 0x800000006f4b97b0dd24883e8000000000c85abe5eb55334800000007d030237a7dc46a6 <|
  consChunk 288 0x80000000291f230d57c51c308000000022e0bc0b190508aa800000000a6f6ca1e302a202 <|
  consChunk 288 0x800000000193da474ea7c9a880000000375ad7d5fcd724878000000001d3b7ca032ae509 <|
  consChunk 288 0x800000000000400423cfec338000000000322e34dd7e83a680000000145e6a6ffc75fe4e <|
  0x80000000004bdecc012304d2800000000048ec6f59170d938000000000000007cd8b26ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4915` pass. -/
theorem node4915_first : firstCheck 4915 node4915 = true := by
  cega

/-- The fields `13` to `24` of the node `4915` pass. -/
theorem node4915_second : fieldsCheck 13 12 4915 node4915 = true := by
  cega

/-- The stored value of the node `4916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4916 : ℕ :=
  consChunk 288 0x7ffffffffff5727ff4fb46607fffffffffed7eb14dbea82680000000000d1a6fff5b65eb <|
  consChunk 288 0x7ffffffffffb95256a7c25b8800000000006be3b5f06c185800000000006d672e0e09610 <|
  consChunk 288 0x800000000002e35371f8739d7ffffffffffe975b8f28cde2800000000003e228a257fab7 <|
  consChunk 288 0x7fffffffffff643fa83e4c1b800000000001dc8359f06e7a7ffffffffffdbf02e4d6f548 <|
  consChunk 288 0x800000000001343c5e6c12af800000000000dd7bdc310bcc7ffffffffffeb6208203a9cf <|
  consChunk 288 0x80000000000051ef6c5d78407ffffffffffef5ba4b0cecfb7fffffffffffd3b70981ffd4 <|
  consChunk 288 0x80000000000031acc52b8cb37fffffffffff4327e87eb5e280000000000090fab14bb1ae <|
  consChunk 288 0x8000000000007c1e9a4c8f0c80000000000020e961c755a7800000000000ba6762c6ced3 <|
  consChunk 288 0x8000007b14eb12f0b00bf26080000037dfbce302a8907d807ffffffffffffb97089e9a36 <|
  consChunk 288 0x80000010195cfc8e145767d480000011646eb391a516751c800000296d1be2192d8f5b20 <|
  consChunk 288 0x80000000debf27a80b36c598800000050a1b2cc91faf05b580000007a8a13b0b3ab8fb08 <|
  consChunk 288 0x80000001325dec698ada0d8a80000001c499dbbe678f2f9380000003413266c0c65bd7e3 <|
  consChunk 288 0x800000004df58c703aee201b80000000888240d4e43e7ddc8000000042199e9b68585d99 <|
  consChunk 288 0x800000006ee2ffecf1ed96598000000000d4f3cb54e0c1b9800000007e03f68c4eacb53e <|
  consChunk 288 0x80000000299ebb9cf509bb4c8000000022ab83cbba60f2d4800000000a4e9d5ca88dc2d2 <|
  consChunk 288 0x800000000195643e49ca8f3c8000000037334aec40f09f6e8000000001e3209b911b766c <|
  consChunk 288 0x8000000000004197dbc91c628000000000305320773057a980000000145f269bad702d91 <|
  0x80000000004c06a64c815ffc8000000000490d839b50c9918000000000000007e5517a7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4916` pass. -/
theorem node4916_first : firstCheck 4916 node4916 = true := by
  cega

/-- The fields `13` to `24` of the node `4916` pass. -/
theorem node4916_second : fieldsCheck 13 12 4916 node4916 = true := by
  cega

/-- The stored value of the node `4917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4917 : ℕ :=
  consChunk 288 0x7ffffffffff566c97b802f027fffffffffed5d39fc49dc7480000000000d3fac14423687 <|
  consChunk 288 0x7ffffffffffb91b39cd7414a800000000006c96f82af5bca800000000006de135a48a7e0 <|
  consChunk 288 0x800000000002e63446f1761f7ffffffffffe96cb08a4993e800000000003e95af6ac0736 <|
  consChunk 288 0x7fffffffffff6643d769f436800000000001e00b07febe287ffffffffffdbbb921abd7db <|
  consChunk 288 0x800000000001369a15934ea0800000000000ddf7e7eabefc7ffffffffffeb3abe870450d <|
  consChunk 288 0x800000000000523f594adfbf7ffffffffffef4febb127cfa7fffffffffffd2335445db9c <|
  consChunk 288 0x80000000000033034ca298587fffffffffff41318160bd818000000000009103a1a1968c <|
  consChunk 288 0x8000000000007cf4ae513b5180000000000020baa70be6d2800000000000bae0e8bdb3ea <|
  consChunk 288 0x8000007b6c81e37b2eb1064080000038697bc652d38801407ffffffffffffbc48f9c0733 <|
  consChunk 288 0x800000101dd01886cf7fd20c8000001159b274ee23a5f640800000294b6d4607b1ee0d28 <|
  consChunk 288 0x80000000dd31c653b076bc26800000050dae114a24063b82800000079ec4132bc4dae070 <|
  consChunk 288 0x800000013365ed2ed43af29f80000001c45e836a93bfa232800000033e355933abd2518c <|
  consChunk 288 0x800000004d84ccabc6110ac880000000887d63de4e0b9ccb8000000040a4841472584208 <|
  consChunk 288 0x800000006e3e0ea27c3d65798000000000e22b0348f8aabe800000007ec4444678480fda <|
  consChunk 288 0x800000002a0c4e25fb2f4ca4800000002263cccad1102fde800000000a2984922a8ae5c6 <|
  consChunk 288 0x800000000195c504dca6d1a28000000036eb98dc27e301078000000001f29fd662db2a18 <|
  consChunk 288 0x800000000000432ce046485d80000000002e6395454e4b22800000001457c829c6677866 <|
  0x80000000004c1a72e9f696378000000000491b048a17b45e8000000000000007fcce2647

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4917` pass. -/
theorem node4917_first : firstCheck 4917 node4917 = true := by
  cega

/-- The fields `13` to `24` of the node `4917` pass. -/
theorem node4917_second : fieldsCheck 13 12 4917 node4917 = true := by
  cega

/-- The stored value of the node `4918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4918 : ℕ :=
  consChunk 288 0x7ffffffffff56133637905d57fffffffffed45c02283904280000000000d5ed79c111b62 <|
  consChunk 288 0x7ffffffffffb90f061562ce7800000000006d0f794be3183800000000006e1be46dd7169 <|
  consChunk 288 0x800000000002e75bb3aa6d227ffffffffffe972a415e8086800000000003ee87a50a362c <|
  consChunk 288 0x7fffffffffff68d96d853abc800000000001e2930de80e1e7ffffffffffdb9a9de48a32e <|
  consChunk 288 0x8000000000013853382c1506800000000000ddea3c33fcfd7ffffffffffeb1dc52c9d60e <|
  consChunk 288 0x80000000000052626bdb9ea37ffffffffffef4e7667554cf7fffffffffffd0aec7fb2081 <|
  consChunk 288 0x8000000000003452393121957fffffffffff3f942575dd3f80000000000090af748c3bdf <|
  consChunk 288 0x8000000000007d8cc077417580000000000020704d8733c9800000000000bae4d32b0b91 <|
  consChunk 288 0x8000007b8340cbc11076932080000038d881b079136330d07ffffffffffffbf4f8be8d00 <|
  consChunk 288 0x8000001019d14a946b53503080000011459e0b8c74b219d88000002913db1d106c6c1988 <|
  consChunk 288 0x80000000db24e17a8dc82347800000050ea74dee9e436a498000000790ca5896086cd5ea <|
  consChunk 288 0x8000000133cb18e1359673dc80000001c337bcee1fcb1abf800000033979fdaee02a1351 <|
  consChunk 288 0x800000004ce99db1f045f06d8000000088377949ea2490a5800000003f0b764fe34ea270 <|
  consChunk 288 0x800000006d5c0010f460f7f68000000000effd500d6b14e1800000007f40e78394527a37 <|
  consChunk 288 0x800000002a669a5efa9beeb78000000022096aea17f08def800000000a002fe9f24fdcf0 <|
  consChunk 288 0x800000000194ef63a4a2424b80000000368360e8c040db6f800000000202288bd352a71d <|
  consChunk 288 0x80000000000044c26d8abfff80000000002c6395d41aed79800000001448014c553449a8 <|
  0x80000000004c19af3f8390a38000000000491479a2b01dfa800000000000000813fafcc6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4918` pass. -/
theorem node4918_first : firstCheck 4918 node4918 = true := by
  cega

/-- The fields `13` to `24` of the node `4918` pass. -/
theorem node4918_second : fieldsCheck 13 12 4918 node4918 = true := by
  cega

/-- The stored value of the node `4919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4919 : ℕ :=
  consChunk 288 0x7ffffffffff56210933e27a37fffffffffed38de2136527e80000000000d77818f4c2d63 <|
  consChunk 288 0x7ffffffffffb92fe2493e03f800000000006d49ca5c5a52d800000000006e13d8b27ff8f <|
  consChunk 288 0x800000000002e6b2c2d8d3867ffffffffffe98848a2def56800000000003f18f25983a54 <|
  consChunk 288 0x7fffffffffff6c04918567af800000000001e40b9a015a6c7ffffffffffdb8e6c7b39dd4 <|
  consChunk 288 0x800000000001395d07fc25ad800000000000dd4c215001da7ffffffffffeb0bb54198b26 <|
  consChunk 288 0x8000000000005256eb6db0da7ffffffffffef57c3bb644787fffffffffffcf2ad8a62f40 <|
  consChunk 288 0x8000000000003597fb2d0e017fffffffffff3e56760d2e218000000000008ff9e8efc14d <|
  consChunk 288 0x8000000000007de32692a9b18000000000002008dafd4e64800000000000ba6d7581f298 <|
  consChunk 288 0x8000007b571c647254326e80800000392b650a99c6cf19807ffffffffffffc280362ad94 <|
  consChunk 288 0x800000100d26c0ae759b223480000011280575340f3ac3f480000028c60c147803750dc0 <|
  consChunk 288 0x80000000d897d838a21d6114800000050cf1c3af3d3b2c35800000077ea7b68d0c592558 <|
  consChunk 288 0x8000000133883560a0e24aa280000001c11fe86df0816e408000000332f9b3b7bc28d980 <|
  consChunk 288 0x800000004c239b1599dee1998000000087aebf4f92447a34800000003d4fda4e11efd55d <|
  consChunk 288 0x800000006c3c648f513227878000000000fe65e762feb752800000007f77272374f3de40 <|
  consChunk 288 0x800000002aac6e9c7edbe29180000000219c4c98194f6eb98000000009d2b26b34d80aa6 <|
  consChunk 288 0x800000000192d84821d8a3928000000035fa719a6082ebab800000000211ac5c175d35a0 <|
  consChunk 288 0x8000000000004657b587ca0280000000002a5727484680e180000000142f8b6bd7c8f369 <|
  0x80000000004c03e0b663aa93800000000048f969907a156a80000000000000082ad1b027

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4919` pass. -/
theorem node4919_first : firstCheck 4919 node4919 = true := by
  cega

/-- The fields `13` to `24` of the node `4919` pass. -/
theorem node4919_second : fieldsCheck 13 12 4919 node4919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
