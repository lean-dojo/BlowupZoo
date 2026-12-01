/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0504
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4128` to `4135` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4128` to `4135`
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

* `node4128` to `node4135`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4128_first`, `_second` to `node4135_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4128`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4128 : ℕ :=
  consChunk 288 0x7ffffffffffffd2c618606487ffffffffffffce86e9078d3800000000000030709bad7e2 <|
  consChunk 288 0x7ffffffffffffe61e879749580000000000001eb5db298b8800000000000024d23078454 <|
  consChunk 288 0x800000000000010709aa32c67fffffffffffff935a83d48f8000000000000142daf02b6f <|
  consChunk 288 0x7fffffffffffffafa42c6fa5800000000000008f3264b8ce7fffffffffffff371264d44f <|
  consChunk 288 0x800000000000005c0720ce42800000000000003654430dfb7fffffffffffff96f67b3114 <|
  consChunk 288 0x80000000000000207cc61eca7fffffffffffffae92adae117ffffffffffffff641d8ec0e <|
  consChunk 288 0x80000000000000107585b3167fffffffffffffcad1f98b44800000000000003938bc29a1 <|
  consChunk 288 0x800000000000002dbc5e31da800000000000000ba4cc7eaa800000000000003b2af47065 <|
  consChunk 288 0x80000003d80480179de4c53980000003aba8c41e824fee3d7ffffffffffffff6ea206663 <|
  consChunk 288 0x8000000186fd2901cb9d1d44800000022abe01fe0123b251800000033be4776a3c287e47 <|
  consChunk 288 0x800000001402a0d5318f5e8180000000af133347efa8316c800000011a2b0c21f9166fe7 <|
  consChunk 288 0x8000000025870a7982a6b4a18000000047cd177944c24a5a8000000077420fda8b340ceb <|
  consChunk 288 0x80000000047f7995bd520fdb80000000151bcbbefb36178b800000000c42c6f200d92817 <|
  consChunk 288 0x800000000b9f20396a402eaf80000000005f3160bc70ce20800000001027afb95e14b3d6 <|
  consChunk 288 0x8000000005ddddd463ba9b4f800000000545d4e8033de5b98000000002e7d0021a88e65d <|
  consChunk 288 0x80000000007f869e8aab20af80000000066f458f8bcb941f8000000000a110060e0e265c <|
  consChunk 288 0x80000000000000000d08d11680000000005f94d2e7d9685c8000000003ddeb80ce2905ed <|
  0x800000000004941f95723b3480000000000493ab4de878f48000000000000000012240f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4128` pass. -/
theorem node4128_first : firstCheck 4128 node4128 = true := by
  cega

/-- The fields `13` to `24` of the node `4128` pass. -/
theorem node4128_second : fieldsCheck 13 12 4128 node4128 = true := by
  cega

/-- The stored value of the node `4129`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4129 : ℕ :=
  consChunk 288 0x7ffffffffffffd25b8a28b647ffffffffffffce0d40a60d7800000000000030ea595869b <|
  consChunk 288 0x7ffffffffffffe5eec5d7d2d80000000000001ef48de5efd80000000000002523a21f66a <|
  consChunk 288 0x80000000000001086c235ff17fffffffffffff92b5a0a38b8000000000000144e36d1f3c <|
  consChunk 288 0x7fffffffffffffaf74e8cd75800000000000008fadd0fe8f7fffffffffffff363c0f7dfd <|
  consChunk 288 0x800000000000005c5185437580000000000000370d9242057fffffffffffff96b51afb7a <|
  consChunk 288 0x80000000000000205cda5d027fffffffffffffae0cfdffaf7ffffffffffffff5d15f3cdf <|
  consChunk 288 0x8000000000000010c3914cd67fffffffffffffcaa36868238000000000000039cbdf12c3 <|
  consChunk 288 0x800000000000002e0d1016fc800000000000000bd6fe0387800000000000003b8db034dd <|
  consChunk 288 0x80000003e3b68d3b8637ded780000003b71ea5346a4c9c6d7ffffffffffffff6cf0c5000 <|
  consChunk 288 0x800000018ab35aef27ab0e7780000002308c828cbcd3a03f80000003453e7e2927ff4479 <|
  consChunk 288 0x80000000142403982faaaee980000000b04f50e978f02943800000011c87e86da4956f1d <|
  consChunk 288 0x8000000025a152c1454e4ec2800000004815f0c0537c76f88000000077eb93ced2fbe89c <|
  consChunk 288 0x8000000004950f326411a7fa8000000015225b79a82ea324800000000c46f3e4d902e446 <|
  consChunk 288 0x800000000bb2b8bd3e3490d080000000006230569d1c2c3380000000102f81184445edb4 <|
  consChunk 288 0x8000000005df818007cbe42f800000000558ea28bd566a788000000002e3ab93ac40fc8f <|
  consChunk 288 0x8000000000823bda90621a708000000006794930ca10eb488000000000a5470beab60dad <|
  consChunk 288 0x80000000000000000d36ebe7800000000061396518b6bcd88000000003e4474d648f6fe6 <|
  0x8000000000049cebc929869e8000000000049c770c8b19a280000000000000000124fefe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4129` pass. -/
theorem node4129_first : firstCheck 4129 node4129 = true := by
  cega

/-- The fields `13` to `24` of the node `4129` pass. -/
theorem node4129_second : fieldsCheck 13 12 4129 node4129 = true := by
  cega

/-- The stored value of the node `4130`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4130 : ℕ :=
  consChunk 288 0x7ffffffffffffd1f2a5a18287ffffffffffffcd9542e8e39800000000000031628a112ba <|
  consChunk 288 0x7ffffffffffffe5c04f4d50b80000000000001f31dc0737880000000000002573928c73a <|
  consChunk 288 0x8000000000000109bf26923f7fffffffffffff9216de2f738000000000000146da3d9e5f <|
  consChunk 288 0x7fffffffffffffaf4aa743c080000000000000902089cda47fffffffffffff357214c116 <|
  consChunk 288 0x800000000000005c978a9d4e8000000000000037c5c705187fffffffffffff9679a4ad19 <|
  consChunk 288 0x80000000000000203bdf1c787fffffffffffffad8a6da86b7ffffffffffffff560d8b5df <|
  consChunk 288 0x80000000000000110fc809e77fffffffffffffca762bed62800000000000003a5c543f8b <|
  consChunk 288 0x800000000000002e5bdaf2ab800000000000000c071896fa800000000000003bee657d2c <|
  consChunk 288 0x80000003ef5ef6c95bb1e4ee80000003c28db5bf1eb1f5a87ffffffffffffff6b5ea4e4c <|
  consChunk 288 0x800000018e5eebda619beb9380000002364f977c995c103b800000034e8c8f973c6bd7f0 <|
  consChunk 288 0x8000000014448aba0d936dcf80000000b18457207c1c6885800000011edb36cbac9cdc3f <|
  consChunk 288 0x8000000025b9b873d346024a80000000485b32ceee92934a80000000788f963672d355b7 <|
  consChunk 288 0x8000000004aac3baada76aa5800000001527ed125fda75e5800000000c4a7fb7d5f95f52 <|
  consChunk 288 0x800000000bc602ed701f9ac580000000006545fbb94fd16f800000001036af01d2025f3c <|
  consChunk 288 0x8000000005e101be2e46115480000000056bec57fe497bf58000000002df768e2d3a5037 <|
  consChunk 288 0x800000000084ef5fbaf16d098000000006831ff5b2bff2288000000000a981464897370c <|
  consChunk 288 0x80000000000000000d65116d800000000062d80730471ff08000000003ea7d1690e5a178 <|
  0x800000000004a5ae540645b6800000000004a539252c51f280000000000000000127bd0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4130` pass. -/
theorem node4130_first : firstCheck 4130 node4130 = true := by
  cega

/-- The fields `13` to `24` of the node `4130` pass. -/
theorem node4130_second : fieldsCheck 13 12 4130 node4130 = true := by
  cega

/-- The stored value of the node `4131`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4131 : ℕ :=
  consChunk 288 0x7ffffffffffffd18b7871b1d7ffffffffffffcd1efe8b355800000000000031d91f891f1 <|
  consChunk 288 0x7ffffffffffffe5932b812e780000000000001f6dbc4a409800000000000025c1f68db2b <|
  consChunk 288 0x800000000000010b02776caf7fffffffffffff917e587bc98000000000000148bf0aa21f <|
  consChunk 288 0x7fffffffffffffaf256b64f480000000000000908a8029607fffffffffffff34b4971179 <|
  consChunk 288 0x800000000000005cd931a71480000000000000387cc942c67fffffffffffff964418a03e <|
  consChunk 288 0x800000000000002019e5050b7fffffffffffffad0b091bd07ffffffffffffff4f05bfb1d <|
  consChunk 288 0x80000000000000115a15a0257fffffffffffffca4a4125c7800000000000003aea01f492 <|
  consChunk 288 0x800000000000002ea8addf0b800000000000000c350e0168800000000000003c4d064449 <|
  consChunk 288 0x80000003fafe119f701dc02680000003cdf6430aeaf9a3d77ffffffffffffff69ec15688 <|
  consChunk 288 0x80000001920015ff1d889f49800000023c0780fb90f948ba8000000357cefb03c05665c8 <|
  consChunk 288 0x8000000014643c8606acf2ea80000000b2b2769d676113a58000000121252fdb8ad6b6bf <|
  consChunk 288 0x8000000025d05441d7cd3e0c80000000489d037fe2acbbf780000000792e456ef03965ec <|
  consChunk 288 0x8000000004c0961801e5eb9380000000152c9239752861c6800000000c4d741479a99eb2 <|
  consChunk 288 0x800000000bd9045f8274cf0780000000006871e870fc6b3980000000103d46c0bb146683 <|
  consChunk 288 0x8000000005e263d5cf66f20180000000057ed9ef39918af58000000002db34f4d9c32575 <|
  consChunk 288 0x8000000000879f1d3bc6aa3f80000000068cccac83c096d78000000000adbcb965903864 <|
  consChunk 288 0x80000000000000000d9340258000000000646ef7d8af03f38000000003f08deec93054b3 <|
  0x800000000004ae686e8da066800000000004adf2d051dea98000000000000000012a7b10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4131` pass. -/
theorem node4131_first : firstCheck 4131 node4131 = true := by
  cega

/-- The fields `13` to `24` of the node `4131` pass. -/
theorem node4131_second : fieldsCheck 13 12 4131 node4131 = true := by
  cega

/-- The stored value of the node `4132`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4132 : ℕ :=
  consChunk 288 0x7ffffffffffffd1260fdcc547ffffffffffffccaa81df3588000000000000324e0bd7d66 <|
  consChunk 288 0x7ffffffffffffe56761b972e80000000000001fa825b6b598000000000000260ec345f97 <|
  consChunk 288 0x800000000000010c35dcaa397fffffffffffff90ec2a507d800000000000014a9180ae3a <|
  consChunk 288 0x7fffffffffffffaf0537d7858000000000000090eba6c9d17fffffffffffff3403b66bbd <|
  consChunk 288 0x800000000000005d167bd6268000000000000039328190827fffffffffffff9614762373 <|
  consChunk 288 0x800000000000001ff6fc50c17fffffffffffffac8edc2aaa7ffffffffffffff47fff3d9f <|
  consChunk 288 0x8000000000000011a26708f07fffffffffffffca1fa578fc800000000000003b74cf732c <|
  consChunk 288 0x800000000000002ef3783028800000000000000c60d18b7a800000000000003ca9849ea6 <|
  consChunk 288 0x80000004069401b0d3e2e71680000003d9586d81d969efa07ffffffffffffff68996e7e9 <|
  consChunk 288 0x800000019596fa492656b4088000000241b45ec9f5d76bf5800000036105e39eae293fcc <|
  consChunk 288 0x8000000014831d8989bd27d580000000b3d9d1a08e74f72f800000012365f7c8ca85a52f <|
  consChunk 288 0x8000000025e53a2105c059ad8000000048db80afc8d7832b8000000079c7c473abd3c6a8 <|
  consChunk 288 0x8000000004d685276822d4998000000015305984ed14f4ad800000000c4fd8e4131196b7 <|
  consChunk 288 0x800000000bebc1953dca8b8380000000006bb3a48f61a7d98000000010435354c5d59075 <|
  consChunk 288 0x8000000005e3ac246009f4f6800000000591b15cb60880598000000002d6ea110ffc1693 <|
  consChunk 288 0x80000000008a4928592bee11800000000696518cb5321dd08000000000b1f78962b66a13 <|
  consChunk 288 0x80000000000000000dc1768d800000000065fc9b2c924f8f8000000003f67aa69d57dfe5 <|
  0x800000000004b71aba9775d2800000000004b6a4afd411498000000000000000012d390a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4132` pass. -/
theorem node4132_first : firstCheck 4132 node4132 = true := by
  cega

/-- The fields `13` to `24` of the node `4132` pass. -/
theorem node4132_second : fieldsCheck 13 12 4132 node4132 = true := by
  cega

/-- The stored value of the node `4133`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4133 : ℕ :=
  consChunk 288 0x7ffffffffffffd0c277a72717ffffffffffffcc37d9a544c800000000000032c142986e2 <|
  consChunk 288 0x7ffffffffffffe53cf8330e280000000000001fe11078fc980000000000002659ef2139e <|
  consChunk 288 0x800000000000010d59298f727fffffffffffff906069902d800000000000014c515a5037 <|
  consChunk 288 0x7fffffffffffffaeea0a792c800000000000009143f861817fffffffffffff335f884e13 <|
  consChunk 288 0x800000000000005d4f6fd4478000000000000039e6d9d3777fffffffffffff95eab63fb7 <|
  consChunk 288 0x800000000000001fd337bd997fffffffffffffac15eefc427ffffffffffffff40fd992df <|
  consChunk 288 0x8000000000000011e8a97b2c7fffffffffffffc9f653892e800000000000003bfca5ca17 <|
  consChunk 288 0x800000000000002f3c2b0fc7800000000000000c8a56d84a800000000000003d03d50f03 <|
  consChunk 288 0x8000000412209cbb23b01c6380000003e4b40dcac9ffaf077ffffffffffffff6766ffdfb <|
  consChunk 288 0x800000019923915d4b5da3d98000000247561cf7c0fae793800000036a312625ed5dee99 <|
  consChunk 288 0x8000000014a12f939874dfa980000000b4fa739c8828da2d80000001259d92493724cbd2 <|
  consChunk 288 0x8000000025f876e06e0082e9800000004916bbe9724a9e58800000007a5c24702db85002 <|
  consChunk 288 0x8000000004ec8fa5827671948000000015334d043e9b3064800000000c51b377567081e7 <|
  consChunk 288 0x800000000bfe3d6ae906be4c80000000006f0ab65c53ff6b800000001048dc7377e74db9 <|
  consChunk 288 0x8000000005e4dddd958cdf6b8000000005a470eb83c923b48000000002d29855d89bc5c8 <|
  consChunk 288 0x80000000008cebefc07e299d80000000069fafee99a1ff2b8000000000b6302479a1bec8 <|
  consChunk 288 0x80000000000000000defb3258000000000677fa489ee83818000000003fc43a5117895d9 <|
  0x800000000004bfc54806c072800000000004bf4ed396261b8000000000000000012ff6f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4133` pass. -/
theorem node4133_first : firstCheck 4133 node4133 = true := by
  cega

/-- The fields `13` to `24` of the node `4133` pass. -/
theorem node4133_second : fieldsCheck 13 12 4133 node4133 = true := by
  cega

/-- The stored value of the node `4134`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4134 : ℕ :=
  consChunk 288 0x7ffffffffffffd060b94286c7ffffffffffffcbc7102f59b80000000000003332b9bce4a <|
  consChunk 288 0x7ffffffffffffe513f38baf7800000000000020187686b9c800000000000026a3728c064 <|
  consChunk 288 0x800000000000010e6c452eaf7fffffffffffff8fdb2469da800000000000014dfe6825d8 <|
  consChunk 288 0x7fffffffffffffaed3d95ac68000000000000091937c7d7b7fffffffffffff32c81181b6 <|
  consChunk 288 0x800000000000005d841d0750800000000000003a99bd9fdc7fffffffffffff95c6c7a43b <|
  consChunk 288 0x800000000000001faeaeea9d7fffffffffffffaba043c7f47ffffffffffffff3a0041b71 <|
  consChunk 288 0x80000000000000122cc980087fffffffffffffc9ce40c2d1800000000000003c81705470 <|
  consChunk 288 0x800000000000002f82baa56a800000000000000cb190e48a800000000000003d5bf04182 <|
  consChunk 288 0x800000041da35e52612a96c980000003f008a9cbdba83b827ffffffffffffff66551e5ab <|
  consChunk 288 0x800000019ca5a5ac8056d35e800000024cec6c2c1a3b2e338000000373504e3b1bb7343d <|
  consChunk 288 0x8000000014be7153beeb3f9480000000b6144e04e15319e38000000127cbddee9cebcbbc <|
  consChunk 288 0x80000000260a0f5d1aa4f5db80000000494eb8e0b31468d6800000007aeb626064769e2f <|
  consChunk 288 0x800000000502b42026af022e80000000153571da0a8ccae8800000000c5306448cb6f4c5 <|
  consChunk 288 0x800000000c1078e35938e3ab80000000007276b0c8b3781d80000000104de645fa59d9ec <|
  consChunk 288 0x8000000005e5fb0a968d63e58000000005b716b320b3bce18000000002ce41718626b60e <|
  consChunk 288 0x80000000008f8659ac6b99c18000000006a8e8328d26c6638000000000ba655be62dce46 <|
  consChunk 288 0x80000000000000000e1df469800000000068f72dc518893e800000000401e8d6d71e3a4d <|
  0x800000000004c86788cc906d800000000004c7f0ad893a2080000000000000000132b4c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4134` pass. -/
theorem node4134_first : firstCheck 4134 node4134 = true := by
  cega

/-- The fields `13` to `24` of the node `4134` pass. -/
theorem node4134_second : fieldsCheck 13 12 4134 node4134 = true := by
  cega

/-- The stored value of the node `4135`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4135 : ℕ :=
  consChunk 288 0x7ffffffffffffd000db725e77ffffffffffffcb582d02d9c800000000000033a269e763b <|
  consChunk 288 0x7ffffffffffffe4ec567d4348000000000000204e53e882e800000000000026eb484455f <|
  consChunk 288 0x800000000000010f6f2dd7027fffffffffffff8f5c6009a5800000000000014f98949759 <|
  consChunk 288 0x7fffffffffffffaec29145c88000000000000091da49e2107fffffffffffff323d43200e <|
  consChunk 288 0x800000000000005db49d461a800000000000003b4b1a3c4c7fffffffffffff95a88ca7c2 <|
  consChunk 288 0x800000000000001f897f93e77fffffffffffffab2dd5d5337ffffffffffffff3309ab42d <|
  consChunk 288 0x80000000000000126eb259977fffffffffffffc9a75c2eec800000000000003d031cca8a <|
  consChunk 288 0x800000000000002fc71e8748800000000000000cd6716645800000000000003db1d3c736 <|
  consChunk 288 0x80000004291b700e11fe880f80000003fb557c224884abe87ffffffffffffff65642c3fd <|
  consChunk 288 0x80000001a01cd7effc15182c800000025276c742b339bed6800000037c629ddeec674236 <|
  consChunk 288 0x8000000014dadeae6521e67b80000000b7273b01c3111bb38000000129f097deaac2de69 <|
  consChunk 288 0x80000000261a018013c437068000000049836f0e67c2c6e8800000007b756944f41e4839 <|
  consChunk 288 0x800000000518f0f0da0dde75800000001536c8edd5501501800000000c53d148e159a996 <|
  consChunk 288 0x800000000c22735c4e7649bf800000000075f73c2f23cb0780000000105271eee1050ba2 <|
  consChunk 288 0x8000000005e704c5c3a490708000000005c9a09281c872c18000000002c9e6860ae7a2a2 <|
  consChunk 288 0x80000000009217c4fa70f1568000000006b1f9dc42e979b78000000000be9664c4816760 <|
  consChunk 288 0x80000000000000000e4c38d680000000006a62b5f204b46480000000040769b7c268c2e0 <|
  0x800000000004d1006f31c5d0800000000004d0892ff60be2800000000000000001357278

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4135` pass. -/
theorem node4135_first : firstCheck 4135 node4135 = true := by
  cega

/-- The fields `13` to `24` of the node `4135` pass. -/
theorem node4135_second : fieldsCheck 13 12 4135 node4135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
