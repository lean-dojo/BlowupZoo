/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0134
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1168` to `1175` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1168` to `1175`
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

* `node1168` to `node1175`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1168_first`, `_second` to `node1175_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1168`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1168 : ℕ :=
  consChunk 288 0x80000000000000463e91f2088000000000000148c6601a827ffffffffffffebece6e71dc <|
  consChunk 288 0x800000000000002ca4dfd06a7fffffffffffffb4aa8c20a27fffffffffffffa77eed7a79 <|
  consChunk 288 0x7fffffffffffffe6e616e32e8000000000000014f3c117107fffffffffffffd1088e4b0c <|
  consChunk 288 0x800000000000000f1d9400d57ffffffffffffff79535608680000000000000216fce3a48 <|
  consChunk 288 0x7ffffffffffffffbec3eb3957ffffffffffffff463a3b57b8000000000000013e24aa3cf <|
  consChunk 288 0x7ffffffffffffff8b01f7b86800000000000001091952b797fffffffffffffff301e0db6 <|
  consChunk 288 0x80000000000000014f7c811b8000000000000001b3b328dc7ffffffffffffff85fb9a56f <|
  consChunk 288 0x7ffffffffffffffdf58db9597ffffffffffffffdc69967937ffffffffffffff3bc6803c0 <|
  consChunk 288 0x80000000000033c706ae775480000000000059170f5d46418000000000000001f8467a22 <|
  consChunk 288 0x8000000000000cdbd808990f8000000000000f0992219cc980000000000014ffa228632f <|
  consChunk 288 0x8000000000000f5004ed880180000000000011e129535e648000000000000bf08e287cea <|
  consChunk 288 0x8000000000000d594a07f14980000000000009e493bebbdf80000000000005d3a2f33446 <|
  consChunk 288 0x8000000000000030ac9efbf48000000000000ea037246edf80000000000001107da12815 <|
  consChunk 288 0x80000000000004cf59ceb29e800000000000005023d7e9448000000000001332aad215a8 <|
  consChunk 288 0x8000000000000e3989d290a7800000000000007d090930968000000000000740843af73d <|
  consChunk 288 0x800000000000002d0f29c05a80000000000006f8ebe3b91a800000000000030485ec76dd <|
  consChunk 288 0x800000000000002355c972f180000000000002ee1246596a800000000000057f1b607ea4 <|
  0x800000000000038694cd09488000000000001f6d45805d208000000000000000347bc4fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1168` pass. -/
theorem node1168_first : firstCheck 1168 node1168 = true := by
  cega

/-- The fields `13` to `24` of the node `1168` pass. -/
theorem node1168_second : fieldsCheck 13 12 1168 node1168 = true := by
  cega

/-- The stored value of the node `1169`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1169 : ℕ :=
  consChunk 288 0x80000000000000448b2c84e88000000000000142432807647ffffffffffffec6069257e5 <|
  consChunk 288 0x800000000000002bde131ad07fffffffffffffb66ac5ef287fffffffffffffa929d4690d <|
  consChunk 288 0x7fffffffffffffe74fb9b5d98000000000000014a659866a7fffffffffffffd234305834 <|
  consChunk 288 0x800000000000000ec051964c7ffffffffffffff796de2d858000000000000020970e1641 <|
  consChunk 288 0x7ffffffffffffffbd5f530c47ffffffffffffff4a70b347a800000000000001352e9682a <|
  consChunk 288 0x7ffffffffffffff8ede5347e80000000000000102117b9337fffffffffffffff3a1e90a3 <|
  consChunk 288 0x8000000000000001390890518000000000000001cc111d7f7ffffffffffffff88d47485b <|
  consChunk 288 0x7ffffffffffffffdebb068be7ffffffffffffffdd4c8d70f7ffffffffffffff4162498f7 <|
  consChunk 288 0x800000000000305cd42541c480000000000053251015c67b8000000000000001e34849c6 <|
  consChunk 288 0x8000000000000c0f0109d0208000000000000e1296ad5d1180000000000013a9c6f3047e <|
  consChunk 288 0x8000000000000e709f9ff91b80000000000010d04c684e748000000000000b311e5f2fbd <|
  consChunk 288 0x8000000000000c8613f64e6c800000000000094b383825a18000000000000574e6b1ff27 <|
  consChunk 288 0x800000000000002d99644dfa8000000000000dc9417155c980000000000000f5a2daf988 <|
  consChunk 288 0x80000000000004897ae1abe7800000000000004922b051628000000000001219674ab806 <|
  consChunk 288 0x8000000000000d6e60a4a9b680000000000000764e80e48880000000000006d51fe97067 <|
  consChunk 288 0x8000000000000029492b42d980000000000006962e78760680000000000002dc1669449d <|
  consChunk 288 0x800000000000002298a7086380000000000002c2f9df85c88000000000000530f01a76df <|
  0x800000000000036b315a9f588000000000001f01db3d6c98800000000000000033e05975

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1169` pass. -/
theorem node1169_first : firstCheck 1169 node1169 = true := by
  cega

/-- The fields `13` to `24` of the node `1169` pass. -/
theorem node1169_second : fieldsCheck 13 12 1169 node1169 = true := by
  cega

/-- The stored value of the node `1170`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1170 : ℕ :=
  consChunk 288 0x8000000000000042e11e0f3a800000000000013be474bcc07ffffffffffffecd12d11391 <|
  consChunk 288 0x800000000000002b1a359cd27fffffffffffffb8214dd9287fffffffffffffaaccb84181 <|
  consChunk 288 0x7fffffffffffffe7b84d90ed80000000000000145a4c8e697fffffffffffffd35983654c <|
  consChunk 288 0x800000000000000e64e6831f7ffffffffffffff799a6d5d6800000000000001fc2cc4891 <|
  consChunk 288 0x7ffffffffffffffbc0fae9067ffffffffffffff4e8d056678000000000000012c676555f <|
  consChunk 288 0x7ffffffffffffff92a8226ca800000000000000fb302f3c27fffffffffffffff443394c7 <|
  consChunk 288 0x800000000000000122c76af08000000000000001e361c9827ffffffffffffff8b9c4aa31 <|
  consChunk 288 0x7ffffffffffffffde239a2857ffffffffffffffde28093c87ffffffffffffff46dea1e16 <|
  consChunk 288 0x8000000000002d193bface9a8000000000004d8248cf50358000000000000001cef5d9d5 <|
  consChunk 288 0x8000000000000b4cc45e74878000000000000d255b7324948000000000001265e859b8b5 <|
  consChunk 288 0x8000000000000d998348c3d98000000000000fcc18ef94848000000000000a78e21ecf20 <|
  consChunk 288 0x8000000000000bbafd86691e80000000000008b942226c7f8000000000000519a82e643c <|
  consChunk 288 0x800000000000002aa5e82d888000000000000cfb84154e1880000000000000dcf4387418 <|
  consChunk 288 0x80000000000004464bddb8c78000000000000042a0a75fa9800000000000110a10111a49 <|
  consChunk 288 0x8000000000000caa549dbf66800000000000006fd1771ee8800000000000066e807f2c99 <|
  consChunk 288 0x8000000000000025c029836380000000000006372cd597b880000000000002b4f90f3a62 <|
  consChunk 288 0x8000000000000021dffefbc58000000000000299a3c5601580000000000004e59dcf1491 <|
  0x80000000000003509eada85e8000000000001e9851d59859800000000000000033473e18

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1170` pass. -/
theorem node1170_first : firstCheck 1170 node1170 = true := by
  cega

/-- The fields `13` to `24` of the node `1170` pass. -/
theorem node1170_second : fieldsCheck 13 12 1170 node1170 = true := by
  cega

/-- The stored value of the node `1171`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1171 : ℕ :=
  consChunk 288 0x800000000000004140dc224a8000000000000135a9df67477ffffffffffffed3f3977f80 <|
  consChunk 288 0x800000000000002a59b161937fffffffffffffb9cdd0eab87fffffffffffffac6743deb5 <|
  consChunk 288 0x7fffffffffffffe81f6dd0ee80000000000000140fb4927e7fffffffffffffd478355672 <|
  consChunk 288 0x800000000000000e0b7f38d87ffffffffffffff79d404c10800000000000001ef351053e <|
  consChunk 288 0x7ffffffffffffffbad15e8ca7ffffffffffffff528ff62be80000000000000123d24cbeb <|
  consChunk 288 0x7ffffffffffffff965d0376a800000000000000f476d2ceb7fffffffffffffff4e3ce3f8 <|
  consChunk 288 0x80000000000000010cd461568000000000000001f9cc4c587ffffffffffffff8e53b099c <|
  consChunk 288 0x7ffffffffffffffdd92204217ffffffffffffffdefda341b7ffffffffffffff4c3aaa823 <|
  consChunk 288 0x80000000000029fdc2183e3a8000000000004829d471169d8000000000000001bb39688c <|
  consChunk 288 0x8000000000000a9400f40e7d8000000000000c42c5e9a9ee800000000000113233f293ad <|
  consChunk 288 0x8000000000000ccac20fec7a8000000000000ed37aba2b8180000000000009c885ea09dd <|
  consChunk 288 0x8000000000000af8687e2a06800000000000082e0667c74580000000000004c25240121a <|
  consChunk 288 0x8000000000000027d1a20bc88000000000000c366cbaa8c080000000000000c645006b20 <|
  consChunk 288 0x8000000000000405a9cafb3f800000000000003c9483aa0c8000000000001004ecfc1165 <|
  consChunk 288 0x8000000000000bed86f722c0800000000000006990aef9b5800000000000060c63545e5c <|
  consChunk 288 0x800000000000002273407ef680000000000005dbc2f9168a800000000000028f2224cb68 <|
  consChunk 288 0x80000000000000212bb2a97980000000000002720d91f322800000000000049d23aafba4 <|
  0x80000000000003358cc94bfe8000000000001e2fadee95fc800000000000000032b067f5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1171` pass. -/
theorem node1171_first : firstCheck 1171 node1171 = true := by
  cega

/-- The fields `13` to `24` of the node `1171` pass. -/
theorem node1171_second : fieldsCheck 13 12 1171 node1171 = true := by
  cega

/-- The stored value of the node `1172`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1172 : ℕ :=
  consChunk 288 0x800000000000003fab0f48b2800000000000012f933f36207ffffffffffffedaa91c9edb <|
  consChunk 288 0x80000000000000299d18b1207fffffffffffffbb6fd043317fffffffffffffadf8f2214f <|
  consChunk 288 0x7fffffffffffffe884952e878000000000000013c6b9a89b7fffffffffffffd58fcf5de2 <|
  consChunk 288 0x800000000000000db4562b7d7ffffffffffffff7a144135b800000000000001e2902e6b9 <|
  consChunk 288 0x7ffffffffffffffb99fafca57ffffffffffffff567a534178000000000000011b73d2b3b <|
  consChunk 288 0x7ffffffffffffff99f9c6aa6800000000000000ede765ebf7fffffffffffffff58130ec8 <|
  consChunk 288 0x8000000000000000f751599c80000000000000020f83e0667ffffffffffffff90fb43ce7 <|
  consChunk 288 0x7ffffffffffffffdd05efca97ffffffffffffffdfcf5dbc27ffffffffffffff51751b0ca <|
  consChunk 288 0x800000000000270baba1337a8000000000004316cb07a1e88000000000000001a7f76c32 <|
  consChunk 288 0x80000000000009e38cea85558000000000000b6ba52790c4800000000000100ccd1786b8 <|
  consChunk 288 0x8000000000000c046adb9eb08000000000000de554958f3f8000000000000920abfe09da <|
  consChunk 288 0x8000000000000a3eb41e567f80000000000007a8d1b62689800000000000046f4b724cc0 <|
  consChunk 288 0x80000000000000251c5b6cfc8000000000000b796297c7cb80000000000000b168361702 <|
  consChunk 288 0x80000000000003c7709154998000000000000036f471c5088000000000000f0a44c52153 <|
  consChunk 288 0x8000000000000b38187fcb1480000000000000638b130d0280000000000005ae8158c89a <|
  consChunk 288 0x800000000000001f61ceb04a8000000000000583cc60071d800000000000026a83624e4c <|
  consChunk 288 0x80000000000000207ba45899800000000000024c35cc6f2680000000000004577fb5eefe <|
  0x800000000000031b49280cf98000000000001dc96e34b0898000000000000000321bcc57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1172` pass. -/
theorem node1172_first : firstCheck 1172 node1172 = true := by
  cega

/-- The fields `13` to `24` of the node `1172` pass. -/
theorem node1172_second : fieldsCheck 13 12 1172 node1172 = true := by
  cega

/-- The stored value of the node `1173`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1173 : ℕ :=
  consChunk 288 0x800000000000003e206088c18000000000000129a07791357ffffffffffffee1339296da <|
  consChunk 288 0x8000000000000028e4fed1997fffffffffffffbd06cb27cb7fffffffffffffaf813a26d1 <|
  consChunk 288 0x7fffffffffffffe8e73ed8fa80000000000000137f855ef77fffffffffffffd69fd8fe02 <|
  consChunk 288 0x800000000000000d5fa531d67ffffffffffffff7a54c0b80800000000000001d644a3c25 <|
  consChunk 288 0x7ffffffffffffffb875ec74f7ffffffffffffff5a4ce5cac80000000000000113508f0be <|
  consChunk 288 0x7ffffffffffffff9d7b3de83800000000000000e783e974e7fffffffffffffff618f65cf <|
  consChunk 288 0x8000000000000000e25fae0d800000000000000224bc79867ffffffffffffff93939f20a <|
  consChunk 288 0x7ffffffffffffffdc7e565ae7ffffffffffffffe09f336b57ffffffffffffff568cac47f <|
  consChunk 288 0x8000000000002443883bf6118000000000003e44dfea6589800000000000000195142498 <|
  consChunk 288 0x800000000000093a699484ae8000000000000aa07a24dfc38000000000000ef4223d6956 <|
  consChunk 288 0x8000000000000b467b5ef5b98000000000000d00ae6be5768000000000000881be6a58a3 <|
  consChunk 288 0x800000000000098e1dc43dd78000000000000729056af0bb8000000000000420d8901b2a <|
  consChunk 288 0x800000000000002286308fd08000000000000ac3db6fff6e800000000000009e341b06b5 <|
  consChunk 288 0x800000000000038b818ce8ad8000000000000031b6c5efa18000000000000e1a43c39557 <|
  consChunk 288 0x8000000000000a8a1aee7027800000000000005dbfc0c17f800000000000055496e65539 <|
  consChunk 288 0x800000000000001c8a739ac8800000000000052f28aeb24f80000000000002470e9f6579 <|
  consChunk 288 0x800000000000001fcfb7331c800000000000022818b811cd8000000000000414ac7da63a <|
  0x800000000000030160d126518000000000001d6400a3eacf8000000000000000318960c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1173` pass. -/
theorem node1173_first : firstCheck 1173 node1173 = true := by
  cega

/-- The fields `13` to `24` of the node `1173` pass. -/
theorem node1173_second : fieldsCheck 13 12 1173 node1173 = true := by
  cega

/-- The stored value of the node `1174`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1174 : ℕ :=
  consChunk 288 0x800000000000003ca147f2ba8000000000000123d145e9527ffffffffffffee7935620c8 <|
  consChunk 288 0x800000000000002831d13aad7fffffffffffffbe926873527fffffffffffffb0ffbb6082 <|
  consChunk 288 0x7fffffffffffffe94706f38280000000000000133a365d2e7fffffffffffffd7a7fa9d3e <|
  consChunk 288 0x800000000000000d0d9745d37ffffffffffffff7a909dc2f800000000000001ca57492b5 <|
  consChunk 288 0x7ffffffffffffffb7506b41f7ffffffffffffff5e0864c508000000000000010b6bf0864 <|
  consChunk 288 0x7ffffffffffffffa0df07e83800000000000000e14dc9b517fffffffffffffff6a93b105 <|
  consChunk 288 0x8000000000000000ce194a278000000000000002399f55d77ffffffffffffff961d4eaf1 <|
  consChunk 288 0x7ffffffffffffffdbfac376f7ffffffffffffffe16ea9ea67ffffffffffffff5b807fdd6 <|
  consChunk 288 0x80000000000021a4f1623f5680000000000039b0d52696c2800000000000000182792a9f <|
  consChunk 288 0x8000000000000897f0484cf980000000000009e15b50a0ff8000000000000de7312bd130 <|
  consChunk 288 0x8000000000000a90d7d799648000000000000c24dd8b157980000000000007ebd72a412d <|
  consChunk 288 0x80000000000008e6ae1b754d80000000000006ae3239e47f80000000000003d70e0bd204 <|
  consChunk 288 0x80000000000000200f70f09e8000000000000a156e6927e1800000000000008c85f20c5f <|
  consChunk 288 0x8000000000000351c8a8fac6800000000000002cd31b4fa58000000000000d34eba84643 <|
  consChunk 288 0x80000000000009e387316c0680000000000000582df705fd80000000000004fe6b8e96b2 <|
  consChunk 288 0x8000000000000019eab3a0c880000000000004ddbf245c218000000000000224b8a078a5 <|
  consChunk 288 0x800000000000001f27cf3e4b8000000000000205ae2f316280000000000003d49f94e710 <|
  0x80000000000002e7c148e5b58000000000001cffe2e727c4800000000000000030f91b04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1174` pass. -/
theorem node1174_first : firstCheck 1174 node1174 = true := by
  cega

/-- The fields `13` to `24` of the node `1174` pass. -/
theorem node1174_second : fieldsCheck 13 12 1174 node1174 = true := by
  cega

/-- The stored value of the node `1175`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1175 : ℕ :=
  consChunk 288 0x800000000000003b2de6c843800000000000011e2519d6757ffffffffffffeedc91263fc <|
  consChunk 288 0x800000000000002783b985157fffffffffffffc01296890a7fffffffffffffb274601d49 <|
  consChunk 288 0x7fffffffffffffe9a3c386098000000000000012f6d684d97fffffffffffffd8a81845a5 <|
  consChunk 288 0x800000000000000cbe3daedc7ffffffffffffff7ac58ff78800000000000001bec9e9243 <|
  consChunk 288 0x7ffffffffffffffb62d627c87ffffffffffffff61ad6a71c80000000000000103c7486a5 <|
  consChunk 288 0x7ffffffffffffffa4242b8a4800000000000000db456c07f7fffffffffffffff730fff87 <|
  consChunk 288 0x8000000000000000ba8b7fab80000000000000024e41f2337ffffffffffffff9898c6002 <|
  consChunk 288 0x7ffffffffffffffdb7aec51b7ffffffffffffffe23e7e18f7ffffffffffffff60506eae7 <|
  consChunk 288 0x8000000000001f2e7e158f6c8000000000003558a433de5a80000000000000017019cd56 <|
  consChunk 288 0x80000000000007fbe920fb59800000000000092df02b55938000000000000ce5a27ee485 <|
  consChunk 288 0x80000000000009e3498b45848000000000000b519b83025e800000000000075ebd358484 <|
  consChunk 288 0x800000000000084834eb2fbe80000000000006382927d8658000000000000391cfbb89c5 <|
  consChunk 288 0x800000000000001db8603b75800000000000096de0032f2e800000000000007c44ccdb2e <|
  consChunk 288 0x800000000000031a3eb68b2d8000000000000028437f104c8000000000000c5a0e93dbd2 <|
  consChunk 288 0x80000000000009443a42c7ba8000000000000052d4e1c26380000000000004abd7f78b58 <|
  consChunk 288 0x80000000000000177f415682800000000000048f8003071680000000000002037b5eb9b4 <|
  consChunk 288 0x800000000000001e83d1538680000000000001e4e8e8f70f80000000000003974916ce1a <|
  0x80000000000002ce7ea3f0a78000000000001c9d404f27ea8000000000000000306af10c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1175` pass. -/
theorem node1175_first : firstCheck 1175 node1175 = true := by
  cega

/-- The fields `13` to `24` of the node `1175` pass. -/
theorem node1175_second : fieldsCheck 13 12 1175 node1175 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
