/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0015
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `216` to `223` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `216` to `223`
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

* `node0216` to `node0223`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0216_first`, `_second` to `node0223_first`, `_second`: the two tests of a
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

/-- The stored value of the node `216`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0216 : ℕ :=
  consChunk 288 0x80000000000000263f978c4a800000000000003db6d53ce87fffffffffffffbbf821f79a <|
  consChunk 288 0x7ffffffffffffff2f4dbe35b8000000000000002262be75c7ffffffffffffff0ed164f7e <|
  consChunk 288 0x800000000000000f6e2f82fe7ffffffffffffff93e2863a48000000000000010a2a9535e <|
  consChunk 288 0x80000000000000016294b24e8000000000000002a32df5a27ffffffffffffff68badc3ab <|
  consChunk 288 0x7ffffffffffffff693583b987ffffffffffffffd8233a34b8000000000000003cbf1d66e <|
  consChunk 288 0x7ffffffffffffff8ca83bc538000000000000009133b154f80000000000000013d3acc58 <|
  consChunk 288 0x8000000000000003e0accde380000000000000074d4b77567ffffffffffffffbfee731ab <|
  consChunk 288 0x80000000000000034c0d600b8000000000000002962298507ffffffffffffffe1d5c3baa <|
  consChunk 288 0x800000000299b76d9d0cab36800000000334cadb3813d6177fffffffffffffff0cb4da86 <|
  consChunk 288 0x80000000001ac4b814a701be80000000002b17f67644d1ee8000000000fd4c0900625090 <|
  consChunk 288 0x80000000000db357177905ff800000000051a7bbb4232c6f800000000047e132d131cbc5 <|
  consChunk 288 0x800000000004accd8799c5968000000000146bd813468ac980000000003bc60ca61031ef <|
  consChunk 288 0x800000000021ed01a334833e80000000000a676498afeab9800000000006f028fcc7039e <|
  consChunk 288 0x80000000001bc56474f3496680000000000521d4fbbc2cfe8000000000213baa7c71fc7c <|
  consChunk 288 0x80000000000ec01ea9b5d013800000000015a6c0399a66e380000000001554ab29fd6178 <|
  consChunk 288 0x800000000008115baa44e78f8000000000063068d81cbd72800000000009fbb5e18ed7d3 <|
  consChunk 288 0x80000000000000001d1f457e80000000000671921782728680000000000691c409da8d79 <|
  0x8000000000004ee8130a46b38000000000004f8c6717471d800000000000000001d09b39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `216` pass. -/
theorem node0216_first : firstCheck 216 node0216 = true := by
  cega

/-- The fields `13` to `24` of the node `216` pass. -/
theorem node0216_second : fieldsCheck 13 12 216 node0216 = true := by
  cega

/-- The stored value of the node `217`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0217 : ℕ :=
  consChunk 288 0x800000000000002607073a7e800000000000003db21f5c777fffffffffffffbbdd47cbd1 <|
  consChunk 288 0x7ffffffffffffff2b0442fc6800000000000000280ad842c7ffffffffffffff1432d4b88 <|
  consChunk 288 0x800000000000000f514df5797ffffffffffffff93c7562bd8000000000000010bb8f883a <|
  consChunk 288 0x800000000000000194c304ab800000000000000253823cb67ffffffffffffff6d0c9c162 <|
  consChunk 288 0x7ffffffffffffff6683d6c507ffffffffffffffd6fed7f3e800000000000000415118e0a <|
  consChunk 288 0x7ffffffffffffff8cb4db8328000000000000009117c3cfc800000000000000129072897 <|
  consChunk 288 0x8000000000000003d2d643b780000000000000071ceeb9317ffffffffffffffc1f3d471b <|
  consChunk 288 0x800000000000000396ec934a8000000000000002716abfb87ffffffffffffffe7106776f <|
  consChunk 288 0x800000000299eecb927c5bff8000000003384878c69e74337fffffffffffffff3699cde2 <|
  consChunk 288 0x80000000001ba7a049441f2d8000000000299efa9689062c8000000000fa70291a763f40 <|
  consChunk 288 0x80000000000dae1215933fe680000000005216c7b36deb93800000000049908cdbb081c4 <|
  consChunk 288 0x8000000000048e2f162bab8a8000000000134f16753c0e3a80000000003aa48d8d7571e9 <|
  consChunk 288 0x800000000021ec2a87bf1e3a80000000000b164f2f9eae348000000000075c5edebe61c6 <|
  consChunk 288 0x80000000001bc1454ea5f97c8000000000052983744557348000000000220b0b83e60ca0 <|
  consChunk 288 0x80000000000ddc03679f77b1800000000015a9307b4669de80000000001510d7164febb5 <|
  consChunk 288 0x80000000000821cbd6f47f21800000000005af2764eb1703800000000009e663e1455445 <|
  consChunk 288 0x80000000000000001d39e2748000000000068aab4c28248b8000000000070d4911c1a8ea <|
  0x8000000000004f35895ab6918000000000004fd987e7dd89800000000000000001d208be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `217` pass. -/
theorem node0217_first : firstCheck 217 node0217 = true := by
  cega

/-- The fields `13` to `24` of the node `217` pass. -/
theorem node0217_second : fieldsCheck 13 12 217 node0217 = true := by
  cega

/-- The stored value of the node `218`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0218 : ℕ :=
  consChunk 288 0x8000000000000025cc649ec0800000000000003daaf1662c7fffffffffffffbbc4cf7de1 <|
  consChunk 288 0x7ffffffffffffff26c6f5c008000000000000002db6d94b57ffffffffffffff19a7d27b0 <|
  consChunk 288 0x800000000000000f32c8eb5e7ffffffffffffff93b5b5dfb8000000000000010d305330a <|
  consChunk 288 0x8000000000000001c667d817800000000000000203ec006f7ffffffffffffff716e9a436 <|
  consChunk 288 0x7ffffffffffffff63fc80e547ffffffffffffffd5e0cca7b80000000000000045c98983a <|
  consChunk 288 0x7ffffffffffffff8ceb7dfe480000000000000090d56513f800000000000000115b77252 <|
  consChunk 288 0x8000000000000003c3c3501e8000000000000006e9cd2d657ffffffffffffffc3ff49c2d <|
  consChunk 288 0x8000000000000003e060af2a80000000000000024bea87977ffffffffffffffec57b83ae <|
  consChunk 288 0x80000000029a14a83674d3ef80000000033bb9d361b018db7fffffffffffffff60526ff3 <|
  consChunk 288 0x80000000001c99b8bb039d558000000000283150d462d41d8000000000f78dacf09847a1 <|
  consChunk 288 0x80000000000da6f66e0ccb248000000000527b8ff351618580000000004b4268bab6a0f4 <|
  consChunk 288 0x8000000000047c9441a837738000000000123aa5d65ec2d48000000000397b718fa415ac <|
  consChunk 288 0x800000000021e965128572e280000000000bc9628c31a264800000000007cc733ad9492d <|
  consChunk 288 0x80000000001bb29f20b97b148000000000053244978a9853800000000022ce6fbf7710ce <|
  consChunk 288 0x80000000000cf723d258c994800000000015aae55357fdad800000000014c2ec220b6790 <|
  consChunk 288 0x80000000000834efdcff48e58000000000053e31b1e6ddc1800000000009d082a0d54f87 <|
  consChunk 288 0x80000000000000001d543220800000000006a59317e4d5f980000000000794653b2c84ab <|
  0x8000000000004f81e583909180000000000050258a8f1a09800000000000000001d37258

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `218` pass. -/
theorem node0218_first : firstCheck 218 node0218 = true := by
  cega

/-- The fields `13` to `24` of the node `218` pass. -/
theorem node0218_second : fieldsCheck 13 12 218 node0218 = true := by
  cega

/-- The stored value of the node `219`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0219 : ℕ :=
  consChunk 288 0x80000000000000258ffc25c7800000000000003da196dc9d7fffffffffffffbbae729545 <|
  consChunk 288 0x7ffffffffffffff2299805a88000000000000003362b25a67ffffffffffffff1f2bff163 <|
  consChunk 288 0x800000000000000f127f766c7ffffffffffffff93ae97e108000000000000010e8dc6917 <|
  consChunk 288 0x8000000000000001f7866d718000000000000001b46385597ffffffffffffff75e1fd318 <|
  consChunk 288 0x7ffffffffffffff619efc2f17ffffffffffffffd4c8f3ce48000000000000004a28aa9fe <|
  consChunk 288 0x7ffffffffffffff8d4b142ad800000000000000906d7d3c880000000000000010349ed22 <|
  consChunk 288 0x8000000000000003b3858cd98000000000000006b40ab5b27ffffffffffffffc61045f6e <|
  consChunk 288 0x80000000000000042840dd35800000000000000225bf84387fffffffffffffff1a8e8ae2 <|
  consChunk 288 0x80000000029a2d6beaea8a9980000000033f23a60d07644d7fffffffffffffff89c1109f <|
  consChunk 288 0x80000000001d99814b7adc4c800000000026cf2783cb980e8000000000f4a6fb9e5e9555 <|
  consChunk 288 0x80000000000d9dc8daf56cb0800000000052d443b4db935a80000000004cf45cc2273111 <|
  consChunk 288 0x8000000000047816bd85b1208000000000112ecfed3ef7bd8000000000384a1e0187dd5a <|
  consChunk 288 0x800000000021e4b8d70738f280000000000c803beb83ae5f8000000000084063d47204ff <|
  consChunk 288 0x80000000001b99bb1035abc38000000000053c26f41d218e80000000002385ae669254b8 <|
  consChunk 288 0x80000000000c130cd7b74371800000000015abdbc6d6c4b08000000000146ba83853564a <|
  consChunk 288 0x8000000000084ab3762d8509800000000004de290a232817800000000009ba3b6a29c779 <|
  consChunk 288 0x80000000000000001d6e34cd800000000006c1f9a81ff73d8000000000082613ad8ed01f <|
  0x8000000000004fcdc40f409380000000000050710b924a8f800000000000000001d4d7fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `219` pass. -/
theorem node0219_first : firstCheck 219 node0219 = true := by
  cega

/-- The fields `13` to `24` of the node `219` pass. -/
theorem node0219_second : fieldsCheck 13 12 219 node0219 = true := by
  cega

/-- The stored value of the node `220`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0220 : ℕ :=
  consChunk 288 0x8000000000000025523d85c9800000000000003d9680d1977fffffffffffffbb99c647d3 <|
  consChunk 288 0x7ffffffffffffff1e80f5ce78000000000000003908b889d7ffffffffffffff24b92013a <|
  consChunk 288 0x800000000000000ef040a1997ffffffffffffff93b3546148000000000000010fcd4c580 <|
  consChunk 288 0x800000000000000228286b93800000000000000164d6a5ca7ffffffffffffff7a68bff17 <|
  consChunk 288 0x7ffffffffffffff5f6a3c4947ffffffffffffffd3b7038c08000000000000004e6f473b2 <|
  consChunk 288 0x7ffffffffffffff8dd23b46d8000000000000008fe15d76a8000000000000000f1bb3fa4 <|
  consChunk 288 0x8000000000000003a22f9b0180000000000000067bd188f77ffffffffffffffc8260fedb <|
  consChunk 288 0x80000000000000046e615d738000000000000001ff0856857fffffffffffffff700daa87 <|
  consChunk 288 0x80000000029a3dd86b49453f8000000003428b23e0fce6157fffffffffffffffb2c7b212 <|
  consChunk 288 0x80000000001ea506dd4dfca3800000000025785beae9ad968000000000f1be755440a6fb <|
  consChunk 288 0x80000000000d9245d7f005718000000000531ed486aeeea780000000004ea3916e9ef7e3 <|
  consChunk 288 0x80000000000480e3e618d1258000000000102bed0f8bc3548000000000370fe6c4abeeb2 <|
  consChunk 288 0x800000000021de30174e08af80000000000d3a933b8cf47c800000000008b84119232eef <|
  consChunk 288 0x80000000001b76f1f2f73ac9800000000005473d1457e23c80000000002430c54c39ad6b <|
  consChunk 288 0x80000000000b3149175a64f5800000000015ac0fc83e0f438000000000140bdf31a10035 <|
  consChunk 288 0x80000000000862f1ac3350ff8000000000048f9205473d4e800000000009a3b290c50eca <|
  consChunk 288 0x80000000000000001d87ead3800000000006df836179b69a800000000008c13b15c3f705 <|
  0x8000000000005019d7d3057880000000000050bcbdc196fb800000000000000001d63999

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `220` pass. -/
theorem node0220_first : firstCheck 220 node0220 = true := by
  cega

/-- The fields `13` to `24` of the node `220` pass. -/
theorem node0220_second : fieldsCheck 13 12 220 node0220 = true := by
  cega

/-- The stored value of the node `221`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0221 : ℕ :=
  consChunk 288 0x800000000000002513a46aa7800000000000003d8a2d6a007fffffffffffffbb86530e91 <|
  consChunk 288 0x7ffffffffffffff1a82d1a1e8000000000000003ea2c18467ffffffffffffff2a485ff54 <|
  consChunk 288 0x800000000000000ecbd798247ffffffffffffff93c55d76880000000000000110ea8faad <|
  consChunk 288 0x80000000000000025858f22080000000000000011530d8477ffffffffffffff7f050d851 <|
  consChunk 288 0x7ffffffffffffff5d5d0be207ffffffffffffffd2aa9c89e800000000000000529e4f2d1 <|
  consChunk 288 0x7ffffffffffffff8e7f78a798000000000000008f327fef98000000000000000e1080ee8 <|
  consChunk 288 0x80000000000000038fd3e9438000000000000006414e185f7ffffffffffffffca3fd5da5 <|
  consChunk 288 0x8000000000000004b295c8568000000000000001d7e33f777fffffffffffffffc5c521d0 <|
  consChunk 288 0x80000000029a49fc12fbe5a0800000000345f4cf9acc18257fffffffffffffffdb4935e7 <|
  consChunk 288 0x80000000001fba452277a5148000000000242c89e4747cde8000000000eed5f7ae671f2d <|
  consChunk 288 0x80000000000d843128f09f9b800000000053596257cc015e8000000000504d4635a46749 <|
  consChunk 288 0x80000000000497301dd71ed880000000000f327594392cbc800000000035cc551b66e4e3 <|
  consChunk 288 0x800000000021d5d682a9c68180000000000df81d9f1be355800000000009341b0bf1a832 <|
  consChunk 288 0x80000000001b4a9bc360bae1800000000005539b8bb50d06800000000024cfb0c9958a65 <|
  consChunk 288 0x80000000000a534fd0a51249800000000015ab7d204166cd800000000013a4640f27401e <|
  consChunk 288 0x8000000000087d7a7867e7f480000000000452cf70807ba38000000000098d075b7286eb <|
  consChunk 288 0x80000000000000001da15492800000000006fdcf5c6fd68880000000000964b0b29dff52 <|
  0x8000000000005066bdd8391780000000000051093e12e2cd800000000000000001d79727

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `221` pass. -/
theorem node0221_first : firstCheck 221 node0221 = true := by
  cega

/-- The fields `13` to `24` of the node `221` pass. -/
theorem node0221_second : fieldsCheck 13 12 221 node0221 = true := by
  cega

/-- The stored value of the node `222`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0222 : ℕ :=
  consChunk 288 0x8000000000000024d49e7179800000000000003d7d0c6fc47fffffffffffffbb73af1a38 <|
  consChunk 288 0x7ffffffffffffff16a3dec4d800000000000000442b5ce0c7ffffffffffffff2fd3b1765 <|
  consChunk 288 0x800000000000000ea518c60f7ffffffffffffff93e5ecf7b80000000000000111e1d94df <|
  consChunk 288 0x8000000000000002881f5e998000000000000000c563c1447ffffffffffffff83b890350 <|
  consChunk 288 0x7ffffffffffffff5b76706717ffffffffffffffd1a35e9e580000000000000056b6659b4 <|
  consChunk 288 0x7ffffffffffffff8f517760b8000000000000008e624129a8000000000000000d12e8169 <|
  consChunk 288 0x80000000000000037c839e74800000000000000604aaad387ffffffffffffffcc5cc616e <|
  consChunk 288 0x8000000000000004f4b3aa238000000000000001b06ccdbc80000000000000001b82e20b <|
  consChunk 288 0x80000000029a5450314d6048800000000349637c0e4394ae8000000000000000032a7525 <|
  consChunk 288 0x800000000020d78fa7e5aede800000000022eb2e98363c578000000000ebee8406727d21 <|
  consChunk 288 0x80000000000d7363d73c34f0800000000053829e38fc5524800000000051ef537d1fd44a <|
  consChunk 288 0x800000000004bb248915b98280000000000e430821f63bf08000000000347f617d5d50e1 <|
  consChunk 288 0x800000000021cbb7d2eaba3280000000000eb86f4429d340800000000009b3ecd02e4d12 <|
  consChunk 288 0x80000000001b1501a64a9fd180000000000561573d44562a80000000002562469de03d3f <|
  consChunk 288 0x8000000000097a7954404cfc800000000015aa205ad9258580000000001335f5fdb72408 <|
  consChunk 288 0x8000000000089a19b282e72e80000000000428203995a6f8800000000009765515e4b564 <|
  consChunk 288 0x80000000000000001dba72748000000000071c7e7a485d3a80000000000a0f3c590388a8 <|
  0x80000000000050b4e5f1994c8000000000005156fc6f8621800000000000000001d8f098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `222` pass. -/
theorem node0222_first : firstCheck 222 node0222 = true := by
  cega

/-- The fields `13` to `24` of the node `222` pass. -/
theorem node0222_second : fieldsCheck 13 12 222 node0222 = true := by
  cega

/-- The stored value of the node `223`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0223 : ℕ :=
  consChunk 288 0x800000000000002495741bef800000000000003d6f66e9197fffffffffffffbb6195e63c <|
  consChunk 288 0x7ffffffffffffff12e7431bb800000000000000499ee675d7ffffffffffffff355708889 <|
  consChunk 288 0x800000000000000e7bed17447ffffffffffffff9415bdd1880000000000000112b0db86e <|
  consChunk 288 0x8000000000000002b77ae77c8000000000000000756e72537ffffffffffffff8883db60a <|
  consChunk 288 0x7ffffffffffffff59b5fe48d7ffffffffffffffd0a0fdc0e8000000000000005ab781935 <|
  consChunk 288 0x7ffffffffffffff90473a6c68000000000000008d71a21198000000000000000c22f5585 <|
  consChunk 288 0x8000000000000003684de2938000000000000005c60bb0e57ffffffffffffffce7c280ac <|
  consChunk 288 0x80000000000000053494ea67800000000000000188beeb8f80000000000000007119bdfd <|
  consChunk 288 0x80000000029a5d345a5a1b2e80000000034cd7ae369ad5d480000000000000002a5309a2 <|
  consChunk 288 0x800000000021fbea60f3d6f8800000000021b3d616d603dd8000000000e9081b3f41e58e <|
  consChunk 288 0x80000000000d5fd590d391448000000000539a0df591e5b4800000000053888cac498773 <|
  consChunk 288 0x800000000004eccbca08165280000000000d5e640fc7deaf8000000000332993f3464b45 <|
  consChunk 288 0x800000000021bfde954df38580000000000f7ae3e011ae7f80000000000a378ba4372177 <|
  consChunk 288 0x80000000001ad655a5629ae28000000000057084402be785800000000025e81c6a263ce8 <|
  consChunk 288 0x800000000008a7faf10ec20f800000000015a7f786868561800000000012c13527ad3712 <|
  consChunk 288 0x800000000008b89da9c17dd98000000000040fa083835cd18000000000095fb4e9cc2988 <|
  consChunk 288 0x80000000000000001dd344e78000000000073b398afb23b680000000000abf9cd8283b86 <|
  0x80000000000051045d8a688980000000000051a606300dfe800000000000000001da45de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `223` pass. -/
theorem node0223_first : firstCheck 223 node0223 = true := by
  cega

/-- The fields `13` to `24` of the node `223` pass. -/
theorem node0223_second : fieldsCheck 13 12 223 node0223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
