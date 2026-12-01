/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0882
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7152` to `7159` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7152` to `7159`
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

* `node7152` to `node7159`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7152_first`, `_second` to `node7159_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7152`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7152 : ℕ :=
  consChunk 288 0x80000000000d4fe96794793a800000000016b60fc750a3947ffffffffff165389f55ee4c <|
  consChunk 288 0x8000000000059aedd47018cb7ffffffffff7a63e9510c08b7ffffffffff78c6d9c30cf4a <|
  consChunk 288 0x7ffffffffffc480434ecae6b800000000001f48c9e44d8857ffffffffffb5e7b722d7a7c <|
  consChunk 288 0x800000000000f05f2378562a7ffffffffffd9d9bbb162617800000000002a840baf7b1c0 <|
  consChunk 288 0x7ffffffffffe79da64503c4a7ffffffffffee6107179c0eb8000000000016f58a7bd1f37 <|
  consChunk 288 0x7fffffffffff9e1d487d543180000000000158da764f3333800000000000231befb6f274 <|
  consChunk 288 0x7fffffffffffc7898c02ffe2800000000000d75794e46cff7fffffffffff4ce2447d90db <|
  consChunk 288 0x7fffffffffff7b1efa2acfa37fffffffffffdeace67c0be27fffffffffff025cee25dee5 <|
  consChunk 288 0x800000a56c3e7239ec240de080000040c7dc761fbe3c0080800000000000123cdfadf77a <|
  consChunk 288 0x8000001750167555d4d8184c80000019462d41ddb80f3bf080000040e5a8f9c6d8066460 <|
  consChunk 288 0x800000014e8beebfb20e2ad6800000070819eb8786c5959d8000000bd5d7e38ba9661c84 <|
  consChunk 288 0x80000001c782c33f714228e6800000027c2a47a3bd87b684800000050df41b9df3f17287 <|
  consChunk 288 0x8000000075926d52034c7bb480000000c5eb7889c21a166c8000000070cfdff9cc6c925d <|
  consChunk 288 0x80000000a9282894760dd2db800000000128ac5ca1313c7380000000b0ecbf49bf104671 <|
  consChunk 288 0x8000000036e13bf61f2509688000000034fa40288c7839028000000012fb43c2cb4436b7 <|
  consChunk 288 0x80000000016b45cf8b69a6d8800000005470ca1dd099fc0680000000033982a0eee1b39f <|
  consChunk 288 0x80000000000025c68101e0718000000000a741e53e21a592800000001e716ee9fbb1a87a <|
  0x80000000007a0006c4020b1880000000007bc3c89719fb298000000000000005fefa0fe8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7152` pass. -/
theorem node7152_first : firstCheck 7152 node7152 = true := by
  cega

/-- The fields `13` to `24` of the node `7152` pass. -/
theorem node7152_second : fieldsCheck 13 12 7152 node7152 = true := by
  cega

/-- The stored value of the node `7153`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7153 : ℕ :=
  consChunk 288 0x80000000000d64ca7fc34158800000000016bf79d175d39a7ffffffffff172add2ded1bf <|
  consChunk 288 0x800000000005a61ce3067c387ffffffffff7a034cff33b227ffffffffff780d45b4054b7 <|
  consChunk 288 0x7ffffffffffc41681deffaf9800000000001f8d95ed218af7ffffffffffb5d36b8956103 <|
  consChunk 288 0x800000000000f67fc622556c7ffffffffffd9d39201e2d00800000000002aab92031721c <|
  consChunk 288 0x7ffffffffffe7ae85ed70c2a7ffffffffffee39dd52f45c380000000000170fb367bb11a <|
  consChunk 288 0x7fffffffffff9c24d1298d908000000000015c061491b607800000000000218e8fde0f40 <|
  consChunk 288 0x7fffffffffffc8811f962031800000000000d5fb4acaa1707fffffffffff4adf4665d12b <|
  consChunk 288 0x7fffffffffff7a297e3b98277fffffffffffde922ecc38a47fffffffffff007d16f75698 <|
  consChunk 288 0x800000a0f8367ae48ca07fc08000003ec4cd58ef081627e08000000000001284f83cf901 <|
  consChunk 288 0x80000016b83c846c90bed51480000018a7dab9a6dc80b37c8000003f6ae0152857529a10 <|
  consChunk 288 0x80000001478e4aa7b457cbcd80000006d692b4d4ef177c758000000b92c469aac0edf1c4 <|
  consChunk 288 0x80000001bb65c3608081fd7d800000026baf1ba4c80a32c680000004f132dea2d30f8f85 <|
  consChunk 288 0x8000000072f9cea6c094b8ea80000000c11daccaf45a4fa4800000006f54d38ba0c87715 <|
  consChunk 288 0x80000000a5916805ad6697df800000000116ed56640c8d3f80000000ab924ef61f3757a5 <|
  consChunk 288 0x800000003512ba0d3dd593f98000000033d806ab44b021e28000000012c04036d7c43ce3 <|
  consChunk 288 0x80000000015cbadaff1b1e2b80000000528a8d3ab942bddd80000000031e8ccac71269bb <|
  consChunk 288 0x80000000000024acb2014ec48000000000a4de7ba5b81627800000001dcc3efeb293ea34 <|
  0x800000000077df0f52681e82800000000079a68627b6ab658000000000000005e76796a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7153` pass. -/
theorem node7153_first : firstCheck 7153 node7153 = true := by
  cega

/-- The fields `13` to `24` of the node `7153` pass. -/
theorem node7153_second : fieldsCheck 13 12 7153 node7153 = true := by
  cega

/-- The stored value of the node `7154`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7154 : ℕ :=
  consChunk 288 0x80000000000d719ab1e9b050800000000016bb91f479299c7ffffffffff1883ea59b4ebd <|
  consChunk 288 0x800000000005add03b30f7277ffffffffff79f149deeeb3a7ffffffffff77a6759490d66 <|
  consChunk 288 0x7ffffffffffc3d15148b9fb8800000000001fbe56e85321d7ffffffffffb5ea187832fd3 <|
  consChunk 288 0x800000000000fbe447b122b47ffffffffffd9e39edb01071800000000002ab9f00d74e3e <|
  consChunk 288 0x7ffffffffffe7cd34d8c2da57ffffffffffee1df8c2bfbbc80000000000171d0c2752966 <|
  consChunk 288 0x7fffffffffff9a6779b4e04d8000000000015e500b6e2885800000000000200629a106d3 <|
  consChunk 288 0x7fffffffffffc980e0925417800000000000d438378e73637fffffffffff4952d7c79cfe <|
  consChunk 288 0x7fffffffffff7974401d64387fffffffffffde9530f1a1c67ffffffffffeff4a6b14f140 <|
  consChunk 288 0x8000009c793321db2ed97fc08000003cc12d5a5fce749e7080000000000012bf0cb40fe6 <|
  consChunk 288 0x800000161e5d2fea6d917e9c80000018072c4f19426b1d548000003de8f4dd8e9c46b840 <|
  consChunk 288 0x800000014063f62115ea0f5280000006a4943738e469fd828000000b4e60ea1c188dc456 <|
  consChunk 288 0x80000001af1f7de561992f57800000025b076944d4f4366b80000004d3dda91501ea73b0 <|
  consChunk 288 0x8000000070530b93baa1d3cc80000000bc461a54ed5c35ef800000006dc3ca6029d14cab <|
  consChunk 288 0x80000000a1e35357c18acde68000000001061d91d9080e6780000000a62de2852c3b4ab6 <|
  consChunk 288 0x80000000334707d71e3e55738000000032af63100fc516d4800000001282a14587c665ac <|
  consChunk 288 0x80000000014e65f4fe6c424c8000000050960509740f4e838000000003044a4bc4f83960 <|
  consChunk 288 0x800000000000239adb94374d8000000000a2211050700672800000001d26d5239b320f89 <|
  0x800000000075b57f6c2973f9800000000077806768afd4d08000000000000005cfd52d5d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7154` pass. -/
theorem node7154_first : firstCheck 7154 node7154 = true := by
  cega

/-- The fields `13` to `24` of the node `7154` pass. -/
theorem node7154_second : fieldsCheck 13 12 7154 node7154 = true := by
  cega

/-- The stored value of the node `7155`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7155 : ℕ :=
  consChunk 288 0x80000000000d76ab7525f60d800000000016aaf14bf6c6b27ffffffffff1a57c906556b7 <|
  consChunk 288 0x800000000005b22962b7ba057ffffffffff7a2a78ae052957ffffffffff778f121fb6dbb <|
  consChunk 288 0x7ffffffffffc3af4d99b4613800000000001fdbbde0663477ffffffffffb629c2da2bda8 <|
  consChunk 288 0x800000000001008fe5ec576a7ffffffffffda08de5bc851c800000000002ab03ecf2483d <|
  consChunk 288 0x7ffffffffffe7f8f7c0c4a067ffffffffffee0cf268f55eb80000000000171e23fa79ca1 <|
  consChunk 288 0x7fffffffffff98e48cb6cfc88000000000015fbfdb1c45548000000000001e842091bbf3 <|
  consChunk 288 0x7fffffffffffca87b78d87bf800000000000d21577c214ff7fffffffffff4838f72f8e15 <|
  consChunk 288 0x7fffffffffff78fc77aef8ee7fffffffffffdeb3c74794667ffffffffffefebf0ee368c4 <|
  consChunk 288 0x80000097f1dffb4142fa4b208000003abe1e4054dbb4962080000000000012ead780a581 <|
  consChunk 288 0x8000001582d6e8bb7c6fdbe48000001764839538c2abc1048000003c60d9d76e5e520ad0 <|
  consChunk 288 0x80000001391150d0e3a6e8a680000006723ce3883201f33f8000000b08d75988f858d6de <|
  consChunk 288 0x80000001a2b7b3c556977c66800000024a3d3a531918c4f280000004b6066b1759439289 <|
  consChunk 288 0x800000006d9fcbd1da7c1e7380000000b76751571a20635d800000006c1da037f7b68669 <|
  consChunk 288 0x800000009e201b546e3a59da8000000000f6381e238cb32480000000a0c3190ae9bb9cbc <|
  consChunk 288 0x80000000317f2f0ee3fd62f380000000318112f35f5931518000000012427176a21e096a <|
  consChunk 288 0x8000000001405324e697b031800000004e947ce4a24ee5878000000002eaba94f09e3a8f <|
  consChunk 288 0x8000000000002290f2ce392180000000009f0c151a8e6161800000001c81763aab935bef <|
  0x800000000073844242be44c680000000007552586880e7198000000000000005b8464d9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7155` pass. -/
theorem node7155_first : firstCheck 7155 node7155 = true := by
  cega

/-- The fields `13` to `24` of the node `7155` pass. -/
theorem node7155_second : fieldsCheck 13 12 7155 node7155 = true := by
  cega

/-- The stored value of the node `7156`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7156 : ℕ :=
  consChunk 288 0x80000000000d745162c803d98000000000168e35448fc7857ffffffffff1c9f775a9e15a <|
  consChunk 288 0x800000000005b34b56a279fc7ffffffffff7aab57b56b7117ffffffffff77c3a3b6283b8 <|
  consChunk 288 0x7ffffffffffc3af0437028c5800000000001fe68580e10787ffffffffffb690625a83b8f <|
  consChunk 288 0x80000000000104866817dc917ffffffffffda4245f1cb1b5800000000002a8fa0286f10e <|
  consChunk 288 0x7ffffffffffe8310fedc37207ffffffffffee065e1e53bdb8000000000017138dccad050 <|
  consChunk 288 0x7fffffffffff979b339dc8ac800000000001605d7131533f8000000000001d09b5eafec3 <|
  consChunk 288 0x7fffffffffffcb94a461cba8800000000000cf9a22ecf1687fffffffffff478d68004097 <|
  consChunk 288 0x7fffffffffff78bf58df91a07fffffffffffdeebc466f46b7ffffffffffefed4c9288477 <|
  consChunk 288 0x8000009364e0393231efce2080000038bcb9b53ee06cd71080000000000013082a27cad1 <|
  consChunk 288 0x80000014e6076f3d40bcd80880000016c041c20aedb78cd48000003ad381962aac21b480 <|
  consChunk 288 0x80000001319acedffa202996800000063faabc7cb66b82ec8000000ac251cc291ee50b18 <|
  consChunk 288 0x8000000196361d750a6449af80000002395a751ad40396648000000497bf2a8750a4708a <|
  consChunk 288 0x800000006ae1b9b9dc754e5e80000000b283d2e42709ef85800000006a6342bcb6fa8eac <|
  consChunk 288 0x800000009a49fd16415ea4448000000000e73744a3fc01bf800000009b5580390f58c277 <|
  consChunk 288 0x800000002fbc296d9a7e433680000000304dd4e1df4352f48000000011ffbcbb7d788f5a <|
  consChunk 288 0x8000000001328d889cfbd713800000004c874cc4b90c49a08000000002d1dc3995e6d6b5 <|
  consChunk 288 0x800000000000218ee781b05580000000009ba2c61b144045800000001bdc62020420ffb3 <|
  0x8000000000714c3e3ed8c61d8000000000731d40743eb6dd8000000000000005a0be50d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7156` pass. -/
theorem node7156_first : firstCheck 7156 node7156 = true := by
  cega

/-- The fields `13` to `24` of the node `7156` pass. -/
theorem node7156_second : fieldsCheck 13 12 7156 node7156 = true := by
  cega

/-- The stored value of the node `7157`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7157 : ℕ :=
  consChunk 288 0x80000000000d6ae3a9d31d6d80000000001665feaa7b22db7ffffffffff1f53e37422a97 <|
  consChunk 288 0x800000000005b15a4e0260b17ffffffffff7b7050330fffe7ffffffffff78409824cfeaf <|
  consChunk 288 0x7ffffffffffc3cef652bc9d9800000000001fdf70bb04a7f7ffffffffffb71be468390c3 <|
  consChunk 288 0x80000000000107cc12fa752e7ffffffffffda8ec5dae01c8800000000002a593d0e848df <|
  consChunk 288 0x7ffffffffffe874bc3d1880a7ffffffffffee09cb58256e48000000000016fddf52f72a3 <|
  consChunk 288 0x7fffffffffff968a79105f12800000000001603119eac9be8000000000001b9808d66d8a <|
  consChunk 288 0x7fffffffffffcca6bdca2fdd800000000000cccd42eeafbc7fffffffffff474bbab37b11 <|
  consChunk 288 0x7fffffffffff78ba1790ee5b7fffffffffffdf3af747b83a7ffffffffffeff850e8818d8 <|
  consChunk 288 0x8000008ed4cbe6dee4341e8080000036be103a9d9aaa2fe08000000000001316ed3b8912 <|
  consChunk 288 0x80000014484b71fbd6c31b98800000161ac74df4d775c9ec8000003941ddaaf05f0a21a0 <|
  consChunk 288 0x800000012a04f421dbba28fb800000060cfb3bc665ea75888000000a7afa4c3bd6308b28 <|
  consChunk 288 0x8000000189a26283f3f6daa6800000022868d580d93fbf8d800000047919f14387b37291 <|
  consChunk 288 0x80000000681a8037446e301b80000000ad9e104e8e36653b800000006895b13e91301dd3 <|
  consChunk 288 0x8000000096633fa459e44bbc8000000000d914a2aa891cfb8000000095e890a3b211a983 <|
  consChunk 288 0x800000002dfee06b9ff64401800000002f1667773a9d73448000000011ba90d0b5f85ee3 <|
  consChunk 288 0x8000000001251f38ecaadd02800000004a6fd73992be375a8000000002b9acfc33e4742d <|
  consChunk 288 0x8000000000002094a4b12df4800000000097e91be80cd1be800000001b37d3520fa6b079 <|
  0x80000000006f0e53528554c7800000000070e20070b87973800000000000000589407119

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7157` pass. -/
theorem node7157_first : firstCheck 7157 node7157 = true := by
  cega

/-- The fields `13` to `24` of the node `7157` pass. -/
theorem node7157_second : fieldsCheck 13 12 7157 node7157 = true := by
  cega

/-- The stored value of the node `7158`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7158 : ℕ :=
  consChunk 288 0x80000000000d5abb88b9784180000000001632f0c21e757f7ffffffffff226df42b1dc7c <|
  consChunk 288 0x800000000005ac7b7f20283b7ffffffffff7c75bb82a62617ffffffffff790248364f7b6 <|
  consChunk 288 0x7ffffffffffc40d9b43d470b800000000001fc749786c68c7ffffffffffb7ca2f18a4913 <|
  consChunk 288 0x8000000000010a659d28e22c7ffffffffffdaed4a903c01b800000000002a0e43cfe8669 <|
  consChunk 288 0x7ffffffffffe8c33a1a6186e7ffffffffffee16c5e739e788000000000016ddb0326e683 <|
  consChunk 288 0x7fffffffffff95b14b338df98000000000015f4372168e338000000000001a3016c647ef <|
  consChunk 288 0x7fffffffffffcdbd30e0304a800000000000c9b5cbd617267fffffffffff476f54e388ce <|
  consChunk 288 0x7fffffffffff78e9eb4de4117fffffffffffdf9f2f5169a57fffffffffff00c90c8ae2aa <|
  consChunk 288 0x8000008a442d27613f15468080000034c32831f8ed7753f8800000000000131720543482 <|
  consChunk 288 0x80000013a9fe2ce4414b6d508000001574738dcb561d205880000037acdd9852209692a8 <|
  consChunk 288 0x8000000122544f0c5dc1686380000005da4b35a557e3df218000000a32faade39c5b4470 <|
  consChunk 288 0x800000017d041135afa2dcab800000021771e4c707e4b9ef800000045a28ba8357e54c26 <|
  consChunk 288 0x80000000654bc8c766fb428e80000000a8b869f10fdef1048000000066b5fc109c1188ba <|
  consChunk 288 0x80000000926e3169760c27918000000000cbc942a8bf0e2680000000907fa9fcaddc8c68 <|
  consChunk 288 0x800000002c482cf0cb28e5ac800000002ddb887be4dd2fbc800000001172fd8094b55eb9 <|
  consChunk 288 0x800000000118113549a358b780000000484f875574ad5dd68000000002a229df1bd37aea <|
  consChunk 288 0x8000000000001fa210febb45800000000093e3c030cd0c2b800000001a94004a811047be <|
  0x80000000006ccb5c30f7ba6780000000006ea1740642bcb6800000000000000571cfc668

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7158` pass. -/
theorem node7158_first : firstCheck 7158 node7158 = true := by
  cega

/-- The fields `13` to `24` of the node `7158` pass. -/
theorem node7158_second : fieldsCheck 13 12 7158 node7158 = true := by
  cega

/-- The stored value of the node `7159`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7159 : ℕ :=
  consChunk 288 0x80000000000d4433cd3e0502800000000015f5b06b9a1ab57ffffffffff25e69144de174 <|
  consChunk 288 0x800000000005a4d4e7225eea7ffffffffff7db7e80641f267ffffffffff7a04fd09dc633 <|
  consChunk 288 0x7ffffffffffc46962c1924a3800000000001f9edf5b0b1267ffffffffffb89923e880830 <|
  consChunk 288 0x8000000000010c58238c321e7ffffffffffdb5cbe1d504128000000000029afe669db4d5 <|
  consChunk 288 0x7ffffffffffe91bc66c7a71e7ffffffffffee2cd6af6db9b8000000000016b399309aa0a <|
  consChunk 288 0x7fffffffffff950e7dd6ed1d8000000000015d9d5991f6dc80000000000018d2bbf57549 <|
  consChunk 288 0x7fffffffffffced7406e9ac1800000000000c65a943168807fffffffffff47f3791270ad <|
  consChunk 288 0x7fffffffffff794c12c4f7fb7fffffffffffe016404a67627fffffffffff0299b43c1c07 <|
  consChunk 288 0x80000085b57d7d644439dea080000032ccfcf72dd512dba08000000000001308d9ff0af0 <|
  consChunk 288 0x800000130b79076fc0f59b5c80000014cda4476eaf9455f480000036156dc7206a3499e0 <|
  consChunk 288 0x800000011a8d734cfb4c4a1180000005a7b6baa7ac5406c980000009ea7c5fad47817dde <|
  consChunk 288 0x80000001706295d3baa7570680000002067eefbf7c8128ae800000043afd5eafcdfa2cc4 <|
  consChunk 288 0x80000000627739891058415480000000a3d52d50df64fa0f8000000064c54364c31ef169 <|
  consChunk 288 0x800000008e6d2576a74074808000000000bf4db5457bed9d800000008b1e0f2b2f7682ac <|
  consChunk 288 0x800000002a98d6eb05293b9f800000002c9df40545ac122280000000112914bf15badf12 <|
  consChunk 288 0x80000000010b6b581c64b865800000004627ce8371576e9f80000000028b4f3a6cc09e29 <|
  consChunk 288 0x8000000000001eb70f186b7d80000000008f98048471ab4a8000000019f11a6db295e7f9 <|
  0x80000000006a842dc1ea1d4a80000000006c5c711b9ea3dd80000000000000055a6f4b06

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7159` pass. -/
theorem node7159_first : firstCheck 7159 node7159 = true := by
  cega

/-- The fields `13` to `24` of the node `7159` pass. -/
theorem node7159_second : fieldsCheck 13 12 7159 node7159 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
