/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0351
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2904` to `2911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2904` to `2911`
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

* `node2904` to `node2911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2904_first`, `_second` to `node2911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2904 : ℕ :=
  consChunk 288 0x7ffffffffffffdc60f1078717ffffffffffff8eb32f441ca80000000000000f47399fbea <|
  consChunk 288 0x7ffffffffffffdd8b7b6b62f80000000000001359f0a571f8000000000000363df8b29c1 <|
  consChunk 288 0x80000000000001155c5df2507ffffffffffffec3b4eb5a6a80000000000000930bf5bb96 <|
  consChunk 288 0x7fffffffffffff1a83909a1a80000000000000629bfa26877fffffffffffff58d7ab6e51 <|
  consChunk 288 0x8000000000000069845d267c8000000000000069806853727fffffffffffffec7c36d8bc <|
  consChunk 288 0x7fffffffffffffeb151c47fa7fffffffffffff96df2b4ea680000000000000425dc8cf9a <|
  consChunk 288 0x7fffffffffffffe19eedc5487fffffffffffffc1d62c1aca8000000000000042b73544f7 <|
  consChunk 288 0x8000000000000028d074b1548000000000000036641797bd800000000000003c23c15b95 <|
  consChunk 288 0x800000000fdac0a7ced399fc80000000082d8e3429f12cc2800000000000001ee0994262 <|
  consChunk 288 0x8000000001c85d9dd5d2f8948000000002d50e2ae78ae2a88000000004e93d6e79f10504 <|
  consChunk 288 0x800000000024eaa8be7442238000000000a5fad24b43dded800000000121dfce70ad93d6 <|
  consChunk 288 0x8000000000252e2cfaad17bb800000000041208fe490506d8000000000694796338d71c1 <|
  consChunk 288 0x800000000009aee71627c40c80000000001b2dba620c73d280000000000b94ecf697a323 <|
  consChunk 288 0x80000000000cf97ca4403b268000000000028e6078a57cb280000000000de42cafe53127 <|
  consChunk 288 0x800000000004671ccd235496800000000005006c62c0cba4800000000004a37341d23387 <|
  consChunk 288 0x8000000000014991c4dd2f9d8000000000078d65475ecbb68000000000019cc1d6dc4f26 <|
  consChunk 288 0x8000000000000081678a1268800000000001825b7f8319fe80000000000272e4eede8686 <|
  0x8000000000019d23087df64380000000000144ec76f4af9980000000000000006c74669f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2904` pass. -/
theorem node2904_first : firstCheck 2904 node2904 = true := by
  cega

/-- The fields `13` to `24` of the node `2904` pass. -/
theorem node2904_second : fieldsCheck 13 12 2904 node2904 = true := by
  cega

/-- The stored value of the node `2905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2905 : ℕ :=
  consChunk 288 0x7ffffffffffffdcda2d9ee0e7ffffffffffff8e64b39f27f80000000000000e9b9391c01 <|
  consChunk 288 0x7ffffffffffffdd693f6e10e8000000000000130b29bad788000000000000368084775c8 <|
  consChunk 288 0x80000000000001150679ba8e7ffffffffffffec03cef5809800000000000008fe4b127ee <|
  consChunk 288 0x7fffffffffffff161e6fdbce800000000000006008037c167fffffffffffff58b7fc2666 <|
  consChunk 288 0x800000000000006859ca0e0d800000000000006a5aca7d697fffffffffffffede248285b <|
  consChunk 288 0x7fffffffffffffea5e2aea347fffffffffffff95e35fcb2a8000000000000044a5fb4fae <|
  consChunk 288 0x7fffffffffffffdfa38226797fffffffffffffc2ee87ade980000000000000435ea9a4e9 <|
  consChunk 288 0x8000000000000028186fe4d38000000000000037e829862c800000000000003cc8b69c0a <|
  consChunk 288 0x80000000101eac1af5bf74f680000000084a4fca37d1f0ad800000000000001fa551d12d <|
  consChunk 288 0x8000000001d19000f6779a418000000002e0440e66e96b878000000005021cfe1a478ce8 <|
  consChunk 288 0x800000000025579b3b4c83308000000000a96c360cc86b3f80000000012655e8fb5f98b6 <|
  consChunk 288 0x800000000025da06c6c92315800000000042663c45b7769680000000006afd802059bc20 <|
  consChunk 288 0x800000000009d67c0e06097c80000000001bc7ab6e775be480000000000bc4e134cf1ff8 <|
  consChunk 288 0x80000000000d36af5f12b773800000000002a29c6635482e80000000000e1682d0ef1a03 <|
  consChunk 288 0x8000000000047639a220ea1a800000000005144691107245800000000004bdb1dc7ef3b2 <|
  consChunk 288 0x80000000000154895cab7c6f800000000007b28d7a1e9c7a800000000001ad9330e96be7 <|
  consChunk 288 0x8000000000000084c356baaf8000000000018d8ad7c667058000000000027b9e52db0f1b <|
  0x8000000000019f8e51b3d05280000000000148f4736b68f380000000000000006e0ae18c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2905` pass. -/
theorem node2905_first : firstCheck 2905 node2905 = true := by
  cega

/-- The fields `13` to `24` of the node `2905` pass. -/
theorem node2905_second : fieldsCheck 13 12 2905 node2905 = true := by
  cega

/-- The stored value of the node `2906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2906 : ℕ :=
  consChunk 288 0x7ffffffffffffdd5ec6673517ffffffffffff8e22e30334180000000000000de42475701 <|
  consChunk 288 0x7ffffffffffffdd4a4476679800000000000012b58703f4f800000000000036bea35ba26 <|
  consChunk 288 0x800000000000011483de3b537ffffffffffffebcc71cdfaa800000000000008c7fac2f16 <|
  consChunk 288 0x7fffffffffffff11a41e0f0a800000000000005d44e888337fffffffffffff58aebd7062 <|
  consChunk 288 0x80000000000000671057faa6800000000000006b3092cca97fffffffffffffef5ba54a85 <|
  consChunk 288 0x7fffffffffffffe9a2eb621f7fffffffffffff94eadea45a800000000000004700bb3220 <|
  consChunk 288 0x7fffffffffffffdd92c770af7fffffffffffffc41f1ca4fc8000000000000044059c53b6 <|
  consChunk 288 0x800000000000002750ed0aea800000000000003977352047800000000000003d6d991421 <|
  consChunk 288 0x8000000010643958c4b441cf800000000867b86b52c5747780000000000000206edc7cc7 <|
  consChunk 288 0x8000000001db03cedf8a69df8000000002ebb9525fdeb5b080000000051bacb3192702dc <|
  consChunk 288 0x800000000025c5e342765a108000000000acf5dad72b247c80000000012ae5cffef647d5 <|
  consChunk 288 0x8000000000268b246e739cdc800000000043b420aadded2580000000006cbe4d6c68a9b8 <|
  consChunk 288 0x800000000009fee775b8b04980000000001c65b583ce977d80000000000bf581a65db4a8 <|
  consChunk 288 0x80000000000d753ea59054c1800000000002b77f0389eb3080000000000e4a6ca2e3af1e <|
  consChunk 288 0x80000000000485f7dba7959d80000000000528864bdb80e2800000000004d88e9c90e28e <|
  consChunk 288 0x8000000000015fdc44ca4de7800000000007d88564b3ecbf800000000001bf23b498b04e <|
  consChunk 288 0x80000000000000883905ea24800000000001990821c513a080000000000284aa5bd7185e <|
  0x800000000001a2019f45ae628000000000014d104b0519b680000000000000006fa92f87

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2906` pass. -/
theorem node2906_first : firstCheck 2906 node2906 = true := by
  cega

/-- The fields `13` to `24` of the node `2906` pass. -/
theorem node2906_second : fieldsCheck 13 12 2906 node2906 = true := by
  cega

/-- The stored value of the node `2907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2907 : ℕ :=
  consChunk 288 0x7ffffffffffffddef61c0cbe7ffffffffffff8deea0b7c4f80000000000000d20464319e <|
  consChunk 288 0x7ffffffffffffdd2ed325adc800000000000012589fbcb84800000000000036f7f322c17 <|
  consChunk 288 0x8000000000000113d11252457ffffffffffffeb95495f8a38000000000000088d8fe31e0 <|
  consChunk 288 0x7fffffffffffff0d14ad3f22800000000000005a4fc01d4f7fffffffffffff58be07093b <|
  consChunk 288 0x8000000000000065a5f81834800000000000006c0157f1457ffffffffffffff0e9a87ab3 <|
  consChunk 288 0x7fffffffffffffe8e2f273e37fffffffffffff93f651631880000000000000496e67010e <|
  consChunk 288 0x7fffffffffffffdb6c2181e47fffffffffffffc5697110408000000000000044abec5977 <|
  consChunk 288 0x8000000000000026791a9261800000000000003b11b54648800000000000003e1215d8b3 <|
  consChunk 288 0x8000000010ab72784b6d78ae800000000885cc110c1bcfab80000000000000213d232509 <|
  consChunk 288 0x8000000001e4ba39d09701828000000002f76e5eb4569494800000000535f09eb56b0c4f <|
  consChunk 288 0x8000000000263572e7ac9cb78000000000b097fea62a2cc780000000012f8f78a132bee1 <|
  consChunk 288 0x800000000027418ea15d8a708000000000450a2f56113a4180000000006e89ee1997a992 <|
  consChunk 288 0x80000000000a2830dec4ac1980000000001d07d7be991c3b80000000000c26c0c93f38f2 <|
  consChunk 288 0x80000000000db5287f7379aa800000000002cd0efe59748c80000000000e7fe868f3d14c <|
  consChunk 288 0x800000000004965915678b8c8000000000053d2ee893c482800000000004f405ccadac36 <|
  consChunk 288 0x8000000000016b8e402306c0800000000007ff4c53c49bc9800000000001d17cb5045f19 <|
  consChunk 288 0x800000000000008bc97cdd26800000000001a4d5be3fdeae8000000000028e0c03eb15c5 <|
  0x800000000001a47d3b6adc058000000000015140b3cd67268000000000000000714f80cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2907` pass. -/
theorem node2907_first : firstCheck 2907 node2907 = true := by
  cega

/-- The fields `13` to `24` of the node `2907` pass. -/
theorem node2907_second : fieldsCheck 13 12 2907 node2907 = true := by
  cega

/-- The stored value of the node `2908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2908 : ℕ :=
  consChunk 288 0x7ffffffffffffde8ca9b8e717ffffffffffff8dc8d73a11a80000000000000c4f4f275e3 <|
  consChunk 288 0x7ffffffffffffdd17348cf15800000000000011f409999b88000000000000372c104f071 <|
  consChunk 288 0x8000000000000112ea9b8c047ffffffffffffeb5e681749f8000000000000084ecbf6bf8 <|
  consChunk 288 0x7fffffffffffff087021a10b8000000000000057259b080b7fffffffffffff58e7e3b880 <|
  consChunk 288 0x800000000000006418979394800000000000006ccca9f7957ffffffffffffff28d9f87a7 <|
  consChunk 288 0x7fffffffffffffe81de2ef137fffffffffffff93065f6cd7800000000000004bef68a221 <|
  consChunk 288 0x7fffffffffffffd92ee6d2657fffffffffffffc6cf0e1bc780000000000000455176ab57 <|
  consChunk 288 0x80000000000000259022ad70800000000000003cb81ee97d800000000000003eb5dc8ced <|
  consChunk 288 0x8000000010f46307c9d920dd8000000008a48f625635f31c800000000000002210140acf <|
  consChunk 288 0x8000000001eeb4cb20da82ac800000000303640a3fbdcc7b800000000550ed968a61b7ac <|
  consChunk 288 0x800000000026a6414ba6fc2a8000000000b45306cac84b5480000000013453138a6600cb <|
  consChunk 288 0x800000000027fd5b24787677800000000046686d40d0f92a800000000070606fad8b9904 <|
  consChunk 288 0x80000000000a525ff64a79f480000000001dae18f57af2dd80000000000c5893b2a46000 <|
  consChunk 288 0x80000000000df66d9e23a963800000000002e352d54dc69180000000000eb6fa538e1c96 <|
  consChunk 288 0x800000000004a7615d5e61588000000000055243ba6b123780000000000510154f94e728 <|
  consChunk 288 0x80000000000177a2fc48954180000000000826e2e37217c5800000000001e4a7a1b9e8c0 <|
  consChunk 288 0x800000000000008f75a9d2cb800000000001b0f60e308c2680000000000297c6eb4b389f <|
  0x800000000001a70129f6ad8e8000000000015585f7a34686800000000000000072fe0709

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2908` pass. -/
theorem node2908_first : firstCheck 2908 node2908 = true := by
  cega

/-- The fields `13` to `24` of the node `2908` pass. -/
theorem node2908_second : fieldsCheck 13 12 2908 node2908 = true := by
  cega

/-- The stored value of the node `2909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2909 : ℕ :=
  consChunk 288 0x7ffffffffffffdf37483b7f17ffffffffffff8db27470b6e80000000000000b7095131a8 <|
  consChunk 288 0x7ffffffffffffdd03af08fbd800000000000011875c160858000000000000375a99ac79f <|
  consChunk 288 0x8000000000000111cd28b4617ffffffffffffeb27dfa7bb68000000000000080b7360060 <|
  consChunk 288 0x7fffffffffffff03b65f39298000000000000053c3a35e047fffffffffffff592e2bdd11 <|
  consChunk 288 0x800000000000006266360d3b800000000000006d9210685c7ffffffffffffff448b184b4 <|
  consChunk 288 0x7fffffffffffffe7537f0f507fffffffffffff921ba1bdeb800000000000004e843f814a <|
  consChunk 288 0x7fffffffffffffd6da575fe97fffffffffffffc851711afd8000000000000045f6146a21 <|
  consChunk 288 0x8000000000000024952e1aee800000000000003e6ad73f38800000000000003f58a838c8 <|
  consChunk 288 0x80000000113f18df875111e78000000008c4080756242a608000000000000022e7a96b2a <|
  consChunk 288 0x8000000001f8f59a0f79653d80000000030f9be96dc4fa7a80000000056ca9a1a558f4ec <|
  consChunk 288 0x800000000027184eb70481cc8000000000b8279c13e1bec38000000001393137bd6f73de <|
  consChunk 288 0x800000000028beb5446eb74d800000000047cf01077e80cb80000000007242126cf331fb <|
  consChunk 288 0x80000000000a7d7c5d47eb6e80000000001e588ddf6fcc6980000000000c8af4af5c5136 <|
  consChunk 288 0x80000000000e391387d8789f800000000002fa50a3a7843380000000000eefb068a4a91e <|
  consChunk 288 0x800000000004b918b4073cd780000000000567c7f90ba9678000000000052cbe02c7c071 <|
  consChunk 288 0x800000000001841de13f28758000000000084f4c15b68051800000000001f8addf1f3b2b <|
  consChunk 288 0x80000000000000933e8472bf800000000001bd6b52d53c67800000000002a1dfa5e6710b <|
  0x800000000001a98d99373e6b80000000000159e0a6eb3f15800000000000000074b4f54d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2909` pass. -/
theorem node2909_first : firstCheck 2909 node2909 = true := by
  cega

/-- The fields `13` to `24` of the node `2909` pass. -/
theorem node2909_second : fieldsCheck 13 12 2909 node2909 = true := by
  cega

/-- The stored value of the node `2910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2910 : ℕ :=
  consChunk 288 0x7ffffffffffffdfefe4be84c7ffffffffffff8dac676eb9d80000000000000a836fe2a00 <|
  consChunk 288 0x7ffffffffffffdcf4844de2d80000000000001112328892b80000000000003783327d453 <|
  consChunk 288 0x800000000000011075acc4847ffffffffffffeaf1c0551ad800000000000007c34f2254a <|
  consChunk 288 0x7ffffffffffffefee71e73af80000000000000502730e4f97fffffffffffff59926df2da <|
  consChunk 288 0x80000000000000608cf3ffef800000000000006e5108bc6a7ffffffffffffff61bce3328 <|
  consChunk 288 0x7fffffffffffffe683b39bbd7fffffffffffff91369af7dc80000000000000512d8720e1 <|
  consChunk 288 0x7fffffffffffffd46d96d2807fffffffffffffc9f20231d3800000000000004699994ac2 <|
  consChunk 288 0x800000000000002387655e2c80000000000000402a2d4747800000000000003ffa453ad8 <|
  consChunk 288 0x80000000118ba49d72ac6a7c8000000008e43cd5471f94688000000000000023c3ee5c17 <|
  consChunk 288 0x8000000002037f6a6b1178a380000000031c1879f266f05e8000000005892c34af7caf95 <|
  consChunk 288 0x8000000000278ba6e1742d138000000000bc16babaa2efc380000000013e2afa04e79a2a <|
  consChunk 288 0x80000000002985e247caca1e8000000000493e3b5b20d42b8000000000742f54dcb29c70 <|
  consChunk 288 0x80000000000aa98d93573ece80000000001f075c9217a99180000000000cbde4c5566197 <|
  consChunk 288 0x80000000000e7d25d3cc8f4d800000000003120e0b2f051480000000000f2a2491a1c196 <|
  consChunk 288 0x800000000004cb8bd6477c8c8000000000057dbeb2a68dc48000000000054a04866126b3 <|
  consChunk 288 0x8000000000019101f2169834800000000008788df19b8dc68000000000020d98b424e5ad <|
  consChunk 288 0x8000000000000097250e381a800000000001ca3794382ad4800000000002ac5be4132f14 <|
  0x800000000001ac22affc59dc8000000000015e5148f99200800000000000000076748032

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2910` pass. -/
theorem node2910_first : firstCheck 2910 node2910 = true := by
  cega

/-- The fields `13` to `24` of the node `2910` pass. -/
theorem node2910_second : fieldsCheck 13 12 2910 node2910 = true := by
  cega

/-- The stored value of the node `2911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2911 : ℕ :=
  consChunk 288 0x7ffffffffffffe0b723fd9fe7ffffffffffff8db7a064d0480000000000000987398f6a5 <|
  consChunk 288 0x7ffffffffffffdce9f11aab9800000000000010942c7be7a800000000000037a582befab <|
  consChunk 288 0x800000000000010ee163ccb67ffffffffffffeabc18bfe5f800000000000007762d2cdcf <|
  consChunk 288 0x7ffffffffffffefa01ea4abb800000000000004c4dcdbe627fffffffffffff5a15ea7ae2 <|
  consChunk 288 0x800000000000005e8b15aa88800000000000006f0905665d7ffffffffffffff807aae582 <|
  consChunk 288 0x7fffffffffffffe5ae9a53547fffffffffffff9057b59ae18000000000000053ebf89bc2 <|
  consChunk 288 0x7fffffffffffffd1e7ab1d337fffffffffffffcbb212dcc080000000000000473bd278a0 <|
  consChunk 288 0x800000000000002265f006bf8000000000000041f658106580000000000000409a92fd76 <|
  consChunk 288 0x8000000011da19af75cfb66080000000090535c9115385bf8000000000000024a4ffcd3f <|
  consChunk 288 0x80000000020e55ac5438eb5e800000000328dd21f6eb28598000000005a67e3029bef5a2 <|
  consChunk 288 0x8000000000280060e396d1588000000000c021b281cfae1180000000014341ebbda68282 <|
  consChunk 288 0x80000000002a5340e4e88ffd80000000004ab6970ecfb17c80000000007628f2f63e3c56 <|
  consChunk 288 0x80000000000ad69af9a9b2cb80000000001fbabc8b2e83d780000000000cf16bbd5e0ad7 <|
  consChunk 288 0x80000000000ec2b62ffe3eed8000000000032a90416d881780000000000f667c5b65a13b <|
  consChunk 288 0x800000000004decc255507e7800000000005942accd771b880000000000567f13b01e4e7 <|
  consChunk 288 0x8000000000019e51c5010495800000000008a2b187275665800000000002237151a24bd7 <|
  consChunk 288 0x800000000000009b2a52e193800000000001d75c93ae5db8800000000002b7426decc37d <|
  0x800000000001aec0b690506380000000000162d8a12e09328000000000000000783cdddd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2911` pass. -/
theorem node2911_first : firstCheck 2911 node2911 = true := by
  cega

/-- The fields `13` to `24` of the node `2911` pass. -/
theorem node2911_second : fieldsCheck 13 12 2911 node2911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
