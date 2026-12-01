/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0934
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7568` to `7575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7568` to `7575`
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

* `node7568` to `node7575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7568_first`, `_second` to `node7575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7568 : ℕ :=
  consChunk 288 0x7ffffffffffffe4e654699527ffffffffffffe56f3af15f68000000000000129d5d971a1 <|
  consChunk 288 0x7fffffffffffff70aeb9744a80000000000000d48d159dfe800000000000014c93f12c78 <|
  consChunk 288 0x80000000000000880bc043b07fffffffffffffccbc6504ae800000000000008137aad56d <|
  consChunk 288 0x7fffffffffffffea7671113580000000000000334d4c75fc7fffffffffffff9ad01f5360 <|
  consChunk 288 0x800000000000002bd575425f80000000000000279aa2c3687fffffffffffffe2f16381a9 <|
  consChunk 288 0x80000000000000219719dd727fffffffffffffd3bb06f8507ffffffffffffff9959352cf <|
  consChunk 288 0x800000000000000266c541347fffffffffffffe167c6003b8000000000000014609b9b58 <|
  consChunk 288 0x80000000000000106c39abf2800000000000001192bcb0768000000000000013252cd2aa <|
  consChunk 288 0x800000058d566189d5a381158000000637d126441312da9d7ffffffffffffff37daaf08e <|
  consChunk 288 0x80000000f4056166a3ec4f3080000001d20f45fc646470ba80000003b9d70bb7c3c8f3c1 <|
  consChunk 288 0x800000000b10af6e761812728000000060e1a989bd05f5938000000098a67b1356b32e3d <|
  consChunk 288 0x8000000012df05c09533365e8000000027d854687da796a4800000004730e327593f0d35 <|
  consChunk 288 0x80000000075aa5aba30cb77f800000000a37682aed5870fc80000000054be4b330cf9cd0 <|
  consChunk 288 0x80000000077a99f9bc9648dc8000000000523222b1b338758000000009e47761caa47fc8 <|
  consChunk 288 0x8000000003445b77b6c4626480000000022c2758c1b90ed48000000001ec8f37186bb637 <|
  consChunk 288 0x80000000004d46256a5af0fa800000000372f5412b65c0e18000000000358d43b834862d <|
  consChunk 288 0x8000000000000000cf5fb521800000000030e25e59640073800000000268ca52c0a8a100 <|
  0x8000000000099dd6944875aa8000000000099ca291729a6d800000000000000005d6e852

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7568` pass. -/
theorem node7568_first : firstCheck 7568 node7568 = true := by
  cega

/-- The fields `13` to `24` of the node `7568` pass. -/
theorem node7568_second : fieldsCheck 13 12 7568 node7568 = true := by
  cega

/-- The stored value of the node `7569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7569 : ℕ :=
  consChunk 288 0x7ffffffffffffe5c68bcc1ae7ffffffffffffe671ca1a9ed800000000000011aeecf14cb <|
  consChunk 288 0x7fffffffffffff75e1f98d2f80000000000000ce2ad0c6fe8000000000000142fb656eb3 <|
  consChunk 288 0x8000000000000083e2dafcd17fffffffffffffce7d3eaf3f800000000000007c6e52b1ad <|
  consChunk 288 0x7fffffffffffffeb332909148000000000000031ea823e517fffffffffffff9d4d8dd0e5 <|
  consChunk 288 0x8000000000000029f33557c880000000000000266f55ab3f7fffffffffffffe46d08bbcc <|
  consChunk 288 0x8000000000000020bd1194857fffffffffffffd51749889f7ffffffffffffff96eb32f57 <|
  consChunk 288 0x8000000000000001d621e3c57fffffffffffffe1cf55a6fa8000000000000013b7647d06 <|
  consChunk 288 0x800000000000000f947280f48000000000000011070822e880000000000000129a870b91 <|
  consChunk 288 0x8000000590a7a431fe0cd550800000063a197105a11bb4c17ffffffffffffff369df649d <|
  consChunk 288 0x80000000f56bc890d65154bf80000001d473e0738cd6a34680000003bd420338f55d3e42 <|
  consChunk 288 0x800000000b17432dc336a24d80000000611a5b4a42d6869d80000000994a4b1105a816c4 <|
  consChunk 288 0x8000000012ffcdfb42117ef2800000002816a8d5975693de80000000476a906276bb43f9 <|
  consChunk 288 0x8000000007628dc486e2ecda800000000a3f3d36864333f58000000005547bf18f7805e0 <|
  consChunk 288 0x80000000078440fd49bf7abd800000000053b16fa81ed3c18000000009e6a1a51cd60a16 <|
  consChunk 288 0x80000000034c48a7013df02780000000022e6ad2f38d16bc8000000001ed3174482848ec <|
  consChunk 288 0x80000000004c5f3ec67cac8c8000000003760922d38dd70180000000003422bf1810cb03 <|
  consChunk 288 0x8000000000000000cbaec264800000000031f7e9dd1df0458000000002696d8ee3617064 <|
  0x800000000009a3957db4ed3f800000000009a265c9e1b6c3800000000000000005c6e04c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7569` pass. -/
theorem node7569_first : firstCheck 7569 node7569 = true := by
  cega

/-- The fields `13` to `24` of the node `7569` pass. -/
theorem node7569_second : fieldsCheck 13 12 7569 node7569 = true := by
  cega

/-- The stored value of the node `7570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7570 : ℕ :=
  consChunk 288 0x7ffffffffffffe6a481784187ffffffffffffe77124e832c800000000000010c3e3ab410 <|
  consChunk 288 0x7fffffffffffff7b06706dd580000000000000c7d4976d388000000000000139755c5443 <|
  consChunk 288 0x800000000000007fc232b3327fffffffffffffd0392787b58000000000000077b3ee52c8 <|
  consChunk 288 0x7fffffffffffffebeca4f51680000000000000308a6111887fffffffffffff9fc9c99792 <|
  consChunk 288 0x8000000000000028181443d480000000000000254664a6567fffffffffffffe5e07227fd <|
  consChunk 288 0x800000000000001fe1158e067fffffffffffffd6727006ef7ffffffffffffff948e65f07 <|
  consChunk 288 0x800000000000000148d7acd67fffffffffffffe23ae347498000000000000013108b803d <|
  consChunk 288 0x800000000000000ec2a81ecf80000000000000107953bd9d80000000000000121353e409 <|
  consChunk 288 0x8000000593f02097ecebe17c800000063c564982e10da7d57ffffffffffffff35bb69fe7 <|
  consChunk 288 0x80000000f6d307e411cd59c880000001d6d7f62c9ce127cf80000003c0a8c1a1aefbae34 <|
  consChunk 288 0x800000000b1dc959796d01fa80000000615306e2a867cf138000000099eee5b08943f1c2 <|
  consChunk 288 0x800000001320cb16ddf31baa800000002854ad53f90d30838000000047a35925a81afa86 <|
  consChunk 288 0x80000000076a651817c4cae6800000000a4755f4e241598280000000055d318f040dae07 <|
  consChunk 288 0x80000000078dd2c924c94cf6800000000055385946421d5c8000000009e8db014452b483 <|
  consChunk 288 0x8000000003542571b3c55d5f800000000230bfa20435c5758000000001eda47d3bad3b70 <|
  consChunk 288 0x80000000004b63227458403a80000000037933134d8fb10e800000000032bfcf1cf5b1b9 <|
  consChunk 288 0x8000000000000000c80fd70880000000003307e0b88568f780000000026a16e85c7ce8a7 <|
  0x800000000009a93b4d36990b800000000009a80fd62c679e800000000000000005b6f56b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7570` pass. -/
theorem node7570_first : firstCheck 7570 node7570 = true := by
  cega

/-- The fields `13` to `24` of the node `7570` pass. -/
theorem node7570_second : fieldsCheck 13 12 7570 node7570 = true := by
  cega

/-- The stored value of the node `7571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7571 : ℕ :=
  consChunk 288 0x7ffffffffffffe78033273d17ffffffffffffe86d4bfa17480000000000000fdc3e92e01 <|
  consChunk 288 0x7fffffffffffff801c33729680000000000000c18a75fe2b800000000000013002036e39 <|
  consChunk 288 0x800000000000007ba9e75ded7fffffffffffffd1f01c97f3800000000000007308778f80 <|
  consChunk 288 0x7fffffffffffffeca303989a800000000000002f2cc8f9027fffffffffffffa244c1e49f <|
  consChunk 288 0x800000000000002644216a5780000000000000241fd64fee7fffffffffffffe74bc501cb <|
  consChunk 288 0x800000000000001f035230fa7fffffffffffffd7cc5591cc7ffffffffffffff92439e92d <|
  consChunk 288 0x8000000000000000bf06125a7fffffffffffffe2aa7166f880000000000000126c0d9515 <|
  consChunk 288 0x800000000000000df6d5ec5f800000000000000fe9e02a8280000000000000118f5bde5c <|
  consChunk 288 0x80000005972f960b65432d29800000063e878001ec75fe9f7ffffffffffffff3531c3217 <|
  consChunk 288 0x80000000f83b09daa4fdafd580000001d93b6276acbde88480000003c40b0d82d9da4072 <|
  consChunk 288 0x800000000b244178bba1b16f80000000618ba7b88c7e9d47800000009a943ee167fadcd2 <|
  consChunk 288 0x800000001341f927147de6fc80000000289259e3b5e5db328000000047db387723d0df05 <|
  consChunk 288 0x8000000007722b0d3fbbacd5800000000a4fb0f4cca1209d8000000005660474ffd58a02 <|
  consChunk 288 0x8000000007974fa075e01d74800000000056c70fe90635d58000000009eb24c89c615cb9 <|
  consChunk 288 0x80000000035bef0ae521c35080000000023325ff031763b28000000001ede843e04c59f3 <|
  consChunk 288 0x80000000004a5283784a027580000000037c72058d8504e38000000000316529b8a0a1e0 <|
  consChunk 288 0x8000000000000000c482a1ec8000000000341107d7d6c26380000000026ac691c9c557b4 <|
  0x800000000009aec7fadebb56800000000009ada0ae9e0e74800000000000000005a72781

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7571` pass. -/
theorem node7571_first : firstCheck 7571 node7571 = true := by
  cega

/-- The fields `13` to `24` of the node `7571` pass. -/
theorem node7571_second : fieldsCheck 13 12 7571 node7571 = true := by
  cega

/-- The stored value of the node `7572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7572 : ℕ :=
  consChunk 288 0x7ffffffffffffe8599bd24087ffffffffffffe9663cfcce880000000000000ef7fd4c5e4 <|
  consChunk 288 0x7fffffffffffff85233a6d9080000000000000bb4c9a5e638000000000000126a1ae12d0 <|
  consChunk 288 0x80000000000000779a2dc6137fffffffffffffd3a212c415800000000000006e6bfff31e <|
  consChunk 288 0x7fffffffffffffed565b396a800000000000002dd1a8d2fd7fffffffffffffa4be536c89 <|
  consChunk 288 0x800000000000002477744cb18000000000000022fbb42f977fffffffffffffe8af1c1eed <|
  consChunk 288 0x800000000000001e23f9c3937fffffffffffffd924ce32517ffffffffffffff900bbbcc0 <|
  consChunk 288 0x800000000000000038c9f51d7fffffffffffffe31df8f9768000000000000011c9eb0d95 <|
  consChunk 288 0x800000000000000d30f966c6800000000000000f58ecb95c80000000000000110e6ebc24 <|
  consChunk 288 0x800000059a65a919191e36388000000640accbd48ed408507ffffffffffffff34ffa1223 <|
  consChunk 288 0x80000000f9a3b0b41ae237a780000001db9df2c72e2d8e6080000003c76896776b8e0c5d <|
  consChunk 288 0x800000000b2aaa875d478c5b8000000061c434b4c9fe8098800000009b3a44c7cd956771 <|
  consChunk 288 0x80000000136353400fd2f6598000000028cfa443e489200f80000000481225a8bef950af <|
  consChunk 288 0x800000000779defa59dfc4a8800000000a584c3166ce83b080000000056ef346e8121258 <|
  consChunk 288 0x8000000007a0b77534df19368000000000585dba8f7313258000000009ed7fa75a2b6d9d <|
  consChunk 288 0x800000000363a2575280d7568000000002359e13e4aa0ab88000000001edfc90f1b66cc7 <|
  consChunk 288 0x8000000000492e40808ff67e80000000037fc4ae7eefc90380000000003013896f3bb89d <|
  consChunk 288 0x8000000000000000c106d351800000000035122d73519e9d80000000026b7ca03d654d7c <|
  0x800000000009b43b8ab68498800000000009b31857795a4180000000000000000597765f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7572` pass. -/
theorem node7572_first : firstCheck 7572 node7572 = true := by
  cega

/-- The fields `13` to `24` of the node `7572` pass. -/
theorem node7572_second : fieldsCheck 13 12 7572 node7572 = true := by
  cega

/-- The stored value of the node `7573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7573 : ℕ :=
  consChunk 288 0x7ffffffffffffe930b42df097ffffffffffffea5bf335cf080000000000000e1721c9faf <|
  consChunk 288 0x7fffffffffffff8a1b63553580000000000000b51b4f2f00800000000000011d54cf5087 <|
  consChunk 288 0x8000000000000073934dac377fffffffffffffd54ef7a64e8000000000000069deae233e <|
  consChunk 288 0x7fffffffffffffee06b9dfe8800000000000002c78fda3047fffffffffffffa736499772 <|
  consChunk 288 0x8000000000000022b22c0eff8000000000000021da0973377fffffffffffffea0a884ab8 <|
  consChunk 288 0x800000000000001d4344b5ea7fffffffffffffda7ba7f8dd7ffffffffffffff8de7b93ec <|
  consChunk 288 0x7fffffffffffffffb63c926c7fffffffffffffe39569d14a80000000000000112a262efa <|
  consChunk 288 0x800000000000000c7110fba3800000000000000ec6b661f7800000000000001090627413 <|
  consChunk 288 0x800000059d91f110674d09b88000000642c5d7a05e20a02f7ffffffffffffff3523966d3 <|
  consChunk 288 0x80000000fb0cdb3c12a67cc480000001ddff6e0c19f58dc180000003cac1009d82912d96 <|
  consChunk 288 0x800000000b31033e49202b748000000061fca2acbaf21a5e800000009be0e334326f5b31 <|
  consChunk 288 0x800000001384d40ff14626c280000000290c811a23587a1c8000000048481631cc415590 <|
  consChunk 288 0x800000000781802b656a686e800000000a6125792f1fca0e800000000577fc9571b83bef <|
  consChunk 288 0x8000000007aa0a194a5c25b3800000000059fc7512f0b6668000000009efebfe70d10975 <|
  consChunk 288 0x80000000036b3c10bbaac2a78000000002382800b32dcc148000000001ede11f5ad819d6 <|
  consChunk 288 0x800000000047f75e011e975b800000000383299b9d5f8e7880000000002ecba7149a81fe <|
  consChunk 288 0x8000000000000000bd9c1cd98000000000360a2a2ad7d2ba80000000026c39179d1d31b7 <|
  0x800000000009b996018bcf34800000000009b876d5c4f40f80000000000000000587e1d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7573` pass. -/
theorem node7573_first : firstCheck 7573 node7573 = true := by
  cega

/-- The fields `13` to `24` of the node `7573` pass. -/
theorem node7573_second : fieldsCheck 13 12 7573 node7573 = true := by
  cega

/-- The stored value of the node `7574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7574 : ℕ :=
  consChunk 288 0x7ffffffffffffea0573b175a7ffffffffffffeb4e68a32ff80000000000000d39af389ad <|
  consChunk 288 0x7fffffffffffff8f047bf65d80000000000000aef6f06bda80000000000001141bec600e <|
  consChunk 288 0x800000000000006f959b5c007fffffffffffffd6f6b42fc8800000000000006560b62f0d <|
  consChunk 288 0x7fffffffffffffeeb4276f07800000000000002b22ced8897fffffffffffffa9ac639a27 <|
  consChunk 288 0x8000000000000020f46cc9688000000000000020bae14cb47fffffffffffffeb5e132574 <|
  consChunk 288 0x800000000000001c617085f47fffffffffffffdbd0ad99367ffffffffffffff8bd8b3c88 <|
  consChunk 288 0x7fffffffffffffff3772ea847fffffffffffffe410ac98fb80000000000000108cc15296 <|
  consChunk 288 0x800000000000000bb71a158a800000000000000e33774b9380000000000000101510faf7 <|
  consChunk 288 0x80000005a0b408829d13fc648000000644d2507cd2d3088c7ffffffffffffff359c2e302 <|
  consChunk 288 0x80000000fc766a5603c1b55980000001e05f9d733b91c7f880000003ce13f2a0fa38026b <|
  consChunk 288 0x800000000b374a6b01dda314800000006234e73fc426298b800000009c88079e51d3b6de <|
  consChunk 288 0x8000000013a6768d5e96fe96800000002948e55c2c24e75680000000487cfffa16b560f2 <|
  consChunk 288 0x8000000007890deab764f4a6800000000a6a3adbd38eb18a8000000005811f15c0910c2e <|
  consChunk 288 0x8000000007b3477979aabeef80000000005ba34fb9fd54a88000000009f26a4a6a5bab55 <|
  consChunk 288 0x800000000372b8f40f43bbcc80000000023ac3e2dfd2ee828000000001ed95c0e1cbc779 <|
  consChunk 288 0x800000000046aefc42ac51178000000003869f5015182aa680000000002d8e316e76cdbd <|
  consChunk 288 0x8000000000000000ba42317d800000000036f7e04fa63e3680000000026cfbf940545124 <|
  0x800000000009bed76c5211be800000000009bdbc36ac81668000000000000000057869b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7574` pass. -/
theorem node7574_first : firstCheck 7574 node7574 = true := by
  cega

/-- The fields `13` to `24` of the node `7574` pass. -/
theorem node7574_second : fieldsCheck 13 12 7574 node7574 = true := by
  cega

/-- The stored value of the node `7575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7575 : ℕ :=
  consChunk 288 0x7ffffffffffffead7d1efee27ffffffffffffec3d976ff1680000000000000c5fa89d25b <|
  consChunk 288 0x7fffffffffffff93de4f8dbc80000000000000a8dfdbdb7c800000000000010af78a874b <|
  consChunk 288 0x800000000000006ba16e11eb7fffffffffffffd899307c698000000000000060f24e7452 <|
  consChunk 288 0x7fffffffffffffef5ea91e8f8000000000000029cf285b3b7fffffffffffffac205c524b <|
  consChunk 288 0x800000000000001f3e5b3b32800000000000001f9e454e287fffffffffffffeca9c3e500 <|
  consChunk 288 0x800000000000001b7ebd75607fffffffffffffdd23a9f7457ffffffffffffff89dfe347c <|
  consChunk 288 0x7ffffffffffffffebc7dbca67fffffffffffffe48fa5e93c800000000000000ff1bcfeda <|
  consChunk 288 0x800000000000000b030eccf7800000000000000d9f66edb9800000000000000f9c55601f <|
  consChunk 288 0x80000005a3cb9d2491f653ae8000000646d1f49c29f0c6907ffffffffffffff3667ea631 <|
  consChunk 288 0x80000000fde04619a2d6bab080000001e2be54bee46ec10480000003d1612349f88ddac5 <|
  consChunk 288 0x800000000b3d7f4318db71d980000000626cfb88684ba8cc800000009d2fa4c5112e6efa <|
  consChunk 288 0x8000000013c83695bdf72a8b800000002984c7add051155e8000000048b0db9609825663 <|
  consChunk 288 0x800000000790878a50d4adce800000000a738b06e3c05cb780000000058a59d06040469d <|
  consChunk 288 0x8000000007bc6fd4f95d5df380000000005d525017db672e8000000009f4fb7f2f97b882 <|
  consChunk 288 0x80000000037a15f0f5570be980000000023d71dd2201872b8000000001ed1a83f2ca9add <|
  consChunk 288 0x800000000045564b6a9955fc80000000038a24622e42463280000000002c5bc49afc16c5 <|
  consChunk 288 0x8000000000000000b6f8c591800000000037da39d321a52180000000026dc551cb1b5cfc <|
  0x800000000009c3ffe61af918800000000009c2e895793b06800000000000000005690dca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7575` pass. -/
theorem node7575_first : firstCheck 7575 node7575 = true := by
  cega

/-- The fields `13` to `24` of the node `7575` pass. -/
theorem node7575_second : fieldsCheck 13 12 7575 node7575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
