/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `80` to `87` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `80` to `87`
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

* `node0080` to `node0087`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0080_first`, `_second` to `node0087_first`, `_second`: the two tests of a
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

/-- The stored value of the node `80`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0080 : ℕ :=
  consChunk 288 0x8000000000000013e1b17f7e80000000000000155d271ff77fffffffffffffec0c0bca29 <|
  consChunk 288 0x800000000000000d959f45657ffffffffffffff0b57400b07fffffffffffffeea7fa1b31 <|
  consChunk 288 0x7ffffffffffffff65fe7c11b8000000000000003944db6e07ffffffffffffff4a1d6ba47 <|
  consChunk 288 0x80000000000000040537e7fa7ffffffffffffffaf4cd3eae8000000000000007b1d55b12 <|
  consChunk 288 0x7ffffffffffffffe64c2d1d8800000000000000849e0a9e58000000000000002e1970ff1 <|
  consChunk 288 0x7ffffffffffffffd63d9c5b67ffffffffffffffd6be6d5f27ffffffffffffffc9e2316e5 <|
  consChunk 288 0x800000000000000201b07dec7ffffffffffffffee586c9fd800000000000000200ad993d <|
  consChunk 288 0x800000000000000203d645177fffffffffffffffafadfc6680000000000000025969f571 <|
  consChunk 288 0x8000000000efefc7f8baedd48000000000d1929ec6387150800000000000000121d89798 <|
  consChunk 288 0x80000000007d22e8d3b664f18000000000a0b7827dfec1ee8000000000d42d02c3af624b <|
  consChunk 288 0x800000000006fd24453abd24800000000046002386ee45e580000000006324cf8b92e45a <|
  consChunk 288 0x80000000001136d72ae67fdc800000000022a0a0927d7e14800000000033767f0c9eb585 <|
  consChunk 288 0x800000000026d7411bf40d50800000000009ef942c2c893580000000000a3416ae173200 <|
  consChunk 288 0x80000000000981a334d9a23a8000000000069e50ffdbea26800000000007dc00b6721cf5 <|
  consChunk 288 0x80000000000aac115a84d55a800000000002981d12ea8de9800000000007f4a99f7f224b <|
  consChunk 288 0x80000000000346ed7806e0e780000000000bba2f35a82c198000000000033af0f1799749 <|
  consChunk 288 0x80000000000000000780b672800000000003f0a5c2d9f0be8000000000096c80a759eb7b <|
  0x80000000000021ac922c9a568000000000002219dfbcd5ab800000000000000000bcb0dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `80` pass. -/
theorem node0080_first : firstCheck 80 node0080 = true := by
  cega

/-- The fields `13` to `24` of the node `80` pass. -/
theorem node0080_second : fieldsCheck 13 12 80 node0080 = true := by
  cega

/-- The stored value of the node `81`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0081 : ℕ :=
  consChunk 288 0x800000000000001443c0ccb98000000000000015cdeff8ae7fffffffffffffeb9f42fddd <|
  consChunk 288 0x800000000000000dbed66fa07ffffffffffffff07ac65c707fffffffffffffee5ab307bc <|
  consChunk 288 0x7ffffffffffffff65b68e427800000000000000398bff6ab7ffffffffffffff48b0db22a <|
  consChunk 288 0x8000000000000003f57b13787ffffffffffffffb0c5d76fc8000000000000007a6591ed2 <|
  consChunk 288 0x7ffffffffffffffe8ceeba3a80000000000000085aec12cb8000000000000002bb81377f <|
  consChunk 288 0x7ffffffffffffffd900b6fd17ffffffffffffffd4e38c1d07ffffffffffffffcb7a79c44 <|
  consChunk 288 0x8000000000000001d9f5a8be7ffffffffffffffeb0dcbcaa8000000000000001f16a651a <|
  consChunk 288 0x800000000000000218c6f4307fffffffffffffff7b1f11278000000000000002785a5212 <|
  consChunk 288 0x8000000000f4b95f26b3e18b8000000000d60a9354793505800000000000000153b5d03c <|
  consChunk 288 0x80000000007e3666e15fbd0d8000000000a2e00edde81c798000000000d7d4273787077c <|
  consChunk 288 0x800000000006eb75576f046b800000000045a7c3d670422d800000000063645b548960bb <|
  consChunk 288 0x800000000010a2778a6c6a4d800000000021c2c160b48d1a800000000032b3149409c704 <|
  consChunk 288 0x800000000026c3dcda353e15800000000009acbba0d121c4800000000009d737c89f03e2 <|
  consChunk 288 0x80000000000a0499c9fd4db480000000000627dd4b407fac800000000007df6eddcbed09 <|
  consChunk 288 0x80000000000b4285a6c6609180000000000271be166ec69780000000000792018cac03e7 <|
  consChunk 288 0x8000000000036dc5a06b407e80000000000c38743c9e06a8800000000002e33d1b517e72 <|
  consChunk 288 0x800000000000000007aa2b6a80000000000437d1939965c6800000000009b22fa9253d89 <|
  0x80000000000022165bd83dac8000000000002284de1eba7b800000000000000000bf0128

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `81` pass. -/
theorem node0081_first : firstCheck 81 node0081 = true := by
  cega

/-- The fields `13` to `24` of the node `81` pass. -/
theorem node0081_second : fieldsCheck 13 12 81 node0081 = true := by
  cega

/-- The stored value of the node `82`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0082 : ℕ :=
  consChunk 288 0x8000000000000014a578f6f680000000000000163ec2d0347fffffffffffffeb32443da1 <|
  consChunk 288 0x800000000000000de68e9a557ffffffffffffff0413373757fffffffffffffee0e24010d <|
  consChunk 288 0x7ffffffffffffff6590246b780000000000000039c8398037ffffffffffffff476080b27 <|
  consChunk 288 0x8000000000000003e45992eb7ffffffffffffffb25ed9df3800000000000000798a50d6d <|
  consChunk 288 0x7ffffffffffffffeb69c1f1f80000000000000086b0367e3800000000000000293881d72 <|
  consChunk 288 0x7ffffffffffffffdbdc485177ffffffffffffffd304637937ffffffffffffffcd294610f <|
  consChunk 288 0x8000000000000001b12549427ffffffffffffffe7b6bff2b8000000000000001e140d1b9 <|
  consChunk 288 0x80000000000000022d0405097fffffffffffffff45e0e195800000000000000297062d31 <|
  consChunk 288 0x8000000000f9803c08b48ff68000000000da83e6724c5802800000000000000185cae1d2 <|
  consChunk 288 0x80000000007f38fb529e61168000000000a4fa3b711b531d8000000000db715fbd7f8096 <|
  consChunk 288 0x800000000006d859c3e966588000000000454117ec98c5f480000000006392516bdc1eac <|
  consChunk 288 0x8000000000101136ba7c77ef800000000020e190b28294c1800000000031e5d8d2d7af61 <|
  consChunk 288 0x800000000026ab5934b99865800000000009735a0e672fd38000000000097b4eb8f60619 <|
  consChunk 288 0x80000000000a8a9ccd4ea111800000000005b466dca6f276800000000007ecb9f63bc04c <|
  consChunk 288 0x80000000000be2734f02e9c78000000000024c551f3d25578000000000073987a53fd85e <|
  consChunk 288 0x8000000000039e4e6d88f6e580000000000cb58cf3a2dedc800000000002936e06402633 <|
  consChunk 288 0x800000000000000007d3df4c800000000004855d3bb828a5800000000009f412c95d061e <|
  0x800000000000227cb19111c580000000000022ec6704aa00800000000000000000c15119

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `82` pass. -/
theorem node0082_first : firstCheck 82 node0082 = true := by
  cega

/-- The fields `13` to `24` of the node `82` pass. -/
theorem node0082_second : fieldsCheck 13 12 82 node0082 = true := by
  cega

/-- The stored value of the node `83`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0083 : ℕ :=
  consChunk 288 0x800000000000001506b246c48000000000000016af7714647fffffffffffffeac535d864 <|
  consChunk 288 0x800000000000000e0caa70b67ffffffffffffff008db6e8e7fffffffffffffedc2705022 <|
  consChunk 288 0x7ffffffffffffff658c8005280000000000000039f905d167ffffffffffffff462de2e52 <|
  consChunk 288 0x8000000000000003d1d07cca7ffffffffffffffb4184d260800000000000000788ab1fa1 <|
  consChunk 288 0x7ffffffffffffffee1c573ce80000000000000087a2641e3800000000000000269ac5402 <|
  consChunk 288 0x7ffffffffffffffdecf7350a7ffffffffffffffd12154e6d7ffffffffffffffceee37771 <|
  consChunk 288 0x8000000000000001875163fe7ffffffffffffffe454885768000000000000001d0358659 <|
  consChunk 288 0x8000000000000002407cbda57fffffffffffffff100d6d938000000000000002b55ce385 <|
  consChunk 288 0x8000000000fe430359b57f6d8000000000defd6735fa2a078000000000000001b7fb951d <|
  consChunk 288 0x8000000000802a597047f4f18000000000a7054a7b71248d8000000000df037bd928c624 <|
  consChunk 288 0x800000000006c3f0feac619b800000000044ccc7520ff3cf800000000063aee47e6fc846 <|
  consChunk 288 0x80000000000f8460677214bd80000000001ffe8c1740b9378000000000311000964e575d <|
  consChunk 288 0x8000000000268de474ef0ed4800000000009449f49bd1f4780000000000920f49f8e7ff1 <|
  consChunk 288 0x80000000000b13b40d69cc2c800000000005446391ee71e480000000000804b059e53ccc <|
  consChunk 288 0x80000000000c8bbaae3e478080000000000228083e8f7251800000000006ebdb723d7ebf <|
  consChunk 288 0x800000000003d8442f3bf83a80000000000d3117478d60208000000000024bbd974f7ed9 <|
  consChunk 288 0x800000000000000007fdd05e800000000004d8c4a01b68e980000000000a31d808f8002d <|
  0x80000000000022deb40acf90800000000000234f9b1d2b91800000000000000000c3a0ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `83` pass. -/
theorem node0083_first : firstCheck 83 node0083 = true := by
  cega

/-- The fields `13` to `24` of the node `83` pass. -/
theorem node0083_second : fieldsCheck 13 12 83 node0083 = true := by
  cega

/-- The stored value of the node `84`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0084 : ℕ :=
  consChunk 288 0x8000000000000015675d586a80000000000000171ffd8ff47fffffffffffffea5825bb1b <|
  consChunk 288 0x800000000000000e311deab17fffffffffffffefd1cb8f737fffffffffffffed77a62daf <|
  consChunk 288 0x7ffffffffffffff65ac087338000000000000003a1e342f37ffffffffffffff45199a23c <|
  consChunk 288 0x8000000000000003bde2d7f47ffffffffffffffb5f20bc7d8000000000000007766925f9 <|
  consChunk 288 0x7fffffffffffffff0e5e06c580000000000000088853aaea80000000000000023df6904c <|
  consChunk 288 0x7ffffffffffffffe1d90a6f47ffffffffffffffcf3b0a3e57ffffffffffffffd0c8c60c9 <|
  consChunk 288 0x80000000000000015c8e268b7ffffffffffffffe0e8b53ff8000000000000001be4c72cd <|
  consChunk 288 0x8000000000000002531e66677ffffffffffffffed9c0ed048000000000000002d34a7630 <|
  consChunk 288 0x80000000010301cb3fd43fc68000000000e37731ff6b7bce8000000000000001ea2a0843 <|
  consChunk 288 0x8000000000810ad4df198a1f8000000000a90163ad70b7978000000000e28a901c78f326 <|
  consChunk 288 0x800000000006ae5bb7666e928000000000444ba561c03352800000000063baad6584b9a0 <|
  consChunk 288 0x80000000000efcfce9945c6880000000001f1b00c7881da480000000003032b84cfce6a4 <|
  consChunk 288 0x8000000000266baed134a88f800000000009215cf3b66ae0800000000008c8a7bce89c58 <|
  consChunk 288 0x80000000000b9fafa42f5ee4800000000004d83cf271d3ad80000000000827c10683a649 <|
  consChunk 288 0x80000000000d3dde2fac91a080000000000204fc829f4302800000000006a95acff80b3f <|
  consChunk 288 0x8000000000041b377f59380780000000000daa8972fcace28000000000020c4aafc32b16 <|
  consChunk 288 0x80000000000000000827fced8000000000053161c26b598a80000000000a6b232badf4a4 <|
  0x800000000000233c70823b8480000000000023ae87a011aa800000000000000000c5efe4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `84` pass. -/
theorem node0084_first : firstCheck 84 node0084 = true := by
  cega

/-- The fields `13` to `24` of the node `84` pass. -/
theorem node0084_second : fieldsCheck 13 12 84 node0084 = true := by
  cega

/-- The stored value of the node `85`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0085 : ℕ :=
  consChunk 288 0x8000000000000015c7857f6a800000000000001790630e9e7fffffffffffffe9eb06d396 <|
  consChunk 288 0x800000000000000e53ef90307fffffffffffffef9bfca48b7fffffffffffffed2dbcdb3e <|
  consChunk 288 0x7ffffffffffffff65ee3f33d8000000000000003a37ed1eb7ffffffffffffff44234180e <|
  consChunk 288 0x8000000000000003a899cb957ffffffffffffffb7eb53106800000000000000761e95158 <|
  consChunk 288 0x7fffffffffffffff3c51c42e80000000000000089589ccfe80000000000000021077e992 <|
  consChunk 288 0x7ffffffffffffffe4f7900687ffffffffffffffcd527b0517ffffffffffffffd2b843bc2 <|
  consChunk 288 0x800000000000000130f1a8137ffffffffffffffdd752a2f68000000000000001ab88719a <|
  consChunk 288 0x800000000000000264d4017b7ffffffffffffffea31995298000000000000002f0b73f9e <|
  consChunk 288 0x800000000107be1c5618f99d8000000000e7f2b4ac3c59f680000000000000021c36e3f1 <|
  consChunk 288 0x800000000081db4ccffb72148000000000aaef864a497bf88000000000e607effbf00629 <|
  consChunk 288 0x80000000000697b790a38670800000000043be93646da25d800000000063b68f61f3e8cd <|
  consChunk 288 0x80000000000e7bb709a99e4180000000001e37e9a36f8b0e80000000002f4f0136034ef2 <|
  consChunk 288 0x80000000002644ea074264df80000000000909ef0aa60a2080000000000872c03d89e172 <|
  consChunk 288 0x80000000000c2e215acc76da800000000004704c10714c9c80000000000855e90621fe3f <|
  consChunk 288 0x80000000000df7f88eaff3fa800000000001e355f5a210a48000000000067216b276670e <|
  consChunk 288 0x800000000004668b0909d8af80000000000e212f8a202dd7800000000001d5166300cb04 <|
  consChunk 288 0x8000000000000000085263458000000000058e6c5d7681e780000000000a9f8dd113006a <|
  0x8000000000002396cda0b3f4800000000000240a133209b0800000000000000000c83eb9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `85` pass. -/
theorem node0085_first : firstCheck 85 node0085 = true := by
  cega

/-- The fields `13` to `24` of the node `85` pass. -/
theorem node0085_second : fieldsCheck 13 12 85 node0085 = true := by
  cega

/-- The stored value of the node `86`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0086 : ℕ :=
  consChunk 288 0x8000000000000016274d4b56800000000000001800ccd96b7fffffffffffffe97db462c1 <|
  consChunk 288 0x800000000000000e7535b11c7fffffffffffffef6755f6807fffffffffffffece497c664 <|
  consChunk 288 0x7ffffffffffffff6651e52ff8000000000000003a46a3c207ffffffffffffff43499e529 <|
  consChunk 288 0x800000000000000392038ef67ffffffffffffffba02ddcff80000000000000074b4020af <|
  consChunk 288 0x7fffffffffffffff6b8673268000000000000008a1c5df058000000000000001e1486679 <|
  consChunk 288 0x7ffffffffffffffe82945de27ffffffffffffffcb68e19957ffffffffffffffd4bbe5c3f <|
  consChunk 288 0x800000000000000104935b107ffffffffffffffd9fc0faea800000000000000197eb3633 <|
  consChunk 288 0x800000000000000275868df27ffffffffffffffe6c37047780000000000000030d88708c <|
  consChunk 288 0x80000000010c7a83c6ca78208000000000ec724dad57138380000000000000024e01d97e <|
  consChunk 288 0x8000000000829ce8b069e9098000000000acd137c824018c8000000000e97dc6821847f2 <|
  consChunk 288 0x800000000006801a6b1a5aef8000000000432656a9e1c57e800000000063a37f3cbf9f1c <|
  consChunk 288 0x80000000000e00d23a49947c80000000001d55d9b5ae11b480000000002e6590d9a3a8ea <|
  consChunk 288 0x80000000002619c8ea43cfd6800000000008fe3a20b264c08000000000081f6bac61ae53 <|
  consChunk 288 0x80000000000cbe625f6f4cc08000000000040cd7d648e5b48000000000088eb5f2624e0c <|
  consChunk 288 0x80000000000eb8c67f5b8841800000000001c3378c2998d880000000000645d517912a84 <|
  consChunk 288 0x800000000004b9788b96ef1f80000000000e943259c18913800000000001a6053118d790 <|
  consChunk 288 0x8000000000000000087d01b9800000000005eeff5e11332880000000000aceab4f1a21ea <|
  0x80000000000023ef568f038a8000000000002463c8f76167800000000000000000ca8d2d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `86` pass. -/
theorem node0086_first : firstCheck 86 node0086 = true := by
  cega

/-- The fields `13` to `24` of the node `86` pass. -/
theorem node0086_second : fieldsCheck 13 12 86 node0086 = true := by
  cega

/-- The stored value of the node `87`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0087 : ℕ :=
  consChunk 288 0x800000000000001686e5cd7a8000000000000018716faa877fffffffffffffe90ffaa88b <|
  consChunk 288 0x800000000000000e951016577fffffffffffffef33b4261b7fffffffffffffec9c0e2462 <|
  consChunk 288 0x7ffffffffffffff66d54a1b28000000000000003a4af74b27ffffffffffffff428af724f <|
  consChunk 288 0x80000000000000037a314d717ffffffffffffffbc371a83f800000000000000732881908 <|
  consChunk 288 0x7fffffffffffffff9bde31f08000000000000008ad0456268000000000000001b0841f28 <|
  consChunk 288 0x7ffffffffffffffeb6c48e1a7ffffffffffffffc97fa22e57ffffffffffffffd6d2d2e77 <|
  consChunk 288 0x8000000000000000d78b4bc17ffffffffffffffd67fb73c6800000000000000183758d40 <|
  consChunk 288 0x8000000000000002851dceb37ffffffffffffffe3539700a800000000000000329a1417f <|
  consChunk 288 0x80000000011139da4153e8078000000000f0f8a5b900ec6580000000000000027f6a540f <|
  consChunk 288 0x80000000008350bd39541dd18000000000aea809fbc536258000000000ecee6fe6bae98b <|
  consChunk 288 0x800000000006678f15dfe4e98000000000428371d8f3483280000000006382413c238e2e <|
  consChunk 288 0x80000000000d8c3652c5be8d80000000001c74fc583304f780000000002d76bf6e8bad7f <|
  consChunk 288 0x800000000025ea7ef6867cdf800000000008fdc1c93cddb1800000000007ceb1266de3bf <|
  consChunk 288 0x80000000000d4fa4ac16a4b1800000000003ae16551667db800000000008d15e9d276be1 <|
  consChunk 288 0x80000000000f7ec2705fa656800000000001a4c304fabf5e800000000006242078e50e12 <|
  consChunk 288 0x800000000005131c52e0d94980000000000f02a66bd74e588000000000017ee43005d053 <|
  consChunk 288 0x800000000000000008a7d69b800000000006522354161fb880000000000af80f9e9f2ee3 <|
  0x8000000000002447e134d39580000000000024bd7ed3615f800000000000000000ccdb3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `87` pass. -/
theorem node0087_first : firstCheck 87 node0087 = true := by
  cega

/-- The fields `13` to `24` of the node `87` pass. -/
theorem node0087_second : fieldsCheck 13 12 87 node0087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
