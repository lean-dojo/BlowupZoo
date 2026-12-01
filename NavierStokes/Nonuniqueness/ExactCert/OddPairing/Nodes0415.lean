/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0403
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3320` to `3327` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3320` to `3327`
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

* `node3320` to `node3327`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3320_first`, `_second` to `node3327_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3320`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3320 : ℕ :=
  consChunk 288 0x800000000000065c327b0e13800000000000176bbdaa0f327fffffffffffeb56565f5e43 <|
  consChunk 288 0x8000000000000436cd72a30c7ffffffffffff96294c67ba37ffffffffffffe49c2f357c0 <|
  consChunk 288 0x7ffffffffffffd07e07925a48000000000000135818ec8f17fffffffffffffb379145928 <|
  consChunk 288 0x7fffffffffffffe87cc3ca0f7fffffffffffffb87d1cd7c580000000000002517ff6ab09 <|
  consChunk 288 0x7ffffffffffffe5be08a7bc17fffffffffffff94fd5e2ce6800000000000011e2bf66392 <|
  consChunk 288 0x800000000000004740b5f60a80000000000000b1d415be2a8000000000000029795189ea <|
  consChunk 288 0x800000000000001703406d39800000000000001ad383fdce7fffffffffffffd2ef768bd4 <|
  consChunk 288 0x7fffffffffffffd88996774780000000000000102da346257ffffffffffffed7aba0a399 <|
  consChunk 288 0x80000002a2a06cf86339e65380000003011e162e92b7533f8000000000000039cf2e23a2 <|
  consChunk 288 0x8000000047484088e12d2caf800000005fd89983b565a00680000000eac18e0b8ef63285 <|
  consChunk 288 0x8000000002aec76731bacebc8000000018f761c1f91ed7538000000034b7392e0d50cee1 <|
  consChunk 288 0x80000000056e9e7acad5dea2800000000c0ef920054dd6ca80000000103c7183069ca215 <|
  consChunk 288 0x8000000001da348a49cbf2c0800000000330945b77aac06480000000013f926c391cd336 <|
  consChunk 288 0x80000000022b0080737379bc80000000002623417445d7e88000000002907857d32ce76e <|
  consChunk 288 0x8000000000b2e4fd597b0e1b80000000017c1f77e1d41e1d80000000008585d935bbbc8f <|
  consChunk 288 0x800000000018f6b71da8dfbd8000000000ec76f1b4a995268000000000168a968077ee12 <|
  consChunk 288 0x800000000000004c916f811b8000000000132f6f1ea9cc3b8000000000b6fdb94d25a13f <|
  0x80000000000a234613e2c6ac80000000000a41ad79cc2e50800000000000000046a166f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3320` pass. -/
theorem node3320_first : firstCheck 3320 node3320 = true := by
  cega

/-- The fields `13` to `24` of the node `3320` pass. -/
theorem node3320_second : fieldsCheck 13 12 3320 node3320 = true := by
  cega

/-- The stored value of the node `3321`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3321 : ℕ :=
  consChunk 288 0x80000000000006690a38999b800000000000175723e731d17fffffffffffeb61999d5d6c <|
  consChunk 288 0x80000000000004400b3bf6ad7ffffffffffff96c3366677e7ffffffffffffe457666676f <|
  consChunk 288 0x7ffffffffffffd1134b18c1d8000000000000132bad263257fffffffffffffaecb153782 <|
  consChunk 288 0x7fffffffffffffe5f91b21467fffffffffffffb38bd7b4de8000000000000258bcb376cb <|
  consChunk 288 0x7ffffffffffffe5c0757f6bf7fffffffffffff9465301e39800000000000011765d8cd95 <|
  consChunk 288 0x800000000000004344f9487780000000000000b7d7635517800000000000002596d7df53 <|
  consChunk 288 0x8000000000000015105c2c3580000000000000151bc72e467fffffffffffffd23dc1bfd1 <|
  consChunk 288 0x7fffffffffffffd1de2af46a80000000000000124e612ebc7ffffffffffffed9cadce058 <|
  consChunk 288 0x80000002a42b7f9269d2681280000003049c5820ecccb10e800000000000003729b94356 <|
  consChunk 288 0x8000000047837c854aa60afa8000000060748d71e28053b880000000ec683f557e961100 <|
  consChunk 288 0x8000000002aff46fa45c4c5f8000000019285ceabadae7d580000000351295d0cce7120c <|
  consChunk 288 0x80000000057c1f92810aa299800000000c21f7d8c8beaa31800000001044c6b6aa09e0e7 <|
  consChunk 288 0x8000000001ddd09cfd59caeb80000000032e4eb5ac3b1a8d800000000143592491d4619f <|
  consChunk 288 0x80000000022f3f9287be023080000000002624fdd36712098000000002935685e5811033 <|
  consChunk 288 0x8000000000b4515f86fb200f80000000017db06508658ca8800000000085c424503b9660 <|
  consChunk 288 0x800000000018d16e54dc82548000000000ec791486f2138e80000000001675a39e85c8d9 <|
  consChunk 288 0x800000000000004ac3ad54888000000000124dce23c9f9198000000000b850aea72fb7d9 <|
  0x80000000000a28f0a35137c880000000000a471a51a54d0380000000000000004596f8ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3321` pass. -/
theorem node3321_first : firstCheck 3321 node3321 = true := by
  cega

/-- The fields `13` to `24` of the node `3321` pass. -/
theorem node3321_second : fieldsCheck 13 12 3321 node3321 = true := by
  cega

/-- The stored value of the node `3322`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3322 : ℕ :=
  consChunk 288 0x8000000000000675724577f9800000000000174182a4974a7fffffffffffeb6d6681228c <|
  consChunk 288 0x8000000000000448ea4056477ffffffffffff976208953407ffffffffffffe413b92b714 <|
  consChunk 288 0x7ffffffffffffd1aab42e226800000000000012ff102b1a27fffffffffffffa9feb81724 <|
  consChunk 288 0x7fffffffffffffe3a4245be47fffffffffffffae74ff16b7800000000000025f9ee6488b <|
  consChunk 288 0x7ffffffffffffe5c7d6a748b7fffffffffffff93cba48649800000000000011094f00c46 <|
  consChunk 288 0x800000000000003f19ff86d380000000000000bdc255fc7d8000000000000021cb51d2de <|
  consChunk 288 0x800000000000001305cc1a6f800000000000000f9c84f7be7fffffffffffffd186ed5e11 <|
  consChunk 288 0x7fffffffffffffcb329739e380000000000000144a61d0cb7ffffffffffffedc38423fd2 <|
  consChunk 288 0x80000002a5c55fc605976a428000000308244ac70a30062f80000000000000346a02945f <|
  consChunk 288 0x8000000047c08021c3a617ac800000006113bd2175fc36ea80000000ee1787f417e7b949 <|
  consChunk 288 0x8000000002b14c6b6f69e91a80000000195a30309ad1f3bc80000000356f87289309251d <|
  consChunk 288 0x800000000589d178e7e3b62a800000000c353060821b727680000000104daadd41c904c1 <|
  consChunk 288 0x8000000001e17d733296948c80000000032c4520b0e3ac4e800000000147298bb69b091a <|
  consChunk 288 0x8000000002338c27f6d456ef8000000000262d2a8930d02c8000000002961ef897e90fbc <|
  consChunk 288 0x8000000000b5e7298b443a9e80000000017f47446118df9f800000000085fb3ba45602d6 <|
  consChunk 288 0x800000000018b0361afbca2c8000000000ec6b9d358a43f1800000000016654acdf1624a <|
  consChunk 288 0x80000000000000490224756c8000000000116f68dd7d5d748000000000b9a9aa71df22d8 <|
  0x80000000000a2e947e817d8280000000000a4c80814493ef8000000000000000448f218a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3322` pass. -/
theorem node3322_first : firstCheck 3322 node3322 = true := by
  cega

/-- The fields `13` to `24` of the node `3322` pass. -/
theorem node3322_second : fieldsCheck 13 12 3322 node3322 = true := by
  cega

/-- The stored value of the node `3323`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3323 : ℕ :=
  consChunk 288 0x8000000000000681719dc5f3800000000000172aee9d615b7fffffffffffeb79b21e7acb <|
  consChunk 288 0x80000000000004516dec22bf7ffffffffffff98053e99cb37ffffffffffffe3d0df43569 <|
  consChunk 288 0x7ffffffffffffd243e527581800000000000012d265207067fffffffffffffa5128bcc12 <|
  consChunk 288 0x7fffffffffffffe17eeb72e47fffffffffffffa9393c4a5b800000000000026627ed3544 <|
  consChunk 288 0x7ffffffffffffe5d40d5ca0d7fffffffffffff933089a83b8000000000000109bdf77ae9 <|
  consChunk 288 0x800000000000003ac231208680000000000000c393ece16a800000000000001e17fcb393 <|
  consChunk 288 0x8000000000000010e5cc57fa800000000000000a58f5b1e47fffffffffffffd0cb2e4c91 <|
  consChunk 288 0x7fffffffffffffc48a710c02800000000000001620414bf57ffffffffffffedef0e23fe9 <|
  consChunk 288 0x80000002a76e1f5e24efdb14800000030bb5e0694973ab2580000000000000319253a94b <|
  consChunk 288 0x8000000047ff510b2c025ecf8000000061b627c571203fec80000000efcf5db01c09267d <|
  consChunk 288 0x8000000002b2cfc4394f0c1e80000000198cdd23331abf538000000035ce08c71f0d8f38 <|
  consChunk 288 0x800000000597b56d8ebc83fd800000000c489ef7118a5eaf8000000010572290b3fd07c4 <|
  consChunk 288 0x8000000001e53ae221ffb76380000000032a7a104c5c09cc80000000014b0306f59c17b1 <|
  consChunk 288 0x800000000237e5bb08b49b738000000000263b49cc18345c800000000298d114c6437559 <|
  consChunk 288 0x8000000000b7a52d7823d6cb800000000180e3cac6222a128000000000862cbe3932bf5d <|
  consChunk 288 0x8000000000189229c1d7f7028000000000ec4fa47bd8a7898000000000165a20c15a8055 <|
  consChunk 288 0x80000000000000474c792e0480000000001095138ff66e168000000000bb0883c94bb14f <|
  0x80000000000a34322907097b80000000000a51e0916d1b4180000000000000004389ea8e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3323` pass. -/
theorem node3323_first : firstCheck 3323 node3323 = true := by
  cega

/-- The fields `13` to `24` of the node `3323` pass. -/
theorem node3323_second : fieldsCheck 13 12 3323 node3323 = true := by
  cega

/-- The stored value of the node `3324`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3324 : ℕ :=
  consChunk 288 0x800000000000068d0e4a3b2d80000000000017137b043d8f7fffffffffffeb8672b651be <|
  consChunk 288 0x8000000000000459990d2ebe7ffffffffffff98ac62c770c7ffffffffffffe38e9e05757 <|
  consChunk 288 0x7ffffffffffffd2de8af7cc8800000000000012a5caa0d617fffffffffffffa005c54c18 <|
  consChunk 288 0x7fffffffffffffdf8a2325fd7fffffffffffffa3d9a88795800000000000026c58cc4e00 <|
  consChunk 288 0x7ffffffffffffe5e4fd1a1517fffffffffffff9293b2999a8000000000000102e53cfa98 <|
  consChunk 288 0x8000000000000036403a292f80000000000000c94b077eab800000000000001a7e19c0b5 <|
  consChunk 288 0x800000000000000eb287158f800000000000000553ea52797fffffffffffffd00ab66af1 <|
  consChunk 288 0x7fffffffffffffbde950701c8000000000000017ceb147d47ffffffffffffee1f1c76ccc <|
  consChunk 288 0x80000002a925c7970093ee6f800000030f5103acc62642ba800000000000002ea51cb1cb <|
  consChunk 288 0x80000000483ff38e0510bf1c80000000625bcc5b9ed57d6b80000000f18fb50acd933e3e <|
  consChunk 288 0x8000000002b47ec8cee4a9918000000019c065305a2daa2d80000000362e15805841ca5f <|
  consChunk 288 0x8000000005a5cc9401933ec4800000000c5c3fa4a323813580000000106131e1c9ac2ef4 <|
  consChunk 288 0x8000000001e908c0e70945ad800000000328efb73b51c56980000000014ee50af9a50d45 <|
  consChunk 288 0x80000000023c4bad3f91b3908000000000264ed3768177a680000000029b6c508ad72059 <|
  consChunk 288 0x8000000000b98a237bd46ac380000000018285b0347e38a18000000000865a544bc97829 <|
  consChunk 288 0x800000000018766269e462178000000000ec265e26a6d4cd80000000001654b59b47e9b3 <|
  consChunk 288 0x8000000000000045a252a5db80000000000fbfa3c36d550c8000000000bc6cfb53ac36cc <|
  0x80000000000a39ca0da25b5880000000000a573af1d3f7d7800000000000000042875bed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3324` pass. -/
theorem node3324_first : firstCheck 3324 node3324 = true := by
  cega

/-- The fields `13` to `24` of the node `3324` pass. -/
theorem node3324_second : fieldsCheck 13 12 3324 node3324 = true := by
  cega

/-- The stored value of the node `3325`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3325 : ℕ :=
  consChunk 288 0x80000000000006984d43292780000000000016fb3967d3347fffffffffffeb939fcccebd <|
  consChunk 288 0x80000000000004616dbacc1f7ffffffffffff99570f905e07ffffffffffffe34cca00110 <|
  consChunk 288 0x7ffffffffffffd37a5e5b134800000000000012795a45d827fffffffffffff9ad852d449 <|
  consChunk 288 0x7fffffffffffffddc61d59d77fffffffffffff9e57d7dd618000000000000272321ad329 <|
  consChunk 288 0x7ffffffffffffe5fa8c516e17fffffffffffff91f4f6ada080000000000000fc0e93eba9 <|
  consChunk 288 0x8000000000000031970f021080000000000000cee6618e2b8000000000000016fef2c1c6 <|
  consChunk 288 0x800000000000000c6e0e6d8680000000000000008fc517d07fffffffffffffcf45b455a7 <|
  consChunk 288 0x7fffffffffffffb752cebda680000000000000195474d06c7ffffffffffffee537fb3073 <|
  consChunk 288 0x80000002aaec55c7b19ef27d8000000312f594c9fe4c1b48800000000000002ba4f47907 <|
  consChunk 288 0x80000000488269c1f2cc0b99800000006304a8e088b2073b80000000f3587f942a06d093 <|
  consChunk 288 0x8000000002b659a0cf1a81e68000000019f4c956b3fd154f80000000368fa6b6e573e766 <|
  consChunk 288 0x8000000005b417d5a184745d800000000c700df8e027acb780000000106bdc0fc49770b9 <|
  consChunk 288 0x8000000001ece6e8b4197242800000000327a7f3b1ea65bd800000000152cf18a4df928b <|
  consChunk 288 0x800000000240bd3eae0b58f88000000000266734bee1cc8d80000000029df022efea84f3 <|
  consChunk 288 0x8000000000bb94aa4213892b8000000001842caf75be394d80000000008685a916e8457e <|
  consChunk 288 0x8000000000185bf8bea903588000000000ebf1146a190d84800000000016559417c93b8d <|
  consChunk 288 0x8000000000000044035acae680000000000eefee6d8ba0448000000000bdd6b83ee0712d <|
  0x80000000000a3f5c7a53eda380000000000a5c8ff5351a58800000000000000041ad9a26

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3325` pass. -/
theorem node3325_first : firstCheck 3325 node3325 = true := by
  cega

/-- The fields `13` to `24` of the node `3325` pass. -/
theorem node3325_second : fieldsCheck 13 12 3325 node3325 = true := by
  cega

/-- The stored value of the node `3326`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3326 : ℕ :=
  consChunk 288 0x80000000000006a332838a0380000000000016e239c7beda7fffffffffffeba13210d8c8 <|
  consChunk 288 0x8000000000000468ed63a8fe7ffffffffffff9a04ee78db87ffffffffffffe30b45e6d84 <|
  consChunk 288 0x7ffffffffffffd41723094008000000000000124d28f1a767fffffffffffff958acdad66 <|
  consChunk 288 0x7fffffffffffffdc32d1c1297fffffffffffff98b5ce3ca38000000000000277b40c463b <|
  consChunk 288 0x7ffffffffffffe614a42428b7fffffffffffff9154316b2f80000000000000f53d5b77c8 <|
  consChunk 288 0x800000000000002cc9e4c1e980000000000000d46497dcce80000000000000139bd73af5 <|
  consChunk 288 0x800000000000000a1a5cd0da7ffffffffffffffc0e7d7ca57fffffffffffffce7c539a4b <|
  consChunk 288 0x7fffffffffffffb0ca82c7aa800000000000001ab062a1a47ffffffffffffee8c085b88c <|
  consChunk 288 0x80000002acc1ba5525ec0a828000000316a36917a1f43e0c800000000000002894933638 <|
  consChunk 288 0x8000000048c6b3283ccd18668000000063b0b9ce710a1b4880000000f529ab17980d8662 <|
  consChunk 288 0x8000000002b8604781f3c13e800000001a2a09f6189031678000000036f2b406c7950810 <|
  consChunk 288 0x8000000005c297d18a9d3a72800000000c8404eb6e71cbdd800000001077236794835fcd <|
  consChunk 288 0x8000000001f0d534cb19e2a9800000000326a446cd43786a800000000156c0b94022404a <|
  consChunk 288 0x800000000245398a40fc6a4b80000000002683d10e4837398000000002a05bfc9852d5be <|
  consChunk 288 0x8000000000bdc34897430c2e800000000185d885a6375762800000000086b064c74eea17 <|
  consChunk 288 0x800000000018420754525b308000000000ebb124ebd3815a8000000000165d4110e12608 <|
  consChunk 288 0x80000000000000426f3e3b4780000000000e26c5793d422f8000000000bf4546656bee3f <|
  0x80000000000a44e99f0a175480000000000a61dfd003179a800000000000000040ef4e9a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3326` pass. -/
theorem node3326_first : firstCheck 3326 node3326 = true := by
  cega

/-- The fields `13` to `24` of the node `3326` pass. -/
theorem node3326_second : fieldsCheck 13 12 3326 node3326 = true := by
  cega

/-- The stored value of the node `3327`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3327 : ℕ :=
  consChunk 288 0x80000000000006adc146712780000000000016c88ad4d95c7fffffffffffebaf231b1f39 <|
  consChunk 288 0x800000000000047018fd256d7ffffffffffff9ab5b4d54397ffffffffffffe2c9ff1eacd <|
  consChunk 288 0x7ffffffffffffd4b4a5313898000000000000122147c4e967fffffffffffff901e4e562a <|
  consChunk 288 0x7fffffffffffffdacff124e77fffffffffffff92f5e13e2a800000000000027cde925174 <|
  consChunk 288 0x7ffffffffffffe6332f37a2f7fffffffffffff90b142fe9680000000000000ee74960c2b <|
  consChunk 288 0x8000000000000027dc1ecdfd80000000000000d9c434ec46800000000000001056131e1c <|
  consChunk 288 0x8000000000000007b95b458b7ffffffffffffff7d1ae45237fffffffffffffcdaebd5349 <|
  consChunk 288 0x7fffffffffffffaa53fa6a6b800000000000001be16d1a8b7ffffffffffffeec8868b388 <|
  consChunk 288 0x80000002aea5da3155598f2e800000031a5a4d0c1ee8fa1f800000000000002576c8c3e5 <|
  consChunk 288 0x80000000490cccd41850533d80000000645ffa051170ce0380000000f70321cf6536933b <|
  consChunk 288 0x8000000002ba928f1bb214b2800000001a6026c96416afa68000000037573362046a044e <|
  consChunk 288 0x8000000005d14cde4e04ea81800000000c981ee599a532a58000000010830951fa02bc99 <|
  consChunk 288 0x8000000001f4d38233b11a5d800000000325e5d8aaf28ac180000000015ab97b1738ce3d <|
  consChunk 288 0x800000000249bf87f384dbc3800000000026a404065bae9b8000000002a2af4b10588c7e <|
  consChunk 288 0x8000000000c01470b9cce12a80000000018788f1ac5a992a800000000086dc27899e192b <|
  consChunk 288 0x80000000001827ada1774af68000000000eb67ffb6213ac48000000000166c3b1e3ed552 <|
  consChunk 288 0x8000000000000040e5ac2fb280000000000d64f4d0b573dc8000000000c0b815e7ed01d6 <|
  0x80000000000a4a71923f86a580000000000a672a9d077ed6800000000000000040536006

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3327` pass. -/
theorem node3327_first : firstCheck 3327 node3327 = true := by
  cega

/-- The fields `13` to `24` of the node `3327` pass. -/
theorem node3327_second : fieldsCheck 13 12 3327 node3327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
