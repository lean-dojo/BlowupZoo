/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0964
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7808` to `7815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7808` to `7815`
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

* `node7808` to `node7815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7808_first`, `_second` to `node7815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7808 : ℕ :=
  consChunk 288 0x7fffffffffffff9bff2ca71e7fffffffffffff938299578c800000000000006e7f37d03e <|
  consChunk 288 0x7fffffffffffffe6ba777d4d800000000000002dbbb625138000000000000046e331c4c3 <|
  consChunk 288 0x8000000000000004f190e7147ffffffffffffffd96dff657800000000000000a8fb86232 <|
  consChunk 288 0x7ffffffffffffffb050a3c6c8000000000000006d7ac77d67ffffffffffffffb41221258 <|
  consChunk 288 0x80000000000000093efbeb8e80000000000000020bb615297ffffffffffffff6ce97a136 <|
  consChunk 288 0x8000000000000004dcfa1ec07ffffffffffffff8d9d288d480000000000000025dd95be9 <|
  consChunk 288 0x8000000000000001195290e27ffffffffffffffb8afd47038000000000000002b4f47f6d <|
  consChunk 288 0x7fffffffffffffffdfadf0eb800000000000000211b92adc8000000000000001c53497a4 <|
  consChunk 288 0x80000002d590a2958fdc520980000002b3464cfce438d38f7ffffffffffffffd290bb242 <|
  consChunk 288 0x80000001217da7ab30cd075480000001a0dac41fb6d07771800000026d3a3a15dd4ce7ab <|
  consChunk 288 0x800000000d029fc35da379ba800000007500591425f9fc9e80000000c8f9cc2f6c9e46bf <|
  consChunk 288 0x80000000135e040b8ac58a0e8000000027ca37c907b9e1d98000000048c9251f00549ada <|
  consChunk 288 0x80000000030e9496db418d0a800000000a5609ae92e0df1b80000000060a51bba978d049 <|
  consChunk 288 0x80000000073fc0a97dfddda08000000000326294d185da3f8000000008403fd35dc6f780 <|
  consChunk 288 0x800000000394bd0691e8f34480000000044cb5f6072fd049800000000123aec11b213189 <|
  consChunk 288 0x80000000004c2d93c94bc4c480000000051e212bd600aa3e800000000084187c76355e95 <|
  consChunk 288 0x80000000000000001debcc5c80000000003423f4ed33c738800000000323d2fe1e3b0da5 <|
  0x8000000000062eece157905c8000000000062e4dd8648b678000000000000000023d9365

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7808` pass. -/
theorem node7808_first : firstCheck 7808 node7808 = true := by
  cega

/-- The fields `13` to `24` of the node `7808` pass. -/
theorem node7808_second : fieldsCheck 13 12 7808 node7808 = true := by
  cega

/-- The stored value of the node `7809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7809 : ℕ :=
  consChunk 288 0x7fffffffffffff99e4012f757fffffffffffff917575917880000000000000705bdf2a2d <|
  consChunk 288 0x7fffffffffffffe51ea72c90800000000000002f920bfca28000000000000048ddbe80d6 <|
  consChunk 288 0x8000000000000005c0ea916c7ffffffffffffffd30d0a4ac800000000000000bbfc2423c <|
  consChunk 288 0x7ffffffffffffffaebe5a974800000000000000718f3a5a07ffffffffffffffacaa39f29 <|
  consChunk 288 0x800000000000000975eebf4180000000000000024dd6b3b47ffffffffffffff69ebbe8b9 <|
  consChunk 288 0x800000000000000502f870657ffffffffffffff891c369548000000000000002575d3325 <|
  consChunk 288 0x800000000000000117f386857ffffffffffffffb3cf5ef648000000000000002e07c0e03 <|
  consChunk 288 0x80000000000000000c1e231c800000000000000207d635908000000000000002129dc121 <|
  consChunk 288 0x80000002ce01cf4bcefac0e380000002abcb7b05458561f47ffffffffffffffd2a07b43a <|
  consChunk 288 0x800000011f580970db3c6f63800000019d3f7f4025fef3e18000000267365735e9e744cb <|
  consChunk 288 0x800000000cf66029424c09f780000000747d8be13ff71d8b80000000c7c67ddd7b84ba5a <|
  consChunk 288 0x800000001350a2ae53ab3fa88000000027b428e75c0d2623800000004892cdc074fc1ae4 <|
  consChunk 288 0x800000000304abb308cf5662800000000a4a6fc57196e40a800000000605d41f7ce40578 <|
  consChunk 288 0x80000000072a490255a8bf0d800000000031cb119b8e10138000000008306596cd189580 <|
  consChunk 288 0x80000000038a38234d06416680000000043edc810fcf5ce98000000001225deb86a773b6 <|
  consChunk 288 0x80000000004be5f70318a8dc8000000005123a0defc6b33b8000000000834be49dde061f <|
  consChunk 288 0x80000000000000001dd344e78000000000345f96656116e3800000000321a18e3525d306 <|
  0x80000000000624d2f13f2d448000000000062433b93548e78000000000000000023b8655

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7809` pass. -/
theorem node7809_first : firstCheck 7809 node7809 = true := by
  cega

/-- The fields `13` to `24` of the node `7809` pass. -/
theorem node7809_second : fieldsCheck 13 12 7809 node7809 = true := by
  cega

/-- The stored value of the node `7810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7810 : ℕ :=
  consChunk 288 0x7fffffffffffff97d4bd32ac7fffffffffffff8f7516221d80000000000000722c195f2c <|
  consChunk 288 0x7fffffffffffffe386f9b49a800000000000003161b3d1a5800000000000004acf0a20f9 <|
  consChunk 288 0x80000000000000068fc200087ffffffffffffffccb34a258800000000000000cee010e28 <|
  consChunk 288 0x7ffffffffffffffad38101da8000000000000007596871307ffffffffffffffa5471c4a3 <|
  consChunk 288 0x8000000000000009aaad3e3a80000000000000028f68dd927ffffffffffffff6709c220c <|
  consChunk 288 0x8000000000000005277402c77ffffffffffffff84b93398180000000000000025059dc88 <|
  consChunk 288 0x800000000000000116862cf87ffffffffffffffaf04ec8f780000000000000030b48dd40 <|
  consChunk 288 0x800000000000000039566ddb8000000000000001fd782f4880000000000000025fc3a713 <|
  consChunk 288 0x80000002c67545bb03d1874a80000002a454ac8ad303466b7ffffffffffffffd2bbed011 <|
  consChunk 288 0x800000011d2edb522371c1e88000000199a171444a46b098800000026131b53f6fd647d2 <|
  consChunk 288 0x800000000ce9dd3988fb93708000000073f86703dc05568880000000c68fb665d2121189 <|
  consChunk 288 0x8000000013434fc0a87ac25b80000000279dc691e20f5db580000000485b38164cc7a01d <|
  consChunk 288 0x8000000002fad0c928c8b433800000000a3efc1d5262a42580000000060162536dde9c0f <|
  consChunk 288 0x800000000714f60aab57146180000000003135517b02721e800000000820b75070b39b9c <|
  consChunk 288 0x80000000037fc0c2ab173de8800000000430f61e394c287b8000000001211d9f6a38280d <|
  consChunk 288 0x80000000004b9947244373b98000000005060ccbca5022b58000000000827a70d466fadd <|
  consChunk 288 0x80000000000000001dba727480000000003493732a50980580000000031f1e7547142239 <|
  0x8000000000061ab20ae51ed88000000000061a12a53d6965800000000000000002397584

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7810` pass. -/
theorem node7810_first : firstCheck 7810 node7810 = true := by
  cega

/-- The fields `13` to `24` of the node `7810` pass. -/
theorem node7810_second : fieldsCheck 13 12 7810 node7810 = true := by
  cega

/-- The stored value of the node `7811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7811 : ℕ :=
  consChunk 288 0x7fffffffffffff95d143a9207fffffffffffff8d815590178000000000000073f00e9b8b <|
  consChunk 288 0x7fffffffffffffe1f36a6a1080000000000000332ab57c22800000000000004cb725198f <|
  consChunk 288 0x80000000000000075e27f0337ffffffffffffffc66089da1800000000000000e1a7c3ddb <|
  consChunk 288 0x7ffffffffffffffabbc8c01f80000000000000079926aabd7ffffffffffffff9de72acdd <|
  consChunk 288 0x8000000000000009dd4a3b078000000000000002d06ac59a7ffffffffffffff6441e2f0e <|
  consChunk 288 0x80000000000000054a7188c97ffffffffffffff8073c521a800000000000000248d5d05d <|
  consChunk 288 0x8000000000000001150c630e7ffffffffffffffaa50d54fb800000000000000335591c83 <|
  consChunk 288 0x800000000000000067500f448000000000000001f2a2650d8000000000000002ac9aad91 <|
  consChunk 288 0x80000002beeb0fc108286f04800000029ce1e90058aad44d7ffffffffffffffd2e3192ec <|
  consChunk 288 0x800000011b021bbe79be76aa8000000196009e0f698001cf800000025b2c5d4bfdc317ee <|
  consChunk 288 0x800000000cdd1567ba2e18fb800000007370dfb2ce8fd3ba80000000c5556e66cb799ee8 <|
  consChunk 288 0x800000001336071e3c0d48ca8000000027870803013eee5480000000482257e609638d2a <|
  consChunk 288 0x8000000002f103faa3617c44800000000a33acac07015a058000000005fcfb16000c5ff9 <|
  consChunk 288 0x8000000006ffc7fad505dad8800000000030a15346c9baba800000000811336d9df49a82 <|
  consChunk 288 0x800000000375584de28064b3800000000423041e467fbcbc80000000011fed26c9148888 <|
  consChunk 288 0x80000000004b47e8cbd4a8c08000000004f99c3d80ea372e800000000081a43535451375 <|
  consChunk 288 0x80000000000000001da15492800000000034bfac7351c97380000000031c496f47c997eb <|
  0x800000000006108a511a54b38000000000060feabf52d576800000000000000002376100

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7811` pass. -/
theorem node7811_first : firstCheck 7811 node7811 = true := by
  cega

/-- The fields `13` to `24` of the node `7811` pass. -/
theorem node7811_second : fieldsCheck 13 12 7811 node7811 = true := by
  cega

/-- The stored value of the node `7812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7812 : ℕ :=
  consChunk 288 0x7fffffffffffff93d944a5d07fffffffffffff8b99d8db388000000000000075a81a9325 <|
  consChunk 288 0x7fffffffffffffe063d277938000000000000034ed3f207a800000000000004e964b618e <|
  consChunk 288 0x80000000000000082c4638737ffffffffffffffc013f6757800000000000000f4557bb78 <|
  consChunk 288 0x7ffffffffffffffaa49f19ad8000000000000007d85abca57ffffffffffffff968775f6a <|
  consChunk 288 0x800000000000000a0de547b7800000000000000310dcfee47ffffffffffffff61919be92 <|
  consChunk 288 0x80000000000000056bfde7ed7ffffffffffffff7c4b0083b800000000000000240dae4d8 <|
  consChunk 288 0x80000000000000011385bad47ffffffffffffffa5b2e137480000000000000035eadea6a <|
  consChunk 288 0x800000000000000096087be28000000000000001e755b0658000000000000002f91de5bc <|
  consChunk 288 0x80000002b76312c494be9b0b8000000295731613522cc9da7ffffffffffffffd31625026 <|
  consChunk 288 0x8000000118d1b791b639006580000001925cf23340ef0025800000025526380c1b0cd4da <|
  consChunk 288 0x800000000cd00634e120ce708000000072e6e2f7a1ac30d380000000c4179142220bb6ae <|
  consChunk 288 0x800000001328c39f354f836480000000276fe1e12adc34048000000047e81bccb576d8a5 <|
  consChunk 288 0x8000000002e745345a9176c7800000000a287f11386b8ca38000000005f89d003b944454 <|
  consChunk 288 0x8000000006eabe5e0246e1b98000000000300f42574be966800000000801d80205a385cf <|
  consChunk 288 0x80000000036affa997e5bdab80000000041507989559cd0a80000000011ecbd94cb71733 <|
  consChunk 288 0x80000000004af225900ab1618000000004ecead68bfabc0b800000000080c944f864d5c7 <|
  consChunk 288 0x80000000000000001d87ead3800000000034e44c1a65ab9880000000031922271a7cb8dc <|
  0x800000000006065be8045d3180000000000605bc2ba0044d8000000000000000023548d7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7812` pass. -/
theorem node7812_first : firstCheck 7812 node7812 = true := by
  cega

/-- The fields `13` to `24` of the node `7812` pass. -/
theorem node7812_second : fieldsCheck 13 12 7812 node7812 = true := by
  cega

/-- The stored value of the node `7813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7813 : ℕ :=
  consChunk 288 0x7fffffffffffff91ec53ea247fffffffffffff89be272f61800000000000007754b5bde6 <|
  consChunk 288 0x7fffffffffffffded7f871618000000000000036a993f55c80000000000000506cd10af5 <|
  consChunk 288 0x8000000000000008fa53efaf7ffffffffffffffb9cc68b4d80000000000000106ec6b214 <|
  consChunk 288 0x7ffffffffffffffa8de0d55080000000000000081739cbcf7ffffffffffffff8f245d138 <|
  consChunk 288 0x800000000000000a3ca4fb97800000000000000350c18d3d7ffffffffffffff5ef5ede5d <|
  consChunk 288 0x80000000000000058c2a92267ffffffffffffff783da8e8280000000000000023874b2fb <|
  consChunk 288 0x800000000000000111f0a75c7ffffffffffffffa12a871868000000000000003874a33a6 <|
  consChunk 288 0x8000000000000000c57f4fd98000000000000001db91cd8f8000000000000003454c16b9 <|
  consChunk 288 0x80000002afdd2148ac9e3031800000028e0807d19c713bee7ffffffffffffffd3554087a <|
  consChunk 288 0x80000001169d92d407e3ccb4800000018eb64e74c7c0a13f800000024f1f1d98df2d74be <|
  consChunk 288 0x800000000cc2acabf82f199c80000000725a59e57334b5f880000000c2d603c622c43ae7 <|
  consChunk 288 0x80000000131b7fd8c9aa7c2480000000275847cc6f88ba748000000047ac7007c147232f <|
  consChunk 288 0x8000000002dd94416ccf5b60800000000a1d71054dd943cb8000000005f446be9e28d061 <|
  consChunk 288 0x8000000006d5d869a464828880000000002f7f6c5e62c35a8000000007f2a32daba7379b <|
  consChunk 288 0x800000000360b77c7173cd3e800000000407017f80a7216c80000000011db93604785365 <|
  consChunk 288 0x80000000004a98347dd349538000000004dffadd9b77b80180000000007fe9b40969a171 <|
  consChunk 288 0x80000000000000001d6e34cd800000000035014c606e385d800000000315a853284a1af6 <|
  0x800000000005fc26f52253e2800000000005fb870fa8ea88800000000000000002332d15

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7813` pass. -/
theorem node7813_first : firstCheck 7813 node7813 = true := by
  cega

/-- The fields `13` to `24` of the node `7813` pass. -/
theorem node7813_second : fieldsCheck 13 12 7813 node7813 = true := by
  cega

/-- The stored value of the node `7814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7814 : ℕ :=
  consChunk 288 0x7fffffffffffff900a055f797fffffffffffff87edc7d0178000000000000078f65890eb <|
  consChunk 288 0x7fffffffffffffdd4fa3df7e80000000000000385ff69cc780000000000000523b09d49c <|
  consChunk 288 0x8000000000000009c886a1b77ffffffffffffffb388c1100800000000000001196fb09f2 <|
  consChunk 288 0x7ffffffffffffffa776b4da2800000000000000855f7ece27ffffffffffffff87ba56eab <|
  consChunk 288 0x800000000000000a69afd39f8000000000000003901aa7f47ffffffffffffff5c6be23dc <|
  consChunk 288 0x8000000000000005ab09059b7ffffffffffffff744a7d51a80000000000000022faea7f1 <|
  consChunk 288 0x8000000000000001104be37d7ffffffffffffff9cb73b0d98000000000000003af313503 <|
  consChunk 288 0x8000000000000000f5b3ab3c8000000000000001cf56f78a80000000000000039123fbc2 <|
  consChunk 288 0x80000002a85910a204cbd7a58000000286a094a7f35225ab7ffffffffffffffd3a091822 <|
  consChunk 288 0x800000011465937c23eff39c800000018b0c95f33e4d8956800000024916e8ed4ea1c712 <|
  consChunk 288 0x800000000cb505faba2851688000000071cb2ec30cd61e8280000000c190ac5fee7f9127 <|
  consChunk 288 0x80000000130e36eb70c196868000000027402e28eac4406e80000000476f41d0761420f7 <|
  consChunk 288 0x8000000002d3f0e5466c844b800000000a1280c12c2c2b458000000005eff7451f5d5d6b <|
  consChunk 288 0x8000000006c115634aff639c80000000002ef22fa94558788000000007e3937cf3660624 <|
  consChunk 288 0x800000000356807b8431eb488000000003f8f2bcf3edc65680000000011cb4f00b790035 <|
  consChunk 288 0x80000000004a3a4608f5b4fb8000000004d2ceb24517cde580000000007f0596e96785da <|
  consChunk 288 0x80000000000000001d54322080000000003516a4e143460a800000000311dbda6c738a16 <|
  0x800000000005f1eba5ecae2a800000000005f14b98eac728800000000000000002310dc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7814` pass. -/
theorem node7814_first : firstCheck 7814 node7814 = true := by
  cega

/-- The fields `13` to `24` of the node `7814` pass. -/
theorem node7814_second : fieldsCheck 13 12 7814 node7814 = true := by
  cega

/-- The stored value of the node `7815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7815 : ℕ :=
  consChunk 288 0x7fffffffffffff8e320933c27fffffffffffff86285fa932800000000000007a8d5f0777 <|
  consChunk 288 0x7fffffffffffffdbcab07173800000000000003a1093d3a98000000000000054013114df <|
  consChunk 288 0x800000000000000a9703d2a47ffffffffffffffad484202c8000000000000012be1534f3 <|
  consChunk 288 0x7ffffffffffffffa61224d8e800000000000000894be95067ffffffffffffff8046b5e38 <|
  consChunk 288 0x800000000000000a95253e1d8000000000000003cee974957ffffffffffffff59f10a14e <|
  consChunk 288 0x8000000000000005c8a6706c7ffffffffffffff707085630800000000000000226922fc2 <|
  consChunk 288 0x80000000000000010e97c1337ffffffffffffff9858bb2558000000000000003d664f483 <|
  consChunk 288 0x800000000000000126a18fb28000000000000001c2a76d9c8000000000000003dca08cdc <|
  consChunk 288 0x80000002a0d6ce15fde913b7800000027f3ca8e0836ccbbf7ffffffffffffffd3f81f77c <|
  consChunk 288 0x800000011229abdd01424cae80000001875fbbdd5881607d80000002430d8acb06146392 <|
  consChunk 288 0x800000000ca71005f1baeff2800000007139520aed4b5a7480000000c0477b0fc287b85f <|
  consChunk 288 0x800000001300e53368fe20a78000000027278bc515da2d1b80000000473082922ba02b18 <|
  consChunk 288 0x8000000002ca5af750a14a71800000000a07ad48e3cb70578000000005ebadf37edcc845 <|
  consChunk 288 0x8000000006ac74febdaeddab80000000002e67e59440e9ea8000000007d4a82e0ca49cab <|
  consChunk 288 0x80000000034c5bab1292c03d8000000003eadc50ecce3ae080000000011bbeeaf860c7b4 <|
  consChunk 288 0x800000000049d890362379f68000000004c569108ad0366c80000000007e1d00823aab6c <|
  consChunk 288 0x80000000000000001d39e2748000000000352459802219c680000000030dbcf9d357dff1 <|
  0x800000000005e7aa29107d8b800000000005e709f61765e58000000000000000022eeafe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7815` pass. -/
theorem node7815_first : firstCheck 7815 node7815 = true := by
  cega

/-- The fields `13` to `24` of the node `7815` pass. -/
theorem node7815_second : fieldsCheck 13 12 7815 node7815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
