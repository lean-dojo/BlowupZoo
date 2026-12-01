/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0569
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4648` to `4655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4648` to `4655`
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

* `node4648` to `node4655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4648_first`, `_second` to `node4655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4648 : ℕ :=
  consChunk 288 0x7ffffffffffff96fde93627b7ffffffffffff1950e0c6cba80000000000010d349cc393a <|
  consChunk 288 0x7ffffffffffffc51e0d0026980000000000002d200c0d2bd8000000000000237b264b5df <|
  consChunk 288 0x80000000000000d8c1d7d29f7fffffffffffff8289e0726580000000000001ddc5b94541 <|
  consChunk 288 0x7fffffffffffffb8ef41429c800000000000015dabaa06f67ffffffffffffe7d20b96b0d <|
  consChunk 288 0x8000000000000032cbee10f380000000000000972f5145797fffffffffffff8f22014938 <|
  consChunk 288 0x800000000000006c295b4f3c7fffffffffffff5036467954800000000000003f9ad65ad0 <|
  consChunk 288 0x800000000000001d4c9b00cd7fffffffffffff8627fdd80280000000000000b338ea049c <|
  consChunk 288 0x8000000000000051f318d7267ffffffffffffff34e6fd8827fffffffffffffe7a5399bde <|
  consChunk 288 0x800000033db6c434330c6c4780000002a5fe6c441530baad800000000000000b1e73bfaa <|
  consChunk 288 0x800000008dcedd86da7cb0f7800000011014bad8c18c624e800000026543846199db0a73 <|
  consChunk 288 0x8000000006824f5eca96d985800000004678f2a2edde8da1800000007125eb33d32e6c53 <|
  consChunk 288 0x800000000df914dd5ec1c39980000000175e571388ad151180000000242f0a3b6fe2b303 <|
  consChunk 288 0x80000000045a0a05373e59168000000006fcd2995ab103548000000004b789f06c513eda <|
  consChunk 288 0x800000000436370e25684479800000000024c217db6623a280000000051575e1aacfdd59 <|
  consChunk 288 0x80000000028dcdca80b26d61800000000247deba8e268b15800000000126b0cb872c4269 <|
  consChunk 288 0x80000000001cce3db780bbc4800000000240b5791647e82f80000000003dbbda1e7fc141 <|
  consChunk 288 0x8000000000000012dc98b800800000000005cfd47f33f2248000000000f786c91b2bc99f <|
  0x80000000000c12a80ae4df3c80000000000c201f62eca363800000000000000023f4ffcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4648` pass. -/
theorem node4648_first : firstCheck 4648 node4648 = true := by
  cega

/-- The fields `13` to `24` of the node `4648` pass. -/
theorem node4648_second : fieldsCheck 13 12 4648 node4648 = true := by
  cega

/-- The stored value of the node `4649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4649 : ℕ :=
  consChunk 288 0x7ffffffffffff97629864f307ffffffffffff179b70d0fad80000000000010fc7472b2b5 <|
  consChunk 288 0x7ffffffffffffc4efcaa9d0d80000000000002d3bc962975800000000000022e29bbc90d <|
  consChunk 288 0x80000000000000d6d1ba66627fffffffffffff842adf1b4680000000000001d82d7da043 <|
  consChunk 288 0x7fffffffffffffbc8a9ab565800000000000015d1a438cd77ffffffffffffe7946d761ac <|
  consChunk 288 0x8000000000000033650367338000000000000096cf095f6f7fffffffffffff91c19debe7 <|
  consChunk 288 0x800000000000006cce05cc867fffffffffffff4dc00614258000000000000041fe6ffb2b <|
  consChunk 288 0x800000000000001d449c82617fffffffffffff89222338a180000000000000b3fa736e8b <|
  consChunk 288 0x80000000000000557f78e6297ffffffffffffff1d41c896c7fffffffffffffe55b3ffc44 <|
  consChunk 288 0x80000003412713a463b983af80000002a615c9342e904f90800000000000000b9301de9b <|
  consChunk 288 0x800000008e426814684fb67a800000011086c89928b7ad8a8000000267499cde0137136d <|
  consChunk 288 0x80000000068337083d25cded80000000469a6ef3e105352b8000000071a8331c7abb0fb6 <|
  consChunk 288 0x800000000e04443f6fcf590c80000000178522ffb783ced080000000243bdf511fca1c73 <|
  consChunk 288 0x80000000045dbba55cce01c18000000006faa74869e427e28000000004b7bbbac1ce3c67 <|
  consChunk 288 0x80000000043dd81edfb5905580000000002453fa134e96e38000000005199acd24e38dec <|
  consChunk 288 0x80000000028c16cfd35462f880000000024a4f6d46a9910f800000000129dc3e1bc547e6 <|
  consChunk 288 0x80000000001c389e5f59596780000000023fd394dd8d737980000000003ee3005cdc0964 <|
  consChunk 288 0x80000000000000133f8b03b78000000000060d5f838007c18000000000fa9e30c702180f <|
  0x80000000000c22e356cfaec680000000000c307fbaa3f16980000000000000002468e0cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4649` pass. -/
theorem node4649_first : firstCheck 4649 node4649 = true := by
  cega

/-- The fields `13` to `24` of the node `4649` pass. -/
theorem node4649_second : fieldsCheck 13 12 4649 node4649 = true := by
  cega

/-- The stored value of the node `4650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4650 : ℕ :=
  consChunk 288 0x7ffffffffffff97ce090dfe77ffffffffffff15e4cb9064a8000000000001125b63b3c61 <|
  consChunk 288 0x7ffffffffffffc4c38316d7380000000000002d568a25979800000000000022458807b8f <|
  consChunk 288 0x80000000000000d4de6591af7fffffffffffff85d516671b80000000000001d25f028026 <|
  consChunk 288 0x7fffffffffffffc040e22a1f800000000000015c64ba79487ffffffffffffe756c7ebce2 <|
  consChunk 288 0x80000000000000340fc7bcb6800000000000009663d65c347fffffffffffff946321ffab <|
  consChunk 288 0x800000000000006d5bb1c3e37fffffffffffff4b4bb581fa80000000000000446c0d2aab <|
  consChunk 288 0x800000000000001d2fe4245a7fffffffffffff8c3aaee33380000000000000b4b5c616be <|
  consChunk 288 0x80000000000000591845a1e57ffffffffffffff04764b2ce7fffffffffffffe31f5c5353 <|
  consChunk 288 0x8000000344a5a249fa29d59a80000002a639634dc6387881800000000000000bfd904c1d <|
  consChunk 288 0x800000008eb76b4ad1d8e2448000000110f8c08451b56f86800000026951031b23a2c664 <|
  consChunk 288 0x8000000006841d1ca5d6b2a28000000046bb93976172707080000000722b0903bcdf6a72 <|
  consChunk 288 0x800000000e0f297a8a2b0aaa8000000017ac61c13acd8ba48000000024492250b3ec6821 <|
  consChunk 288 0x8000000004616cb0b7891b968000000006f88c55c8bbfac28000000004b7d53d8d41c5e1 <|
  consChunk 288 0x80000000044589fb3dfece2b800000000023e9c9f8854b3280000000051dfccd00f9c55b <|
  consChunk 288 0x80000000028a42449a2729f880000000024cc6fbbce8870180000000012cee8fca2f10ff <|
  consChunk 288 0x80000000001b9e284e600ba180000000023f02702a041a8e800000000040097ff77427fe <|
  consChunk 288 0x8000000000000013a4b843db8000000000064dbc434b77d08000000000fdd5bbcb59b834 <|
  0x80000000000c332870f3325880000000000c40ea2e8a37e7800000000000000024ddd661

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4650` pass. -/
theorem node4650_first : firstCheck 4650 node4650 = true := by
  cega

/-- The fields `13` to `24` of the node `4650` pass. -/
theorem node4650_second : fieldsCheck 13 12 4650 node4650 = true := by
  cega

/-- The stored value of the node `4651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4651 : ℕ :=
  consChunk 288 0x7ffffffffffff984021c82187ffffffffffff142ca421d74800000000000114f11b03cf8 <|
  consChunk 288 0x7ffffffffffffc4992363f4480000000000002d706e4a36c800000000000021a4029ae28 <|
  consChunk 288 0x80000000000000d2e96e244e7fffffffffffff8787e19a0f80000000000001cc5af5d8e1 <|
  consChunk 288 0x7fffffffffffffc411c6ff7c800000000000015b8b1a94897ffffffffffffe7190fc087d <|
  consChunk 288 0x8000000000000034cd035bff8000000000000095edacf0747fffffffffffff97052f85f3 <|
  consChunk 288 0x800000000000006dd1c939657fffffffffffff48d979d4cc8000000000000046e398f6df <|
  consChunk 288 0x800000000000001d0d9544bb7fffffffffffff8f71058c6480000000000000b56acf38db <|
  consChunk 288 0x800000000000005cbcd9e7ff7fffffffffffffeea82980c17fffffffffffffe0f2a08757 <|
  consChunk 288 0x8000000348328c082f3f92b380000002a66949aa64e3671b800000000000000c5d4eb454 <|
  consChunk 288 0x800000008f2def04443ba03580000001116aa942ce1386fc800000026b59b5eef5a9da65 <|
  consChunk 288 0x8000000006850226920d823b8000000046dc63c6f2f0fac88000000072ae6e416c31eda0 <|
  consChunk 288 0x800000000e19c4e274b4d00a8000000017d4129ca1b69cf0800000002456d78c65b5134a <|
  consChunk 288 0x8000000004651cf2dd56a94d8000000006f6836c847acd828000000004b7d78a07c13983 <|
  consChunk 288 0x80000000044d4b51ad670a2a80000000002383b9143649308000000005229d42c748f3b0 <|
  consChunk 288 0x80000000028852492b3bd51780000000024f45675ac2173d80000000012fe679e26e0752 <|
  consChunk 288 0x80000000001aff912f28b2ca80000000023e42b5507390478000000000412e8178225191 <|
  consChunk 288 0x80000000000000140c2ef4578000000000069068ec9eb0228000000001012c9282491693 <|
  0x80000000000c437763fba2ce80000000000c515ec8c0bf3e80000000000000002553e147

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4651` pass. -/
theorem node4651_first : firstCheck 4651 node4651 = true := by
  cega

/-- The fields `13` to `24` of the node `4651` pass. -/
theorem node4651_second : fieldsCheck 13 12 4651 node4651 = true := by
  cega

/-- The stored value of the node `4652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4652 : ℕ :=
  consChunk 288 0x7ffffffffffff98b8cb53a3a7ffffffffffff1272add38a080000000000011788938e60c <|
  consChunk 288 0x7ffffffffffffc4709afc8e180000000000002d8993cfb9b800000000000020fe209e332 <|
  consChunk 288 0x80000000000000d0f44b75a07fffffffffffff8942a554e380000000000001c621e11b1f <|
  consChunk 288 0x7fffffffffffffc7fd07cba7800000000000015a8d552da67ffffffffffffe6db3bd4a77 <|
  consChunk 288 0x80000000000000359d693c2080000000000000956c853e057fffffffffffff99a6793f9d <|
  consChunk 288 0x800000000000006e2fa472c17fffffffffffff466983f401800000000000004964efd609 <|
  consChunk 288 0x800000000000001cdcd9d9907fffffffffffff92c490854880000000000000b6197deccf <|
  consChunk 288 0x80000000000000606c8630ad7fffffffffffffecf65cdd497fffffffffffffded618a369 <|
  consChunk 288 0x800000034bcddfa9a79f4c9f80000002a6a57a5b79867564800000000000000cb1605cc1 <|
  consChunk 288 0x800000008fa5f953ee27d9368000000111dc8839c94bcbad800000026d63af67baf9f60d <|
  consChunk 288 0x800000000685e6a05825359c8000000046fce1c94591479280000000733261df92db593d <|
  consChunk 288 0x800000000e241660d21a96d98000000017fc341aadec887f80000000246502ffe41dccca <|
  consChunk 288 0x800000000468cc38c1d38dba8000000006f48e1582f918078000000004b7c3a428ce8733 <|
  consChunk 288 0x8000000004551aaec872a5cd80000000002321ecc6753db18000000005277d8074166485 <|
  consChunk 288 0x80000000028648e75d1e788e800000000251cab0fd8925ab800000000132c2b3da9f8846 <|
  consChunk 288 0x80000000001a5d93d0b6188580000000023d95175d6e45c9800000000042512bff9c9560 <|
  consChunk 288 0x800000000000001475fdfa74800000000006d4df2c39fb79800000000104a1ba75ce775d <|
  0x80000000000c53d03c48012780000000000c61dd950cdfb7800000000000000025cb0229

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4652` pass. -/
theorem node4652_first : firstCheck 4652 node4652 = true := by
  cega

/-- The fields `13` to `24` of the node `4652` pass. -/
theorem node4652_second : fieldsCheck 13 12 4652 node4652 = true := by
  cega

/-- The stored value of the node `4653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4653 : ℕ :=
  consChunk 288 0x7ffffffffffff9937f36595e7ffffffffffff10b69ed144480000000000011a21eedf8cc <|
  consChunk 288 0x7ffffffffffffc449dde371680000000000002da2145d66780000000000002053f271848 <|
  consChunk 288 0x80000000000000cf00384e027fffffffffffff8b04db53ae80000000000001bfb40878d0 <|
  consChunk 288 0x7fffffffffffffcc0280907680000000000001596b2a666a7ffffffffffffe69d46dab05 <|
  consChunk 288 0x800000000000003681866e418000000000000094e05c55e87fffffffffffff9c45d5c493 <|
  consChunk 288 0x800000000000006e747d25717fffffffffffff43fc195e23800000000000004befd74542 <|
  consChunk 288 0x800000000000001c9ce9e2187fffffffffffff9634c8b0af80000000000000b6c1c47f21 <|
  consChunk 288 0x8000000000000064268e43b77fffffffffffffeb3208fd1b7fffffffffffffdccac4e63d <|
  consChunk 288 0x800000034f7799d22f6d91ff80000002a6eddeee9ecbc566800000000000000cf8d64dd3 <|
  consChunk 288 0x80000000901f8ce12ef6592980000001124e5f0586ff8e9e800000026f6ee06448597d20 <|
  consChunk 288 0x800000000686cadefcba5b6d80000000471d0e233f6e884d8000000073b6df49dd285785 <|
  consChunk 288 0x800000000e2e1d3e47e9459d800000001824c39d1d741612800000002473a7c8b7f7a613 <|
  consChunk 288 0x80000000046c7a4bf911eab68000000006f2ad9f027027c68000000004b79a7065466aa7 <|
  consChunk 288 0x80000000045cf66c955de6f8800000000022c47e7e65ece680000000052c9eabb62a0e42 <|
  consChunk 288 0x80000000028428080ed9b55980000000025456d48e917abe80000000013581e9b075544c <|
  consChunk 288 0x800000000019b8f01336962d80000000023cfa49cd87d36980000000004370a85aab9c9d <|
  consChunk 288 0x8000000000000014e234a8268000000000071a9453e7d359800000000108341150b41644 <|
  0x80000000000c6433074b3cfc80000000000c7266a038927680000000000000002643399d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4653` pass. -/
theorem node4653_first : firstCheck 4653 node4653 = true := by
  cega

/-- The fields `13` to `24` of the node `4653` pass. -/
theorem node4653_second : fieldsCheck 13 12 4653 node4653 = true := by
  cega

/-- The stored value of the node `4654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4654 : ℕ :=
  consChunk 288 0x7ffffffffffff99bd8e04d8b7ffffffffffff0ef8316a0df80000000000011cbd4850bd1 <|
  consChunk 288 0x7ffffffffffffc424e5d627e80000000000002dba04146b980000000000001fa5826ffe2 <|
  consChunk 288 0x80000000000000cd0e2350377fffffffffffff8cce182f3380000000000001b9115a84e3 <|
  consChunk 288 0x7fffffffffffffd02231b8618000000000000158241d8d637ffffffffffffe65f30350d8 <|
  consChunk 288 0x800000000000003779b99ed6800000000000009449352d777fffffffffffff9ee249093a <|
  consChunk 288 0x800000000000006e9f67f2367fffffffffffff41919892f9800000000000004e83f96c8f <|
  consChunk 288 0x800000000000001c4d0f49487fffffffffffff99c13bec3580000000000000b76399455c <|
  consChunk 288 0x8000000000000067ea2834257fffffffffffffe95b5469e17fffffffffffffdad1969d3a <|
  consChunk 288 0x80000003532fa4096f82726780000002a7424d62ab86499b800000000000000d32ac4dfc <|
  consChunk 288 0x80000000909aa80505129c178000000112c029d0e4e7395480000002717b2e3d44decd03 <|
  consChunk 288 0x800000000687af05aff3a17d80000000473ce72f9cf8f76180000000743bddc80745ab80 <|
  consChunk 288 0x800000000e37d814565d8b0180000000184dbd2e7172ef84800000002482c7cfbf0e90b3 <|
  consChunk 288 0x80000000047026ef2bda56d08000000006f0e3112434ec4d8000000004b75ca922cb0ba9 <|
  consChunk 288 0x800000000464dcab313dfae68000000000226b7d4c6e517c80000000053201a77e5964e2 <|
  consChunk 288 0x800000000281f170716c089d800000000256e9c58e6771e280000000013822b911702049 <|
  consChunk 288 0x800000000019126a8ef0a71780000000023c72f91fd5bfb48000000000448c23d0fa312b <|
  consChunk 288 0x800000000000001550e2bf7a80000000000760f9832ec31980000000010be24a0ebe9717 <|
  0x80000000000c749fd2db9a9b80000000000c82f9f7613d72800000000000000026bc8826

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4654` pass. -/
theorem node4654_first : firstCheck 4654 node4654 = true := by
  cega

/-- The fields `13` to `24` of the node `4654` pass. -/
theorem node4654_second : fieldsCheck 13 12 4654 node4654 = true := by
  cega

/-- The stored value of the node `4655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4655 : ℕ :=
  consChunk 288 0x7ffffffffffff9a499515ef37ffffffffffff0d37238d51080000000000011f5ab58366c <|
  consChunk 288 0x7ffffffffffffc401b1fbeb980000000000002dd171eaa7780000000000001ef2d551884 <|
  consChunk 288 0x80000000000000cb1eb3182a7fffffffffffff8e9e0989d380000000000001b2397494e8 <|
  consChunk 288 0x7fffffffffffffd45c3dfab68000000000000156b77796d07ffffffffffffe620fbbc91a <|
  consChunk 288 0x80000000000000388634df558000000000000093a718d84d7fffffffffffffa17b01c4c6 <|
  consChunk 288 0x800000000000006eaf55e1137fffffffffffff3f2a77f5a9800000000000005120e5dd42 <|
  consChunk 288 0x800000000000001beca541f27fffffffffffff9d698b71b380000000000000b7fef6c392 <|
  consChunk 288 0x800000000000006bb67cf01f7fffffffffffffe77281944a7fffffffffffffd8eb709c40 <|
  consChunk 288 0x8000000356f5d80982ecfbc080000002a7a28d4b4465b495800000000000000d5dc97690 <|
  consChunk 288 0x80000000911744d7d705a228800000011331dedfdf1bd97180000002738872f5ce5b0fe5 <|
  consChunk 288 0x80000000068893044792871780000000475c6930804d3bd28000000074c150dd1b97fcdb <|
  consChunk 288 0x800000000e4144e9f2cf24dc8000000018771b96f80e198980000000249263b5306061b3 <|
  consChunk 288 0x800000000473d1dc857a9c6e8000000006ef2f31643c3e8c8000000004b70add90c249dc <|
  consChunk 288 0x80000000046ccb54acf6e82d80000000002216f08980f1fc800000000537a7088b34daae <|
  consChunk 288 0x80000000027fa6c6d0ce0fb4800000000259836d53dde01080000000013aa3b621ca1990 <|
  consChunk 288 0x8000000000186acbd3a1a4ee80000000023bffc5cb200579800000000045a2d23ec91118 <|
  consChunk 288 0x8000000000000015c218761a800000000007a77c1623737880000000010faaed3a8d65a4 <|
  0x80000000000c8516ac9888fd80000000000c9397a75cea2f80000000000000002736ee2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4655` pass. -/
theorem node4655_first : firstCheck 4655 node4655 = true := by
  cega

/-- The fields `13` to `24` of the node `4655` pass. -/
theorem node4655_second : fieldsCheck 13 12 4655 node4655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
