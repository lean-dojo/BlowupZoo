/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0978
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7920` to `7927` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7920` to `7927`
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

* `node7920` to `node7927`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7920_first`, `_second` to `node7927_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7920`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7920 : ℕ :=
  consChunk 288 0x7fffffffffffffae3774eada7fffffffffffffaeb795d7a0800000000000004d5f33f365 <|
  consChunk 288 0x7fffffffffffffc5c4331e8d80000000000000410a2e473d80000000000000484096a2a4 <|
  consChunk 288 0x8000000000000028116c5b627fffffffffffffef48d6a361800000000000002f69ad53c4 <|
  consChunk 288 0x7ffffffffffffff454c6dadf8000000000000016cb2ce7fe7fffffffffffffe0ce2f0266 <|
  consChunk 288 0x800000000000000de118ab4d800000000000000bea305cd57fffffffffffffee8bf0fe89 <|
  consChunk 288 0x800000000000000598596c8b7ffffffffffffff3f1d5e41e8000000000000000fd643b30 <|
  consChunk 288 0x80000000000000003eab58087ffffffffffffff6cbac027280000000000000045fb85ae9 <|
  consChunk 288 0x8000000000000005cc4205947ffffffffffffffdc9e99d9e8000000000000007fc42c5fa <|
  consChunk 288 0x8000000051c2c222f8b979fa800000004b5ba8527aed30918000000000000002870094bc <|
  consChunk 288 0x800000002b253f2421dc14bf80000000372e955e66715f09800000004ac24aba132cc449 <|
  consChunk 288 0x8000000002e83538a52cae658000000018059b45ff3de07980000000229e30c2436a2358 <|
  consChunk 288 0x800000000736725743000a0f800000000c8958197455859c800000001277476bd0f87abb <|
  consChunk 288 0x80000000006b927d488fa77c800000000493d1831a5d3407800000000287dcca09290054 <|
  consChunk 288 0x8000000001828919f0aa1fb5800000000048b38e98c1a52a80000000032c5a2184ccf6f4 <|
  consChunk 288 0x80000000013268fff647829d800000000043f514fde6fd3380000000010e952199b6e174 <|
  consChunk 288 0x800000000019d4b727cbcab78000000000bb6281ea35e33e80000000001c5d77d6075865 <|
  consChunk 288 0x80000000000000000d08d11680000000000d8c4f9b0acee080000000005f221a8db5a466 <|
  0x800000000001dc0228ca6772800000000001ba0825df16998000000000000000012240f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7920` pass. -/
theorem node7920_first : firstCheck 7920 node7920 = true := by
  cega

/-- The fields `13` to `24` of the node `7920` pass. -/
theorem node7920_second : fieldsCheck 13 12 7920 node7920 = true := by
  cega

/-- The stored value of the node `7921`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7921 : ℕ :=
  consChunk 288 0x7fffffffffffffafdcae07f17fffffffffffffb0610c8bed800000000000004bc8f3a588 <|
  consChunk 288 0x7fffffffffffffc6c7915f93800000000000003fd3f35b268000000000000046d6f93677 <|
  consChunk 288 0x8000000000000027817961557fffffffffffffef8923aeab800000000000002ea877df6a <|
  consChunk 288 0x7ffffffffffffff47195efc380000000000000168ed33cf97fffffffffffffe12ed986dc <|
  consChunk 288 0x800000000000000dc5ee6549800000000000000bd73a1ab37fffffffffffffeeb16e947e <|
  consChunk 288 0x80000000000000058c88f7417ffffffffffffff408ae05138000000000000000fb5249ea <|
  consChunk 288 0x80000000000000003d00a0497ffffffffffffff6e0b6c8e4800000000000000452b60eb6 <|
  consChunk 288 0x8000000000000005b23f4dc57ffffffffffffffdcbb0279e8000000000000007e24c8493 <|
  consChunk 288 0x800000004ef64bf7571c405a8000000048c4821624cdfc20800000000000000285f57ea9 <|
  consChunk 288 0x8000000029bd5642cb389bcb800000003557d323ba97db5280000000483a0ba05f42a2fe <|
  consChunk 288 0x8000000002d200e33ec935db80000000174a19458368786a800000002185be51af2e5512 <|
  consChunk 288 0x80000000070840022ca44e2d800000000c3258b720e3bff58000000011ee78837e66fe7b <|
  consChunk 288 0x80000000006964b27943d69a80000000047a75e06827e9f18000000002787838223f5b08 <|
  consChunk 288 0x80000000017a976c19e5f1ba800000000048107c7b5f871e80000000031c64f70b85e5cd <|
  consChunk 288 0x80000000012ee5fde66dede080000000004190c7d55f408980000000010bc1d83eaf8ed1 <|
  consChunk 288 0x80000000001a9c0ad4c186058000000000b7c419eff373fd80000000001cd51a59a90adb <|
  consChunk 288 0x80000000000000000cdac27c80000000000e0e18ff7a739b80000000005ce991e50ac154 <|
  0x800000000001d757631cea11800000000001b166367ae11c8000000000000000011f82e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7921` pass. -/
theorem node7921_first : firstCheck 7921 node7921 = true := by
  cega

/-- The fields `13` to `24` of the node `7921` pass. -/
theorem node7921_second : fieldsCheck 13 12 7921 node7921 = true := by
  cega

/-- The stored value of the node `7922`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7922 : ℕ :=
  consChunk 288 0x7fffffffffffffb18182a02c7fffffffffffffb209be725c800000000000004a33a254a2 <|
  consChunk 288 0x7fffffffffffffc7cce646f3800000000000003e9c952bae80000000000000456d07badf <|
  consChunk 288 0x8000000000000026ee924eda7fffffffffffffefca731172800000000000002de4c39a86 <|
  consChunk 288 0x7ffffffffffffff48fd68c668000000000000016500bb8777fffffffffffffe19271ac97 <|
  consChunk 288 0x800000000000000da9433721800000000000000bc3dad5827fffffffffffffeed8efb011 <|
  consChunk 288 0x80000000000000057fda4cce7ffffffffffffff42048816b8000000000000000f89f51de <|
  consChunk 288 0x80000000000000003bddf3557ffffffffffffff6f66ff252800000000000000445fceb85 <|
  consChunk 288 0x8000000000000005984276c37ffffffffffffffdce2865cd8000000000000007c83d704e <|
  consChunk 288 0x800000004c386446f220c44880000000463b08a5f21c3e9c8000000000000002842481f6 <|
  consChunk 288 0x80000000285ba8cd48484ce3800000003389d9b00f6362948000000045be8cff300c94e0 <|
  consChunk 288 0x8000000002bc11b21fc27daa800000001691171be69e059b800000002071aa45f0d60819 <|
  consChunk 288 0x8000000006da1ebb92a014af800000000bdbe307d5b62ed48000000011670e9c33e7b36a <|
  consChunk 288 0x8000000000674267f7fb6ff2800000000460ec36dfbe1c5f8000000002690abd9021de81 <|
  consChunk 288 0x800000000172a34b6dec6b6d8000000000475cb263f083a280000000030c410c2c05d7a3 <|
  consChunk 288 0x80000000012b4321d169032080000000003f3e7561ea23d4800000000108c0cc16be1e85 <|
  consChunk 288 0x80000000001b610032d02c028000000000b42dac7abda83380000000001d4755fccd64ba <|
  consChunk 288 0x80000000000000000cacc1a380000000000e946c253dbf0e80000000005abe29b41bde58 <|
  0x800000000001d2a8e17094f2800000000001a8d342dc13058000000000000000011cc4e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7922` pass. -/
theorem node7922_first : firstCheck 7922 node7922 = true := by
  cega

/-- The fields `13` to `24` of the node `7922` pass. -/
theorem node7922_second : fieldsCheck 13 12 7922 node7922 = true := by
  cega

/-- The stored value of the node `7923`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7923 : ℕ :=
  consChunk 288 0x7fffffffffffffb325bad3cc7fffffffffffffb3b174dc2d80000000000000489f72cbb0 <|
  consChunk 288 0x7fffffffffffffc8d404b7ff800000000000003d64448c87800000000000004402f5ffff <|
  consChunk 288 0x800000000000002658d41d527ffffffffffffff00cb8279c800000000000002d1eb560d1 <|
  consChunk 288 0x7ffffffffffffff4af85bde080000000000000160edf860c7fffffffffffffe1f8e4a2f8 <|
  consChunk 288 0x800000000000000d8b138f6d800000000000000bb0157c237fffffffffffffef0273834b <|
  consChunk 288 0x80000000000000057245fa1f7ffffffffffffff438a87b688000000000000000f54765ed <|
  consChunk 288 0x80000000000000003b49c7bf7ffffffffffffff70cdf132c8000000000000004398f00eb <|
  consChunk 288 0x80000000000000057e4d76dd7ffffffffffffffdd1590af08000000000000007ae12fa87 <|
  consChunk 288 0x800000004988eaf638c976ea8000000043bf1aba05cf07a7800000000000000281883e9f <|
  consChunk 288 0x80000000270035e1d85ce27b8000000031c49feb8822e21780000000434fb8c1d44d1248 <|
  consChunk 288 0x8000000002a668b1f8be271a8000000015da9bf86e0448e8800000001f61f93e083aee29 <|
  consChunk 288 0x8000000006ac139857de9dd4800000000b85feeae466efc88000000010e1126f9ed1a8ec <|
  consChunk 288 0x8000000000652b51c31e1620800000000447378ba58c3b3680000000025996547bf4c6e8 <|
  consChunk 288 0x80000000016aac20d33b9d5a80000000004698600edb5f658000000002fbef827149944d <|
  consChunk 288 0x8000000001277eef0f5a5e2680000000003cfd7f9ce6b66580000000010591bb6d69799c <|
  consChunk 288 0x80000000001c223a16cd85008000000000b09ddf6bc8eca580000000001db3427ef747d9 <|
  consChunk 288 0x80000000000000000c7ed01780000000000f1e315ee12add8000000000589ef5f8a99994 <|
  0x800000000001cdf6a4d4915a800000000001a04f815e619e8000000000000000011a06f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7923` pass. -/
theorem node7923_first : firstCheck 7923 node7923 = true := by
  cega

/-- The fields `13` to `24` of the node `7923` pass. -/
theorem node7923_second : fieldsCheck 13 12 7923 node7923 = true := by
  cega

/-- The stored value of the node `7924`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7924 : ℕ :=
  consChunk 288 0x7fffffffffffffb4c943b3e67fffffffffffffb5581feee780000000000000470c726492 <|
  consChunk 288 0x7fffffffffffffc9dcd878bb800000000000003c2b167a29800000000000004298d84134 <|
  consChunk 288 0x8000000000000025c04982427ffffffffffffff04fed7ed3800000000000002c565d4be5 <|
  consChunk 288 0x7ffffffffffffff4d0a7aaca8000000000000015cb4c26a67fffffffffffffe2622ec945 <|
  consChunk 288 0x800000000000000d6b537630800000000000000b9beb50b47fffffffffffffef2e02d35a <|
  consChunk 288 0x800000000000000563bf50c27ffffffffffffff451d70ad48000000000000000f1448c89 <|
  consChunk 288 0x80000000000000003b4c0acf7ffffffffffffff72411bc0b80000000000000042d6c37f9 <|
  consChunk 288 0x8000000000000005645e9b427ffffffffffffffdd54a8dae800000000000000793c59f3a <|
  consChunk 288 0x8000000046e7e8014a5892b5800000004150bc92ac30b25180000000000000027e19ec59 <|
  consChunk 288 0x8000000025ab0fe242758ca680000000300835b7a4a7e0088000000040ed9bd8dcb2e8f6 <|
  consChunk 288 0x800000000291085983dec9d5800000001526ba774f73a635800000001e56bf92122ebb79 <|
  consChunk 288 0x80000000067e2834989a8ec1800000000b30bb5cc092817680000000105c963992cb289a <|
  consChunk 288 0x8000000000631f56339b503280000000042d5e2ef74bfb5180000000024a1ea8607b0088 <|
  consChunk 288 0x800000000162b2a41936dfdc800000000045c3f0844a540c8000000002eb740458931b64 <|
  consChunk 288 0x8000000001239903b4c7055480000000003acd8efdf9d8a5800000000102355207d56b8c <|
  consChunk 288 0x80000000001cde634b50092d8000000000ad140ab8af511c80000000001e180bddd40ad0 <|
  consChunk 288 0x80000000000000000c50ef6980000000000faa423ce345958000000000568b663901e8f9 <|
  0x800000000001c940b6a00c6080000000000197db373dfd6c80000000000000000117491c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7924` pass. -/
theorem node7924_first : firstCheck 7924 node7924 = true := by
  cega

/-- The fields `13` to `24` of the node `7924` pass. -/
theorem node7924_second : fieldsCheck 13 12 7924 node7924 = true := by
  cega

/-- The stored value of the node `7925`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7925 : ℕ :=
  consChunk 288 0x7fffffffffffffb66c277f3b7fffffffffffffb6fdce969880000000000000457a90b854 <|
  consChunk 288 0x7fffffffffffffcae76091f6800000000000003af10a376780000000000000412ea9eb8a <|
  consChunk 288 0x800000000000002524ef5e867ffffffffffffff0941322e8800000000000002b8bbb8cb2 <|
  consChunk 288 0x7ffffffffffffff4f345aeb6800000000000001585467a677fffffffffffffe2ce57d9bf <|
  consChunk 288 0x800000000000000d49f0c93e800000000000000b875c137a7fffffffffffffef5bad64ad <|
  consChunk 288 0x80000000000000055435f58f7ffffffffffffff46be1d62a8000000000000000ec8f8d47 <|
  consChunk 288 0x80000000000000003bed74647ffffffffffffff73c19e907800000000000000421928b20 <|
  consChunk 288 0x80000000000000054a712e907ffffffffffffffdda0670ec80000000000000077949f0cf <|
  consChunk 288 0x80000000445585a0af74dced800000003ef012902ae1f1d6800000000000000279d1f0f9 <|
  consChunk 288 0x80000000245c596cb29e3585800000002e54c0168d8f3e1e800000003e9860fcecded0d0 <|
  consChunk 288 0x80000000027bf4526817fa328000000014758eda05bda800800000001d501ed7724743a2 <|
  consChunk 288 0x8000000006506a27086b9058800000000adc2d7db1070f52800000000fd9b44f09b54fd1 <|
  consChunk 288 0x8000000000611e877d9c548f800000000413696af9f0a79380000000023aa8e43b2762a7 <|
  consChunk 288 0x80000000015ab8c2fd2c6dbe800000000044e0089d012a3e8000000002dad4920e2e600c <|
  consChunk 288 0x80000000011f9214d3ce0185800000000038ae8ae665b9558000000000fead245fd2f0ac <|
  consChunk 288 0x80000000001d943b479e31c48000000000a9902fde12da4580000000001e74fa317e607c <|
  consChunk 288 0x80000000000000000c23212e8000000000103774af6d50ac800000000054833fa895147e <|
  0x800000000001c487244e08718000000000018f76b081b1b1800000000000000001148b5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7925` pass. -/
theorem node7925_first : firstCheck 7925 node7925 = true := by
  cega

/-- The fields `13` to `24` of the node `7925` pass. -/
theorem node7925_second : fieldsCheck 13 12 7925 node7925 = true := by
  cega

/-- The stored value of the node `7926`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7926 : ℕ :=
  consChunk 288 0x7fffffffffffffb80e7fac9d7fffffffffffffb8a29ff09f8000000000000043e9ad9f1d <|
  consChunk 288 0x7fffffffffffffcbf3a5804d8000000000000039b61414ec800000000000003fc459adb7 <|
  consChunk 288 0x800000000000002486bc4e4a7ffffffffffffff0d92bb0ef800000000000002abec8c8f9 <|
  consChunk 288 0x7ffffffffffffff5176b35a380000000000000153cbfd5fb7fffffffffffffe33d6c725f <|
  consChunk 288 0x800000000000000d26d6f52b800000000000000b72667cda7fffffffffffffef8b85b547 <|
  consChunk 288 0x8000000000000005439859377ffffffffffffff486d89ec28000000000000000e7211aa0 <|
  consChunk 288 0x80000000000000003d369b267ffffffffffffff7550b68be800000000000000415fe9cb0 <|
  consChunk 288 0x8000000000000005307eba5d7ffffffffffffffddf963f5f80000000000000075e9278f9 <|
  consChunk 288 0x8000000041d202b8f8ee6b68800000003c9d549337824399800000000000000274a8b58d <|
  consChunk 288 0x8000000023143ea1b58aa71f800000002caa7085e65eabff800000003c5044b59ca75bf6 <|
  consChunk 288 0x80000000026730fc67ac72198000000013c73b0dab34a5f6800000001c4e40605925c883 <|
  consChunk 288 0x800000000622e99375c19e48800000000a886e3847bb2417800000000f588bdff565f234 <|
  consChunk 288 0x80000000005f29139c4517678000000003f9648edff0e4bb80000000022b3b2cf33b25ac <|
  consChunk 288 0x800000000152c146b28e9f52800000000043ed7a98858dfd8000000002ca18d039711011 <|
  consChunk 288 0x80000000011b6bb23149ba83800000000036a084db6c9a718000000000fafb7cf329d26a <|
  consChunk 288 0x80000000001e429efcf4d6528000000000a612cd25cd80e180000000001ec97518e3da84 <|
  consChunk 288 0x80000000000000000bf56701800000000010c4a5c866cb188000000000528684567f776d <|
  0x800000000001bfc9fba06659800000000001872238d593e580000000000000000111cdba

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7926` pass. -/
theorem node7926_first : firstCheck 7926 node7926 = true := by
  cega

/-- The fields `13` to `24` of the node `7926` pass. -/
theorem node7926_second : fieldsCheck 13 12 7926 node7926 = true := by
  cega

/-- The stored value of the node `7927`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7927 : ℕ :=
  consChunk 288 0x7fffffffffffffb9b063ed727fffffffffffffba46b17d97800000000000004259aa530e <|
  consChunk 288 0x7fffffffffffffcd01ad6f9080000000000000387a2a70c7800000000000003e59d8152b <|
  consChunk 288 0x8000000000000023e5a9a3127ffffffffffffff11f38db028000000000000029ef801729 <|
  consChunk 288 0x7ffffffffffffff53d220d0e8000000000000014f1abfd5a7fffffffffffffe3af7671ee <|
  consChunk 288 0x800000000000000d01f354ac800000000000000b5d08ea6e7fffffffffffffefbd9bfb72 <|
  consChunk 288 0x800000000000000531d68dd37ffffffffffffff4a2ca4cea8000000000000000e0f315bd <|
  consChunk 288 0x80000000000000003f2efc6d7ffffffffffffff76ef8ceec80000000000000040aac8988 <|
  consChunk 288 0x800000000000000516809bd37ffffffffffffffde60272fe80000000000000074392038c <|
  consChunk 288 0x800000003f5da0a87ecf7dce800000003a58bd029f0da11480000000000000026e978bf3 <|
  consChunk 288 0x8000000021d2ec3e2ef22ea6800000002b0979834230873a800000003a15855b7eee532d <|
  consChunk 288 0x800000000252c2c72367764980000000131be166162beb8d800000001b514df65b523b00 <|
  consChunk 288 0x8000000005f5b72db77cd55d800000000a35970ea7e2aa1f800000000ed93c9f79caf50a <|
  consChunk 288 0x80000000005d3f2e57b8126e8000000003df5b8bdd3a746780000000021bdbe561ba995c <|
  consChunk 288 0x80000000014acf4b9a7c44bf800000000042ed3129cbf5ed8000000002b948fef3a93d8f <|
  consChunk 288 0x80000000011727dd7a5f269e800000000034a39b4e901ac28000000000f7230595efeaf3 <|
  consChunk 288 0x80000000001ee88b4ef875378000000000a29c962a10ee7c80000000001f150186832f0a <|
  consChunk 288 0x80000000000000000bc7c27b80000000001150c169c72400800000000050954cb0a9c1dd <|
  0x800000000001bb0947340ac98000000000017ede1596c4a48000000000000000010f103e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7927` pass. -/
theorem node7927_first : firstCheck 7927 node7927 = true := by
  cega

/-- The fields `13` to `24` of the node `7927` pass. -/
theorem node7927_second : fieldsCheck 13 12 7927 node7927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
