/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0339
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2808` to `2815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2808` to `2815`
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

* `node2808` to `node2815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2808_first`, `_second` to `node2815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2808 : ℕ :=
  consChunk 288 0x7ffffffffffffec2362e31957ffffffffffffd59901e4cf380000000000000c60b39d808 <|
  consChunk 288 0x7fffffffffffff36ddb5049c80000000000000b4bce46f548000000000000135040431ab <|
  consChunk 288 0x80000000000000754e482cfa7fffffffffffffaaa996d8318000000000000061354d6635 <|
  consChunk 288 0x7fffffffffffffd8554b024280000000000000466852da417fffffffffffffbce6a351e9 <|
  consChunk 288 0x8000000000000036b083062f80000000000000210dc42da77fffffffffffffe4e301ac8a <|
  consChunk 288 0x80000000000000035e5097367fffffffffffffe115b3f1e37fffffffffffffff4cab8aed <|
  consChunk 288 0x80000000000000087e950cb97fffffffffffffdd2d0e75bd8000000000000015bbdb6667 <|
  consChunk 288 0x8000000000000017bc2bc9c78000000000000004db3f54ea800000000000001295acc9fc <|
  consChunk 288 0x80000000043943c4eecea6338000000002fe52f6f5065d1c8000000000000003596a9dbf <|
  consChunk 288 0x8000000000669042aa3b06688000000000ce64fcdfeee1f6800000000123538d0c46fa66 <|
  consChunk 288 0x80000000000bd71e94939486800000000023190d5cbb843c800000000053f99701ac4156 <|
  consChunk 288 0x80000000000ac7c1cd45184e80000000000e577bb6c2b56180000000001e0c2cddffd5e9 <|
  consChunk 288 0x80000000000292183a93e117800000000004c5761ceecb4180000000000276ba915dabeb <|
  consChunk 288 0x800000000002d8c0385728078000000000002af246edc7ca8000000000051be34eec015f <|
  consChunk 288 0x800000000001dc27837bd58380000000000157c04427bc2b800000000000a95bf944dccd <|
  consChunk 288 0x8000000000000f0696328b398000000000017f271c2edae2800000000000224330edb914 <|
  consChunk 288 0x800000000000000fd5c301348000000000001676f5f12281800000000000f82d50c3e6ea <|
  0x8000000000010c11425feb8880000000000081b50dcb5f30800000000000000042de4ef2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2808` pass. -/
theorem node2808_first : firstCheck 2808 node2808 = true := by
  cega

/-- The fields `13` to `24` of the node `2808` pass. -/
theorem node2808_second : fieldsCheck 13 12 2808 node2808 = true := by
  cega

/-- The stored value of the node `2809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2809 : ℕ :=
  consChunk 288 0x7ffffffffffffebe9ea109a37ffffffffffffd50c825783280000000000000c8309c298c <|
  consChunk 288 0x7fffffffffffff343dfccd1980000000000000b6c1be8cb1800000000000013909da7e2e <|
  consChunk 288 0x8000000000000076c9e081e57fffffffffffffa96108e8428000000000000062379b0908 <|
  consChunk 288 0x7fffffffffffffd7acbbc692800000000000004740d72c8b7fffffffffffffbc1f65721b <|
  consChunk 288 0x80000000000000376a5ec31680000000000000217bee3c4a7fffffffffffffe4aeff139f <|
  consChunk 288 0x8000000000000003517cd1507fffffffffffffe0b3436b1f7fffffffffffffff5f4af1d5 <|
  consChunk 288 0x800000000000000894bb362b7fffffffffffffdcb23f33768000000000000015fed04b89 <|
  consChunk 288 0x80000000000000180c9ef5e68000000000000004f47b5b0b8000000000000012c8b7b249 <|
  consChunk 288 0x8000000004472e283c694d3a80000000030510f46cb5215f80000000000000036f4613f1 <|
  consChunk 288 0x800000000067e86636bdd3df8000000000d0fc4d68e73f808000000001271787ac1a3468 <|
  consChunk 288 0x80000000000bfe92585023c18000000000239193ee72b1b380000000005506102f9e8131 <|
  consChunk 288 0x80000000000ae9d62311ae3180000000000e880432fb938080000000001e6c32845d7412 <|
  consChunk 288 0x8000000000029a659db706c5800000000004d7b3c51028de800000000002800798a6a5a5 <|
  consChunk 288 0x800000000002e273241aa3f48000000000002c0e1c4e7cb98000000000052b4c372e17a8 <|
  consChunk 288 0x800000000001e1a567ba064e8000000000015c201091987c800000000000ac855cc4c590 <|
  consChunk 288 0x8000000000000f71ab22398a800000000001849bb29c130380000000000022c46635a711 <|
  consChunk 288 0x800000000000001023f51d82800000000000172862b7c526800000000000fb00f64f0366 <|
  0x8000000000010d190b78540680000000000082c16b6232ec800000000000000043052091

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2809` pass. -/
theorem node2809_first : firstCheck 2809 node2809 = true := by
  cega

/-- The fields `13` to `24` of the node `2809` pass. -/
theorem node2809_second : fieldsCheck 13 12 2809 node2809 = true := by
  cega

/-- The stored value of the node `2810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2810 : ℕ :=
  consChunk 288 0x7ffffffffffffebafcdc82f67ffffffffffffd47e55fd88680000000000000ca5cf6aaee <|
  consChunk 288 0x7fffffffffffff3195b6358980000000000000b8ccc4aebf800000000000013d1cc30133 <|
  consChunk 288 0x80000000000000784a2253277fffffffffffffa814037c8880000000000000633d7f98fc <|
  consChunk 288 0x7fffffffffffffd70074147d80000000000000481b1d083b7fffffffffffffbb54a22a81 <|
  consChunk 288 0x800000000000003825d3be268000000000000021eb99e2db7fffffffffffffe479ca6a40 <|
  consChunk 288 0x800000000000000344e386a57fffffffffffffe04eca04e77fffffffffffffff7320e238 <|
  consChunk 288 0x8000000000000008aa2a26467fffffffffffffdc367e5daa800000000000001642ac5383 <|
  consChunk 288 0x80000000000000185d8879f080000000000000050e4228c88000000000000012fd08e1b6 <|
  consChunk 288 0x8000000004554c6b58a5f03280000000030be3e2d8e1e5d4800000000000000385825e18 <|
  consChunk 288 0x80000000006947003600660d8000000000d39dc1f4237d9f80000000012aec3b4d650b6f <|
  consChunk 288 0x80000000000c267efdb8ef9a8000000000240ca9b524255880000000005616d1e88ea761 <|
  consChunk 288 0x80000000000b0c80c3e8dea680000000000eb9a5d0b2c31e80000000001ecde7caa5256c <|
  consChunk 288 0x800000000002a2cfb15e04c0800000000004ea675379777e800000000002898e0a63b897 <|
  consChunk 288 0x800000000002ec5c4f23d3b28000000000002d31a0ea4aa38000000000053ae495b3080b <|
  consChunk 288 0x800000000001e72df87b90a2800000000001608fce87f016800000000000afc4d105e810 <|
  consChunk 288 0x8000000000000fdffb4ab9878000000000018a2f9547faa38000000000002346136bfcb6 <|
  consChunk 288 0x800000000000001073d9394b80000000000017ddebf78c9d800000000000fdd832272412 <|
  0x8000000000010e21f0b7d76c80000000000083d03f5caca88000000000000000432c623b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2810` pass. -/
theorem node2810_first : firstCheck 2810 node2810 = true := by
  cega

/-- The fields `13` to `24` of the node `2810` pass. -/
theorem node2810_second : fieldsCheck 13 12 2810 node2810 = true := by
  cega

/-- The stored value of the node `2811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2811 : ℕ :=
  consChunk 288 0x7ffffffffffffeb75152897c7ffffffffffffd3ee825f5d480000000000000cc8fe4a540 <|
  consChunk 288 0x7fffffffffffff2ee535d96b80000000000000badd9792ad80000000000001413c659072 <|
  consChunk 288 0x8000000000000079cebf27897fffffffffffffa6c29774e8800000000000006446abbe8e <|
  consChunk 288 0x7fffffffffffffd6507faaaf8000000000000048f6dfaa167fffffffffffffba8692fcb8 <|
  consChunk 288 0x8000000000000038e2b2417280000000000000225ccebddb7fffffffffffffe443928cee <|
  consChunk 288 0x80000000000000033863f1db7fffffffffffffdfe853c0ef7fffffffffffffff88263e01 <|
  consChunk 288 0x8000000000000008bee952b67fffffffffffffdbb9ec3f91800000000000001687736712 <|
  consChunk 288 0x8000000000000018aeddbd79800000000000000528ab7e24800000000000001332973863 <|
  consChunk 288 0x8000000004639da12c237aad800000000312cb68333c1b7280000000000000039c157975 <|
  consChunk 288 0x80000000006aabc2b20924ce8000000000d648d4829987db80000000012ed119d5b28efb <|
  consChunk 288 0x80000000000c4edbc7a94fab8000000000248a25d7588a1a8000000000572b8bd512d040 <|
  consChunk 288 0x80000000000b2faf2908a5b280000000000eec4985015cc580000000001f31232a6bfd3c <|
  consChunk 288 0x800000000002ab574dae420e800000000004fd888c7581f18000000000029349f4789f8a <|
  consChunk 288 0x800000000002f678df14186a8000000000002e5dac82d37e8000000000054aa2b5555872 <|
  consChunk 288 0x800000000001ecbd43bab4de800000000001650ff9085a83800000000000b318b42ac72b <|
  consChunk 288 0x8000000000001051fcf49ad38000000000018fe1a0a6643380000000000023c8c920f6e9 <|
  consChunk 288 0x8000000000000010c579f11d8000000000001897eaa97f9080000000000100b235bb78ac <|
  0x8000000000010f2c38f7276380000000000084e1e059d05c80000000000000004353ece9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2811` pass. -/
theorem node2811_first : firstCheck 2811 node2811 = true := by
  cega

/-- The fields `13` to `24` of the node `2811` pass. -/
theorem node2811_second : fieldsCheck 13 12 2811 node2811 = true := by
  cega

/-- The stored value of the node `2812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2812 : ℕ :=
  consChunk 288 0x7ffffffffffffeb39cac200f7ffffffffffffd35d10b7bdc80000000000000cec8ce782c <|
  consChunk 288 0x7fffffffffffff2c2cfcb23280000000000000bcf3a98076800000000000014568375d98 <|
  consChunk 288 0x800000000000007b5743591d7fffffffffffffa56ce423b5800000000000006552a96bcf <|
  consChunk 288 0x7fffffffffffffd59cf9af3b8000000000000049d3bec5b67fffffffffffffb9b591291e <|
  consChunk 288 0x8000000000000039a0b665588000000000000022cf95ac3e7fffffffffffffe40c9c3ad2 <|
  consChunk 288 0x80000000000000032bcf3a527fffffffffffffdf7ff6a0397fffffffffffffff9e4b8da1 <|
  consChunk 288 0x8000000000000008d30761867fffffffffffffdb3cb6eddd8000000000000016cd2aaa74 <|
  consChunk 288 0x80000000000000190090b828800000000000000543d7339380000000000000136952d3d2 <|
  consChunk 288 0x80000000047220238ca61749800000000319c6e146319df48000000000000003b2ee8785 <|
  consChunk 288 0x80000000006c1630ab565c2c8000000000d8fcb65593c0da800000000132c536e4cd9f20 <|
  consChunk 288 0x80000000000c779ba80bef9f80000000002509c8143bfd9380000000005843c4fff2324d <|
  consChunk 288 0x80000000000b534616d9c2bf80000000000f1fcbe3db0d4980000000001f95a6c540a6eb <|
  consChunk 288 0x800000000002b3fd73eeba6c800000000005110a66fdb4a88000000000029d35183ec350 <|
  consChunk 288 0x80000000000300c4368fe8648000000000002f9353e8485c8000000000055a78978c6d84 <|
  consChunk 288 0x800000000001f24da033872880000000000169a1231b0132800000000000b67e61b14b8f <|
  consChunk 288 0x80000000000010c84b49236f80000000000195afd662ab38800000000000244d55c4f8fe <|
  consChunk 288 0x800000000000001118e22c308000000000001956bc1a480d800000000001038dde29e60c <|
  0x8000000000011037712c8bb480000000000085f5d6879e4c8000000000000000437c0293

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2812` pass. -/
theorem node2812_first : firstCheck 2812 node2812 = true := by
  cega

/-- The fields `13` to `24` of the node `2812` pass. -/
theorem node2812_second : fieldsCheck 13 12 2812 node2812 = true := by
  cega

/-- The stored value of the node `2813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2813 : ℕ :=
  consChunk 288 0x7ffffffffffffeafdfa476497ffffffffffffd2ca0ba191380000000000000d1070d2fee <|
  consChunk 288 0x7fffffffffffff296d9b220b80000000000000bf0e5d260380000000000001499f9bf442 <|
  consChunk 288 0x800000000000007ce32e29217fffffffffffffa4130e3a10800000000000006660f5d295 <|
  consChunk 288 0x7fffffffffffffd4e601c10d800000000000004ab14f883a7fffffffffffffb8e2001f11 <|
  consChunk 288 0x800000000000003a5f9485d5800000000000002343f840307fffffffffffffe3d53332f9 <|
  consChunk 288 0x80000000000000031ef20e897fffffffffffffdf15cbafa37fffffffffffffffb57ec34d <|
  consChunk 288 0x8000000000000008e6951b5b7fffffffffffffdabf11b7c9800000000000001713d80271 <|
  consChunk 288 0x8000000000000019529219ca80000000000000055fe80bb58000000000000013a129c705 <|
  consChunk 288 0x800000000480d2105c797345800000000320d5965d083b128000000000000003c9fa0b54 <|
  consChunk 288 0x80000000006d85bf23db23c38000000000dbb8818707baed800000000136c78ad1062620 <|
  consChunk 288 0x80000000000ca0b01bb4dbe78000000000258b49241581ca8000000000595ef790536e3d <|
  consChunk 288 0x80000000000b772779e0096280000000000f5405c44de4ee80000000001ffb2e44384d0f <|
  consChunk 288 0x800000000002bcc336ad1ffc80000000000524de68c57266800000000002a748832b4d07 <|
  consChunk 288 0x8000000000030b3933467a8e80000000000030d3bd64dbd08000000000056a56d076aabd <|
  consChunk 288 0x800000000001f7d8d26640258000000000016e43e901e32d800000000000b9f2e46f52de <|
  consChunk 288 0x80000000000011438d88b3a68000000000019b97f7b774a080000000000024d49b800c7a <|
  consChunk 288 0x80000000000000116e1d1ea38000000000001a1abdbe59a08000000000010669ed0738a8 <|
  0x8000000000011143f946a815800000000000870c85a3212c800000000000000043a475d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2813` pass. -/
theorem node2813_first : firstCheck 2813 node2813 = true := by
  cega

/-- The fields `13` to `24` of the node `2813` pass. -/
theorem node2813_second : fieldsCheck 13 12 2813 node2813 = true := by
  cega

/-- The stored value of the node `2814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2814 : ℕ :=
  consChunk 288 0x7ffffffffffffeac1adfed5c7ffffffffffffd2357c7592280000000000000d34a11981b <|
  consChunk 288 0x7fffffffffffff26a7904e1e80000000000000c12d2800a6800000000000014de20a6dbc <|
  consChunk 288 0x800000000000007e720cec297fffffffffffffa2b53546ac8000000000000067711e470b <|
  consChunk 288 0x7fffffffffffffd42bafc946800000000000004b8f3007b37fffffffffffffb80c357ed5 <|
  consChunk 288 0x800000000000003b1f0795c38000000000000023ba0007d17fffffffffffffe39d99bd88 <|
  consChunk 288 0x8000000000000003119f3e977fffffffffffffdea9e75a957fffffffffffffffcdb1b28d <|
  consChunk 288 0x8000000000000008f99fd72f7fffffffffffffda412b4aa380000000000000175b8166fa <|
  consChunk 288 0x8000000000000019a4d3c74c80000000000000057cfddb3a8000000000000013da0d4338 <|
  consChunk 288 0x80000000048fb1d5bb3c00b5800000000327f6f5a39fcfbf8000000000000003e126d80d <|
  consChunk 288 0x80000000006ef9f9d9ead4cb8000000000de7b705ae352f080000000013ad73cf3a2f575 <|
  consChunk 288 0x80000000000cca0c63f870fc8000000000260e6cf36437a280000000005a7cafb18cb067 <|
  consChunk 288 0x80000000000b9b38f4330a4880000000000f88d5dfd6e4f5800000000020617e5071c961 <|
  consChunk 288 0x800000000002c5a99e9c885880000000000538f8664e7d33800000000002b17e566b1c27 <|
  consChunk 288 0x80000000000315d38f928b9a800000000000321ff1363ecd8000000000057a2fbc6b250f <|
  consChunk 288 0x800000000001fd5956463c6280000000000172f8df464e7b800000000000bd73bf0c603f <|
  consChunk 288 0x80000000000011c45bc37812800000000001a1983147c74f800000000000255f61d342cb <|
  consChunk 288 0x8000000000000011c5364bd78000000000001ae4496e4b68800000000001094547f18263 <|
  0x8000000000011251c1f4da8d8000000000008825f05c5434800000000000000043cd4ab8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2814` pass. -/
theorem node2814_first : firstCheck 2814 node2814 = true := by
  cega

/-- The fields `13` to `24` of the node `2814` pass. -/
theorem node2814_second : fieldsCheck 13 12 2814 node2814 = true := by
  cega

/-- The stored value of the node `2815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2815 : ℕ :=
  consChunk 288 0x7ffffffffffffea84ec7e7247ffffffffffffd19f68e9da380000000000000d591865af0 <|
  consChunk 288 0x7fffffffffffff23db2cd8fe80000000000000c34fb0e6fb80000000000001522f2ecd3f <|
  consChunk 288 0x800000000000008003936dc97fffffffffffffa1536a0d46800000000000006882d9d35b <|
  consChunk 288 0x7fffffffffffffd36e092ea8800000000000004c6d18ea1f7fffffffffffffb73463d9ea <|
  consChunk 288 0x800000000000003bdede3419800000000000002431b5d5037fffffffffffffe365fa2bf4 <|
  consChunk 288 0x800000000000000303b90fb17fffffffffffffde3c52aa777fffffffffffffffe6dfd676 <|
  consChunk 288 0x80000000000000090c2c92c37fffffffffffffd9c324ad538000000000000017a42c28cd <|
  consChunk 288 0x8000000000000019f74b1fd280000000000000059b304901800000000000001413f616f3 <|
  consChunk 288 0x80000000049ebeaeee69fddb80000000032f2ac6951ebdc58000000000000003f86a9dd7 <|
  consChunk 288 0x80000000007072a3c5f6cf408000000000e1450e5197589580000000013ef3e53d12a3f8 <|
  consChunk 288 0x80000000000cf3a86aed383d8000000000269312c9367c7e80000000005b9ca6f82dda22 <|
  consChunk 288 0x80000000000bbf69af74ab9080000000000fbe2958df4be9800000000020c8724af54436 <|
  consChunk 288 0x800000000002ceb1922d295b8000000000054d51d7510c8d800000000002bbd35ae97d56 <|
  consChunk 288 0x80000000000320911b99368b8000000000003378b043191f80000000000589fa5c93fdb2 <|
  consChunk 288 0x80000000000202cb85cf2c0c80000000000177c083651b29800000000000c0ff9f4f14f2 <|
  consChunk 288 0x800000000000124b26e6a0f0800000000001a7afb37f7f0480000000000025ee2d08005f <|
  consChunk 288 0x80000000000000121e3988ca8000000000001bb3b2a291018000000000010c1f31213653 <|
  0x8000000000011360a0eaaab28000000000008941ea01e6ea800000000000000043f69cc9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2815` pass. -/
theorem node2815_first : firstCheck 2815 node2815 = true := by
  cega

/-- The fields `13` to `24` of the node `2815` pass. -/
theorem node2815_second : fieldsCheck 13 12 2815 node2815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
