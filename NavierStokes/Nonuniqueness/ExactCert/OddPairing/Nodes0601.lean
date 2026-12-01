/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0589
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4808` to `4815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4808` to `4815`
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

* `node4808` to `node4815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4808_first`, `_second` to `node4815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4808 : ℕ :=
  consChunk 288 0x7fffffffffff2d9dc1baf50e7ffffffffffe23dc76f81eff80000000000154f94adab77b <|
  consChunk 288 0x7fffffffffffa6663eb583c0800000000000a20add4fa1588000000000008c2fa4e7db82 <|
  consChunk 288 0x8000000000004b0e66006b1f7fffffffffffd90f5b7d492d8000000000004c7ed44eb692 <|
  consChunk 288 0x7fffffffffffe97c40fe309a8000000000002b6863e422a87fffffffffffdc07e632b8ea <|
  consChunk 288 0x80000000000010cc5ee6476a800000000000138d18caab487fffffffffffe30b771431e4 <|
  consChunk 288 0x8000000000000d9914f4a22c7fffffffffffe4b3572888267ffffffffffffad533a6b066 <|
  consChunk 288 0x80000000000007b4296667e37ffffffffffff2320e64ec9a8000000000000a7d7740f743 <|
  consChunk 288 0x8000000000000e8e52b0084480000000000002b4b7b718208000000000000e52275f5ab2 <|
  consChunk 288 0x8000000cea7d41284b65d41680000006c510433e646a53df80000000000002a981266e45 <|
  consChunk 288 0x80000001a9d8008645aed3b480000001ce12feec455db399800000045f2ed3590aa00758 <|
  consChunk 288 0x8000000015e8610ec2be41a680000000784f48e0c08a89b080000000db3b0d346b3be49c <|
  consChunk 288 0x800000001c0a8936257c995a800000002cbcac7644ba3b9580000000632681fc3b181756 <|
  consChunk 288 0x80000000088f2038b7c1e1808000000012b5ffa35b652eb78000000008d2b513b693fecd <|
  consChunk 288 0x800000000ba927092dca7092800000000045e1087895f9988000000009211ba183a19ff4 <|
  consChunk 288 0x8000000004c43e21218a049f800000000475582d35d6b486800000000233922364d129b8 <|
  consChunk 288 0x800000000041b69f6d0a6b11800000000404572161b018978000000000741cbf070b5586 <|
  consChunk 288 0x80000000000003d69d745958800000000028080a841e42578000000003c080b5544d1eda <|
  0x80000000001da93075f4a28e80000000001d929910d04a1d8000000000000001a11deebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4808` pass. -/
theorem node4808_first : firstCheck 4808 node4808 = true := by
  cega

/-- The fields `13` to `24` of the node `4808` pass. -/
theorem node4808_second : fieldsCheck 13 12 4808 node4808 = true := by
  cega

/-- The stored value of the node `4809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4809 : ℕ :=
  consChunk 288 0x7fffffffffff289aad6fb0147ffffffffffe19a4166649828000000000015cc700d294a0 <|
  consChunk 288 0x7fffffffffffa47be8ed1cca800000000000a5ae88a27e0b8000000000008fb5cadeb462 <|
  consChunk 288 0x8000000000004c80adf05f4e7fffffffffffd84d69b9ca1f8000000000004eb967cdca03 <|
  consChunk 288 0x7fffffffffffe90d1322bbe88000000000002cbabbf2fdf37fffffffffffdb25be3abcc4 <|
  consChunk 288 0x800000000000116009b742cf8000000000001405f652ab647fffffffffffe2bbeeeb1dd0 <|
  consChunk 288 0x8000000000000df4670e8acd7fffffffffffe3f9e17f493e7ffffffffffffadce91f58df <|
  consChunk 288 0x80000000000007ec982b51827ffffffffffff22994c257758000000000000ac3ff7829aa <|
  consChunk 288 0x8000000000000ec1975656e98000000000000281c90f03838000000000000edea7ebd64c <|
  consChunk 288 0x8000000d09db8caa9afec14280000006d684af809d5ab62d800000000000029ee8b12d67 <|
  consChunk 288 0x80000001ad741c5e96af585080000001d1400f99e225013b8000000464fcbefbe238a3d2 <|
  consChunk 288 0x80000000161f3b33581c1ef88000000079813f51ae91ec6d80000000dc13f272d316552e <|
  consChunk 288 0x800000001c7cf844c00072fe800000002ce87b713b1514598000000063ad08ce9c6ef451 <|
  consChunk 288 0x80000000089d8637f32b819f8000000012b41f7cc4cdbbbe8000000008dff4996293c9f7 <|
  consChunk 288 0x800000000bd22a795fc01b86800000000044bd209c41147780000000092ec9b83f1d90a8 <|
  consChunk 288 0x8000000004bc68b9a5b28c6780000000047976dffdeb8fa880000000023cc3bc0ec2b4a2 <|
  consChunk 288 0x80000000003f73685187e4a480000000041550d4d4499277800000000077c59e40c86d24 <|
  consChunk 288 0x80000000000003f1366979f380000000002843bb23df99168000000003c4f89ec72fd484 <|
  0x80000000001de2f7ff8eb55c80000000001dc9b4da1928ec8000000000000001a82bcb23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4809` pass. -/
theorem node4809_first : firstCheck 4809 node4809 = true := by
  cega

/-- The fields `13` to `24` of the node `4809` pass. -/
theorem node4809_second : fieldsCheck 13 12 4809 node4809 = true := by
  cega

/-- The stored value of the node `4810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4810 : ℕ :=
  consChunk 288 0x7fffffffffff2398ce7dc8a47ffffffffffe0f6de6af1679800000000001649d6c0a9972 <|
  consChunk 288 0x7fffffffffffa2935dc4a3a9800000000000a9514a17b234800000000000933c767e3320 <|
  consChunk 288 0x8000000000004def41db48837fffffffffffd78e06d2ec3680000000000050f7be1a87a3 <|
  consChunk 288 0x7fffffffffffe8a1446b82e38000000000002e0ee128060d7fffffffffffda4169227850 <|
  consChunk 288 0x80000000000011f7e08eb042800000000000147e7afa2c4c7fffffffffffe26f58efea2f <|
  consChunk 288 0x8000000000000e4d08c38eec7fffffffffffe340bb0ebfa07ffffffffffffae65a76a928 <|
  consChunk 288 0x80000000000008230ad129c47ffffffffffff222ef5454328000000000000b0ae52fd255 <|
  consChunk 288 0x8000000000000ef157798695800000000000024d552babd78000000000000f6e62b7d03f <|
  consChunk 288 0x8000000d286717d7ee5d366e80000006e7b9fd3821fb1d7b8000000000000290e0b1f174 <|
  consChunk 288 0x80000001b0f77ab40d09500680000001d45f49188d5a0899800000046aa980de1d5e8b9a <|
  consChunk 288 0x800000001653bab829882cdf800000007ab1cc3ce36226e480000000dce659c8946a99fb <|
  consChunk 288 0x800000001ceede2f6b65b07d800000002d14ae23bd1ca2ef80000000642be2714d313ada <|
  consChunk 288 0x8000000008ab8d44308fb96b8000000012b107c6de83b4608000000008ec0615942739b4 <|
  consChunk 288 0x800000000bfa7cbe62423fc88000000000438831b8d7866c80000000093d32c3c0956116 <|
  consChunk 288 0x8000000004b4658da1e4667a80000000047d8c7955cb4f908000000002455f6e69ea00e0 <|
  consChunk 288 0x80000000003d4bb4105925a8800000000426e48821c38d2d80000000007b3fc5a30fb24b <|
  consChunk 288 0x800000000000040c72661aef8000000000286a4daa9a4ab88000000003c8af82006b6ec0 <|
  0x80000000001e1cfb3cb41a2380000000001e00f52e6856cd8000000000000001af41ccff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4810` pass. -/
theorem node4810_first : firstCheck 4810 node4810 = true := by
  cega

/-- The fields `13` to `24` of the node `4810` pass. -/
theorem node4810_second : fieldsCheck 13 12 4810 node4810 = true := by
  cega

/-- The stored value of the node `4811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4811 : ℕ :=
  consChunk 288 0x7fffffffffff1e999f91a6ad7ffffffffffe053cf759bae98000000000016c7a7d4782d3 <|
  consChunk 288 0x7fffffffffffa0ad313a54a3800000000000acf20f8c92b180000000000096c2a728df96 <|
  consChunk 288 0x8000000000004f59a18bb9417fffffffffffd6d18561bdaf80000000000053394b1b6362 <|
  consChunk 288 0x7fffffffffffe839198bde3b8000000000002f646a2963d67fffffffffffd95b094d9c4f <|
  consChunk 288 0x8000000000001293ddff82fd80000000000014f67c8b1e417fffffffffffe225c10fa804 <|
  consChunk 288 0x8000000000000ea2b76480747fffffffffffe28832faa0aa7ffffffffffffaf183827809 <|
  consChunk 288 0x8000000000000857548e98937ffffffffffff21dfdd717848000000000000b52151d171b <|
  consChunk 288 0x8000000000000f1d6b155c9280000000000002178710f38d80000000000010012f84ee8c <|
  consChunk 288 0x8000000d461022433d3eaf9880000006f8a75a870da8d900800000000000027f5b5b8aab <|
  consChunk 288 0x80000001b4606ce80bbba1a280000001d76f80d6c7c79ee28000000470337ae904a6d6e5 <|
  consChunk 288 0x800000001685c2ef94fee0a4800000007be0696e1f9e2b3980000000ddb2296a8b627f08 <|
  consChunk 288 0x800000001d5ff68a3646ee6e800000002d41470c45ae99968000000064a2dcb58931add7 <|
  consChunk 288 0x8000000008b92f609c663a288000000012accc8da921ffe28000000008f6e3b1bb499b38 <|
  consChunk 288 0x800000000c22015ea4dc44f980000000004244190f979e4880000000094c56eee1a6f4f1 <|
  consChunk 288 0x8000000004ac41d0f5d9f8dc800000000481993fd72062a980000000024d5a9df3246b02 <|
  consChunk 288 0x80000000003b4233156463918000000004390ad051b124aa80000000007e86103e5d358d <|
  consChunk 288 0x8000000000000428541dcc608000000000287cd308fe69cd8000000003cba770bc2c601f <|
  0x80000000001e5732f3c4d03480000000001e38524f9c1a868000000000000001b65f1d75

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4811` pass. -/
theorem node4811_first : firstCheck 4811 node4811 = true := by
  cega

/-- The fields `13` to `24` of the node `4811` pass. -/
theorem node4811_second : fieldsCheck 13 12 4811 node4811 = true := by
  cega

/-- The stored value of the node `4812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4812 : ℕ :=
  consChunk 288 0x7fffffffffff199ea39af9a57ffffffffffdfb146ae216e6800000000001745c0f4e727b <|
  consChunk 288 0x7fffffffffff9ec9fba551d4800000000000b08fbe7a3e5f8000000000009a47543ec115 <|
  consChunk 288 0x80000000000050bf49b055d57fffffffffffd61839a39ba6800000000000557d7ad7681c <|
  consChunk 288 0x7fffffffffffe7d4d814af6f80000000000030bae79c6dad7fffffffffffd872c53b40d4 <|
  consChunk 288 0x8000000000001333f7c20a8b800000000000156dd077d4407fffffffffffe1df32485628 <|
  consChunk 288 0x8000000000000ef52fa52bb87fffffffffffe1d09b26560d7ffffffffffffafe5d4fb004 <|
  consChunk 288 0x80000000000008894a4fb14b7ffffffffffff21a9dc8da6d8000000000000b997ba169e9 <|
  consChunk 288 0x8000000000000f45ad0ec3db80000000000001e08d65709e8000000000001096e0dd295f <|
  consChunk 288 0x8000000d62c73bffc048dbee800000070943cbf244d2dd76800000000000026a4dd35980 <|
  consChunk 288 0x80000001b7ad526029bccd1d80000001da6f9ff92a779378800000047599518bf5f9dc81 <|
  consChunk 288 0x8000000016b5390dea1245d0800000007d0c8faf7bb2489180000000de77559021623118 <|
  consChunk 288 0x800000001dcffae44962c7c2800000002d6e49cd54cd906f800000006511cc944ea56a08 <|
  consChunk 288 0x8000000008c6672a6ff3731f8000000012a783780e22ff19800000000900896fc66da25e <|
  consChunk 288 0x800000000c489bf5e3974672800000000040f2ccfb17525780000000095c35b2662fa8e5 <|
  consChunk 288 0x8000000004a40ab110931eaf8000000004859db73b00d5a0800000000254ab71baec659a <|
  consChunk 288 0x800000000039593766ad105880000000044bbb0381e8a31a80000000008193b79d633568 <|
  consChunk 288 0x8000000000000444de49e79d8000000000287ca1a89b1a188000000003cde40b046e9f04 <|
  0x80000000001e91978074439380000000001e6fc413b28e348000000000000001bd82ded4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4812` pass. -/
theorem node4812_first : firstCheck 4812 node4812 = true := by
  cega

/-- The fields `13` to `24` of the node `4812` pass. -/
theorem node4812_second : fieldsCheck 13 12 4812 node4812 = true := by
  cega

/-- The stored value of the node `4813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4813 : ℕ :=
  consChunk 288 0x7fffffffffff14a964674a207ffffffffffdf0f7745dc22d8000000000017c3fe81020f1 <|
  consChunk 288 0x7fffffffffff9cea59578063800000000000b42934a6c36d8000000000009dc96dbe19f1 <|
  consChunk 288 0x800000000000521fb4206df87fffffffffffd5627931694780000000000057c3b18f954d <|
  consChunk 288 0x7fffffffffffe774c64213d18000000000003211e436f6897fffffffffffd788c7a70459 <|
  consChunk 288 0x80000000000013d81e6f457080000000000015e44c0ff3617fffffffffffe19bb6aec9df <|
  consChunk 288 0x8000000000000f442dced9ce7fffffffffffe11a47fd953d7ffffffffffffb0cde016cca <|
  consChunk 288 0x80000000000008b8c30894e07ffffffffffff218aa959ed38000000000000be104e464d9 <|
  consChunk 288 0x8000000000000f69fb8131b780000000000001a89a639044800000000000112f44098995 <|
  consChunk 288 0x8000000d7e7d615c26a5547e8000000719863437a798c45c8000000000000251b047be5f <|
  consChunk 288 0x80000001badc9bbd93794fc080000001dd5ea67298aff3e7800000047ad9f3fc30c5c324 <|
  consChunk 288 0x8000000016e204791045a68e800000007e35b7564c529c8f80000000df35e1bd845db48f <|
  consChunk 288 0x800000001e3ea2fcea56cf86800000002d9bbb4191fa18618000000065788ee12a6cf820 <|
  consChunk 288 0x8000000008d32fefb53110678000000012a143c89252b7ea800000000908f54ef74c1609 <|
  consChunk 288 0x800000000c6e30674368bd2880000000003f9657763ff65680000000096ccdc1241f14f7 <|
  consChunk 288 0x80000000049bcd45f13d8a3e8000000004899aa5db092d8e80000000025b48eb6e3f6c33 <|
  consChunk 288 0x80000000003792ad8290220180000000045eeb30c07509de80000000008464607b32fbdd <|
  consChunk 288 0x800000000000046213aa8b998000000000286b501e37a51f8000000003cf6a8368d6139d <|
  0x80000000001ecc20d11cd1de80000000001ea741e22d95a48000000000000001c4ac29b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4813` pass. -/
theorem node4813_first : firstCheck 4813 node4813 = true := by
  cega

/-- The fields `13` to `24` of the node `4813` pass. -/
theorem node4813_second : fieldsCheck 13 12 4813 node4813 = true := by
  cega

/-- The stored value of the node `4814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4814 : ℕ :=
  consChunk 288 0x7fffffffffff0fbb6fbbd2327ffffffffffde6e9537da6eb8000000000018423bb56e0ba <|
  consChunk 288 0x7fffffffffff9b0ee9232c30800000000000b7bd4a0d8143800000000000a147de3025d1 <|
  consChunk 288 0x800000000000537a590943837fffffffffffd4b09a5b1a678000000000005a0b4cd5aadb <|
  consChunk 288 0x7fffffffffffe7192a5e6cb58000000000003368e57645907fffffffffffd69d3edd952e <|
  consChunk 288 0x80000000000014803db3d5a08000000000001659c4b5fa567fffffffffffe15b56ed5208 <|
  consChunk 288 0x8000000000000f8f6e4c59fe7fffffffffffe0658ff6560f7ffffffffffffb1cf8e814a6 <|
  consChunk 288 0x80000000000008e597d9ec927ffffffffffff217fd77fee98000000000000c289cee047f <|
  consChunk 288 0x8000000000000f8a3821c90e800000000000016fe39768d180000000000011ca213afde5 <|
  consChunk 288 0x8000000d99241e4551a22b9c80000007296561351ec6a54280000000000002357e27f1e4 <|
  consChunk 288 0x80000001bdeccfb969f4fa5280000001e03baf8b3a88ec3a800000047ff4a6c5a4729897 <|
  consChunk 288 0x80000000170c0f38b4e79eea800000007f5b5966d059c77b80000000dfede2b97c5d5da5 <|
  consChunk 288 0x800000001eaba53905a3799b800000002dc9a1b992700cfb8000000065d7097f72928487 <|
  consChunk 288 0x8000000008df85c768d3f99d80000000129a2676daddb237800000000910277fc535d320 <|
  consChunk 288 0x800000000c92a321a5ae88b280000000003e30cdd0dcfbea80000000097e1cffe6a25c1e <|
  consChunk 288 0x8000000004939689f476e62580000000048d911b4b0184858000000002612b07b0a4dd5b <|
  consChunk 288 0x800000000035f015cd79c5118000000004729020559309d2800000000086f422e9dae06b <|
  consChunk 288 0x800000000000047ff707c2788000000000284ab0675436b58000000003d041a27355ad02 <|
  0x80000000001f06c663e22e9b80000000001edec2b146b8828000000000000001cbda2fd7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4814` pass. -/
theorem node4814_first : firstCheck 4814 node4814 = true := by
  cega

/-- The fields `13` to `24` of the node `4814` pass. -/
theorem node4814_second : fieldsCheck 13 12 4814 node4814 = true := by
  cega

/-- The stored value of the node `4815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4815 : ℕ :=
  consChunk 288 0x7fffffffffff0ad65314b1037ffffffffffddced4f05b43d8000000000018c052ecfad1f <|
  consChunk 288 0x7fffffffffff993849df7bd9800000000000bb4ad3e11a00800000000000a4c18dc644ca <|
  consChunk 288 0x80000000000054ceb0ed0af87fffffffffffd402f33391b98000000000005c53a58a06e5 <|
  consChunk 288 0x7fffffffffffe6c249c6a11d80000000000034bf6cebf2d07fffffffffffd5b05b5816a1 <|
  consChunk 288 0x800000000000152c3cef7e1d80000000000016ce101599d97fffffffffffe11e19486aac <|
  consChunk 288 0x8000000000000fd6ae8656ea7fffffffffffdfb2cad3140e7ffffffffffffb2e9eca84cd <|
  consChunk 288 0x800000000000090fa40b98807ffffffffffff2186d16c65e8000000000000c702fc1b8f3 <|
  consChunk 288 0x8000000000000fa648b5a0738000000000000136a16ed75780000000000012673be13298 <|
  consChunk 288 0x8000000db2adb8e4471112a08000000738d81dae73e8f2648000000000000215b67ac40e <|
  consChunk 288 0x80000001c0dc918df7af6a5a80000001e305f7daaeb2a52c8000000484e910b8ac4328bf <|
  consChunk 288 0x8000000017334681c838433c80000000807cf151dc09cf2c80000000e09f812aa3fe3890 <|
  consChunk 288 0x800000001f16b757d4cf6bff800000002df80564765d5ef680000000662d2d0c87016c2e <|
  consChunk 288 0x8000000008eb65ab6d6e6e7b800000001292465c6dbd51d280000000091622a4d578009f <|
  consChunk 288 0x800000000cb5d9752f85446b80000000003cc446ab6fff9d800000000990208adc5d48e7 <|
  consChunk 288 0x80000000048b7356b770267b800000000491827878596a958000000002664ae6b4617cc2 <|
  consChunk 288 0x800000000034727fc883f44b8000000004869d5d4e411cb58000000000893f8e382afee7 <|
  consChunk 288 0x800000000000049e8b32d3c08000000000281ccb1bd54fc98000000003d071c93025e59f <|
  0x80000000001f417f43b6598780000000001f163d030699dc8000000000000001d30f2e5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4815` pass. -/
theorem node4815_first : firstCheck 4815 node4815 = true := by
  cega

/-- The fields `13` to `24` of the node `4815` pass. -/
theorem node4815_second : fieldsCheck 13 12 4815 node4815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
