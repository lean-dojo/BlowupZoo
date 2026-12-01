/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0474
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3888` to `3895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3888` to `3895`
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

* `node3888` to `node3895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3888_first`, `_second` to `node3895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3888 : ℕ :=
  consChunk 288 0x7ffffffffffffd2a7743cb667ffffffffffffcd95d055a1a800000000000031b9ced8301 <|
  consChunk 288 0x7ffffffffffffe767b24324a80000000000001da7266400d80000000000002437de21320 <|
  consChunk 288 0x80000000000000f4a11d139c7fffffffffffff9a9f3ab6de800000000000012eaf453a08 <|
  consChunk 288 0x7fffffffffffffb53766e9e78000000000000085e24d24047fffffffffffff45a4c2aa14 <|
  consChunk 288 0x800000000000005ae1a33d41800000000000003eab9c70177fffffffffffff9c212df70c <|
  consChunk 288 0x800000000000001e279b58877fffffffffffffaacd6903617ffffffffffffff058ee7ab9 <|
  consChunk 288 0x80000000000000122ed76d4d7fffffffffffffc9e3ca6462800000000000003d9358dd26 <|
  consChunk 288 0x800000000000002d0011d1d1800000000000000c514101fd800000000000003c9aa0a567 <|
  consChunk 288 0x8000000321643c036671ca4c80000003038e453f47e2c5f67ffffffffffffff6a6427dae <|
  consChunk 288 0x800000012ed83a32e528c0f980000001b3c3e1eb5333a51f80000002963f18b9820df5b2 <|
  consChunk 288 0x800000000f73f2232f8ca0a08000000086f156beeef18caf80000000d911dd6fd3245696 <|
  consChunk 288 0x800000001f0d8bb018589ed0800000003999e7fcf2bb4599800000005d3dc82fc5e79358 <|
  consChunk 288 0x80000000043f7624a15764b4800000001245dbf64eca04d9800000000a74fdc716ee8350 <|
  consChunk 288 0x8000000009f5a28a43e665758000000000d62630fe632a56800000000e2e36d22978bf81 <|
  consChunk 288 0x80000000053183105c12f58e8000000004800b51c51e76ce8000000003072d6308bd1d35 <|
  consChunk 288 0x800000000063ace0f46f888780000000053c4f5a77217bf080000000009a31d90fefecd6 <|
  consChunk 288 0x80000000000000000fec37e480000000003bf7a4279b48418000000002e320f2c75baac6 <|
  0x800000000005416375c9c06c80000000000540c4547f23ff800000000000000001297d67

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3888` pass. -/
theorem node3888_first : firstCheck 3888 node3888 = true := by
  cega

/-- The fields `13` to `24` of the node `3888` pass. -/
theorem node3888_second : fieldsCheck 13 12 3888 node3888 = true := by
  cega

/-- The stored value of the node `3889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3889 : ℕ :=
  consChunk 288 0x7ffffffffffffd2ef485712c7ffffffffffffcdebceeedb380000000000003161f72206c <|
  consChunk 288 0x7ffffffffffffe7831b62a7880000000000001d81739d2c2800000000000024040a043ec <|
  consChunk 288 0x80000000000000f3dc8c39da7fffffffffffff9af9e28380800000000000012d8effd81a <|
  consChunk 288 0x7fffffffffffffb5569afa4f80000000000000859195d5527fffffffffffff462092e2f3 <|
  consChunk 288 0x800000000000005aa36eb1b4800000000000003e13bab0077fffffffffffff9c55c9c70a <|
  consChunk 288 0x800000000000001e3b965b647fffffffffffffab2dc491eb7ffffffffffffff0a937dea2 <|
  consChunk 288 0x800000000000001203819c327fffffffffffffc9f7741706800000000000003d3ca3c15d <|
  consChunk 288 0x800000000000002d03905ee6800000000000000c3336a52d800000000000003c804400d1 <|
  consChunk 288 0x800000031b97d6149b51821080000002fdce8fea0955ec9e7ffffffffffffff6b7fe6b41 <|
  consChunk 288 0x800000012d0c80572e02da2380000001b0fcff1e32b55d958000000291b8292bb57b73a7 <|
  consChunk 288 0x800000000f605aeb95e4e8b6800000008640a52071f8640180000000d7def9d0447f7201 <|
  consChunk 288 0x800000001ef2713a65c4879a80000000395d85a57b5a3d75800000005cce633c57c1f514 <|
  consChunk 288 0x8000000004342f9ac11539c180000000123c7daaf02d1293800000000a6ddfd7ed9a0f0b <|
  consChunk 288 0x8000000009ee5c28841afa598000000000d521ae3d44009a800000000e29784abc722d01 <|
  consChunk 288 0x8000000005370634c747415580000000047983375d84b4a680000000030c385c6a88180b <|
  consChunk 288 0x8000000000649f93c46b841080000000053f50fbdb61f8ea80000000009aad48d65a0a7e <|
  consChunk 288 0x80000000000000000fbe19ee80000000003c5e3730da4c678000000002e6dceb08e02f28 <|
  0x800000000005379dbd4a057680000000000536ff73c24b868000000000000000012749ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3889` pass. -/
theorem node3889_first : firstCheck 3889 node3889 = true := by
  cega

/-- The fields `13` to `24` of the node `3889` pass. -/
theorem node3889_second : fieldsCheck 13 12 3889 node3889 = true := by
  cega

/-- The stored value of the node `3890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3890 : ℕ :=
  consChunk 288 0x7ffffffffffffd3389df40ee7ffffffffffffce435b9710180000000000003108a6abd5e <|
  consChunk 288 0x7ffffffffffffe79f801ce1c80000000000001d5a9eb5d3a800000000000023cee94ab7c <|
  consChunk 288 0x80000000000000f30dd349d37fffffffffffff9b58bccab2800000000000012c62415d5b <|
  consChunk 288 0x7fffffffffffffb578eebad280000000000000853b7a91b87fffffffffffff46a417c6f5 <|
  consChunk 288 0x800000000000005a61a6d754800000000000003d7a37b9827fffffffffffff9c8e53ff75 <|
  consChunk 288 0x800000000000001e4e4cecb97fffffffffffffab91aabc0d7ffffffffffffff0f9fdcc37 <|
  consChunk 288 0x8000000000000011d6e4f8657fffffffffffffca0db7cccd800000000000003ce2ca51ff <|
  consChunk 288 0x800000000000002d0415b5e5800000000000000c141f7e0f800000000000003c62577bea <|
  consChunk 288 0x8000000315bfa66e2b7b89fa80000002f803e70878ed04a47ffffffffffffff6cab8a099 <|
  consChunk 288 0x800000012b3bd24eee2824b180000001ae2f239fa2e10c1a800000028d270280902d4dc2 <|
  consChunk 288 0x800000000f4c795425c7c7d480000000858d87030b32143d80000000d6a86f49b9508994 <|
  consChunk 288 0x800000001ed6441c14f9347f80000000391f9aed8d97a77f800000005c5d099f55afa6cb <|
  consChunk 288 0x800000000428d69c67e3aa228000000012323d9c508d839a800000000a6651a095cbbd45 <|
  consChunk 288 0x8000000009e6a6912f17beb58000000000d404eb86d1e1d6800000000e23f8d616e6c689 <|
  consChunk 288 0x80000000053c2c168517a36b800000000472d589d260d070800000000310f4a761c1ebce <|
  consChunk 288 0x8000000000659e042f87748680000000054207f6edfba93880000000009b25d07cfb8c4d <|
  consChunk 288 0x80000000000000000f8ff1f280000000003cd5db3ff7e3678000000002ea797952c630d9 <|
  0x8000000000052dd208a6b52a8000000000052d34994f6d1b80000000000000000125159e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3890` pass. -/
theorem node3890_first : firstCheck 3890 node3890 = true := by
  cega

/-- The fields `13` to `24` of the node `3890` pass. -/
theorem node3890_second : fieldsCheck 13 12 3890 node3890 = true := by
  cega

/-- The stored value of the node `3891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3891 : ℕ :=
  consChunk 288 0x7ffffffffffffd3836c530bb7ffffffffffffce9c6c90566800000000000030ade713a76 <|
  consChunk 288 0x7ffffffffffffe7bcdc0d23480000000000001d32ad2f77a8000000000000239882dad6d <|
  consChunk 288 0x80000000000000f2351a56c17fffffffffffff9bbbb8945e800000000000012b293d6b8c <|
  consChunk 288 0x7fffffffffffffb59e5545968000000000000084e011dc1e7fffffffffffff472f333388 <|
  consChunk 288 0x800000000000005a1c5eaf7b800000000000003cdf2304167fffffffffffff9ccaba1194 <|
  consChunk 288 0x800000000000001e5fc4f3777fffffffffffffabf907bcb17ffffffffffffff14b3b81cc <|
  consChunk 288 0x8000000000000011a905dc3a7fffffffffffffca268ae1bf800000000000003c85da327b <|
  consChunk 288 0x800000000000002d019e03ef800000000000000bf3ffb355800000000000003c40e26928 <|
  consChunk 288 0x800000030fdc00e3791b537580000002f22e9b15455567047ffffffffffffff6de6c0b98 <|
  consChunk 288 0x8000000129665920db72419680000001ab5a8356ede3c7af80000002888bed8783f0e18f <|
  consChunk 288 0x800000000f3850c03bdcbf6f8000000084d817676e177b6980000000d56e60db3bea4d59 <|
  consChunk 288 0x800000001eb90e96b5c6535d8000000038e0397f5e540770800000005be9d2f7556c0243 <|
  consChunk 288 0x80000000041d6b68745ba7da80000000122721075b4429ec800000000a5e56b9f98a39b4 <|
  consChunk 288 0x8000000009de82b788dfb68a8000000000d2cef45a6cad61800000000e1dbaee74eeea88 <|
  consChunk 288 0x800000000540f204ade78da980000000046c019a38ffba198000000003156033f785269e <|
  consChunk 288 0x800000000066a5ceb577e8e580000000054471c78791e1bd80000000009b991c1d6d3fa5 <|
  consChunk 288 0x80000000000000000f61c15580000000003d5d344868b4268000000002edf3a272532eb5 <|
  0x800000000005240174cb8dd78000000000052364e20d808380000000000000000122e04b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3891` pass. -/
theorem node3891_first : firstCheck 3891 node3891 = true := by
  cega

/-- The fields `13` to `24` of the node `3891` pass. -/
theorem node3891_second : fieldsCheck 13 12 3891 node3891 = true := by
  cega

/-- The stored value of the node `3892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3892 : ℕ :=
  consChunk 288 0x7ffffffffffffd3cfaac8b137ffffffffffffcef6f83a47280000000000003051c1d7bc1 <|
  consChunk 288 0x7ffffffffffffe7db2acd02880000000000001d09a487e5480000000000002360dd8fa8c <|
  consChunk 288 0x80000000000000f15289e8ef7fffffffffffff9c22c4c1948000000000000129e427f804 <|
  consChunk 288 0x7fffffffffffffb5c6c1627680000000000000847f72a58c7fffffffffffff47c1c686a2 <|
  consChunk 288 0x8000000000000059d3a99153800000000000003c428b85bc7fffffffffffff9d0ae9021f <|
  consChunk 288 0x800000000000001e7004f0567fffffffffffffac63c7d3777ffffffffffffff19cecce80 <|
  consChunk 288 0x800000000000001179e807dc7fffffffffffffca41e2369e800000000000003c25e09ec8 <|
  consChunk 288 0x800000000000002cfc259f5e800000000000000bd2dacc80800000000000003c1bec5ba0 <|
  consChunk 288 0x8000000309ed46b87d4f619480000002ec4f08f3a2c28ed47ffffffffffffff6f31417ce <|
  consChunk 288 0x80000001278c44b2927d5ba380000001a87f5af1df7b2fe58000000283e73f100a676920 <|
  consChunk 288 0x800000000f23e515ad1021fe800000008420756cd0bd74cb80000000d430f728e99a6638 <|
  consChunk 288 0x800000001e9adcb0026ec69780000000389f75b1574a1c1f800000005b74da592eb33762 <|
  consChunk 288 0x800000000411ee446598849c80000000121b2e88501a6f58800000000a55f372be787101 <|
  consChunk 288 0x8000000009d5f1ffc951defb8000000000d17efe5dc1f28f800000000e16c2215abbc48e <|
  consChunk 288 0x80000000054555d35a15e45a80000000046506c329f36ebb800000000319797af2ea6026 <|
  consChunk 288 0x800000000067b485bb38cd768000000005468c3184d5114f80000000009c04e0371e137f <|
  consChunk 288 0x80000000000000000f33898180000000003df2ce081014998000000002f14887cf39f137 <|
  0x8000000000051a2d485d0cff8000000000051991949c412280000000000000000120aa0a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3892` pass. -/
theorem node3892_first : firstCheck 3892 node3892 = true := by
  cega

/-- The fields `13` to `24` of the node `3892` pass. -/
theorem node3892_second : fieldsCheck 13 12 3892 node3892 = true := by
  cega

/-- The stored value of the node `3893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3893 : ℕ :=
  consChunk 288 0x7ffffffffffffd41d51d56017ffffffffffffcf52f635a9680000000000002ff43f3db88 <|
  consChunk 288 0x7ffffffffffffe7fa68b574880000000000001cdf896408f80000000000002327ff4976d <|
  consChunk 288 0x80000000000000f06641c8667fffffffffffff9c8dd39fb28000000000000128932b0e3d <|
  consChunk 288 0x7fffffffffffffb5f2294cb0800000000000008419ae2c957fffffffffffff485bba7358 <|
  consChunk 288 0x80000000000000598796b257800000000000003ba47efee47fffffffffffff9d4ed2886a <|
  consChunk 288 0x800000000000001e7f111cba7fffffffffffffacd1da48b67ffffffffffffff1ef0cc90a <|
  consChunk 288 0x8000000000000011498f98f17fffffffffffffca5fb548ef800000000000003bc2e99348 <|
  consChunk 288 0x800000000000002cf3a7750b800000000000000bb0b4c7f2800000000000003bf37ad740 <|
  consChunk 288 0x8000000303f3cd4ac8bf3be880000002e66582a1dcd2c8a17ffffffffffffff708abce9a <|
  consChunk 288 0x8000000125adbdd61f22571e80000001a59dde48dbf0ec6a800000027f39406a6ed4a976 <|
  consChunk 288 0x800000000f0f39cccd363867800000008366bc76f50593bf80000000d2f05535f6343b5b <|
  consChunk 288 0x800000001e7bba02b389868480000000385d628e991af85c800000005afe3855e6498e16 <|
  consChunk 288 0x8000000004065f80dd7fb8aa80000000120e6cd828fbd37c800000000a4d2c0b640acdcb <|
  consChunk 288 0x8000000009ccf5cbeb383c508000000000d014848682f822800000000e0f122e5c340ea3 <|
  consChunk 288 0x80000000054955a360562d4d80000000045de46fd767ff4380000000031d3f65c4b68e07 <|
  consChunk 288 0x800000000068c7e5dc7dcf39800000000548551177ac33fe80000000009c670b21d89df7 <|
  consChunk 288 0x80000000000000000f054be380000000003e9543583dafab8000000002f47557b76518c4 <|
  0x8000000000051056a3dff4ff8000000000050fbbd17b9f0a8000000000000000011e72df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3893` pass. -/
theorem node3893_first : firstCheck 3893 node3893 = true := by
  cega

/-- The fields `13` to `24` of the node `3893` pass. -/
theorem node3893_second : fieldsCheck 13 12 3893 node3893 = true := by
  cega

/-- The stored value of the node `3894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3894 : ℕ :=
  consChunk 288 0x7ffffffffffffd46c5bf132c7ffffffffffffcfb06038c0380000000000002f956586d28 <|
  consChunk 288 0x7ffffffffffffe81a93700cb80000000000001cb45ef1080800000000000022edec3cc79 <|
  consChunk 288 0x80000000000000ef7051eddb7fffffffffffff9cfcdda2698000000000000127365f0936 <|
  consChunk 288 0x7fffffffffffffb62089a6ff8000000000000083aecb38ba7fffffffffffff48fd05106b <|
  consChunk 288 0x8000000000000059382dabc8800000000000003b050994077fffffffffffff9d967111a6 <|
  consChunk 288 0x800000000000001e8ce916b97fffffffffffffad4333ade87ffffffffffffff24194acaf <|
  consChunk 288 0x80000000000000111801f0527fffffffffffffca80009919800000000000003b5cff521b <|
  consChunk 288 0x800000000000002ce81bf77d800000000000000b8d9312c4800000000000003bc78fa4eb <|
  consChunk 288 0x80000002fdefc7e05760aebf80000002e0723ad45739d4417ffffffffffffff71f2d10d0 <|
  consChunk 288 0x8000000123cada0996183f7980000001a2b628f57422820f800000027a821addbb790524 <|
  consChunk 288 0x800000000efa511872c461038000000082aafd283d41e74c80000000d1ac8e6ae7d04932 <|
  consChunk 288 0x800000001e5bafaa62179fa180000000381a0e27dffc3e55800000005a85fd8bbcf743a9 <|
  consChunk 288 0x8000000003fabf7cda7bf6fa800000001200e18b9e57f203800000000a4403f8123acf00 <|
  consChunk 288 0x8000000009c38f0f2975303a8000000000ce8f550756022f800000000e06ae24824dde36 <|
  consChunk 288 0x80000000054cef9f69c595978000000004569a21998cc5b4800000000320b1234ffbdbef <|
  consChunk 288 0x800000000069ddfc021d5cea800000000549ca2dea6bed2f80000000009cbde8630237a7 <|
  consChunk 288 0x80000000000000000ed709ee80000000003f435beec0f3958000000002f7773dad0fc17f <|
  0x800000000005067e43fdc22b80000000000505e4555022c48000000000000000011c3ad0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3894` pass. -/
theorem node3894_first : firstCheck 3894 node3894 = true := by
  cega

/-- The fields `13` to `24` of the node `3894` pass. -/
theorem node3894_second : fieldsCheck 13 12 3894 node3894 = true := by
  cega

/-- The stored value of the node `3895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3895 : ℕ :=
  consChunk 288 0x7ffffffffffffd4bcc5e20f57ffffffffffffd00f3266ffb80000000000002f35389c674 <|
  consChunk 288 0x7ffffffffffffe83baa394fe80000000000001c88269d973800000000000022b2a6a5bf2 <|
  consChunk 288 0x80000000000000ee70b71d7c7fffffffffffff9d6fe2af018000000000000125cdc6ee3e <|
  consChunk 288 0x7fffffffffffffb651e6fbbf80000000000000833ec3b7a97fffffffffffff49a5acd3ed <|
  consChunk 288 0x8000000000000058e56cbbdb800000000000003a6435c9c97fffffffffffff9de1c9cbdd <|
  consChunk 288 0x800000000000001e99869a4e7fffffffffffffadb7cedfdd7ffffffffffffff2947b1b79 <|
  consChunk 288 0x8000000000000010e54653cd7fffffffffffffcaa2c6db38800000000000003af42a5f37 <|
  consChunk 288 0x800000000000002cd978cae5800000000000000b697d2c55800000000000003b982825a9 <|
  consChunk 288 0x80000002f7e139642e6a255780000002da7537dd3e61c09b7ffffffffffffff736901594 <|
  consChunk 288 0x8000000121e3938fc4363866800000019fc8346fe8c367b08000000275c1ca80dfe7710d <|
  consChunk 288 0x800000000ee52b54f7b9e6608000000081ed38b6aef5f1ac80000000d065a0121aa2ccfb <|
  consChunk 288 0x800000001e3ac2bea603731f8000000037d57efa83a0cad3800000005a0c2ef156a4e682 <|
  consChunk 288 0x8000000003ef0ea6faf2c72f8000000011f2901a0b17ec53800000000a3a7d51af3b79d6 <|
  consChunk 288 0x8000000009b9bdffba1f7f758000000000ccef8f52f52dd5800000000dfd97afe0ca0f8b <|
  consChunk 288 0x80000000055021bd702db98480000000044f2772ca52d6ff800000000323cdf38b4cef5b <|
  consChunk 288 0x80000000006af535277d7a3580000000054ae913ba9a1dfc80000000009d082e7d6c9ffa <|
  consChunk 288 0x80000000000000000ea8c51b80000000003ffc1a09e16a158000000002fa4b5681d1e8e5 <|
  0x800000000004fca457b7157e800000000004fc0b4f154f028000000000000000011a01e1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3895` pass. -/
theorem node3895_first : firstCheck 3895 node3895 = true := by
  cega

/-- The fields `13` to `24` of the node `3895` pass. -/
theorem node3895_second : fieldsCheck 13 12 3895 node3895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
