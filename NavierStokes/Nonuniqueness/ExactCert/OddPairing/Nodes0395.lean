/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0383
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3160` to `3167` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3160` to `3167`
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

* `node3160` to `node3167`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3160_first`, `_second` to `node3167_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3160`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3160 : ℕ :=
  consChunk 288 0x80000000000bbc1b0fcd7023800000000012dad541641e107ffffffffff436ba11e7aab8 <|
  consChunk 288 0x8000000000051d767237ab187ffffffffff900de98081ca07ffffffffff895767a0cae1b <|
  consChunk 288 0x7ffffffffffca8208ce48c4c800000000001bb04028ff1047ffffffffffc3806293a7ad9 <|
  consChunk 288 0x80000000000109a695f7d0967ffffffffffe19730a54a1e58000000000024903c8e0d1db <|
  consChunk 288 0x7ffffffffffedd74cf5a7b9d7ffffffffffefe4631ac23bb8000000000014fde2ff459c9 <|
  consChunk 288 0x7fffffffffff8fcdf2b7583d80000000000139e088b8c5e6800000000000115f63a54f2c <|
  consChunk 288 0x7fffffffffffd7700a6411da800000000000a4006dec11187fffffffffff5484fa9f96f3 <|
  consChunk 288 0x7fffffffffff77f22404fc8a7fffffffffffe5e59191f3587fffffffffff29afa1847724 <|
  consChunk 288 0x800000791867f981a8d0b960800000317fec43a9720336d08000000000000f096cbf71fb <|
  consChunk 288 0x80000010e3d1918e69ad3bf080000012bf3fa75a893a43ec800000302e467f01982b7e20 <|
  consChunk 288 0x80000000fea75affaad3ae0f80000004ec14b92ec746f0fc800000090e423662ecb5ffc6 <|
  consChunk 288 0x80000001400440eeb6549e2e80000001ccaddd67e9cdf96280000003ded442b20b3b4c9f <|
  consChunk 288 0x8000000058e6dcc3a2958a1b800000009ca5f1517315fd39800000005d12680f437e6b44 <|
  consChunk 288 0x8000000082bc0af7a23f4b498000000000a56501e9049e568000000070cecf7760a12b2f <|
  consChunk 288 0x8000000024ecd0a1296110ab8000000028437b0ee8bc558a8000000011f0ee1af902aacb <|
  consChunk 288 0x8000000000e65d4a8c2adf76800000003cb759d306e21bf88000000002864a6670d35d0e <|
  consChunk 288 0x8000000000001305b416eaa6800000000054080ec3080c3e800000001a615d6962c6d3f6 <|
  0x80000000004ad84fb448097d80000000004c66851e80a8098000000000000003b9feef4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3160` pass. -/
theorem node3160_first : firstCheck 3160 node3160 = true := by
  cega

/-- The fields `13` to `24` of the node `3160` pass. -/
theorem node3160_second : fieldsCheck 13 12 3160 node3160 = true := by
  cega

/-- The stored value of the node `3161`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3161 : ℕ :=
  consChunk 288 0x80000000000b54c748e09d4b80000000001226cf0d11b6277ffffffffff4aeba4882962a <|
  consChunk 288 0x800000000004f18ecc527bca7ffffffffff9423e5378c0267ffffffffff8d82384fa218f <|
  consChunk 288 0x7ffffffffffcc562f0d62fdd800000000001abd41d96e69e7ffffffffffc5c6159b2b3bc <|
  consChunk 288 0x800000000001020007154b347ffffffffffe2c3e63b90028800000000002345da86a2811 <|
  consChunk 288 0x7ffffffffffee923d1adaa3b7fffffffffff07007be06d2480000000000144cd3a1771a4 <|
  consChunk 288 0x7fffffffffff92f7c6807d4f8000000000012ef16585423a8000000000001097c1a9bcf3 <|
  consChunk 288 0x7fffffffffffd8ef78ea98ba8000000000009e01ec0b32d27fffffffffff5a15b54af8ab <|
  consChunk 288 0x7fffffffffff7bb36ef9146e7fffffffffffe6cf4567f84f7fffffffffff31e7e1c3b231 <|
  consChunk 288 0x80000075492ec9a9370be4808000002fdb4edf977db08aa08000000000000e539a5d8820 <|
  consChunk 288 0x800000105cfe380fba33b4248000001232e550053eeddd2c8000002ece8324d0814028b0 <|
  consChunk 288 0x80000000f7b19a024ef8875580000004c2507fba4efdca6280000008d014e245520becd6 <|
  consChunk 288 0x8000000134e9f55ac180e06280000001bf20ff54ce74852480000003c35a9d9ad62ab64d <|
  consChunk 288 0x80000000567219db8b89fe4f8000000098c961acdbbc9a67800000005b2570761c760f4e <|
  consChunk 288 0x800000007f05e022481c3acc80000000009fc45acfd4671b800000006c822a740c65b206 <|
  consChunk 288 0x8000000023cdacdd317f1c7a800000002737249bb75064db80000000119b710af19f252e <|
  consChunk 288 0x8000000000e1f4cb8a4f8739800000003aa15de874277006800000000273b0488d211ced <|
  consChunk 288 0x80000000000012861f617c5380000000004e928cbb87c1df8000000019ed4d49778120c4 <|
  0x80000000004a4f5dd0d02b3180000000004bd1d6dd9c25b68000000000000003a66a7e0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3161` pass. -/
theorem node3161_first : firstCheck 3161 node3161 = true := by
  cega

/-- The fields `13` to `24` of the node `3161` pass. -/
theorem node3161_second : fieldsCheck 13 12 3161 node3161 = true := by
  cega

/-- The stored value of the node `3162`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3162 : ℕ :=
  consChunk 288 0x80000000000aeeb29877547180000000001175ad8ab435247ffffffffff524452b16a7fe <|
  consChunk 288 0x800000000004c6211888e53b7ffffffffff982a53a364e427ffffffffff919f2a8e254ad <|
  consChunk 288 0x7ffffffffffce25038d9f6ca8000000000019ccb4b64678b7ffffffffffc8022c877689f <|
  consChunk 288 0x800000000000fa54a82229ac7ffffffffffe3eb9039da6f080000000000220041a680d16 <|
  consChunk 288 0x7ffffffffffef4950c95f5eb7fffffffffff0fa358a231ef80000000000139df3fbbcefd <|
  consChunk 288 0x7fffffffffff9624cf52b15b800000000001241e0f87d3ff8000000000000fd9fcc652b4 <|
  consChunk 288 0x7fffffffffffda68059c0a6780000000000098260e1a6a937fffffffffff5f99483e36c5 <|
  consChunk 288 0x7fffffffffff7f6f354643927fffffffffffe7b19af565e97fffffffffff3a04d72ae8d5 <|
  consChunk 288 0x80000071826bfec0fb48ad008000002e3bfb2b13191c94208000000000000da072299097 <|
  consChunk 288 0x8000000fd74c4f857f70485880000011a76a4f42d4df37b88000002d70c193dd9f61e988 <|
  consChunk 288 0x80000000f0bad4040dfae062800000049908eff490d8e2d780000008921cc4c4aeb3c9c4 <|
  consChunk 288 0x8000000129eec4497e3dcad980000001b1b5fe0deb4ad62580000003a7f5f4456e247d0f <|
  consChunk 288 0x8000000053fed7542af874b28000000094f268f6557186d680000000592f1a69d2b6c395 <|
  consChunk 288 0x800000007b4f138e806095f980000000009a8568b472a69580000000684a92af729e247f <|
  consChunk 288 0x8000000022b5b4f123aa85e380000000262b8551038324738000000011435b2f83f78a38 <|
  consChunk 288 0x8000000000dde046572592bb80000000388dcd5032e29554800000000261339e370daf43 <|
  consChunk 288 0x800000000000120ac2c2d4de80000000004942fee46632b5800000001978ad016726ce90 <|
  0x800000000049ba16bafc866380000000004b3102eac56c2b800000000000000393043fd9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3162` pass. -/
theorem node3162_first : firstCheck 3162 node3162 = true := by
  cega

/-- The fields `13` to `24` of the node `3162` pass. -/
theorem node3162_second : fieldsCheck 13 12 3162 node3162 = true := by
  cega

/-- The stored value of the node `3163`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3163 : ℕ :=
  consChunk 288 0x80000000000a8a04b105a956800000000010c7aaa584db0f7ffffffffff5973d90459a6e <|
  consChunk 288 0x8000000000049b3ef6d4c46d7ffffffffff9c1fcfa7efd367ffffffffff95acb15951183 <|
  consChunk 288 0x7ffffffffffcfedcea8b07a28000000000018df01209cf4f7ffffffffffca33ee034c0eb <|
  consChunk 288 0x800000000000f2a951a4de557ffffffffffe50dcd77b68968000000000020bfe3a8ec090 <|
  consChunk 288 0x7ffffffffffeffc550418b9c7fffffffffff182b283f079d8000000000012f17fca02c87 <|
  consChunk 288 0x7fffffffffff995345caa71b800000000001196b43905e708000000000000f2597e7765d <|
  consChunk 288 0x7fffffffffffdbd998c79c4c800000000000926dcf5bfd1b7fffffffffff650d457c4bfe <|
  consChunk 288 0x7fffffffffff83243aeb240e7fffffffffffe88c79c3979b7fffffffffff4202f36acfb8 <|
  consChunk 288 0x8000006dc58e8a96b41ecc108000002ca2863d8b2eedba508000000000000cf07656fb8d <|
  consChunk 288 0x8000000f52ed9c6d961b7460800000111d03fdaa4edc9f0c8000002c1585d4c7668c8770 <|
  consChunk 288 0x80000000e9c639f63f4a63c480000004704c4292bfbc73ad80000008547220809ec5d088 <|
  consChunk 288 0x800000011f16eaefd884198f80000001a47154da5fc7f71c800000038cb1512a4aceb7c7 <|
  consChunk 288 0x80000000518e1a9fffcd3b748000000091221919a3ec11548000000057306ef86b4e8a8c <|
  consChunk 288 0x8000000077996d45543e6ca8800000000095a12e7a380799800000006429541c683beb56 <|
  consChunk 288 0x8000000021a4f7d1240eefb68000000025210888cd666ec78000000010e8d2f8fe63d133 <|
  consChunk 288 0x8000000000da1e84e634f14980000000367dcca27560b46680000000024ed3acbf84f01a <|
  consChunk 288 0x8000000000001193724107638000000000441e93e3455570800000001903829fbfafb1d0 <|
  0x800000000049193450609cc480000000004a84c34f65afe980000000000000037fcd4889

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3163` pass. -/
theorem node3163_first : firstCheck 3163 node3163 = true := by
  cega

/-- The fields `13` to `24` of the node `3163` pass. -/
theorem node3163_second : fieldsCheck 13 12 3163 node3163 = true := by
  cega

/-- The stored value of the node `3164`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3164 : ℕ :=
  consChunk 288 0x80000000000a26e18e37bc328000000000101cfa0a11db407ffffffffff6078a44034d5d <|
  consChunk 288 0x80000000000470f86fe89d567ffffffffffa00318f383e0d7ffffffffff99a965f75aa8d <|
  consChunk 288 0x7ffffffffffd1afe9720ac8e8000000000017f4866e394fe7ffffffffffcc5ab535e8090 <|
  consChunk 288 0x800000000000eb028ccdfc0b7ffffffffffe62a477a11f1c800000000001f852671d5b5f <|
  consChunk 288 0x7fffffffffff0ab1dbf7e0cb7fffffffffff20949c9fee6e800000000001247acfa263a6 <|
  consChunk 288 0x7fffffffffff9c817922a4b88000000000010edd582731138000000000000e7a186719c9 <|
  consChunk 288 0x7fffffffffffdd441c6609ae8000000000008cd9f8c3f12d7fffffffffff6a6f74a7f4dd <|
  consChunk 288 0x7fffffffffff86d15b48d61b7fffffffffffe95fd704b1177fffffffffff49defb92db81 <|
  consChunk 288 0x8000006a13ef78f3d702a1a08000002b0f79ae457e4d4d588000000000000c441ef43ee8 <|
  consChunk 288 0x8000000ed010f9c136a80b508000001093e4faa408ee26188000002abd4d4af43ff5f310 <|
  consChunk 288 0x80000000e2d6e22e87702dc5800000044827b39c9ebc19a780000008172c2812c9dec462 <|
  consChunk 288 0x8000000114665ec6526bf607800000019757350a08f94b008000000371974533f0f50485 <|
  consChunk 288 0x800000004f20ded6b213ceae800000008d59757298d2d60e80000000552a7a3e96aba771 <|
  consChunk 288 0x8000000073e6a72e21f7df7d80000000009110e97229042780000000601f96e5baf39358 <|
  consChunk 288 0x80000000209b7c86d8089cd0800000002418153dd5447ec780000000108c01581cd8fc65 <|
  consChunk 288 0x8000000000d6adf43bde1e1280000000347272f142710a6480000000023c902a6bf99371 <|
  consChunk 288 0x8000000000001120030b4e1b80000000003f29f61bfbe72180000000188dd5055e0ee589 <|
  0x8000000000486d6cf4f00cb4800000000049cdce974cca8680000000000000036cc69abd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3164` pass. -/
theorem node3164_first : firstCheck 3164 node3164 = true := by
  cega

/-- The fields `13` to `24` of the node `3164` pass. -/
theorem node3164_second : fieldsCheck 13 12 3164 node3164 = true := by
  cega

/-- The stored value of the node `3165`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3165 : ℕ :=
  consChunk 288 0x800000000009c56996df4ba780000000000f75c96974ed2a7ffffffffff67515d62e9160 <|
  consChunk 288 0x800000000004475c03239f9c7ffffffffffa3d3128a0bc9a7ffffffffff9d940688e23a1 <|
  consChunk 288 0x7ffffffffffd36abd253107d80000000000170d9b3093ec07ffffffffffce75f0e3ed834 <|
  consChunk 288 0x800000000000e364947768b47ffffffffffe740b205071a2800000000001e50648a4d2b5 <|
  consChunk 288 0x7fffffffffff155858b474877fffffffffff28dcb697e32a8000000000011a0abe8c307d <|
  consChunk 288 0x7fffffffffff9fadcf5db4f6800000000001047840731d078000000000000dd706a5913e <|
  consChunk 288 0x7fffffffffffdea77bec8972800000000000876b2471e9a97fffffffffff6fbdd1444829 <|
  consChunk 288 0x7fffffffffff8a75880ae66d7fffffffffffea2bb42b165f7fffffffffff519605bb5305 <|
  consChunk 288 0x800000666ed16791b11eea608000002983538a3cb95754008000000000000b9bd9adcb65 <|
  consChunk 288 0x8000000e4ee2467a9f0b7868800000100c3d132b30ec530480000029688e6ea50697c808 <|
  consChunk 288 0x80000000dbefc59b2de202a78000000420a780822d87b5ea80000007da60f03adfdabfb6 <|
  consChunk 288 0x8000000109e0cc5d071d1433800000018a6b8589e95ec7848000000356b1e16ed53f62a5 <|
  consChunk 288 0x800000004cb813e82b28f40380000000899972f736c5e15b80000000531e49e8171e4f33 <|
  consChunk 288 0x8000000070386b6dfc0b303d80000000008cce13cf883a82800000005c2e600a57f89c67 <|
  consChunk 288 0x800000001f9942e25ad830488000000023110db96315c72180000000102d11932bcb5a12 <|
  consChunk 288 0x8000000000d38cab05501df480000000326cc8b6d499c47180000000022a693cf6f7b9ec <|
  consChunk 288 0x80000000000010b04b8b371c80000000003a6943097c502f800000001817ac0a8bc8d076 <|
  0x800000000047b77355f8d4478000000000490cd7931f683c800000000000000359f12823

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3165` pass. -/
theorem node3165_first : firstCheck 3165 node3165 = true := by
  cega

/-- The fields `13` to `24` of the node `3165` pass. -/
theorem node3165_second : fieldsCheck 13 12 3165 node3165 = true := by
  cega

/-- The stored value of the node `3166`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3166 : ℕ :=
  consChunk 288 0x80000000000965b9c13d4e9480000000000ed240be78699e7ffffffffff6dfce67a934e7 <|
  consChunk 288 0x8000000000041e76b5b8bc027ffffffffffa78ec13a843617ffffffffffa16b748521ad4 <|
  consChunk 288 0x7ffffffffffd51dc2850277a80000000000162a8d84172b87ffffffffffd08522846fad4 <|
  consChunk 288 0x800000000000dbd356ae15da7ffffffffffe850caa4b8e2e800000000001d21eda586e96 <|
  consChunk 288 0x7fffffffffff1fb6d37166b77fffffffffff3100c30c4afd8000000000010fca7a286132 <|
  consChunk 288 0x7fffffffffffa2d6c5329bf3800000000000fa3f8f7e88fb8000000000000d3bee67d433 <|
  consChunk 288 0x7fffffffffffe003a446b9668000000000008221c13a3bc67fffffffffff74f688db6969 <|
  consChunk 288 0x7fffffffffff8e0fc80ff2e07fffffffffffeaf01da7bd597fffffffffff5925765e2a1e <|
  consChunk 288 0x80000062d76027cc048b2a8080000027fe86606075896a908000000000000af809a2e8b1 <|
  consChunk 288 0x8000000dcf8a5940b27a4fc08000000f86392db94c3902d08000002817b897decc56cd30 <|
  consChunk 288 0x80000000d513bd647fc3e00f80000003f9d6e7a832722bad800000079e25647122f37ff6 <|
  consChunk 288 0x80000000ff8996be86dadf78800000017db1e2ca4310bcd6800000033c0ab1e22150338c <|
  consChunk 288 0x800000004a549df15f49b09f8000000085e2f85aaff93fa780000000510cebc4191e0d1c <|
  consChunk 288 0x800000006c9052fb2b54dc67800000000088d2666ceb5632800000005856922bf3582b8b <|
  consChunk 288 0x800000001e9e4426ab9870f080000000220c4f4e96e75707800000000fcc31119cc7dfd6 <|
  consChunk 288 0x8000000000d0b86ff791c20b80000000306dc6f2f137a6e08000000002185f772cb93fed <|
  consChunk 288 0x80000000000010442372c812800000000035e00581e59ee28000000017a1109c78b22905 <|
  0x800000000046f7f626ce7170800000000048428cffd1e7388000000000000003474dd359

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3166` pass. -/
theorem node3166_first : firstCheck 3166 node3166 = true := by
  cega

/-- The fields `13` to `24` of the node `3166` pass. -/
theorem node3166_second : fieldsCheck 13 12 3166 node3166 = true := by
  cega

/-- The stored value of the node `3167`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3167 : ℕ :=
  consChunk 288 0x80000000000907ebb94071f980000000000e3282940c83a97ffffffffff747a57651190e <|
  consChunk 288 0x800000000003f65422d5d8327ffffffffffab354a03497fb7ffffffffffa52eb325b7300 <|
  consChunk 288 0x7ffffffffffd6c8812e424bd80000000000154ba366945cb7ffffffffffd287dd4d2a043 <|
  consChunk 288 0x800000000000d45276b752b47ffffffffffe95a582ec399b800000000001bfa072c630a0 <|
  consChunk 288 0x7fffffffffff29cbb73694377fffffffffff38fe57fe3e8780000000000105bc629036e9 <|
  consChunk 288 0x7fffffffffffa5faedbaf6fe800000000000f0367bcfeec58000000000000ca85f01d16f <|
  consChunk 288 0x7fffffffffffe15883f022d38000000000007cfe163167987fffffffffff7a17f910fe37 <|
  consChunk 288 0x7fffffffffff919f365742847fffffffffffebad29d1ae367fffffffffff608afd6736ab <|
  consChunk 288 0x8000005f4eb084da7cd5aa6080000026817961c427d6dc508000000000000a5907509e8f <|
  consChunk 288 0x8000000d522ef93a679c7e788000000f02033a366b90cc8c80000026cb33d83f9aee3b88 <|
  consChunk 288 0x80000000ce4580ebaca0aa2280000003d3c028f5a5376dc880000007628d3d531e3e0090 <|
  consChunk 288 0x80000000f563d7494f54751580000001712d9eb867c6603d8000000321aab9579eef3cdd <|
  consChunk 288 0x8000000047f754b1da612fe9800000008236de1418eeb972800000004ef76c6657cb94b2 <|
  consChunk 288 0x8000000068efe460a4c805d480000000008517da42c994f8800000005498ee7ee63234a1 <|
  consChunk 288 0x800000001daa73a8a455f49680000000210a322275af6c29800000000f698f1c63f0b85b <|
  consChunk 288 0x8000000000ce2ec039f9fd89800000002e765675e6a4929780000000020673d64fbc079f <|
  consChunk 288 0x8000000000000fdb63c7ca908000000000319132ffaadd8980000000172a0ccfc5e1b141 <|
  0x8000000000462f9fe2b7e8028000000000476f9969574ae1800000000000000334dd6d52

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3167` pass. -/
theorem node3167_first : firstCheck 3167 node3167 = true := by
  cega

/-- The fields `13` to `24` of the node `3167` pass. -/
theorem node3167_second : fieldsCheck 13 12 3167 node3167 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
