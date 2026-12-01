/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0541
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4424` to `4431` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4424` to `4431`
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

* `node4424` to `node4431`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4424_first`, `_second` to `node4431_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4424`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4424 : ℕ :=
  consChunk 288 0x80000000000004491df2b6f38000000000000553328f25547ffffffffffffa5945bdd1fc <|
  consChunk 288 0x8000000000000205f6c8169a7ffffffffffffd8f11ea88ab7ffffffffffffce3d48ba245 <|
  consChunk 288 0x7ffffffffffffec9c530365580000000000000833ae709177ffffffffffffe75d9a0d3b9 <|
  consChunk 288 0x800000000000005b287ac8df7fffffffffffff568a549c1180000000000000e44bd490d9 <|
  consChunk 288 0x7fffffffffffff8356443d1d7fffffffffffffa057372398800000000000008860ac2e5f <|
  consChunk 288 0x7fffffffffffffd2e96351ca800000000000006b5adda6e1800000000000000a0b0c3209 <|
  consChunk 288 0x7fffffffffffffeaf779638f8000000000000042ad7866477fffffffffffffbadc899a4c <|
  consChunk 288 0x7fffffffffffffca462438b77ffffffffffffff3003d30e17fffffffffffffb985f5a79f <|
  consChunk 288 0x800000055f87e411f723bb25800000063fa956d7078afeb380000000000000055d47da76 <|
  consChunk 288 0x80000000ddc6c7a52f29b49680000001942382ccde4f2a7e800000034a7bb2d4d23e6cbd <|
  consChunk 288 0x8000000009d4f625423a681a8000000056aa9e60d9351d99800000008ef46600057d866e <|
  consChunk 288 0x800000001274aef4264af7798000000023d43342666fa4ca800000003d1ce007d81131f7 <|
  consChunk 288 0x80000000067c766776af36b88000000009efdaadd52b9cd28000000004f14bebdf815ed1 <|
  consChunk 288 0x8000000005ddb6e70543ddea80000000003b34510ba0a85f8000000008150a973d9cdb13 <|
  consChunk 288 0x8000000003006fe1ec001a2680000000024c8baa50d1b3468000000001615c577a7133d5 <|
  consChunk 288 0x800000000035af1e9dd406d08000000003d1f18c59d7e08880000000003b3a9e133f40eb <|
  consChunk 288 0x8000000000000000516873698000000000268cd13ec8bbad8000000002598852f987851f <|
  0x8000000000097788815490a680000000000978402c9eb56280000000000000000330f7a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4424` pass. -/
theorem node4424_first : firstCheck 4424 node4424 = true := by
  cega

/-- The fields `13` to `24` of the node `4424` pass. -/
theorem node4424_second : fieldsCheck 13 12 4424 node4424 = true := by
  cega

/-- The stored value of the node `4425`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4425 : ℕ :=
  consChunk 288 0x80000000000004470396ed898000000000000552fc0d67127ffffffffffffa5789664539 <|
  consChunk 288 0x800000000000020559d249b27ffffffffffffd90626358b87ffffffffffffce600f79828 <|
  consChunk 288 0x7ffffffffffffeca94764a0e8000000000000083040620687ffffffffffffe766d3f3dfb <|
  consChunk 288 0x800000000000005b0426a1b57fffffffffffff56d4c2158180000000000000e39007978f <|
  consChunk 288 0x7fffffffffffff8377c5c1cb7fffffffffffffa09502e840800000000000008866ddfa0f <|
  consChunk 288 0x7fffffffffffffd32b699fda800000000000006b185a64cc8000000000000009e269c2d6 <|
  consChunk 288 0x7fffffffffffffead4e8b23f8000000000000042550002e37fffffffffffffbadcbe938e <|
  consChunk 288 0x7fffffffffffffca4e9ac5b17ffffffffffffff31aa2afda7fffffffffffffb9b17ee75a <|
  consChunk 288 0x8000000559b744e985855c97800000063a548cbe4839b66f80000000000000051ae4ce46 <|
  consChunk 288 0x80000000dc89c26421a237d88000000191d83161e3412aad8000000346102ffb2c72e944 <|
  consChunk 288 0x8000000009c9d94ca1f89de980000000564a0b13d9f756cd800000008e409423b673cd01 <|
  consChunk 288 0x800000001255ce75925d50998000000023a17c0d2d267c29800000003cd647f2a71d0fe6 <|
  consChunk 288 0x80000000067310a49a2e9ba48000000009e25a96a185d06f8000000004e898ae975b52b1 <|
  consChunk 288 0x8000000005d5ca3bd01643e580000000003ad5dd15c468ff80000000080b18487eb98663 <|
  consChunk 288 0x8000000002fe15ad02f47a6c80000000024aad7ac16f0c86800000000160427ee189ee5e <|
  consChunk 288 0x8000000000360de762f2d76b8000000003cf266500c55c9880000000003bc64b8ef9aeb9 <|
  consChunk 288 0x8000000000000000529cc6e48000000000267db4ed9ab6718000000002549d97101c1e4a <|
  0x8000000000097db973f6262c8000000000097e6cfe31173a800000000000000003301617

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4425` pass. -/
theorem node4425_first : firstCheck 4425 node4425 = true := by
  cega

/-- The fields `13` to `24` of the node `4425` pass. -/
theorem node4425_second : fieldsCheck 13 12 4425 node4425 = true := by
  cega

/-- The stored value of the node `4426`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4426 : ℕ :=
  consChunk 288 0x8000000000000444b4a0feba800000000000055286c1f9e17ffffffffffffa560a270726 <|
  consChunk 288 0x8000000000000204aad12e687ffffffffffffd91c902ea9a7ffffffffffffce84fa09461 <|
  consChunk 288 0x7ffffffffffffecb735b6f058000000000000082c71b65fe7ffffffffffffe7711ee2d4f <|
  consChunk 288 0x800000000000005adde25b567fffffffffffff5723e2590280000000000000e2ca74677e <|
  consChunk 288 0x7fffffffffffff839f0d1f747fffffffffffffa0d77bc3a9800000000000008869436f2b <|
  consChunk 288 0x7fffffffffffffd371f1593f800000000000006ad0bd37b48000000000000009bad5be28 <|
  consChunk 288 0x7fffffffffffffeab48e850e8000000000000041f90db87d7fffffffffffffbadefb77c3 <|
  consChunk 288 0x7fffffffffffffca58041b9c7ffffffffffffff338af28327fffffffffffffb9def82bfa <|
  consChunk 288 0x8000000553e737f7489a3cd08000000634fc1a0286fbee8c8000000000000004d682f88d <|
  consChunk 288 0x80000000db4f54d41e9c8f37800000018f917a29e93593fc8000000341a9d8cb39570e58 <|
  consChunk 288 0x8000000009bec6f51627abf68000000055e9ee54d0cbd72a800000008d8df360a26f2b49 <|
  consChunk 288 0x8000000012372e89b6904d0e80000000236efd2d66a487bb800000003c8ff4a8cbdb6e38 <|
  consChunk 288 0x800000000669b44e421850d58000000009d50d91d937e8008000000004e0032e9fb03200 <|
  consChunk 288 0x8000000005cdf0e6bdea713980000000003a761ae47a8d4f80000000080139bb2ba83474 <|
  consChunk 288 0x8000000002fbc2c88a7b8a62800000000248d462fa82a9cc80000000015f2e9d1b0cea99 <|
  consChunk 288 0x80000000003668bc6b7f55fd8000000003cc4847eda2705080000000003c50542809e55e <|
  consChunk 288 0x800000000000000053d7e4c88000000000266ea3982d0def80000000024fb041c7177499 <|
  0x80000000000983d3a9eb2c7480000000000984830273e68c8000000000000000032f4294

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4426` pass. -/
theorem node4426_first : firstCheck 4426 node4426 = true := by
  cega

/-- The fields `13` to `24` of the node `4426` pass. -/
theorem node4426_second : fieldsCheck 13 12 4426 node4426 = true := by
  cega

/-- The stored value of the node `4427`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4427 : ℕ :=
  consChunk 288 0x800000000000044230e4e5558000000000000551d2491cc57ffffffffffffa54c87a5ffd <|
  consChunk 288 0x8000000000000203e9a3961e7ffffffffffffd9345cdb1297ffffffffffffceac088b448 <|
  consChunk 288 0x7ffffffffffffecc61f13f2880000000000000828419368c7ffffffffffffe77c7d8812b <|
  consChunk 288 0x800000000000005ab5aaf51b7fffffffffffff5777ae223280000000000000e1fb27dca8 <|
  consChunk 288 0x7fffffffffffff83cc3dae4e7fffffffffffffa11e9c4370800000000000008867c1bdff <|
  consChunk 288 0x7fffffffffffffd3bd007efe800000000000006a83fb4e7e800000000000000994660327 <|
  consChunk 288 0x7fffffffffffffea9685a602800000000000004199b95f0b7fffffffffffffbae348448b <|
  consChunk 288 0x7fffffffffffffca62676e127ffffffffffffff35a6a4c0c7fffffffffffffba0e50747e <|
  consChunk 288 0x800000054e17a6a0acaf8ec9800000062f9fdd9cbf5941508000000000000004903f8629 <|
  consChunk 288 0x80000000da177124eae7763d800000018d4f4dc8572a2af3800000033d489e509ab04913 <|
  consChunk 288 0x8000000009b3be781f4cee2f80000000558a4244efc92607800000008cdc79403f348c6d <|
  consChunk 288 0x800000001218cd8a1a28179580000000233cb3a67b643cac800000003c49e1e99517f999 <|
  consChunk 288 0x80000000066061c7dafd30978000000009c7f1029a6ec4b38000000004d78a9e958cc94d <|
  consChunk 288 0x8000000005c62ad5ede2401880000000003a153785b961798000000007f76d5b7334c3a8 <|
  consChunk 288 0x8000000002f975f30bcbfdd3800000000247006a402e29de80000000015e20c71890d8f1 <|
  consChunk 288 0x800000000036bffe321c0bb78000000003c956fdbb6cf05580000000003cd89854107d3f <|
  consChunk 288 0x80000000000000005519edf78000000000265fb6159bb35e80000000024ac16007d80e5d <|
  0x80000000000989d71800a7c78000000000098a822e0825f88000000000000000032e8884

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4427` pass. -/
theorem node4427_first : firstCheck 4427 node4427 = true := by
  cega

/-- The fields `13` to `24` of the node `4427` pass. -/
theorem node4427_second : fieldsCheck 13 12 4427 node4427 = true := by
  cega

/-- The stored value of the node `4428`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4428 : ℕ :=
  consChunk 288 0x800000000000043f780009458000000000000550de0460e07ffffffffffffa53c5132bfd <|
  consChunk 288 0x800000000000020316039d567ffffffffffffd94d8f117c07ffffffffffffced53e078ad <|
  consChunk 288 0x7ffffffffffffecd6062bf0480000000000000823ae7b9647ffffffffffffe788f470795 <|
  consChunk 288 0x800000000000005a8b72ac807fffffffffffff57d02f7f2a80000000000000e122198a4f <|
  consChunk 288 0x7fffffffffffff83ff871f477fffffffffffffa16a6262a08000000000000088622f3afd <|
  consChunk 288 0x7fffffffffffffd40ca28e16800000000000006a3201320c80000000000000096f322c83 <|
  consChunk 288 0x7fffffffffffffea7ae7b9c2800000000000004137137a257fffffffffffffbae9b1510b <|
  consChunk 288 0x7fffffffffffffca6dd3412f7ffffffffffffff37fd896d27fffffffffffffba3f7ecec7 <|
  consChunk 288 0x80000005484841a72573c2a2800000062a3f80baa5995e8b8000000000000004483aba98 <|
  consChunk 288 0x80000000d8e1f7293954edc8800000018b117fe4d11b05798000000338ec42e0751c498f <|
  consChunk 288 0x8000000009a8be2b291c47e080000000552af88f1a65eaef800000008c2c0ec04c8c3ae8 <|
  consChunk 288 0x8000000011faa707b27e10c680000000230a97732cd4980d800000003c04045631066e17 <|
  consChunk 288 0x800000000657195c65500f5b8000000009bb00d7e8124d038000000004cf2d52be4dd989 <|
  consChunk 288 0x8000000005be775b44cc26d9800000000039b37548a1ecad8000000007edb09490eb3a69 <|
  consChunk 288 0x8000000002f72d4de525a7108000000002453181cc7227ab80000000015d18b347cf1984 <|
  consChunk 288 0x800000000037141cadda1cd08000000003c651ed017eb05180000000003d5f008900c364 <|
  consChunk 288 0x8000000000000000566303dc800000000026510c02593d0a800000000245d1be70a74233 <|
  0x8000000000098fc3ad3fb5f4800000000009906a6fca7d398000000000000000032df3be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4428` pass. -/
theorem node4428_first : firstCheck 4428 node4428 = true := by
  cega

/-- The fields `13` to `24` of the node `4428` pass. -/
theorem node4428_second : fieldsCheck 13 12 4428 node4428 = true := by
  cega

/-- The stored value of the node `4429`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4429 : ℕ :=
  consChunk 288 0x800000000000043c89680335800000000000054fa92a1f037ffffffffffffa5300ce37c1 <|
  consChunk 288 0x80000000000002022f9123547ffffffffffffd9682b80e5f7ffffffffffffcf009f9f89c <|
  consChunk 288 0x7ffffffffffffece6eec3b088000000000000081eb6803677ffffffffffffe79689783dc <|
  consChunk 288 0x800000000000005a5f245aa57fffffffffffff582d7c5c7580000000000000e03f32a941 <|
  consChunk 288 0x7fffffffffffff84392171447fffffffffffffa1bacf20a280000000000000885857f92e <|
  consChunk 288 0x7fffffffffffffd460e5ccbb8000000000000069dab55f8180000000000000094b523d52 <|
  consChunk 288 0x7fffffffffffffea61ce38dc8000000000000040d127ee377fffffffffffffbaf246bfb0 <|
  consChunk 288 0x7fffffffffffffca7a5c25127ffffffffffffff3a8fc5e347fffffffffffffba72807753 <|
  consChunk 288 0x8000000542789a768d9c161a8000000624da8fdf0fe404da8000000000000003fe96fda1 <|
  consChunk 288 0x80000000d7aebb8281f912618000000188d7d29c28bd58638000000334946d90496f41be <|
  consChunk 288 0x80000000099dc3cdc3ee4c358000000054cbfdf9f93d29e5800000008b7c956b95bec51d <|
  consChunk 288 0x8000000011dcb5094a69aa378000000022d89db6b0571f1c800000003bbe4c7ff337942d <|
  consChunk 288 0x80000000064ddb3c71918b1c8000000009ae383cb366b5638000000004c6e92433166a26 <|
  consChunk 288 0x8000000005b6d564b5c3339e800000000039512286faed3f8000000007e4004d9c9531a8 <|
  consChunk 288 0x8000000002f4e698f8ce91008000000002436786f2e1506780000000015c15e09f56ee59 <|
  consChunk 288 0x800000000037658fa143cb688000000003c338465e8599ef80000000003de37ac6670658 <|
  consChunk 288 0x800000000000000057b3486a80000000002642c461329cdd800000000240e1fc3605ad4a <|
  0x800000000009959956e987c3800000000009963bb4cf311e8000000000000000032d8b90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4429` pass. -/
theorem node4429_first : firstCheck 4429 node4429 = true := by
  cega

/-- The fields `13` to `24` of the node `4429` pass. -/
theorem node4429_second : fieldsCheck 13 12 4429 node4429 = true := by
  cega

/-- The stored value of the node `4430`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4430 : ℕ :=
  consChunk 288 0x80000000000004396482722e800000000000054e32deafe07ffffffffffffa527c9a398e <|
  consChunk 288 0x800000000000020135e1fadc7ffffffffffffd9843790de37ffffffffffffcf2e3347a35 <|
  consChunk 288 0x7ffffffffffffecf8dcf1bf180000000000000819578d4a87ffffffffffffe7a542f08e4 <|
  consChunk 288 0x800000000000005a30a84d717fffffffffffff588fae8f1280000000000000df525852cb <|
  consChunk 288 0x7fffffffffffff847947157c7fffffffffffffa20fe5630780000000000000884a046d96 <|
  consChunk 288 0x7fffffffffffffd4b9d7a88180000000000000697dfc5c3b800000000000000928dd230d <|
  consChunk 288 0x7fffffffffffffea4b536a8180000000000000406801fb4b7fffffffffffffbafd1b2442 <|
  consChunk 288 0x7fffffffffffffca881a6cf87ffffffffffffff3d5d700b77fffffffffffffbaa755bab2 <|
  consChunk 288 0x800000053ca8431476d0dc6a800000061f709a19c6e5aad78000000000000003b377cece <|
  consChunk 288 0x80000000d67d9121c7929c438000000186a205955eb9287d800000033040c36110c851a4 <|
  consChunk 288 0x800000000992cd18449ca92c80000000546d3f083ed38630800000008acdee06a8722cc9 <|
  consChunk 288 0x8000000011bef1984ffffb108000000022a6bb85b461c845800000003b78aad4d7a3d127 <|
  consChunk 288 0x800000000644a781e4d320808000000009a1926e7c03d3348000000004bebbeb7a681172 <|
  consChunk 288 0x8000000005af43ca440c532e800000000038ee8eb29daa898000000007da5985015929bf <|
  consChunk 288 0x8000000002f29f828cbb905b800000000241a2499737f65280000000015b17c8801d0b3f <|
  consChunk 288 0x800000000037b4cd443f9f288000000003c0093f803b95d080000000003e65f7a53a3cfb <|
  consChunk 288 0x8000000000000000590ade2680000000002634f47a6bb09580000000023bf2a4a4ba2ec5 <|
  0x8000000000099b57fd30529e8000000000099bf5e51b13cc80000000000000000333c553

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4430` pass. -/
theorem node4430_first : firstCheck 4430 node4430 = true := by
  cega

/-- The fields `13` to `24` of the node `4430` pass. -/
theorem node4430_second : fieldsCheck 13 12 4430 node4430 = true := by
  cega

/-- The stored value of the node `4431`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4431 : ℕ :=
  consChunk 288 0x800000000000043608c097d3800000000000054c7a51cda87ffffffffffffa52395bbdb1 <|
  consChunk 288 0x80000000000002002894393f7ffffffffffffd9a1b8195297ffffffffffffcf5dfe4fad7 <|
  consChunk 288 0x7ffffffffffffed0bd446907800000000000008138fbe2517ffffffffffffe7b526ab0c3 <|
  consChunk 288 0x8000000000000059ffe986347fffffffffffff58f6db262780000000000000de5b76bde5 <|
  consChunk 288 0x7fffffffffffff84c02e8f4c7fffffffffffffa269a86253800000000000008837009fd1 <|
  consChunk 288 0x7fffffffffffffd51780f4ea80000000000000691bbd5c93800000000000000907e761e0 <|
  consChunk 288 0x7fffffffffffffea3793239f800000000000003ffbb096bd7fffffffffffffbb0a41a937 <|
  consChunk 288 0x7fffffffffffffca972762ef7ffffffffffffff40669e99c7fffffffffffffbaddfe4e0c <|
  consChunk 288 0x8000000536d6edadf8a89788800000061a014f7b8eb0482880000000000000036700da0d <|
  consChunk 288 0x80000000d54e5306ed4626e380000001846fe56b1c824ec3800000032bf10098bf006bbb <|
  consChunk 288 0x800000000987d84b848885c380000000540eaca3ac7b00e7800000008a1fff597512d588 <|
  consChunk 288 0x8000000011a15844a08f34eb800000002274e8aaac1e4124800000003b33138e1e247d7d <|
  consChunk 288 0x80000000063b7e387c1a0d028000000009950b8b9a690ffe8000000004b6a3f7a53ebaa7 <|
  consChunk 288 0x8000000005a7c1a09714279e8000000000388c0015fafa618000000007d0b9e8d3010713 <|
  consChunk 288 0x8000000002f055fa1b6b2ebf80000000023fe195819d4c9080000000015a1e1095eb010b <|
  consChunk 288 0x800000000038024118593ddf8000000003bcc44ffe30690880000000003ee667910b7b0e <|
  consChunk 288 0x80000000000000005a69e82b800000000026279ef8cbfebb800000000237044972955ab4 <|
  0x800000000009a0ff82cb2c1e800000000009a198e3375eee8000000000000000033efb9d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4431` pass. -/
theorem node4431_first : firstCheck 4431 node4431 = true := by
  cega

/-- The fields `13` to `24` of the node `4431` pass. -/
theorem node4431_second : fieldsCheck 13 12 4431 node4431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
