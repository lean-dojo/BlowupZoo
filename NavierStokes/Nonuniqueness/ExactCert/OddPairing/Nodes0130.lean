/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0118
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1040` to `1047` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1040` to `1047`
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

* `node1040` to `node1047`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1040_first`, `_second` to `node1047_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1040`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1040 : ℕ :=
  consChunk 288 0x8000000000000a5817056eb9800000000000280a9f8f87dd7fffffffffffd49bd558d769 <|
  consChunk 288 0x80000000000004e090106f417ffffffffffff563e1e9451e7ffffffffffff5d8e1f5fb43 <|
  consChunk 288 0x7ffffffffffffd38812331ea800000000000022e2c46f7057ffffffffffff932ee0b1065 <|
  consChunk 288 0x800000000000014a8b64b7977ffffffffffffef7dfa96011800000000000049fe10332f0 <|
  consChunk 288 0x7fffffffffffff79090a1dcd7ffffffffffffea448521ed380000000000002fd0f7849b3 <|
  consChunk 288 0x7ffffffffffffec3eada386e80000000000001d6ab0d5580800000000000005a534b3bd7 <|
  consChunk 288 0x7fffffffffffffc5fc849aac800000000000005d04675dec7fffffffffffff0e7e2047f0 <|
  consChunk 288 0x7fffffffffffff84bb8eb21c80000000000000088c23e3457ffffffffffffea5c7df155d <|
  consChunk 288 0x80000000001e4448a5c48ee88000000000302affbfba0820800000000000002e8abed850 <|
  consChunk 288 0x8000000000079b2cbbe5282f80000000000997c38bdd443e80000000000d6ced549eb320 <|
  consChunk 288 0x800000000005cc9984ae593d80000000000771f28f6d0c448000000000061800c2310155 <|
  consChunk 288 0x800000000001f7927f9268c3800000000002abd1def1bdd780000000000241acc843d05a <|
  consChunk 288 0x8000000000002294e648cb3180000000000560ab2c55b59380000000000418afe04d24c6 <|
  consChunk 288 0x80000000000021050134d5e48000000000019f41429c818f8000000000025def7f03d58b <|
  consChunk 288 0x80000000000163c1f20bd09580000000000018b264c3243a8000000000031aee30744e0b <|
  consChunk 288 0x800000000002129da25330528000000000006baad1363432800000000000d585c58a22dd <|
  consChunk 288 0x800000000000048420cbfbe1800000000002a010d46e8e698000000000004cbc1fe25e5d <|
  0x8000000000005a500d03caa6800000000000f6e7fb7c726680000000000000018e9d29f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1040` pass. -/
theorem node1040_first : firstCheck 1040 node1040 = true := by
  cega

/-- The fields `13` to `24` of the node `1040` pass. -/
theorem node1040_second : fieldsCheck 13 12 1040 node1040 = true := by
  cega

/-- The stored value of the node `1041`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1041 : ℕ :=
  consChunk 288 0x80000000000009f8ae0fef0b80000000000026979c6adb6c7fffffffffffd629bcf51db3 <|
  consChunk 288 0x80000000000004b2e60b2dbe7ffffffffffff5c5b1849d457ffffffffffff6368c093773 <|
  consChunk 288 0x7ffffffffffffd536dc295de800000000000021890c65bb07ffffffffffff97050b2420f <|
  consChunk 288 0x8000000000000141ad7dbd4b7fffffffffffff0579ea495c80000000000004777d9ba90e <|
  consChunk 288 0x7fffffffffffff824d9482907ffffffffffffeb002d2427580000000000002e3c4237551 <|
  consChunk 288 0x7ffffffffffffecd439f883480000000000001c88acde76d8000000000000055b10dcb11 <|
  consChunk 288 0x7fffffffffffffca797089278000000000000055718a8c5b7fffffffffffff1683cd116d <|
  consChunk 288 0x7fffffffffffff8c5b2d18e38000000000000007936e69767ffffffffffffeaef137858c <|
  consChunk 288 0x80000000001d2ea2610b7ce680000000002e8eff99f43b79800000000000002e32a26118 <|
  consChunk 288 0x80000000000750d4b412d24e80000000000937ca7b05409e80000000000ce992af68ffcf <|
  consChunk 288 0x8000000000059f3fd03221e2800000000007336622c4921c800000000005dfdbf4c3b8d1 <|
  consChunk 288 0x800000000001f3df8fed64af8000000000029cd6f399b8c780000000000230fc61b61c0b <|
  consChunk 288 0x80000000000020a86b20623b8000000000053ace0221b95e800000000003e4d1345b7914 <|
  consChunk 288 0x800000000000224acc1e30a080000000000189deddb05f488000000000025c2d0014a421 <|
  consChunk 288 0x80000000000167163fa8696480000000000017e18439762b80000000000307827065c8d3 <|
  consChunk 288 0x800000000001f6dfb690f43a8000000000006eb908ac18bc800000000000c7d9f8917ac1 <|
  consChunk 288 0x800000000000045a6b272d0880000000000286189bf174fc8000000000004f8df66b347b <|
  0x8000000000005a74392c7d00800000000000f1a8ec9c088380000000000000018e92af6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1041` pass. -/
theorem node1041_first : firstCheck 1041 node1041 = true := by
  cega

/-- The fields `13` to `24` of the node `1041` pass. -/
theorem node1041_second : fieldsCheck 13 12 1041 node1041 = true := by
  cega

/-- The stored value of the node `1042`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1042 : ℕ :=
  consChunk 288 0x800000000000099d4b3609f480000000000025344189908a7fffffffffffd7a6fdaff011 <|
  consChunk 288 0x8000000000000487321aa9477ffffffffffff623629c1e767ffffffffffff6904348654c <|
  consChunk 288 0x7ffffffffffffd6d274149db8000000000000203f0bca1cf7ffffffffffff9ab2c6f52a3 <|
  consChunk 288 0x8000000000000139178b1d537fffffffffffff1255e4c22f8000000000000450b58f40f0 <|
  consChunk 288 0x7fffffffffffff8aff6048587ffffffffffffebb462b738d80000000000002cb6dcf3139 <|
  consChunk 288 0x7ffffffffffffed652dfd04d80000000000001baeabb70718000000000000051473413f1 <|
  consChunk 288 0x7fffffffffffffceb2b437f0800000000000004e5d9ba2407fffffffffffff1e3b882f80 <|
  consChunk 288 0x7fffffffffffff938854aee68000000000000006a6af5b0e7ffffffffffffeb7d8f4f08b <|
  consChunk 288 0x80000000001c24e713b26ee580000000002d02a161bee7c4800000000000002dd0828b7c <|
  consChunk 288 0x8000000000070998c077ae17800000000008dc53b2370f9b80000000000c6bc019e5be85 <|
  consChunk 288 0x800000000005736baaaa2483800000000006f6fec059b3ce800000000005aa260c73d9dc <|
  consChunk 288 0x800000000001f0062fad68d18000000000028e06a217042b80000000000220dd38b8e135 <|
  consChunk 288 0x8000000000001edace587f5080000000000515d4bc903e8c800000000003b3c039e2dbbb <|
  consChunk 288 0x8000000000002391e67e31ca800000000001759e1314622980000000000259f68f4a38f6 <|
  consChunk 288 0x80000000000169ec1196dc99800000000000171efdafade0800000000002f45e38dbf9e2 <|
  consChunk 288 0x800000000001dc96fbf0d11c80000000000071910dc50cc2800000000000bb30a5303f92 <|
  consChunk 288 0x8000000000000432766a74da8000000000026d29dff9b0198000000000005237ed7b1493 <|
  0x8000000000005a97c72be377800000000000ec8f1a6c1d9b80000000000000018e88b1cf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1042` pass. -/
theorem node1042_first : firstCheck 1042 node1042 = true := by
  cega

/-- The fields `13` to `24` of the node `1042` pass. -/
theorem node1042_second : fieldsCheck 13 12 1042 node1042 = true := by
  cega

/-- The stored value of the node `1043`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1043 : ℕ :=
  consChunk 288 0x8000000000000945bb576bb080000000000023dfcfcd60fe7fffffffffffd91464071b42 <|
  consChunk 288 0x800000000000045d5b07d5a17ffffffffffff67d28c738727ffffffffffff6e638815dd4 <|
  consChunk 288 0x7ffffffffffffd85bdf525e080000000000001f03f4756907ffffffffffff9e3a0604d42 <|
  consChunk 288 0x8000000000000130c682b5d57fffffffffffff1e7f2e80c2800000000000042b75b02914 <|
  consChunk 288 0x7fffffffffffff9327be499b7ffffffffffffec617bee3e080000000000002b4019d828d <|
  consChunk 288 0x7ffffffffffffedf1b26357180000000000001adc5420f0f800000000000004d133ca5dc <|
  consChunk 288 0x7fffffffffffffd2abeb21898000000000000047c077b6077fffffffffffff25a89de270 <|
  consChunk 288 0x7fffffffffffff9a49c2bf0a8000000000000005c54bb4907ffffffffffffec081266e19 <|
  consChunk 288 0x80000000001b26620b1f3a6180000000002b853d80433612800000000000002d65904622 <|
  consChunk 288 0x800000000006c55b30d3857e8000000000088515f45bf7ff80000000000bf33cdc28d4d9 <|
  consChunk 288 0x800000000005490b86251ddf800000000006bcaedf13c9a480000000000576b957545708 <|
  consChunk 288 0x800000000001ec058f81e3b08000000000027f66dda2b4b680000000000211468f60bc19 <|
  consChunk 288 0x8000000000001d2a0168bcc5800000000004f1beca81ff8f800000000003855200b769c0 <|
  consChunk 288 0x80000000000024d81dfcd29c800000000001626e9d1665d380000000000257516021021c <|
  consChunk 288 0x8000000000016c47732ca55880000000000016696c2f2e99800000000002e184a1d2e9e8 <|
  consChunk 288 0x800000000001c3af9f6db4dc800000000000743349bc19f4800000000000af7656d9fcd2 <|
  consChunk 288 0x800000000000040c2d44e25e800000000002553a7c1c6ed880000000000054b94d11972c <|
  0x8000000000005abaa739349b800000000000e79937e6bb0b80000000000000018e7f3fc0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1043` pass. -/
theorem node1043_first : firstCheck 1043 node1043 = true := by
  cega

/-- The fields `13` to `24` of the node `1043` pass. -/
theorem node1043_second : fieldsCheck 13 12 1043 node1043 = true := by
  cega

/-- The stored value of the node `1044`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1044 : ℕ :=
  consChunk 288 0x80000000000008f1cd622fad8000000000002299912e63977fffffffffffda72b29ed8f4 <|
  consChunk 288 0x8000000000000435487669f47ffffffffffff6d33577f07a7ffffffffffff7389a8be46a <|
  consChunk 288 0x7ffffffffffffd9d41b34cca80000000000001dd7002b0607ffffffffffffa19ca796da2 <|
  consChunk 288 0x8000000000000128b74a3d327fffffffffffff2a00f3a9c48000000000000407ab683f5b <|
  consChunk 288 0x7fffffffffffff9acfa109577ffffffffffffed07ca9751e800000000000029d74f6a329 <|
  consChunk 288 0x7ffffffffffffee79f12d10e80000000000001a114ef62e6800000000000004912e053c5 <|
  consChunk 288 0x7fffffffffffffd668670f2a8000000000000041925d72377fffffffffffff2cce31f9f6 <|
  consChunk 288 0x7fffffffffffffa0a5d3307f8000000000000004ee95f5e07ffffffffffffec8ebe506ba <|
  consChunk 288 0x80000000001a3258d54be61680000000002a1644b1e8a905800000000000002cf2ed6ab5 <|
  consChunk 288 0x800000000006840567271afb80000000000831c49e4737d580000000000b7fdc2c21d15e <|
  consChunk 288 0x800000000005200d6661c671800000000006846e57b8f99c800000000005456d055d4cca <|
  consChunk 288 0x800000000001e7daeb9b362980000000000270ffda1d4d16800000000002022d6dca59b5 <|
  consChunk 288 0x8000000000001b941925a9a8800000000004ce8d27c426b2800000000003595e6cf5cac0 <|
  consChunk 288 0x800000000000261bd46f889a8000000000015041314bd84d8000000000025440e9963f1f <|
  consChunk 288 0x8000000000016e2bccc6cf3680000000000015bf894f5124800000000002cef8faf7a939 <|
  consChunk 288 0x800000000001ac16bd95c7b780000000000076a0954911a9800000000000a4993ac790ef <|
  consChunk 288 0x80000000000003e77b79edb18000000000023e406e03eed480000000000057119c83fd05 <|
  0x8000000000005adcd296410d800000000000e2c60480043780000000000000018e766917

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1044` pass. -/
theorem node1044_first : firstCheck 1044 node1044 = true := by
  cega

/-- The fields `13` to `24` of the node `1044` pass. -/
theorem node1044_second : fieldsCheck 13 12 1044 node1044 = true := by
  cega

/-- The stored value of the node `1045`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1045 : ℕ :=
  consChunk 288 0x80000000000008a152c278938000000000002160d89a84477fffffffffffdbc2a21e7238 <|
  consChunk 288 0x800000000000040ee333cac47ffffffffffff725b7af42a97ffffffffffff787960bc4d1 <|
  consChunk 288 0x7ffffffffffffdb3c184511480000000000001cb772065957ffffffffffffa4dc74987e7 <|
  consChunk 288 0x8000000000000120e6e110447fffffffffffff34e5c2794980000000000003e544eb07c6 <|
  consChunk 288 0x7fffffffffffffa1ff7c33607ffffffffffffeda79c7383c8000000000000287bdac37f1 <|
  consChunk 288 0x7ffffffffffffeefe13b36e28000000000000194d48ab6c9800000000000004543f88d14 <|
  consChunk 288 0x7fffffffffffffd9eb468f76800000000000003bcbfb3b017fffffffffffff33af41ed91 <|
  consChunk 288 0x7fffffffffffffa6a283c703800000000000000421e207987ffffffffffffed11b3ece59 <|
  consChunk 288 0x800000000019481655a0792a800000000028b536b430e3ee800000000000002c79a81d14 <|
  consChunk 288 0x8000000000064583ef231b07800000000007e214b2f4892c80000000000b11772f18f9c7 <|
  consChunk 288 0x800000000004f85fb340e0f38000000000064e370fa6429a80000000000516185dca45e8 <|
  consChunk 288 0x800000000001e382bdb8d0cb80000000000262da58f5d030800000000001f386370306e2 <|
  consChunk 288 0x8000000000001a174b576dcc800000000004ac4133d8980d8000000000032fc01677b9a4 <|
  consChunk 288 0x800000000000275bd56b51528000000000013f07768d851780000000000250c7c3453813 <|
  consChunk 288 0x8000000000016f9c3a40797e80000000000015202cd0e402800000000002bcbe72662a6a <|
  consChunk 288 0x80000000000195ba5a23ccba80000000000078da1924b5818000000000009a88f603476b <|
  consChunk 288 0x80000000000003c44dd482678000000000022831d9bb60ea80000000000059409daa1236 <|
  0x8000000000005afe2a8ba68a800000000000de1448b0745980000000000000018e6e4458

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1045` pass. -/
theorem node1045_first : firstCheck 1045 node1045 = true := by
  cega

/-- The fields `13` to `24` of the node `1045` pass. -/
theorem node1045_second : fieldsCheck 13 12 1045 node1045 = true := by
  cega

/-- The stored value of the node `1046`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1046 : ℕ :=
  consChunk 288 0x80000000000008541fcaa761800000000000203501e0bace7fffffffffffdd04e1195805 <|
  consChunk 288 0x80000000000003ea158380277ffffffffffff774dbb2d3067ffffffffffff7d3553030c1 <|
  consChunk 288 0x7ffffffffffffdc94b5c8d4d80000000000001ba497f4aa17ffffffffffffa7fb1bc8ae7 <|
  consChunk 288 0x80000000000001195286c0e77fffffffffffff3f3758a69b80000000000003c43169ffa8 <|
  consChunk 288 0x7fffffffffffffa8bf2393427ffffffffffffee413b766b98000000000000272d21dcdde <|
  consChunk 288 0x7ffffffffffffef7e40c81738000000000000188ff2bcd3f8000000000000041a46739dd <|
  consChunk 288 0x7fffffffffffffdd378ac9db8000000000000036667f7b507fffffffffffff3a4ea78fd7 <|
  consChunk 288 0x7fffffffffffffac4576649580000000000000035e9736397ffffffffffffed9112391d4 <|
  consChunk 288 0x80000000001866f5c582f71480000000002761982f2acbe3800000000000002bfab43aed <|
  consChunk 288 0x80000000000609c28da409b880000000000795c1f5bfe4e180000000000aa7e6d4ec9678 <|
  consChunk 288 0x800000000004d1f2153b97998000000000061a018d1f3ea7800000000004e89616c31c96 <|
  consChunk 288 0x800000000001defa12f59d9980000000000254fddc8d4d98800000000001e54658406b63 <|
  consChunk 288 0x80000000000018b1ecd36bda8000000000048adb7258ca96800000000003085420791b77 <|
  consChunk 288 0x80000000000028972409e4718000000000012eb3f720e9038000000000024ce89e4baf93 <|
  consChunk 288 0x800000000001709bf4a3574d800000000000148a4c8b2e58800000000002aad7ae376d95 <|
  consChunk 288 0x800000000001808958fbc1278000000000007ae12a362135800000000000913675c19da8 <|
  consChunk 288 0x80000000000003a2921a4b638000000000021305121be55b8000000000005b464ce7d53c <|
  0x8000000000005b1eae256c40800000000000d982e856419880000000000000018e66ccd1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1046` pass. -/
theorem node1046_first : firstCheck 1046 node1046 = true := by
  cega

/-- The fields `13` to `24` of the node `1046` pass. -/
theorem node1046_second : fieldsCheck 13 12 1046 node1046 = true := by
  cega

/-- The stored value of the node `1047`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1047 : ℕ :=
  consChunk 288 0x800000000000080a0bf882698000000000001f15719584ab7fffffffffffde3a1421c1a7 <|
  consChunk 288 0x80000000000003c6cb56caa97ffffffffffff7c0cad9b0c37ffffffffffff81bff833925 <|
  consChunk 288 0x7ffffffffffffdddebe94cf380000000000001a9dcbd71337ffffffffffffaafa2ecbf56 <|
  consChunk 288 0x8000000000000111f7d6b5b27fffffffffffff48fe7edc3380000000000003a4613e5e31 <|
  consChunk 288 0x7fffffffffffffaf15b224a37ffffffffffffeed4ee084f8800000000000025ea9561d86 <|
  consChunk 288 0x7ffffffffffffeffa9b4b17a800000000000017d904b4f2b800000000000003e3204b438 <|
  consChunk 288 0x7fffffffffffffe050289eb180000000000000315ba5f78f7fffffffffffff40af1c0d2f <|
  consChunk 288 0x7fffffffffffffb193f30cf78000000000000002a43cf7947ffffffffffffee0cf56d54f <|
  consChunk 288 0x8000000000178e6b30e5cc878000000000261ae9e4876280800000000000002b76e4e9bd <|
  consChunk 288 0x800000000005d0a9176b357c8000000000074c92f397ca8680000000000a42fecb3aa6e6 <|
  consChunk 288 0x800000000004acb62a48c22c800000000005e7c22fcd6957800000000004bcc716cdae88 <|
  consChunk 288 0x800000000001da3fbb59186b800000000002476f28f135dd800000000001d765b899771c <|
  consChunk 288 0x80000000000017626fe43d278000000000046a5a7e27535f800000000002e2fa0a820d57 <|
  consChunk 288 0x80000000000029cccaa72bd58000000000011f3a10689ecd80000000000248a724c59928 <|
  consChunk 288 0x800000000001712eb5c4c4c380000000000013fcfbefa35f800000000002994672cb3ae3 <|
  consChunk 288 0x8000000000016c7379218f2d8000000000007cb727296ec18000000000008893c0116cde <|
  consChunk 288 0x800000000000038236ff517e800000000001feb0a4a7c07f8000000000005d22e34bb4a9 <|
  0x8000000000005b3e6c22fe37800000000000d510d78eae7d80000000000000018e5ff3b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1047` pass. -/
theorem node1047_first : firstCheck 1047 node1047 = true := by
  cega

/-- The fields `13` to `24` of the node `1047` pass. -/
theorem node1047_second : fieldsCheck 13 12 1047 node1047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
