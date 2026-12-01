/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0975
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7896` to `7903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7896` to `7903`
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

* `node7896` to `node7903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7896_first`, `_second` to `node7903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7896 : ℕ :=
  consChunk 288 0x7fffffffffffff892a0614247fffffffffffff88cf0d483b8000000000000071dc62f405 <|
  consChunk 288 0x7fffffffffffffb1ee69c320800000000000005a5ef5c4ff8000000000000067235283ec <|
  consChunk 288 0x8000000000000030c5273cae7fffffffffffffeb06db60f3800000000000003cdd8d6a0c <|
  consChunk 288 0x7ffffffffffffff377fa1f1d80000000000000192f51260f7fffffffffffffdc065d4f13 <|
  consChunk 288 0x800000000000000ec0563b52800000000000000d157fad3a7fffffffffffffed764eb17c <|
  consChunk 288 0x8000000000000005eba3f0707ffffffffffffff2a2a1545e8000000000000000991cf028 <|
  consChunk 288 0x8000000000000000cbe805b17ffffffffffffff56e832ab38000000000000005cbcfb8d0 <|
  consChunk 288 0x800000000000000811809d567ffffffffffffffe36ed185d800000000000000a44a7754a <|
  consChunk 288 0x80000000a7356af50a3746f3800000009ad496882d3689078000000000000001e6ef5672 <|
  consChunk 288 0x8000000054320d7b1cebe25a800000006ded5127926aba4080000000974b44fc8f2155dd <|
  consChunk 288 0x800000000543a295a2dc320f800000002c3ef5c4378d99d58000000041d4c1238a9db216 <|
  consChunk 288 0x800000000b74e586e5977de280000000150b32b72145a7eb80000000209903ee710f7718 <|
  consChunk 288 0x8000000000b0662d599c6d568000000006ab2ac69bc2f5518000000003dfe877cda8493b <|
  consChunk 288 0x8000000002472f57fa18863b800000000045900ea12e05588000000004734153a242280e <|
  consChunk 288 0x800000000173c00b6df880208000000000992af16b77036c8000000001262ea97481e86e <|
  consChunk 288 0x80000000000fc5ec4c45aab9800000000128d457c6d42ef38000000000148aa49b315edc <|
  consChunk 288 0x8000000000000000115b179180000000000d918ce51659978000000000ac24480d77ea52 <|
  0x800000000002993252805afc800000000002989f6b761f4980000000000000000163e41a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7896` pass. -/
theorem node7896_first : firstCheck 7896 node7896 = true := by
  cega

/-- The fields `13` to `24` of the node `7896` pass. -/
theorem node7896_second : fieldsCheck 13 12 7896 node7896 = true := by
  cega

/-- The stored value of the node `7897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7897 : ℕ :=
  consChunk 288 0x7fffffffffffff8a8a84e95d7fffffffffffff8a3d8b0a5d800000000000007077ebadc7 <|
  consChunk 288 0x7fffffffffffffb28895e5c58000000000000059852428038000000000000066089f2d8a <|
  consChunk 288 0x80000000000000309d83fcba7fffffffffffffeb1fbb7773800000000000003c859624b3 <|
  consChunk 288 0x7ffffffffffffff37085863e80000000000000193547d03e7fffffffffffffdc0d127fb0 <|
  consChunk 288 0x800000000000000ec3dcdcfb800000000000000d0fefdc457fffffffffffffed6cfe576e <|
  consChunk 288 0x8000000000000005ec2511f67ffffffffffffff2aa6631418000000000000000a0a1abd3 <|
  consChunk 288 0x8000000000000000c4b371f27ffffffffffffff579eb66c68000000000000005bbdb320f <|
  consChunk 288 0x8000000000000007fcb46bd07ffffffffffffffe2ef9c0c0800000000000000a2dde2797 <|
  consChunk 288 0x80000000a2f229582438b9c48000000096d954160b1190168000000000000001f2ad704b <|
  consChunk 288 0x800000005239c75d283a5c56800000006b414da5539fd8018000000093825842228e481e <|
  consChunk 288 0x800000000528822dc1586a36800000002b52c50c9a1b0aae80000000405d9526f35473a6 <|
  consChunk 288 0x800000000b4a95472ee76d2f8000000014b0d7e79893cb50800000001ffa953ec7e7a3d3 <|
  consChunk 288 0x8000000000acd4c70863df81800000000698903d4f81c2bb8000000003d33d1a5e55b54d <|
  consChunk 288 0x80000000023e9595f2211d148000000000464bb64cb4a4ca800000000467ef4d3a974e00 <|
  consChunk 288 0x800000000171359fee1f5d138000000000945b0e9082dd378000000001268212351c97d2 <|
  consChunk 288 0x80000000000f920d61fa6ff38000000001231743d585a88c8000000000146a2918255b01 <|
  consChunk 288 0x8000000000000000112d7bf080000000000d0000c8157ec78000000000a7d53560644cff <|
  0x8000000000028f681819fdff8000000000028ed5b603de7f800000000000000001612bd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7897` pass. -/
theorem node7897_first : firstCheck 7897 node7897 = true := by
  cega

/-- The fields `13` to `24` of the node `7897` pass. -/
theorem node7897_second : fieldsCheck 13 12 7897 node7897 = true := by
  cega

/-- The stored value of the node `7898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7898 : ℕ :=
  consChunk 288 0x7fffffffffffff8bef9a25997fffffffffffff8bb026a42c800000000000006f0fdce481 <|
  consChunk 288 0x7fffffffffffffb3284cbb8d8000000000000058a60f3c408000000000000064e90d21ff <|
  consChunk 288 0x8000000000000030713b220b7fffffffffffffeb3a7901ee800000000000003c287dfe88 <|
  consChunk 288 0x7ffffffffffffff36a34b190800000000000001938e1df997fffffffffffffdc1764acda <|
  consChunk 288 0x800000000000000ec6c0fc6a800000000000000d09b8fa837fffffffffffffed650094b2 <|
  consChunk 288 0x8000000000000005ecb14cd77ffffffffffffff2b273921d8000000000000000a81d21be <|
  consChunk 288 0x8000000000000000bd6382087ffffffffffffff5854fc8128000000000000005abe1cf8c <|
  consChunk 288 0x8000000000000007e7797b047ffffffffffffffe271ea46c800000000000000a16f4310c <|
  consChunk 288 0x800000009ebdc863711c4b8d8000000092ec6555d4f1364b8000000000000001fe26c8fb <|
  consChunk 288 0x800000005046762ee69a402380000000689d2739cb47b20e800000008fc5ce930d2fca23 <|
  consChunk 288 0x80000000050d78ffbecee07d800000002a67b6d69a086d28800000003ee94a38296af607 <|
  consChunk 288 0x800000000b1fd06b3ca1837380000000145611a0013f688f800000001f5c4418669f6214 <|
  consChunk 288 0x8000000000a953731e7de3898000000006859009082e71c98000000003c65d086407465f <|
  consChunk 288 0x800000000236066955dc1ae7800000000046fd9a21432e6180000000045c671db972596a <|
  consChunk 288 0x80000000016eb0bbaaabd6f080000000008faa3f1c9e3323800000000126c1fc0965a2f1 <|
  consChunk 288 0x80000000000f6fbb972f498080000000011d782d168f088d80000000001459c01fd1524a <|
  consChunk 288 0x800000000000000010ffcb2980000000000c7ab37171a3838000000000a3a0e52270e7ba <|
  0x80000000000285a7a8efe9eb8000000000028515ce2e4b418000000000000000015e730f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7898` pass. -/
theorem node7898_first : firstCheck 7898 node7898 = true := by
  cega

/-- The fields `13` to `24` of the node `7898` pass. -/
theorem node7898_second : fieldsCheck 13 12 7898 node7898 = true := by
  cega

/-- The stored value of the node `7899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7899 : ℕ :=
  consChunk 288 0x7fffffffffffff8d596c927e7fffffffffffff8d270b2bc9800000000000006da40bd1d2 <|
  consChunk 288 0x7fffffffffffffb3cdae936a8000000000000057c1987c678000000000000063c47bdbf5 <|
  consChunk 288 0x80000000000000304023bdb17fffffffffffffeb57212d14800000000000003bc62253db <|
  consChunk 288 0x7ffffffffffffff365237689800000000000001939f639fd7fffffffffffffdc258021cc <|
  consChunk 288 0x800000000000000ec8df59ae800000000000000d02da83ab7fffffffffffffed5e7d3789 <|
  consChunk 288 0x8000000000000005ed301bbc7ffffffffffffff2badd8a338000000000000000af80b0cc <|
  consChunk 288 0x8000000000000000b60356e57ffffffffffffff590c4aae180000000000000059be451cb <|
  consChunk 288 0x8000000000000007d1cff9207ffffffffffffffe1f66443e8000000000000009ffe2a3ab <|
  consChunk 288 0x800000009a98a664185c7a99800000008f0e1daea7e17f2c80000000000000020952670b <|
  consChunk 288 0x800000004e585862977c407980000000660126f43a75d057800000008c1602feb842ee79 <|
  consChunk 288 0x8000000004f28c268a040a5480000000297df4718ba58fc5800000003d78172ea79d8bbe <|
  consChunk 288 0x800000000af4a2915ddc8ffc8000000013faf6662b162bfc800000001ebe31f2a9458500 <|
  consChunk 288 0x8000000000a5e26c9b1daf3a8000000006722f3534ec06d88000000003b94bdf9be69776 <|
  consChunk 288 0x80000000022d82cefc5fd986800000000047a51aa6be19ef800000000450aad0cd29bc7a <|
  consChunk 288 0x80000000016c30d94ff530fd80000000008b187a52d30560800000000126ed48eecd7fb9 <|
  consChunk 288 0x80000000000f5ea123769431800000000117f76030575c1780000000001458a15175e61e <|
  consChunk 288 0x800000000000000010d2069a80000000000c01daafaa893c80000000009f878125f8ef0f <|
  0x8000000000027bf148bc55768000000000027b5ff7b023908000000000000000015bb9cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7899` pass. -/
theorem node7899_first : firstCheck 7899 node7899 = true := by
  cega

/-- The fields `13` to `24` of the node `7899` pass. -/
theorem node7899_second : fieldsCheck 13 12 7899 node7899 = true := by
  cega

/-- The stored value of the node `7900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7900 : ℕ :=
  consChunk 288 0x7fffffffffffff8ec829b6b27fffffffffffff8ea26b1c80800000000000006c3446580a <|
  consChunk 288 0x7fffffffffffffb478df22ae8000000000000056d79d182880000000000000629ac57caa <|
  consChunk 288 0x80000000000000300a1306cd7fffffffffffffeb75c1f3f2800000000000003b5e5e0cb2 <|
  consChunk 288 0x7ffffffffffffff3616e561c8000000000000019385ab2b67fffffffffffffdc37928ca8 <|
  consChunk 288 0x800000000000000eca137f33800000000000000cfb5347767fffffffffffffed599d1807 <|
  consChunk 288 0x8000000000000005ed88352f7ffffffffffffff2c3b97c5d8000000000000000b6bdc67f <|
  consChunk 288 0x8000000000000000ae9e19be7ffffffffffffff59c5fc29b80000000000000058be2989a <|
  consChunk 288 0x8000000000000007bbb6f6267ffffffffffffffe17db51218000000000000009e8a11d63 <|
  consChunk 288 0x8000000096832c09888d665f800000008b3eda6c3344e7e98000000000000002142731e9 <|
  consChunk 288 0x800000004c6fb11f33db087480000000636d9c02be7ff496800000008873596411b6cbab <|
  consChunk 288 0x8000000004d7c11ff40323ae800000002895aa2ab987464d800000003c0a36d1261a6ad3 <|
  consChunk 288 0x800000000ac918c803ccb6ae80000000139f9ee4b98a646d800000001e2082f252d98291 <|
  consChunk 288 0x8000000000a28200bcf57d7280000000065e73daa7e97d758000000003ac0dc3159f3595 <|
  consChunk 288 0x8000000002250c27afad5ae180000000004841a3ec7816f5800000000444bd2ff0e0e28f <|
  consChunk 288 0x800000000169b596a358fb77800000000086a5d0254566d080000000012702fa41b6ffe6 <|
  consChunk 288 0x80000000000f5e4542aed81c800000000112954a8a190cff80000000001465ec3e603d07 <|
  consChunk 288 0x800000000000000010a42fa780000000000b958de048538480000000009b8947715d3c0f <|
  0x800000000002724539ecbd6780000000000271b474f75f21800000000000000001590013

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7900` pass. -/
theorem node7900_first : firstCheck 7900 node7900 = true := by
  cega

/-- The fields `13` to `24` of the node `7900` pass. -/
theorem node7900_second : fieldsCheck 13 12 7900 node7900 = true := by
  cega

/-- The stored value of the node `7901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7901 : ℕ :=
  consChunk 288 0x7fffffffffffff903bf1056c7fffffffffffff90226a7d67800000000000006ac0680df4 <|
  consChunk 288 0x7fffffffffffffb529f732f98000000000000055e805ce9b80000000000000616bd0a918 <|
  consChunk 288 0x800000000000002fcee73a6f7fffffffffffffeb9665e571800000000000003af115bbfc <|
  consChunk 288 0x7ffffffffffffff35f2e0d75800000000000001933eb41467fffffffffffffdc4dc1c355 <|
  consChunk 288 0x800000000000000eca3d049e800000000000000cf3224cc77fffffffffffffed56841270 <|
  consChunk 288 0x8000000000000005eda2e5eb7ffffffffffffff2cd1a84048000000000000000bdc75392 <|
  consChunk 288 0x8000000000000000a73de8c87ffffffffffffff5a834752180000000000000057bdcb522 <|
  consChunk 288 0x8000000000000007a52e51e87ffffffffffffffe108772668000000000000009d1288e0f <|
  consChunk 288 0x80000000927db795edfd9e0480000000877eef57c78df50a80000000000000021e9cf123 <|
  consChunk 288 0x800000004a8cbe054c770e768000000060e2ce83052c765e8000000084de2c206c47867e <|
  consChunk 288 0x8000000004bd1d11f48079698000000027af0159571dd520800000003a9fdf81446fd949 <|
  consChunk 288 0x800000000a9d3f9ce96fcfc580000000134422961ede3b01800000001d83592753e013e8 <|
  consChunk 288 0x80000000009f32744afca64c80000000064a63ebe41d433480000000039ea6b07a5ca6a5 <|
  consChunk 288 0x80000000021ca3bd08514ade800000000048d2ab985f3ee5800000000438a0efd3b7ffb1 <|
  consChunk 288 0x8000000001673e7eae33394b80000000008252470027e025800000000127021449db6c29 <|
  consChunk 288 0x80000000000f6e24ad232da480000000010d524001a1e52080000000001480bc3899cc5a <|
  consChunk 288 0x8000000000000000107647b680000000000b35da4bd9e4b9800000000097a66694c0b4f8 <|
  0x80000000000268a3bd5e39e4800000000002681386e184498000000000000000015645e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7901` pass. -/
theorem node7901_first : firstCheck 7901 node7901 = true := by
  cega

/-- The fields `13` to `24` of the node `7901` pass. -/
theorem node7901_second : fieldsCheck 13 12 7901 node7901 = true := by
  cega

/-- The stored value of the node `7902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7902 : ℕ :=
  consChunk 288 0x7fffffffffffff91b4c251017fffffffffffff91a70c683b8000000000000069486c13e2 <|
  consChunk 288 0x7fffffffffffffb5e0f8b3f58000000000000054f2d431e78000000000000060379f8b80 <|
  consChunk 288 0x800000000000002f8e9096437fffffffffffffebb910a3a2800000000000003a7e41ad76 <|
  consChunk 288 0x7ffffffffffffff35e73f5a480000000000000192c8feb9e7fffffffffffffdc68242c0c <|
  consChunk 288 0x800000000000000ec943df9f800000000000000cea47a5d67fffffffffffffed554c1aa6 <|
  consChunk 288 0x8000000000000005ed6ec2927ffffffffffffff2d70e72cc8000000000000000c492e73f <|
  consChunk 288 0x80000000000000009feb0dc37ffffffffffffff5b450dc6180000000000000056bd3e7fb <|
  consChunk 288 0x80000000000000078e3868547ffffffffffffffe0972599b8000000000000009b975915d <|
  consChunk 288 0x800000008e888a3e148483f08000000083ce95504015dfc2800000000000000228ad0c84 <|
  consChunk 288 0x8000000048afae219889b396800000005e60f3d02052b246800000008156bbbc23c08a80 <|
  consChunk 288 0x8000000004a2a423b8d930d98000000026ca1b12cf9941ed8000000039393bdb59aa0b5a <|
  consChunk 288 0x800000000a71214f05738d5a8000000012e894ba4af06063800000001ce6d0457fe9fb09 <|
  consChunk 288 0x80000000009bf3ead57ca88e800000000636040e12ff3b7880000000039119e00d4a73de <|
  consChunk 288 0x8000000002144a4a84ba9e1f80000000004957ac85e1047380000000042c57e2e4bcd063 <|
  consChunk 288 0x800000000164cad112c8b3e080000000007e1dbb8fdb5d8a800000000126e97ccf3ab0a3 <|
  consChunk 288 0x80000000000f8dc63a1c676c8000000001082e436ab91b39800000000014a83878dc8685 <|
  consChunk 288 0x80000000000000001048502c80000000000ae2d5879517c1800000000093dedc899203de <|
  0x8000000000025f0d108ae54d8000000000025e7d6ae90ed9800000000000000001538b56

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7902` pass. -/
theorem node7902_first : firstCheck 7902 node7902 = true := by
  cega

/-- The fields `13` to `24` of the node `7902` pass. -/
theorem node7902_second : fieldsCheck 13 12 7902 node7902 = true := by
  cega

/-- The stored value of the node `7903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7903 : ℕ :=
  consChunk 288 0x7fffffffffffff9332734d3f7fffffffffffff933027f04b8000000000000067cc77d5a3 <|
  consChunk 288 0x7fffffffffffffb69dc7c6188000000000000053f82a74ff800000000000005efe58b99d <|
  consChunk 288 0x800000000000002f49167d377fffffffffffffebddbcdec4800000000000003a05f3b56f <|
  consChunk 288 0x7ffffffffffffff35f47f9e6800000000000001922401db77fffffffffffffdc86bc6ccc <|
  consChunk 288 0x800000000000000ec71ad5c6800000000000000ce0c507577fffffffffffffed5602773b <|
  consChunk 288 0x8000000000000005ece11d557ffffffffffffff2e19c08818000000000000000cb193516 <|
  consChunk 288 0x800000000000000098aba8d57ffffffffffffff5c0bc128580000000000000055bcb53f1 <|
  consChunk 288 0x800000000000000776db1ebd7ffffffffffffffe02a156148000000000000009a189da8e <|
  consChunk 288 0x800000008aa3bbc0030cbb8080000000802ddea5186aac5080000000000000023252e3fc <|
  consChunk 288 0x8000000046d89c0138cc87a5800000005be826d3c6206bf5800000007ddd241c16bfc088 <|
  consChunk 288 0x800000000488590ea405675e8000000025e70cacaa3235a18000000037d665e2107eff7a <|
  consChunk 288 0x800000000a44c4889e94f0b180000000128d0240c92bff98800000001c4afac5ebdc7fee <|
  consChunk 288 0x800000000098c655553d3bf080000000062156bff9c9a3f58000000003836952ab4b2ca2 <|
  consChunk 288 0x80000000020bffa5034c91da800000000049d021403ea24180000000041fe25ebe429f79 <|
  consChunk 288 0x8000000001625953246a79f680000000007a07c9993f7f32800000000126b7dcb16b11fd <|
  consChunk 288 0x80000000000fbcc6fca6899380000000010328ddbaf3bc52800000000014db9d39a4afa4 <|
  consChunk 288 0x8000000000000000101a4a6f80000000000a9ca968f45977800000000090325f24504e8c <|
  0x80000000000255815a3c4b1f80000000000254f247d7df3a80000000000000000150d05f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7903` pass. -/
theorem node7903_first : firstCheck 7903 node7903 = true := by
  cega

/-- The fields `13` to `24` of the node `7903` pass. -/
theorem node7903_second : fieldsCheck 13 12 7903 node7903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
