/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0396
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3264` to `3271` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3264` to `3271`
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

* `node3264` to `node3271`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3264_first`, `_second` to `node3271_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3264`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3264 : ℕ :=
  consChunk 288 0x7fffffffffffff71d8cbcec2800000000000098f3d26c9077ffffffffffff2db08e81e16 <|
  consChunk 288 0x800000000000000fe261f4937ffffffffffffd6ef99feea28000000000000129e09297ae <|
  consChunk 288 0x7ffffffffffffe54c62fd24a800000000000007a09a8dcbe80000000000000f84d411ef5 <|
  consChunk 288 0x80000000000000900e6a572180000000000000649981401c7fffffffffffff8a6731fb55 <|
  consChunk 288 0x7fffffffffffffb24c4e55207fffffffffffffd92e0223ea800000000000008df57b8b2a <|
  consChunk 288 0x7ffffffffffffff7b64f7cbf7fffffffffffff1fc7043b2b800000000000006d1aaa4c13 <|
  consChunk 288 0x7ffffffffffffff5c6d8505980000000000000bbb035f8717fffffffffffff96479e41f1 <|
  consChunk 288 0x800000000000003c31f8fe5d8000000000000013a5ae95308000000000000043b0e1ad2a <|
  consChunk 288 0x80000002b101ea06a9645ec4800000028b9fe88fb6c182c48000000000000059c487a2fc <|
  consChunk 288 0x8000000046e3d98eb2cc579e800000005bbb207698a146ac80000000e373585e154f1eaf <|
  consChunk 288 0x800000000363e70987130879800000001501a80802620aff8000000033f037aece5864f9 <|
  consChunk 288 0x8000000003e8180377edb78f800000000cc4be163d07690280000000112db4f47846bb08 <|
  consChunk 288 0x8000000001ab380830402231800000000443f37c54a01f688000000000f3d7d9b831ce82 <|
  consChunk 288 0x8000000001d4a203d5bcbbfe80000000003a56038a9a85a780000000028c7e0fc61ec1ca <|
  consChunk 288 0x80000000010d650e7586af3b800000000188ff7d33fe5fb580000000003bd2f7d0dbada4 <|
  consChunk 288 0x800000000036b8adf2ea75898000000000cdf59d497d64a580000000002c43af48d1bc8c <|
  consChunk 288 0x800000000000014658262fc280000000004a675611ca26b28000000000b02070fa077d74 <|
  0x800000000008bee7e308d1b5800000000008df606c01a9208000000000000000b703ec4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3264` pass. -/
theorem node3264_first : firstCheck 3264 node3264 = true := by
  cega

/-- The fields `13` to `24` of the node `3264` pass. -/
theorem node3264_second : fieldsCheck 13 12 3264 node3264 = true := by
  cega

/-- The stored value of the node `3265`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3265 : ℕ :=
  consChunk 288 0x7fffffffffffff88f22b3f588000000000000a38c59d4ca57ffffffffffff279ac0a0f4e <|
  consChunk 288 0x80000000000000190262889a7ffffffffffffd3ac296b3da800000000000011d8a96373b <|
  consChunk 288 0x7ffffffffffffe3f031bd4ae800000000000008617a9957a80000000000000ef4bfbf94e <|
  consChunk 288 0x800000000000009075c98273800000000000005d0f4a19de7fffffffffffff8df80cb6e8 <|
  consChunk 288 0x7fffffffffffffaec6abc7b67fffffffffffffd8626c69be80000000000000988f1ac82f <|
  consChunk 288 0x7ffffffffffffff85a33ff297fffffffffffff27db3a30e28000000000000072e07e1c30 <|
  consChunk 288 0x7ffffffffffffff30aadfacc80000000000000bf21ea91747fffffffffffff9c45e0bd66 <|
  consChunk 288 0x80000000000000400919b654800000000000000e6fdf6db3800000000000003a00566b3d <|
  consChunk 288 0x80000002add44989d4181e5f800000028bd95b0b107c12c98000000000000054618f2885 <|
  consChunk 288 0x80000000467ad90ab3290378800000005ad34c028cab654680000000e0b4d8d3a5737b46 <|
  consChunk 288 0x80000000035a351cd65585778000000014e29ae291b9fe58800000003344b30280a58a3b <|
  consChunk 288 0x8000000003e539baef68385c800000000c9635e20176ef5480000000110ef8e6fbfe302e <|
  consChunk 288 0x8000000001a7348ad85f65b5800000000438d26440a820238000000000f1a880fc2d0a95 <|
  consChunk 288 0x8000000001d165bf9b8f2dbb80000000003aee52c591b210800000000284943e28356cbd <|
  consChunk 288 0x80000000010aae1b0a94bb5280000000018528d44bca89f980000000003c573473645868 <|
  consChunk 288 0x800000000036ff1c4a91266d8000000000cd05b7c294245180000000002b0e519ac392f7 <|
  consChunk 288 0x800000000000013d78c02d3b800000000048f7773cf36def8000000000ad28f99ae4ea5c <|
  0x800000000008bf9003b198a2800000000008e06d2ebd348d8000000000000000b35fd9ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3265` pass. -/
theorem node3265_first : firstCheck 3265 node3265 = true := by
  cega

/-- The fields `13` to `24` of the node `3265` pass. -/
theorem node3265_second : fieldsCheck 13 12 3265 node3265 = true := by
  cega

/-- The stored value of the node `3266`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3266 : ℕ :=
  consChunk 288 0x7fffffffffffffa41bcf3ae98000000000000ae114dcc9607ffffffffffff2199c8bf748 <|
  consChunk 288 0x80000000000000248e06e0107ffffffffffffd069a92d749800000000000010f4b3f19ce <|
  consChunk 288 0x7ffffffffffffe28f10cee4680000000000000921ab5a74080000000000000e60186a220 <|
  consChunk 288 0x8000000000000090deae5bb78000000000000055e3de4cc67fffffffffffff92f36164b2 <|
  consChunk 288 0x7fffffffffffffaaa5fea3c57fffffffffffffd75362024c80000000000000a38da7953c <|
  consChunk 288 0x7ffffffffffffff958663d347fffffffffffff2ff72c5d27800000000000007862ad3774 <|
  consChunk 288 0x7ffffffffffffff0c59bad7780000000000000c2b67a028d7fffffffffffffa1d09b7859 <|
  consChunk 288 0x80000000000000439f710645800000000000000931b7e882800000000000003028d8db65 <|
  consChunk 288 0x80000002aae6283b5a02dcc2800000028c2f3d1a8a7db38e800000000000004f7f3e9e7c <|
  consChunk 288 0x80000000461b8f19d23f97708000000059fe1314d5e3b70280000000de2d0e2bab941e1f <|
  consChunk 288 0x80000000035118a129c33e308000000014c6ef6bf6dae3f28000000032a5ef018556e36d <|
  consChunk 288 0x8000000003e2ef4c2ae53b77800000000c6a727b943ef2f48000000010f31ff46b334032 <|
  consChunk 288 0x8000000001a38b2804de998d80000000042e97786acbb48e8000000000efb7f5f49d020a <|
  consChunk 288 0x8000000001ce8085195b9e7f80000000003b738a0661711680000000027d197968f46d69 <|
  consChunk 288 0x8000000001082689b7619009800000000181912cf6eec93a80000000003cee98e0fc902f <|
  consChunk 288 0x80000000003740f3f90af77a8000000000cc2d1c4f514c29800000000029ddd7c4a10b6a <|
  consChunk 288 0x8000000000000134da0aa0ae800000000047811b8aaa48588000000000aa6bbb00b8f032 <|
  0x800000000008c0057f570993800000000008e109443dac558000000000000000afc787d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3266` pass. -/
theorem node3266_first : firstCheck 3266 node3266 = true := by
  cega

/-- The fields `13` to `24` of the node `3266` pass. -/
theorem node3266_second : fieldsCheck 13 12 3266 node3266 = true := by
  cega

/-- The stored value of the node `3267`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3267 : ℕ :=
  consChunk 288 0x7fffffffffffffc2d587951a8000000000000b87987a31687ffffffffffff1bb1dd88878 <|
  consChunk 288 0x800000000000003246a1be887ffffffffffffcd2ba9680cf80000000000000ff680603d1 <|
  consChunk 288 0x7ffffffffffffe12b4278e7f800000000000009e03dbfd7c80000000000000dc82c775e2 <|
  consChunk 288 0x80000000000000913edae0e8800000000000004f1863c1f77fffffffffffff993e6f095e <|
  consChunk 288 0x7fffffffffffffa5f3416af77fffffffffffffd60b11d4e980000000000000aed964686d <|
  consChunk 288 0x7ffffffffffffffaadaf88517fffffffffffff3815f77cd1800000000000007d9cd73a69 <|
  consChunk 288 0x7fffffffffffffeef3d2da2880000000000000c65e15797c7fffffffffffffa6f0073899 <|
  consChunk 288 0x8000000000000046faa00cf28000000000000003f5fe8f7380000000000000262dc5ed1f <|
  consChunk 288 0x80000002a8329054f8a7d854800000028ca02685eaed5355800000000000004b1adafc32 <|
  consChunk 288 0x8000000045c5363920794d4180000000593a66489b28643080000000dbd8f2ba9495292b <|
  consChunk 288 0x80000000034884835a85c8d28000000014ae75a1404e6372800000003213451cb5f70a19 <|
  consChunk 288 0x8000000003e132f09d173909800000000c415857a02cf4278000000010d9e94a75fd7704 <|
  consChunk 288 0x8000000001a036c583083a9f8000000004252d9a0f9dac2f8000000000ee00ef5022aaca <|
  consChunk 288 0x8000000001cbed931341c1d480000000003be568aca09a1e8000000002760c1c899af370 <|
  consChunk 288 0x800000000105c65f87e75c7e80000000017e35c2b11a4f6d80000000003d99ef99dcb4b7 <|
  consChunk 288 0x8000000000377c083fbf5d2b8000000000cb6ba542b00d7a800000000028b3ba0aa1c00e <|
  consChunk 288 0x800000000000012c7a44cd35800000000046064cd58216398000000000a7e67a47217ade <|
  0x800000000008c0254a0bcfd2800000000008e14b51d2ac078000000000000000ac3b1e7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3267` pass. -/
theorem node3267_first : firstCheck 3267 node3267 = true := by
  cega

/-- The fields `13` to `24` of the node `3267` pass. -/
theorem node3267_second : fieldsCheck 13 12 3267 node3267 = true := by
  cega

/-- The stored value of the node `3268`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3268 : ℕ :=
  consChunk 288 0x7fffffffffffffe4a9c815348000000000000c2bce438dfb7ffffffffffff15e6ab7e2db <|
  consChunk 288 0x8000000000000041f250a1c07ffffffffffffc9f5566684b80000000000000ee1fe7c666 <|
  consChunk 288 0x7ffffffffffffdfc6d0a938a80000000000000a9c5ec246580000000000000d2e1ce3f65 <|
  consChunk 288 0x80000000000000918d7ce7f78000000000000048acb7126c7fffffffffffffa0c0362151 <|
  consChunk 288 0x7fffffffffffffa0b71860db7fffffffffffffd492bc53a280000000000000ba5c640500 <|
  consChunk 288 0x7ffffffffffffffc561cbaba7fffffffffffff4033ab788980000000000000828b040c53 <|
  consChunk 288 0x7fffffffffffffed91270d8780000000000000ca0a1f32a87fffffffffffffababcba753 <|
  consChunk 288 0x800000000000004a1f4861837ffffffffffffffec6e33777800000000000001c1275e888 <|
  consChunk 288 0x80000002a5b4fbeb9ef7fc54800000028d2ad44fbc41c6028000000000000047311bcfe4 <|
  consChunk 288 0x8000000045771a16ccf3705a80000000588748909d2d300c80000000d9b5b16855934516 <|
  consChunk 288 0x8000000003406cec3390f08e800000001499015687ac29d780000000318c18aa7b6739c7 <|
  consChunk 288 0x8000000003dfff8582920af9800000000c1acd7732ec0dee8000000010c3196dffe015ac <|
  consChunk 288 0x80000000019d32a02ea7f4fc80000000041c80ff74bf0ed28000000000ec7ec412d99597 <|
  consChunk 288 0x8000000001c9a889465874c880000000003c43c78387af3e80000000026f6aa82846d0e5 <|
  consChunk 288 0x800000000103863dceda605980000000017b13f495d0401280000000003e59e4c80a2d53 <|
  consChunk 288 0x800000000037ae54bcee837d8000000000cac14444f83ddc800000000027915066e693d5 <|
  consChunk 288 0x800000000000012457b73b8d800000000044890129290b2f8000000000a5971b4230ffbb <|
  0x800000000008bfe5474700b5800000000008e12c6c0e4db18000000000000000a8efaa36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3268` pass. -/
theorem node3268_first : firstCheck 3268 node3268 = true := by
  cega

/-- The fields `13` to `24` of the node `3268` pass. -/
theorem node3268_second : fieldsCheck 13 12 3268 node3268 = true := by
  cega

/-- The stored value of the node `3269`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3269 : ℕ :=
  consChunk 288 0x80000000000000092bf1e61e8000000000000ccd42203ca67ffffffffffff103b6fd71e2 <|
  consChunk 288 0x80000000000000535ae320777ffffffffffffc6c98d2357080000000000000dbacbc9f27 <|
  consChunk 288 0x7ffffffffffffde639b24faa80000000000000b55515358680000000000000c92ec3b563 <|
  consChunk 288 0x8000000000000091c2c66f788000000000000042a006d1327fffffffffffffa960c5bab6 <|
  consChunk 288 0x7fffffffffffff9afa30f21f7fffffffffffffd2f2c091ca80000000000000c6020ee15c <|
  consChunk 288 0x7ffffffffffffffe4d55f2bd7fffffffffffff484d0155bc800000000000008729cc7e2f <|
  consChunk 288 0x7fffffffffffffec98f5571380000000000000cdace973517fffffffffffffb00b062384 <|
  consChunk 288 0x800000000000004d11306a767ffffffffffffff9add6057f8000000000000011da64464e <|
  consChunk 288 0x80000002a3694b086d8f4ea6800000028dce22ef6fd340d78000000000000043be50c4a6 <|
  consChunk 288 0x800000004530960baf234d0e8000000057e3ce3250a26b0580000000d7c0a2c50ba67a41 <|
  consChunk 288 0x800000000338c72399bd0c5580000000148669f7147eb33680000000310fd641ee132c06 <|
  consChunk 288 0x8000000003df5072cfaef5f4800000000bf6b94f62d5efd68000000010ae79c4103638d4 <|
  consChunk 288 0x80000000019a7a46ba4b00248000000004147f1d550e07de8000000000eb2d60ffc40b67 <|
  consChunk 288 0x8000000001c7ad5e5cdae4be80000000003c8e9992ff051480000000026933ba6dea105b <|
  consChunk 288 0x8000000001015f5fa04f8b8f80000000017829437931bd0080000000003f2f0436740830 <|
  consChunk 288 0x800000000037d6027b9938368000000000ca2dfce39ef42c80000000002677cfe9313bec <|
  consChunk 288 0x800000000000011c70b3bad78000000000430b174f9228318000000000a37b9ab152792e <|
  0x800000000008bf4b0cc2329a800000000008e26b0307c7ea8000000000000000a5b7ac27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3269` pass. -/
theorem node3269_first : firstCheck 3269 node3269 = true := by
  cega

/-- The fields `13` to `24` of the node `3269` pass. -/
theorem node3269_second : fieldsCheck 13 12 3269 node3269 = true := by
  cega

/-- The stored value of the node `3270`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3270 : ℕ :=
  consChunk 288 0x800000000000002ff6e6da018000000000000d6b8c3e5dd57ffffffffffff0ab30ea4dcb <|
  consChunk 288 0x80000000000000664cf76f9b7ffffffffffffc3aaec1dc6980000000000000c84451f6c3 <|
  consChunk 288 0x7ffffffffffffdd0362f7c3280000000000000c0a69563dd80000000000000bf78a9c853 <|
  consChunk 288 0x8000000000000091d799a4c9800000000000003cf14f34fe7fffffffffffffb308adc488 <|
  consChunk 288 0x7fffffffffffff94c58add6b7fffffffffffffd132a9150e80000000000000d1b6c12fff <|
  consChunk 288 0x80000000000000008ee5bb0c7fffffffffffff505f1ec9f3800000000000008b76789a43 <|
  consChunk 288 0x7fffffffffffffec0614191e80000000000000d139830b697fffffffffffffb414505d53 <|
  consChunk 288 0x800000000000004fd363a7567ffffffffffffff4b367c69f8000000000000007894dac03 <|
  consChunk 288 0x80000002a14bb92ac11f554e800000028e89083d415baa928000000000000040be80d727 <|
  consChunk 288 0x8000000044f1135e5d9409ff80000000574f1b87e343d60080000000d5f749cc6d04b050 <|
  consChunk 288 0x80000000033189703143e65e8000000014768a315d89f5c880000000309df2ee508c5c24 <|
  consChunk 288 0x8000000003df218c95d57a17800000000bd504a1d70dde2780000000109bd8049cf4d83e <|
  consChunk 288 0x8000000001980994d1b55b1380000000040d1687d001299d8000000000ea093c633b3058 <|
  consChunk 288 0x8000000001c5f8547417cd3580000000003cc5ecf91249708000000002636602d1229ef3 <|
  consChunk 288 0x8000000000ff4b944164879b800000000175734ff16110e880000000004019b7cc853f77 <|
  consChunk 288 0x800000000037f16ca8e7ac648000000000c9b1ddf30a2c7280000000002568487f17b6c4 <|
  consChunk 288 0x8000000000000114c3955e048000000000418e54003ffaae8000000000a192089ad2533a <|
  0x800000000008c4a9d46eb087800000000008e963fea07f9a8000000000000000a2b7b952

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3270` pass. -/
theorem node3270_first : firstCheck 3270 node3270 = true := by
  cega

/-- The fields `13` to `24` of the node `3270` pass. -/
theorem node3270_second : fieldsCheck 13 12 3270 node3270 = true := by
  cega

/-- The stored value of the node `3271`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3271 : ℕ :=
  consChunk 288 0x8000000000000058ac0fcead8000000000000e064fb532187ffffffffffff055021bd5f4 <|
  consChunk 288 0x800000000000007a976c81d57ffffffffffffc09bde5e56980000000000000b419223586 <|
  consChunk 288 0x7ffffffffffffdba7d17241d80000000000000cbb084d93480000000000000b5cdd06728 <|
  consChunk 288 0x8000000000000091c555428580000000000000379fa35a077fffffffffffffbda0ae7efe <|
  consChunk 288 0x7fffffffffffff8e229d63257fffffffffffffcf5938e40680000000000000dd679213ab <|
  consChunk 288 0x80000000000000031664d5197fffffffffffff58676f1fb3800000000000008f6f0d126a <|
  consChunk 288 0x7fffffffffffffebd2d0dd3480000000000000d4a39aed967fffffffffffffb7cdc72b00 <|
  consChunk 288 0x8000000000000052684c34d27fffffffffffffefdf3989247ffffffffffffffd233f1e86 <|
  consChunk 288 0x800000029f58d314b3d9e1ae800000028f5a8de2f92e82b3800000000000003e2d7ed65d <|
  consChunk 288 0x8000000044b8077e201f05538000000056c8639b37e707cf80000000d457508a398fa64e <|
  consChunk 288 0x80000000032aaaf6e706d0928000000014693f94d34573b6800000003035eb509bc8c851 <|
  consChunk 288 0x8000000003df6ef2991c184d800000000bb5994b2d465ad980000000108b05a96a391894 <|
  consChunk 288 0x800000000195dcae8aeb9f6a80000000040636d1030f97d28000000000e90f487d43eee5 <|
  consChunk 288 0x8000000001c485ed4a18647880000000003ce9eb7774c26880000000025e003352ed6c5d <|
  consChunk 288 0x8000000000fd45385cccb8c4800000000172efd85d5167d38000000000411a461f9624cc <|
  consChunk 288 0x800000000037ff246ac133a38000000000c94cfa4d68d97c80000000002463a367920681 <|
  consChunk 288 0x800000000000010d4ec0761f800000000040145f8712bdb280000000009fd8831054533b <|
  0x800000000008cb5ad91a45e4800000000008f08aa6fabd4e80000000000000009fd0f30f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3271` pass. -/
theorem node3271_first : firstCheck 3271 node3271 = true := by
  cega

/-- The fields `13` to `24` of the node `3271` pass. -/
theorem node3271_second : fieldsCheck 13 12 3271 node3271 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
