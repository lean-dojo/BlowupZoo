/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0893
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7240` to `7247` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7240` to `7247`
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

* `node7240` to `node7247`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7240_first`, `_second` to `node7247_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7240`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7240 : ℕ :=
  consChunk 288 0x7fffffffffff6d3c7965e5747ffffffffffe3290463809cd800000000001744da3fedecd <|
  consChunk 288 0x7fffffffffffc43ee63af31f80000000000093700c52e81d8000000000006e29e732e17f <|
  consChunk 288 0x8000000000003eeea1b091f07fffffffffffdafa9194039f8000000000004255eba8a1c0 <|
  consChunk 288 0x7fffffffffffef4216a3c7e58000000000002b13918d4d8b7fffffffffffe9c308a415d3 <|
  consChunk 288 0x8000000000000bbfab6808808000000000000eb2e572ab097fffffffffffea3bb0503607 <|
  consChunk 288 0x8000000000000d066592d03d7fffffffffffe5a7b6f185017ffffffffffffa570996b8f8 <|
  consChunk 288 0x8000000000000975faa0a9887ffffffffffff6e6b4a02b17800000000000049a51ea9591 <|
  consChunk 288 0x8000000000000aaf445758c880000000000001b4dc90517c8000000000000dfa3bbb5c35 <|
  consChunk 288 0x8000000661b0548dd7fa4a1c80000003fce2d78c01e4717480000000000004febb17f9de <|
  consChunk 288 0x80000000b9988c63088a1ccf80000000bab1d0f94c8521eb80000001af5bbd7868d0d668 <|
  consChunk 288 0x800000000b4be2fff637c3458000000033eb55e5af9803a5800000005466c9ce7c29a2ef <|
  consChunk 288 0x800000000e223225be1a7ec380000000115eaf2c745d92c880000000280fb25776199e8b <|
  consChunk 288 0x8000000003630a22e888cd2580000000070edc2c21bee7248000000003c04544cff90f6d <|
  consChunk 288 0x8000000005412a8051322c6780000000002df21b67006dab8000000003f691307ef46196 <|
  consChunk 288 0x8000000001c7f62020e1d5ff8000000001afacf0cc25dac9800000000132be02ea96e3c0 <|
  consChunk 288 0x80000000003b0fcec6aa82a380000000020b7b8b40f41111800000000083cf87aed5a5eb <|
  consChunk 288 0x80000000000003d69d74595880000000002b685b742b10d180000000017b744f7d8cee8d <|
  0x800000000010318dc6ec572380000000000ff804d598244c8000000000000001a11deebb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7240` pass. -/
theorem node7240_first : firstCheck 7240 node7240 = true := by
  cega

/-- The fields `13` to `24` of the node `7240` pass. -/
theorem node7240_second : fieldsCheck 13 12 7240 node7240 = true := by
  cega

/-- The stored value of the node `7241`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7241 : ℕ :=
  consChunk 288 0x7fffffffffff6bbe426badbd7ffffffffffe355fbf1942488000000000016ffce8023583 <|
  consChunk 288 0x7fffffffffffc333e90bf18a80000000000092eccd7199108000000000006e52259cf44b <|
  consChunk 288 0x8000000000003f440a74b4137fffffffffffdafc696620ce80000000000041b0c31519df <|
  consChunk 288 0x7fffffffffffef0a25b144e48000000000002a5e215f77317fffffffffffe963584b8c24 <|
  consChunk 288 0x8000000000000ba1150d652e8000000000000ec4c890acfe7fffffffffffe9acfd7c46c2 <|
  consChunk 288 0x8000000000000ce59185a57d7fffffffffffe5e68ce3e6c67ffffffffffffa40551b57dd <|
  consChunk 288 0x800000000000094112b52b097ffffffffffff67532f6c2e780000000000004c6eb188b20 <|
  consChunk 288 0x8000000000000aeec3ea8c03800000000000020ccd7b806f8000000000000da270b500b7 <|
  consChunk 288 0x8000000664299edb31e9a3db80000003ff0dc559658446e98000000000000501eff77668 <|
  consChunk 288 0x80000000b9f68ee5c86b353080000000ba920da599ca4f8480000001ad20feead5453b6b <|
  consChunk 288 0x800000000b3dce6dcf4c5d248000000033fa97c7f916b0fc8000000053d5bc688822c00f <|
  consChunk 288 0x800000000e2093a6bde947ed80000000114015e93bfeb02080000000281fdc33ec980cfb <|
  consChunk 288 0x800000000360ce8c0ee30a7c80000000070dd399563825448000000003be397ad72df97b <|
  consChunk 288 0x80000000053e6bc7a5fa528080000000002f70d23b720e6d8000000003f2868ecb1f01b5 <|
  consChunk 288 0x8000000001c82dfddeed626e8000000001ab4e6fd1dd723a800000000134c60239b936d6 <|
  consChunk 288 0x80000000003b0c9837711eea800000000208e8107f9a56cc8000000000850d7ac994955f <|
  consChunk 288 0x80000000000003bca4d81c3180000000002c30fbf0def584800000000179fb53585ddffb <|
  0x8000000000103de71a9216ce80000000001007a392f1d85480000000000000019a19082a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7241` pass. -/
theorem node7241_first : firstCheck 7241 node7241 = true := by
  cega

/-- The fields `13` to `24` of the node `7241` pass. -/
theorem node7241_second : fieldsCheck 13 12 7241 node7241 = true := by
  cega

/-- The stored value of the node `7242`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7242 : ℕ :=
  consChunk 288 0x7fffffffffff6aad13d3d48d7ffffffffffe38cfaa757f778000000000016b5dc85f85f9 <|
  consChunk 288 0x7fffffffffffc25a1884a6f2800000000000922b02def66e8000000000006e397c83c0a2 <|
  consChunk 288 0x8000000000003f75cfe841a37fffffffffffdb10c906b6de80000000000040f03e767f9b <|
  consChunk 288 0x7fffffffffffeee143300348800000000000299b5c97fba57fffffffffffe914f27b1804 <|
  consChunk 288 0x8000000000000b7f559da18f8000000000000eccee7a12757fffffffffffe92ec96dad68 <|
  consChunk 288 0x8000000000000cbc5fa206b67fffffffffffe630ba792fd67ffffffffffffa2c75001ef9 <|
  consChunk 288 0x80000000000009082bca87887ffffffffffff60bdc020f0b80000000000004ed70a2f17c <|
  consChunk 288 0x8000000000000b23351859c78000000000000261c7512f938000000000000d4896da8114 <|
  consChunk 288 0x8000000666d2e1ab82b73344800000040116ecc986b039e08000000000000500e146442f <|
  consChunk 288 0x80000000ba669d2f859b691f80000000ba91b7afe42c830080000001ab61130f45d2e819 <|
  consChunk 288 0x800000000b313fc5df440b9f80000000340d1af14d0e8b8580000000535eaf63a482c6e2 <|
  consChunk 288 0x800000000e1e982aeeb4255a800000001125c936daad07698000000028386115b4bb9c45 <|
  consChunk 288 0x80000000035f47f6199bb2fd80000000070f586b98b0b1758000000003bd588253c29da3 <|
  consChunk 288 0x80000000053bf3438b46ce7c800000000030f73b8952b39d8000000003eef641ebdb7b6a <|
  consChunk 288 0x8000000001c946d4b874553c8000000001a7660324dcb9a6800000000136ae7b7dea9d76 <|
  consChunk 288 0x80000000003b28037450e2318000000002067b0b2fc532a58000000000862367269449f0 <|
  consChunk 288 0x80000000000003a349ea65c480000000002ceb27af128a7a800000000178debf471a2ff7 <|
  0x8000000000104855f7e01a31800000000010153f3a90d0e98000000000000001932ebc80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7242` pass. -/
theorem node7242_first : firstCheck 7242 node7242 = true := by
  cega

/-- The fields `13` to `24` of the node `7242` pass. -/
theorem node7242_second : fieldsCheck 13 12 7242 node7242 = true := by
  cega

/-- The stored value of the node `7243`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7243 : ℕ :=
  consChunk 288 0x7fffffffffff6a0189316ca07ffffffffffe3cd335403ac5800000000001667801869635 <|
  consChunk 288 0x7fffffffffffc1ae5c0316fd800000000000912f64fc90cc8000000000006de4b1dd129e <|
  consChunk 288 0x8000000000003f862d9bd18f7fffffffffffdb3667c017918000000000004016db2ac265 <|
  consChunk 288 0x7fffffffffffeec68d44efa180000000000028ccb75b0d4a7fffffffffffe8d6a5294c8e <|
  consChunk 288 0x8000000000000b5aed579a758000000000000ecc088b1d1d7fffffffffffe8c06b8b887e <|
  consChunk 288 0x8000000000000c8b67f7792c7fffffffffffe685381ebfd97ffffffffffffa1b68d73e0c <|
  consChunk 288 0x80000000000008cb98d716837ffffffffffff5aa9ac2f9f6800000000000050e49131381 <|
  consChunk 288 0x8000000000000b4d136ef8b880000000000002b399de47a98000000000000ced4a2466ac <|
  consChunk 288 0x800000066999146cbcf57fd18000000402fac56ecd81d25d80000000000004fba05f9f38 <|
  consChunk 288 0x80000000bae568a6ce7cc89680000000baacfcf59172422880000001aa10a50502dc10f8 <|
  consChunk 288 0x800000000b25fbe8fafa841780000000342221aae6dba24d8000000052ff72b2ea879848 <|
  consChunk 288 0x800000000e1c1bf8730cc2af80000000110f7514b07e509e8000000028583a59ab25ccaf <|
  consChunk 288 0x80000000035e6199f98fe6a7800000000713383524e643538000000003bd7ca46472c7db <|
  consChunk 288 0x800000000539a9df9cd116e58000000000328407e3fdbbd88000000003ebd6fe100fe47e <|
  consChunk 288 0x8000000001cb35f2effef9978000000001a3ea443f29b3418000000001386f8edc909e3c <|
  consChunk 288 0x80000000003b62245695f2d38000000002043113557518f880000000008710efac63cecb <|
  consChunk 288 0x800000000000038a8a0486f280000000002d95ba1a82bf238000000001780e882e2d876d <|
  0x80000000001050ec5f6d65e180000000001020f10d8bdae180000000000000018c71e5ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7243` pass. -/
theorem node7243_first : firstCheck 7243 node7243 = true := by
  cega

/-- The fields `13` to `24` of the node `7243` pass. -/
theorem node7243_second : fieldsCheck 13 12 7243 node7243 = true := by
  cega

/-- The stored value of the node `7244`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7244 : ℕ :=
  consChunk 288 0x7fffffffffff69b4845883387ffffffffffe415e14541a1f8000000000016152f3a1b7b5 <|
  consChunk 288 0x7fffffffffffc12db5c9ec038000000000008ffe7db1cedd8000000000006d585cb33f85 <|
  consChunk 288 0x8000000000003f774e467a3f7fffffffffffdb6c07e238bc8000000000003f26fb0851d5 <|
  consChunk 288 0x7fffffffffffeeb92631be7b80000000000027f395a3eb857fffffffffffe8a74af1f260 <|
  consChunk 288 0x8000000000000b34527a40bd8000000000000ec2c165170f7fffffffffffe8613c621e1b <|
  consChunk 288 0x8000000000000c53419f0eb57fffffffffffe6e3086ed08a7ffffffffffffa0d2e47c6ad <|
  consChunk 288 0x800000000000088bac3875e87ffffffffffff551572fc3578000000000000529d6ce54a8 <|
  consChunk 288 0x8000000000000b6cdcc58312800000000000030218712b4c8000000000000c911a5dd200 <|
  consChunk 288 0x800000066c6b43158f7bd64d8000000404b67195b87269c980000000000004f24429a9df <|
  consChunk 288 0x80000000bb6ff3d6f233c95b80000000bae060ca06b9459c80000001a9253721a9a37d2b <|
  consChunk 288 0x800000000b1bcd57b3bbcbad8000000034390434233693228000000052b5fe5a7b83e734 <|
  consChunk 288 0x800000000e1901c96c7d0ee68000000010fccc5189b64f2180000000287e75a3a16a7245 <|
  consChunk 288 0x80000000035e0856ed088bc180000000071942c7f194cd588000000003be82edaf91a7ab <|
  consChunk 288 0x8000000005377b9bf7fe607480000000003415d7916fdbe58000000003e920d178d999d7 <|
  consChunk 288 0x8000000001cdf079c47caff78000000001a0d2747e03707980000000013a0286791e9bd2 <|
  consChunk 288 0x80000000003bbac7c27c5df680000000020207872f5a54ea800000000087d5f6956806c3 <|
  consChunk 288 0x80000000000003726283093f80000000002e2fb87c0fc77d8000000001777b9ee05813f6 <|
  0x80000000001068ed2b635cb6800000000010331ba987094b800000000000000185be31d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7244` pass. -/
theorem node7244_first : firstCheck 7244 node7244 = true := by
  cega

/-- The fields `13` to `24` of the node `7244` pass. -/
theorem node7244_second : fieldsCheck 13 12 7244 node7244 = true := by
  cega

/-- The stored value of the node `7245`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7245 : ℕ :=
  consChunk 288 0x7fffffffffff69bf2b6b5d807ffffffffffe4664818a8bb78000000000015bf5a5dc6f6e <|
  consChunk 288 0x7fffffffffffc0d541bd56568000000000008e9caa0f11de8000000000006c98e6cf9225 <|
  consChunk 288 0x8000000000003f4b4ca3e8e07fffffffffffdbb076662ba68000000000003e22e5ccb6b2 <|
  consChunk 288 0x7fffffffffffeeb83429b5b580000000000027114c1856847fffffffffffe885c9ed6c5b <|
  consChunk 288 0x8000000000000b0bf243a74f8000000000000eb1bceb9b707fffffffffffe81095270608 <|
  consChunk 288 0x8000000000000c1482ad87df7fffffffffffe74937fc12df7ffffffffffffa01c15e6ed6 <|
  consChunk 288 0x8000000000000848b734b7ca7ffffffffffff4fff5c241928000000000000540781aac9a <|
  consChunk 288 0x8000000000000b8310d6ad24800000000000034d19c8599e8000000000000c348ba8700d <|
  consChunk 288 0x800000066f3a6e4e37189ed7800000040647b1f1d02a3be980000000000004e4e8de9b22 <|
  consChunk 288 0x80000000bc038eea081dd5c880000000bb28b7eea905efed80000001a8951888e4f3a643 <|
  consChunk 288 0x800000000b1284088217c36f8000000034512faa2af7677780000000528071076b16b311 <|
  consChunk 288 0x800000000e153277192d591f8000000010ed8854ee4ece0c8000000028aa347bf980dbef <|
  consChunk 288 0x80000000035e2a97a2de4e5a8000000007214a5961cf4b408000000003c04b2d7f9f4987 <|
  consChunk 288 0x80000000053557630a422ea7800000000035ab3748b129ae8000000003e6cd0f19231424 <|
  consChunk 288 0x8000000001d16b7004d4f53180000000019e167274a70b0580000000013b61d5c45627d2 <|
  consChunk 288 0x80000000003c316f5a14b9f68000000001fffc7692bc37308000000000887295f872b819 <|
  consChunk 288 0x800000000000035ad0c554eb80000000002eb857ac3742e980000000017717f8e8e44c37 <|
  0x80000000001084a40f70231380000000001051e4ee2be17880000000000000017f14b839

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7245` pass. -/
theorem node7245_first : firstCheck 7245 node7245 = true := by
  cega

/-- The fields `13` to `24` of the node `7245` pass. -/
theorem node7245_second : fieldsCheck 13 12 7245 node7245 = true := by
  cega

/-- The stored value of the node `7246`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7246 : ℕ :=
  consChunk 288 0x7fffffffffff6a1ae7ed659e7ffffffffffe4bdb39bc93f58000000000015666c8a2eea2 <|
  consChunk 288 0x7fffffffffffc0a234fcf7418000000000008d0e1b0ca5088000000000006baa8d70d7d9 <|
  consChunk 288 0x8000000000003f043398e5e17fffffffffffdc028ad3f8f18000000000003d0cc9c2d967 <|
  consChunk 288 0x7fffffffffffeec2e17a29c08000000000002627205a16577fffffffffffe8711334e94b <|
  consChunk 288 0x8000000000000ae2318984ea8000000000000e99984a80e57fffffffffffe7cdcfb687ed <|
  consChunk 288 0x8000000000000bcfbfde84f77fffffffffffe7b6dd4c29437ffffffffffff9f91cafe706 <|
  consChunk 288 0x800000000000080309a9d7b87ffffffffffff4b65755750e80000000000005528728467c <|
  consChunk 288 0x8000000000000b9030c9b8e7800000000000039478225c798000000000000bd816e30008 <|
  consChunk 288 0x8000000671f966ce2b223ac18000000407acd5a2c432b68080000000000004d3afb09500 <|
  consChunk 288 0x80000000bc9dd2aa576d4bbd80000000bb832349d3574f2680000001a85758da1c932905 <|
  consChunk 288 0x800000000b09f51e30ef5fa480000000346a2469f842379f80000000525d0dfaa7340f76 <|
  consChunk 288 0x800000000e109c6c0a3bbff98000000010e168be39f94d688000000028daab60f138b43a <|
  consChunk 288 0x80000000035eb837c799533780000000072b2385c18d34ce8000000003c2b7e1fdbded65 <|
  consChunk 288 0x8000000005332ed0653bddac80000000003742a01d62a2708000000003e4d62e74ebde3f <|
  consChunk 288 0x8000000001d59bcd9695ccbd80000000019baeaed05182bf80000000013c890c9822a907 <|
  consChunk 288 0x80000000003cc54f5610f88b8000000001fe0e8a573de17e800000000088e71c05c8ff14 <|
  consChunk 288 0x8000000000000343d22d6f9980000000002f2efefb6e3abe800000000176d6944beaf44c <|
  0x8000000000109e2f15b87a168000000000106e6b17a69f4c800000000000000178758d7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7246` pass. -/
theorem node7246_first : firstCheck 7246 node7246 = true := by
  cega

/-- The fields `13` to `24` of the node `7246` pass. -/
theorem node7246_second : fieldsCheck 13 12 7246 node7246 = true := by
  cega

/-- The stored value of the node `7247`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7247 : ℕ :=
  consChunk 288 0x7fffffffffff6ac166e927ef7ffffffffffe51b77bb4849280000000000150acb6c995d9 <|
  consChunk 288 0x7fffffffffffc091de61af9e8000000000008b56d55d4ed38000000000006a916107d3bf <|
  consChunk 288 0x8000000000003ea3fd98cd587fffffffffffdc61276ee0cb8000000000003be6bb9c79e8 <|
  consChunk 288 0x7fffffffffffeed85d0a1283800000000000253648d31e297fffffffffffe86823174952 <|
  consChunk 288 0x8000000000000ab76ce8ad938000000000000e7aea03cade7fffffffffffe798470c265f <|
  consChunk 288 0x8000000000000b858bf72e897fffffffffffe82b1902faf97ffffffffffff9f3394b19f5 <|
  consChunk 288 0x80000000000007baf1ec6bec7ffffffffffff47459532d8180000000000005605a1feb85 <|
  consChunk 288 0x8000000000000b94bea9c01b80000000000003d81170de6d8000000000000b7c29f09c82 <|
  consChunk 288 0x80000006749ca4559e4ee5368000000408e4a72cb2f9c19a80000000000004bebe49afa4 <|
  consChunk 288 0x80000000bd3c9a1892a55ca080000000bbed096db8bb2eea80000001a863ba1624ea833e <|
  consChunk 288 0x800000000b01fa7dd421dccf80000000348373f695558a1780000000524a3a47357cfd5a <|
  consChunk 288 0x800000000e0b32e399ff41228000000010d832d6c7f6c27780000000290f204a96216495 <|
  consChunk 288 0x80000000035fa26a955d7664800000000736a52f063afcd38000000003c5ae1050056c55 <|
  consChunk 288 0x800000000530f5e9eb1e0e88800000000038da7b3bfa40358000000003e337a1b2700e56 <|
  consChunk 288 0x8000000001da767db8c8841d80000000019994214b77afcc80000000013d74bebca85c5a <|
  consChunk 288 0x80000000003d754f9ada7c9a8000000001fc3ce8b42139bc800000000089340ab7c41bf1 <|
  consChunk 288 0x800000000000032d641fd13480000000002f934830d9e2b0800000000176ab764d174775 <|
  0x800000000010b59e319af34a80000000001088be35064b2f800000000000000171e15dc6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7247` pass. -/
theorem node7247_first : firstCheck 7247 node7247 = true := by
  cega

/-- The fields `13` to `24` of the node `7247` pass. -/
theorem node7247_second : fieldsCheck 13 12 7247 node7247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
