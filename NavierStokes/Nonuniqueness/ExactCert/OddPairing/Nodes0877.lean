/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0865
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7016` to `7023` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7016` to `7023`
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

* `node7016` to `node7023`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7016_first`, `_second` to `node7023_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7016`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7016 : ℕ :=
  consChunk 288 0x80000000000052d72dde7bea8000000000007cddff3748697fffffffffffba6b782543f2 <|
  consChunk 288 0x8000000000002429772468dd7fffffffffffd064d41086937fffffffffffcec55a76de65 <|
  consChunk 288 0x7fffffffffffe53a037c3c6a80000000000009afd88b9f5c7fffffffffffe826a367934c <|
  consChunk 288 0x800000000000016ca8d9d8097fffffffffffea286747015980000000000009de6c82b6e0 <|
  consChunk 288 0x7fffffffffffeff7d41fa5e37ffffffffffffaeca73eb20c80000000000003a8850469f7 <|
  consChunk 288 0x80000000000002263f7cb1a980000000000004d439f943c6800000000000023b77c1186f <|
  consChunk 288 0x7ffffffffffffba29a9cfeb28000000000000b48a28ee0197ffffffffffffdf882549d53 <|
  consChunk 288 0x7ffffffffffff9dd67e4d2587ffffffffffffee8ceaa3cbc7ffffffffffffdf8d83cda9a <|
  consChunk 288 0x80000000f8bb3dff4f0a39108000000068069f470ba02bd27ffffffffffffde19330db7e <|
  consChunk 288 0x8000000026d6d5bdf24b83dd80000000247268019bc0563f8000000066473eae9fd6110f <|
  consChunk 288 0x800000000128f837bdf194be800000000dcdc011055ff532800000000f614ecbe8d5b5f6 <|
  consChunk 288 0x80000000032fb854a4c30e5280000000049ece9611d2f73d8000000006a4b68afc1d5426 <|
  consChunk 288 0x80000000007fc7b173ebb34c800000000204900ea86a07b680000000001ec674db7ab7ab <|
  consChunk 288 0x8000000000b1f01b27b0d750800000000033bf55966de2b9800000000151c915e793de0c <|
  consChunk 288 0x8000000000a133f571cd614180000000003455a93881d4c7800000000043b4668d61c1ae <|
  consChunk 288 0x800000000010544bb9c1e4e7800000000057b0700117b5c580000000004780cda74ae9ea <|
  consChunk 288 0x8000000000000bada69aaed380000000000dbf8b79593cf5800000000047d1ffc104eac0 <|
  0x80000000000701cade6b4e70800000000007b316dcbcb1008000000000000002a71d97f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7016` pass. -/
theorem node7016_first : firstCheck 7016 node7016 = true := by
  cega

/-- The fields `13` to `24` of the node `7016` pass. -/
theorem node7016_second : fieldsCheck 13 12 7016 node7016 = true := by
  cega

/-- The stored value of the node `7017`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7017 : ℕ :=
  consChunk 288 0x800000000000555d7c30045680000000000081428eda3f5a7fffffffffffb94ae59de66b <|
  consChunk 288 0x80000000000025b24bdc770e7fffffffffffcf2262256e0e7fffffffffffccc4779a9813 <|
  consChunk 288 0x7fffffffffffe42b170312468000000000000a4767df46457fffffffffffe7ad32df3d69 <|
  consChunk 288 0x80000000000001db015c7d577fffffffffffe9730652bcab8000000000000a1266836812 <|
  consChunk 288 0x7fffffffffffef6265839d737ffffffffffffaad0d3ebd3780000000000003853ed8aa0d <|
  consChunk 288 0x80000000000002634ccd480e8000000000000511e96db01b8000000000000212bd05d025 <|
  consChunk 288 0x7ffffffffffffbb2b3fdc6ad8000000000000ba3e6df6e487ffffffffffffdda3f46d1c6 <|
  consChunk 288 0x7ffffffffffff9b7e9c28fa37ffffffffffffea5138059417ffffffffffffdd9e3d2da5b <|
  consChunk 288 0x8000000106ecb7642405ba3b800000006f5e732026dec3777ffffffffffffda36537a9f4 <|
  consChunk 288 0x80000000292f75d3705c09f4800000002665134899669053800000006c35bf1255341559 <|
  consChunk 288 0x800000000139b21edc9641f6800000000ea29de60f1857b08000000010335ea458103366 <|
  consChunk 288 0x80000000035af5139c1bd1d38000000004e5251baf784ef7800000000700e1aa84069c36 <|
  consChunk 288 0x80000000008723504459b2f18000000002223a72b9d398df80000000001f725ff12803f5 <|
  consChunk 288 0x8000000000bbafd43098bf2680000000003633d91de4f5f0800000000164b52afad01df6 <|
  consChunk 288 0x8000000000aa7e9a3217091b800000000037406efa36218c80000000004725d583a38ab4 <|
  consChunk 288 0x800000000010c7b217137a5780000000005bf3398744282480000000004a86b65f6cafd9 <|
  consChunk 288 0x8000000000000c2d5a6f5c6480000000000e265ad8439fd680000000004c3d21cfcec775 <|
  0x800000000007450d4e7a24c2800000000007fde11d7fcf6e8000000000000002b8af8908

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7017` pass. -/
theorem node7017_first : firstCheck 7017 node7017 = true := by
  cega

/-- The fields `13` to `24` of the node `7017` pass. -/
theorem node7017_second : fieldsCheck 13 12 7017 node7017 = true := by
  cega

/-- The stored value of the node `7018`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7018 : ℕ :=
  consChunk 288 0x80000000000057c5c99c0c6e8000000000008577e6d4be8b7fffffffffffb86dbd37b401 <|
  consChunk 288 0x8000000000002738712544aa7fffffffffffcdf913ecb2e47fffffffffffcacd1b65f292 <|
  consChunk 288 0x7fffffffffffe31e860dd3c68000000000000ae1a2b1a8577fffffffffffe7462e67dc4f <|
  consChunk 288 0x8000000000000251ebfee4d47fffffffffffe8c2442ef20b8000000000000a3ca1ba0511 <|
  consChunk 288 0x7fffffffffffeece98870ce47ffffffffffffa6d87f82dcf800000000000035762fc8c91 <|
  consChunk 288 0x80000000000002a5b7003f49800000000000054f3d30e83d80000000000001e318945f68 <|
  consChunk 288 0x7ffffffffffffbc9746a733f8000000000000bfc65b196997ffffffffffffdbbf075d22d <|
  consChunk 288 0x7ffffffffffff9959b7679167ffffffffffffe5b129ee5407ffffffffffffdbafa18a5ab <|
  consChunk 288 0x800000011686d35514dadfc5800000007791b7f6e61a453c7ffffffffffffd60409e4957 <|
  consChunk 288 0x800000002bc5d22eec3056ae8000000028863b9211577dff8000000072b9851bbb0b192d <|
  consChunk 288 0x80000000014bf57f833f2abd800000000f8d951dfe1615d880000000111851919dfd2f0a <|
  consChunk 288 0x800000000389e4cd4c4c0dd8800000000532cdf569ddf6178000000007654470669d56eb <|
  consChunk 288 0x80000000008f3e553906ff7c800000000242ebee0b0d06a58000000000203fa54c866a22 <|
  consChunk 288 0x8000000000c669dd106fca5d800000000038e71ca3b025198000000001793658a09860d3 <|
  consChunk 288 0x8000000000b49533ce70658680000000003a7c5a1c739fbe80000000004ae5a57d38ae87 <|
  consChunk 288 0x80000000001145ec34d3c583800000000060a16f527c69ac80000000004dcbc53afa4023 <|
  consChunk 288 0x8000000000000cb2b5df98f080000000000e98d50816e0e88000000000511a0bca453aa8 <|
  0x8000000000078cafc504e8918000000000084d4a562b4bec8000000000000002cacf140f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7018` pass. -/
theorem node7018_first : firstCheck 7018 node7018 = true := by
  cega

/-- The fields `13` to `24` of the node `7018` pass. -/
theorem node7018_second : fieldsCheck 13 12 7018 node7018 = true := by
  cega

/-- The stored value of the node `7019`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7019 : ℕ :=
  consChunk 288 0x8000000000005a071c16907d800000000000896e22604ce47fffffffffffb7e0eca32185 <|
  consChunk 288 0x80000000000028b8a61cbe877fffffffffffccef06b703eb7fffffffffffc8e49145a046 <|
  consChunk 288 0x7fffffffffffe2169099419a8000000000000b7dc59d2fa87fffffffffffe6f5486b8e37 <|
  consChunk 288 0x80000000000002d1c5d096397fffffffffffe817fca28d7a8000000000000a5b29f77126 <|
  consChunk 288 0x7fffffffffffee3da2cce6797ffffffffffffa2e9b403a1e800000000000031d8b2420b2 <|
  consChunk 288 0x80000000000002ede6bcb678800000000000058ba25529bb80000000000001abdbd1b4c9 <|
  consChunk 288 0x7ffffffffffffbe7a41593438000000000000c5126ec002a7ffffffffffffd9dd90dc430 <|
  consChunk 288 0x7ffffffffffff9772c10d09d7ffffffffffffe0a671c117c7ffffffffffffd9c6a4cef20 <|
  consChunk 288 0x8000000127c4af02777425348000000080c51418a5926f117ffffffffffffd17da2c7bf9 <|
  consChunk 288 0x800000002ea3967aed3029a6800000002add4ce72797df6d8000000079e99cbc9c0d2117 <|
  consChunk 288 0x8000000001600178411201f08000000010920bfb347ecd3b8000000012132539829050aa <|
  consChunk 288 0x8000000003bd22e67fca1b73800000000588e6df6568400e8000000007d32df2f5f3d3dd <|
  consChunk 288 0x800000000098372c2d3ffc34800000000267149458d80c0c80000000002132b5587727df <|
  consChunk 288 0x8000000000d2456869dd34af80000000003be1b2442675e580000000018f8f1d06fd842e <|
  consChunk 288 0x8000000000bf99a2d8bd7bb780000000003e1694edd7d2af80000000004efcf328f0c5ec <|
  consChunk 288 0x800000000011d000f77c8d8f800000000065cbaf77afdbb680000000005159e8aaee21d6 <|
  consChunk 288 0x8000000000000d3de5e91bda80000000000f1870e5d101de8000000000567be3b3f6036c <|
  0x800000000007db390a1c2ab3800000000008a1a58a511cac8000000000000002dd7ffba5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7019` pass. -/
theorem node7019_first : firstCheck 7019 node7019 = true := by
  cega

/-- The fields `13` to `24` of the node `7019` pass. -/
theorem node7019_second : fieldsCheck 13 12 7019 node7019 = true := by
  cega

/-- The stored value of the node `7020`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7020 : ℕ :=
  consChunk 288 0x8000000000005c175af35dd38000000000008d134ae426317fffffffffffb7b2d56ce01f <|
  consChunk 288 0x8000000000002a2f2f66cfeb7fffffffffffcc0b1317f9fb7fffffffffffc710e208fe5b <|
  consChunk 288 0x7fffffffffffe115c9f9351d8000000000000c1ae93b37627fffffffffffe6be9e9367c3 <|
  consChunk 288 0x800000000000035ae68ffc3b7fffffffffffe77649ac1bb08000000000000a6bd16f5c66 <|
  consChunk 288 0x7fffffffffffedb0e4b9454e7ffffffffffff9f0df3e3d9680000000000002d62f398e1c <|
  consChunk 288 0x800000000000033c4a7cfb0f80000000000005c66ee014e6800000000000016c4cf21565 <|
  consChunk 288 0x7ffffffffffffc0e1a09bc788000000000000ca113fa605b7ffffffffffffd80471c1f29 <|
  consChunk 288 0x7ffffffffffff95d5d21428e7ffffffffffffdb2aa70be367ffffffffffffd7e91759850 <|
  consChunk 288 0x800000013aed6895087b6a7b800000008b23eedb368a7af07ffffffffffffcc9e5a9fa1a <|
  consChunk 288 0x8000000031d432e584523ef0800000002d733f3ebeb3d1238000000081e153bc3b0334b0 <|
  consChunk 288 0x80000000017624242710656d8000000011b401f25a225a838000000013277b1231ddd8d1 <|
  consChunk 288 0x8000000003f56c37fd4b3d398000000005e8bff0564f409080000000084c351edeec29ac <|
  consChunk 288 0x8000000000a2324bc39dcd7580000000028f365aa2f3e72680000000002250f6955afc06 <|
  consChunk 288 0x8000000000df71613ebc834680000000003f2d1ade8428818000000001a810ed9a3b218e <|
  consChunk 288 0x8000000000cbb50b6fd4469d8000000000421ed2efaaf08a80000000005375ff0b3ac188 <|
  consChunk 288 0x80000000001266ecf460a99580000000006b85c9bed9e8978000000000553c843afdaee3 <|
  consChunk 288 0x8000000000000dcf15574b5680000000000fa6b7c90dd58080000000005c797d85d65497 <|
  0x80000000000830db7d9bed6d800000000008fb48674d2dc48000000000000002f0c5e9a9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7020` pass. -/
theorem node7020_first : firstCheck 7020 node7020 = true := by
  cega

/-- The fields `13` to `24` of the node `7020` pass. -/
theorem node7020_second : fieldsCheck 13 12 7020 node7020 = true := by
  cega

/-- The stored value of the node `7021`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7021 : ℕ :=
  consChunk 288 0x8000000000005deb3e1ec411800000000000905337cc1a227fffffffffffb7f35faa7983 <|
  consChunk 288 0x8000000000002b97cec281497fffffffffffcb54d74c42367fffffffffffc558e03681fc <|
  consChunk 288 0x7fffffffffffe01f1e95a7f68000000000000cb7ff374be47fffffffffffe6a6bf392c9e <|
  consChunk 288 0x80000000000003ed9f3150cb7fffffffffffe6df8772e9288000000000000a6c2dcd3b6c <|
  consChunk 288 0x7fffffffffffed29ec33521d7ffffffffffff9b501dbee5c800000000000027fa4325807 <|
  consChunk 288 0x80000000000003915666ad6380000000000005fee0054c468000000000000123a719646f <|
  consChunk 288 0x7ffffffffffffc3dbc3cd7628000000000000ceaf62f5ec87ffffffffffffd63945543ee <|
  consChunk 288 0x7ffffffffffff949035d20957ffffffffffffd53752fc9db7ffffffffffffd61db9d91f1 <|
  consChunk 288 0x8000000150566478029b4fba8000000096e18a5cd3c57e937ffffffffffffc761662c749 <|
  consChunk 288 0x80000000356527d05b8b55b9800000003052e4ec8eb97829800000008ac0f5201ae6cd44 <|
  consChunk 288 0x80000000018ebe1b289df5508000000012f827f96341851e800000001459b9d65a552863 <|
  consChunk 288 0x800000000433a57bb181ab29800000000653e3b184b355888000000008d24730a58b8a5a <|
  consChunk 288 0x8000000000ad5b64c60558eb8000000002bbe7895faa16af800000000023a128a51dfe4a <|
  consChunk 288 0x8000000000ee25eaa0de8419800000000042d3ce6f54e84e8000000001c31f37953bbc13 <|
  consChunk 288 0x8000000000d91929fcaa6a4d800000000046a7ccf603033b8000000000585c45578b7fdb <|
  consChunk 288 0x8000000000130b9aa0bb37fd800000000071e75e8390ed698000000000598090028f42a3 <|
  consChunk 288 0x8000000000000e666c2f37ad80000000001045426cab97c78000000000632df30f29ff75 <|
  0x8000000000088c45dd0e12fc8000000000095a8a8d3ea6fd800000000000000304a4675d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7021` pass. -/
theorem node7021_first : firstCheck 7021 node7021 = true := by
  cega

/-- The fields `13` to `24` of the node `7021` pass. -/
theorem node7021_second : fieldsCheck 13 12 7021 node7021 = true := by
  cega

/-- The stored value of the node `7022`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7022 : ℕ :=
  consChunk 288 0x8000000000005f763fc79a2f800000000000931772883e677fffffffffffb8b4091ea136 <|
  consChunk 288 0x8000000000002cedbba3c1047fffffffffffcad4bfea9ec87fffffffffffc3c432d4d2d2 <|
  consChunk 288 0x7fffffffffffdf35d8efc5198000000000000d53cfb2b8d37fffffffffffe6b2adc6938e <|
  consChunk 288 0x800000000000048a386deabf7fffffffffffe65657a9bbab8000000000000a5995eeeb4c <|
  consChunk 288 0x7fffffffffffecaa770470ac7ffffffffffff97bc814ab2380000000000002181b55d124 <|
  consChunk 288 0x80000000000003ed83f6d7d880000000000006341891457480000000000000d11a97bbf0 <|
  consChunk 288 0x7ffffffffffffc777f7b5dcf8000000000000d2d75741b017ffffffffffffd4826c8a10e <|
  consChunk 288 0x7ffffffffffff93b0711a0bc7ffffffffffffcec5fe4c8137ffffffffffffd46c4f9cfd6 <|
  consChunk 288 0x800000016865deaac316051080000000a43a395f4ba1eebc7ffffffffffffc1c1fbbb13c <|
  consChunk 288 0x80000000396659a859bb5ede80000000338943f56f03405a8000000094ae9a986815daa5 <|
  consChunk 288 0x8000000001aa468cbfb60a44800000001463fb16ff9639dc8000000015af33ca21533e13 <|
  consChunk 288 0x800000000478e28076bbb8db8000000006cc1ff841e33c61800000000967b82e2333904b <|
  consChunk 288 0x8000000000b9e6bfe33fc6ff8000000002edd54df38ca8f38000000000252be796620667 <|
  consChunk 288 0x8000000000fea616a6a856eb800000000046e1415f2408b18000000001e132c1043ee7a0 <|
  consChunk 288 0x8000000000e801c99eebbf0080000000004bc7d06737998880000000005dbc917928e7bc <|
  consChunk 288 0x800000000013bed9bb802ef68000000000790c95be88243880000000005e34b613e523a7 <|
  consChunk 288 0x8000000000000f040f123705800000000010f5b5956a416880000000006ab94875fe1371 <|
  0x800000000008edda0734fbc1800000000009bfc4a37ff6af8000000000000003191ed637

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7022` pass. -/
theorem node7022_first : firstCheck 7022 node7022 = true := by
  cega

/-- The fields `13` to `24` of the node `7022` pass. -/
theorem node7022_second : fieldsCheck 13 12 7022 node7022 = true := by
  cega

/-- The stored value of the node `7023`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7023 : ℕ :=
  consChunk 288 0x80000000000060aa912f258280000000000095471ff3bcd97fffffffffffba07efe66dd9 <|
  consChunk 288 0x8000000000002e2b9d1d56a87fffffffffffca940e6e11497fffffffffffc25b5e38c144 <|
  consChunk 288 0x7fffffffffffde5da5bb78978000000000000decf716f57b7fffffffffffe6e7e5c85c7c <|
  consChunk 288 0x8000000000000530f164d4697fffffffffffe5dda43e96938000000000000a31206352e4 <|
  consChunk 288 0x7fffffffffffec3474bcf6ef7ffffffffffff9460f159f9d800000000000019da2040070 <|
  consChunk 288 0x8000000000000451518034d880000000000006651f94f4f58000000000000073cd46518d <|
  consChunk 288 0x7ffffffffffffcbc6724084a8000000000000d671753d2bc7ffffffffffffd2e717bea3c <|
  consChunk 288 0x7ffffffffffff9346459027b7ffffffffffffc7d041a43137ffffffffffffd2ddaea56a4 <|
  consChunk 288 0x800000018395c7ec27cd955080000000b374aec84ecf94187ffffffffffffbbbb5da8dce <|
  consChunk 288 0x800000003dea6c954e708e8a800000003725fa889a3f7981800000009fd713aeeb4c0606 <|
  consChunk 288 0x8000000001c94fff050179738000000015fde109def6ad4d80000000172e51fb1c810c97 <|
  consChunk 288 0x8000000004c66e1f4773124f8000000007538f788a032c7d800000000a0f556c11951402 <|
  consChunk 288 0x8000000000c812cbe1186998800000000325c664aa2bd86e800000000026fc565040f1e7 <|
  consChunk 288 0x80000000011141d79b646a8980000000004b61e56d209421800000000202dd67d599fd12 <|
  consChunk 288 0x8000000000f8b6589d962f7f80000000005199629f56053e800000000063a50d5c801fc2 <|
  consChunk 288 0x80000000001481569a006a2280000000008116f02cf08bde800000000063696c27f57d7e <|
  consChunk 288 0x8000000000000fa81e98e4bc800000000011b9be5cb1dd21800000000073411b52187285 <|
  0x80000000000955fa9af42f9c80000000000a2b4f3b4a7e4680000000000000032e38659d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7023` pass. -/
theorem node7023_first : firstCheck 7023 node7023 = true := by
  cega

/-- The fields `13` to `24` of the node `7023` pass. -/
theorem node7023_second : fieldsCheck 13 12 7023 node7023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
