/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0480
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3936` to `3943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3936` to `3943`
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

* `node3936` to `node3943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3936_first`, `_second` to `node3943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3936 : ℕ :=
  consChunk 288 0x7ffffffffffffe5665311eed7ffffffffffffe3025bebe2480000000000001c506c86d59 <|
  consChunk 288 0x7fffffffffffff05909446eb80000000000001257dfa62be800000000000015cbc61b704 <|
  consChunk 288 0x80000000000000a589a3d57a7fffffffffffffbcb08c194980000000000000c69f61e664 <|
  consChunk 288 0x7fffffffffffffc91a352457800000000000005f13afcbc17fffffffffffff7e04ec78a8 <|
  consChunk 288 0x80000000000000400d118e30800000000000001e6d684eae7fffffffffffffb788ada58d <|
  consChunk 288 0x800000000000001b10ea9c9c7fffffffffffffc9ef2dbb247ffffffffffffffed2d49e82 <|
  consChunk 288 0x8000000000000006b966f55f7fffffffffffffd899fda8c98000000000000022e5eff43b <|
  consChunk 288 0x80000000000000202e63a7f5800000000000000418d44745800000000000002941814887 <|
  consChunk 288 0x80000001d938db3f695019f780000001c26221902ca5229c7ffffffffffffffc699716b8 <|
  consChunk 288 0x80000000c10b235c0b95c57d800000010e52ffd7ed791be5800000018fdeffb6b53c947e <|
  consChunk 288 0x800000000a75cfb9c21b9b76800000005a8349621ec90ad8800000008dfd06da4f7edc29 <|
  consChunk 288 0x800000001614eae0a3b88a7280000000285a6078f04781d8800000003ffbe23b17dd0d1b <|
  consChunk 288 0x8000000001f80ecc6e5ab712800000000d547f99977e53e380000000079311d62ddbb777 <|
  consChunk 288 0x8000000006d19c0054afdcfb8000000000502a5a9cd3a502800000000a6408862defe97b <|
  consChunk 288 0x80000000044b4be02df777ce80000000029df12a3894090080000000028ce0518a3d86c2 <|
  consChunk 288 0x800000000059d0c7b8c848e180000000041e33915ccb6c5680000000005d5165e92c8c71 <|
  consChunk 288 0x80000000000000000780b672800000000043c43cb8b332b680000000027eb2f8d81ae7ea <|
  0x8000000000035b8a554a6ac18000000000035b1d07c41299800000000000000000bcb0dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3936` pass. -/
theorem node3936_first : firstCheck 3936 node3936 = true := by
  cega

/-- The fields `13` to `24` of the node `3936` pass. -/
theorem node3936_second : fieldsCheck 13 12 3936 node3936 = true := by
  cega

/-- The stored value of the node `3937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3937 : ℕ :=
  consChunk 288 0x7ffffffffffffe5de2eaf1767ffffffffffffe38787f539380000000000001bcd24ce667 <|
  consChunk 288 0x7fffffffffffff09995c8b8680000000000001209b0a7c008000000000000156c139eeab <|
  consChunk 288 0x80000000000000a3147473a57fffffffffffffbdb773361d80000000000000c38b2336ed <|
  consChunk 288 0x7fffffffffffffc9d1735422800000000000005dc68d6da77fffffffffffff7fdc7e4a2c <|
  consChunk 288 0x800000000000003f2e7347d1800000000000001dc17576707fffffffffffffb87b7bde36 <|
  consChunk 288 0x800000000000001ad2f24a557fffffffffffffcacc6fa8c87fffffffffffffff0b6829ae <|
  consChunk 288 0x800000000000000679ad73737fffffffffffffd91fbe9324800000000000002236a40b57 <|
  consChunk 288 0x800000000000001fab80c6c58000000000000003eb2f811280000000000000289b7ccde3 <|
  consChunk 288 0x80000001d16b3315e56570b980000001bad871703c4a90cd7ffffffffffffffc8b82566b <|
  consChunk 288 0x80000000be349293332c0559800000010a2b66ada16abf268000000189799a9827559e56 <|
  consChunk 288 0x800000000a52cfe46b811c7c80000000594e63003c0f5ea2800000008bff33f1db588fee <|
  consChunk 288 0x8000000015d1947d29179b5f8000000027dce7eea3bfb7da800000003f2c2c6073a0613e <|
  consChunk 288 0x8000000001ec3d36a408cb19800000000d2c14552e43fa9c80000000077c881f64b79b72 <|
  consChunk 288 0x8000000006b8c30810b7a55d80000000004cfb3f41bb96a6800000000a431ca684b1c39b <|
  consChunk 288 0x80000000043ceaf4685583de8000000002911ad5b0fde2c98000000002846463be24874c <|
  consChunk 288 0x80000000005742d940e389b580000000040f453eb168af5d80000000005a199c82c76084 <|
  consChunk 288 0x80000000000000000757821c8000000000423250c92fe887800000000275ad8482f4055a <|
  0x8000000000035120b5323f0d80000000000350b49de4705e800000000000000000ba6037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3937` pass. -/
theorem node3937_first : firstCheck 3937 node3937 = true := by
  cega

/-- The fields `13` to `24` of the node `3937` pass. -/
theorem node3937_second : fieldsCheck 13 12 3937 node3937 = true := by
  cega

/-- The stored value of the node `3938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3938 : ℕ :=
  consChunk 288 0x7ffffffffffffe6565b5fe0f7ffffffffffffe40cef83fe380000000000001b49b1018b5 <|
  consChunk 288 0x7fffffffffffff0da8ff647a800000000000011bb1a0dc098000000000000150c03360ff <|
  consChunk 288 0x80000000000000a098e83a577fffffffffffffbec0b6dccf80000000000000c070581b05 <|
  consChunk 288 0x7fffffffffffffca8b85ceef800000000000005c7500de867fffffffffffff81b9ba894f <|
  consChunk 288 0x800000000000003e4d03f958800000000000001d1668fb857fffffffffffffb971df25b4 <|
  consChunk 288 0x800000000000001a92e38aba7fffffffffffffcbab0d139e7fffffffffffffff426e0b07 <|
  consChunk 288 0x80000000000000063a9883627fffffffffffffd9a7559caa80000000000000218737b64c <|
  consChunk 288 0x800000000000001f272137ca8000000000000003be07e2888000000000000027f3fb797e <|
  consChunk 288 0x80000001c996be99e259d22180000001b34948092b4d15a67ffffffffffffffcad270859 <|
  consChunk 288 0x80000000bb5897c896b75fe58000000105fd76669370204280000001830cc83683462191 <|
  consChunk 288 0x800000000a2f6fe1de22a6ba800000005816506ce072c90c8000000089fcd8175b37ee14 <|
  consChunk 288 0x80000000158d73d92a50c1ed80000000275df15915ec9567800000003e5a1ccb4c6e5534 <|
  consChunk 288 0x8000000001e07f7bcb9e03a6800000000d0333b40cf0aef1800000000765ba313d7e55e4 <|
  consChunk 288 0x80000000069fb1d0e85c67ac800000000049dcc1685519c5800000000a21d3f657668e01 <|
  consChunk 288 0x80000000042e50166993adb98000000002843acf45d64ea680000000027bd150b7bae4e8 <|
  consChunk 288 0x800000000054a68e85645c5b80000000040019c061fcb400800000000056de72c2bcb507 <|
  consChunk 288 0x8000000000000000072e90238000000000408f2d951886c280000000026c73385820b00b <|
  0x80000000000346b3e52691e18000000000034649058fcd48800000000000000000b80f3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3938` pass. -/
theorem node3938_first : firstCheck 3938 node3938 = true := by
  cega

/-- The fields `13` to `24` of the node `3938` pass. -/
theorem node3938_second : fieldsCheck 13 12 3938 node3938 = true := by
  cega

/-- The stored value of the node `3939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3939 : ℕ :=
  consChunk 288 0x7ffffffffffffe6ced2a2f227ffffffffffffe4928b8e48080000000000001ac617ef6a6 <|
  consChunk 288 0x7fffffffffffff11bf452e148000000000000116c202e53d800000000000014ab9a2e95b <|
  consChunk 288 0x800000000000009e171a1dbc7fffffffffffffbfcc4a805a80000000000000bd4f281a42 <|
  consChunk 288 0x7fffffffffffffcb486ad790800000000000005b1f10aeab7fffffffffffff839c91ff3b <|
  consChunk 288 0x800000000000003d68c44a51800000000000001c6c4ea5af7fffffffffffffba6bd743bd <|
  consChunk 288 0x800000000000001a50b5e70c7fffffffffffffcc8afcfd8e7fffffffffffffff77d99c03 <|
  consChunk 288 0x8000000000000005fc3706ff7fffffffffffffda30c1d0b18000000000000020d7bd68c0 <|
  consChunk 288 0x800000000000001ea1573f9380000000000000039169d28c80000000000000274b0b91b9 <|
  consChunk 288 0x80000001c1bb94bb3bda7cfc80000001abb4bfed944ca1ee7ffffffffffffffcce7c4834 <|
  consChunk 288 0x80000000b87722c18335fe568000000101c928012158ea49800000017c98900c5e81ed8d <|
  consChunk 288 0x800000000a0bacdd727067478000000056dafc4d26d360848000000087f5dd7766aff9cd <|
  consChunk 288 0x8000000015487fb1cbd66d128000000026dd6cb2e0f973d2800000003d859ecbfd7c0a89 <|
  consChunk 288 0x8000000001d4d6a499c95b9c800000000cd9d8cad38ed34980000000074ea4af52b5caa2 <|
  consChunk 288 0x800000000686689db633a085800000000046cfbace0f4f4c800000000a002c41abac0391 <|
  consChunk 288 0x80000000041f7d0e43b49c4980000000027752cdb91154d2800000000273280910a6ab78 <|
  consChunk 288 0x800000000051fe0786d58eb08000000003f0b3592dd8afea800000000053a1e2b889d635 <|
  consChunk 288 0x80000000000000000705e24180000000003edc6110fa79ca8000000002630662b9c129e8 <|
  0x8000000000033c42035f22058000000000033bd85cf87664800000000000000000b5bdea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3939` pass. -/
theorem node3939_first : firstCheck 3939 node3939 = true := by
  cega

/-- The fields `13` to `24` of the node `3939` pass. -/
theorem node3939_second : fieldsCheck 13 12 3939 node3939 = true := by
  cega

/-- The stored value of the node `3940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3940 : ℕ :=
  consChunk 288 0x7ffffffffffffe7478cbed507ffffffffffffe51853c2a8e80000000000001a4261a2d31 <|
  consChunk 288 0x7fffffffffffff15dbe8d0278000000000000111cc84dba08000000000000144adee23d2 <|
  consChunk 288 0x800000000000009b8f2f435d7fffffffffffffc0da1d9ccb80000000000000ba27c62019 <|
  consChunk 288 0x7fffffffffffffcc081ca22d8000000000000059c4ca13a37fffffffffffff8584ecdc3a <|
  consChunk 288 0x800000000000003c81b98c8e800000000000001bc333100c7fffffffffffffbb695e9216 <|
  consChunk 288 0x800000000000001a0c63b4657fffffffffffffcd6c3337e17fffffffffffffffab9f6293 <|
  consChunk 288 0x8000000000000005be973c5a7fffffffffffffdabbff2bf280000000000000202848bb5e <|
  consChunk 288 0x800000000000001e1a3715858000000000000003656100e18000000000000026a0bddab2 <|
  consChunk 288 0x80000001b9d9e07fe131083980000001a41b0607fed316b17ffffffffffffffcef79c11e <|
  consChunk 288 0x80000000b5902f0fc660e42280000000fd8e83167c47197d80000001761d0ca329d0ef10 <|
  consChunk 288 0x8000000009e784d0f8e1400f80000000559c580a4d51f5428000000085ea37e7916f0b65 <|
  consChunk 288 0x800000001502b080a6b7584480000000265b4d448249a1c8800000003caea2ce529e6dec <|
  consChunk 288 0x8000000001c943b517b0b884800000000cafff9663c719a280000000073744d3a2076e18 <|
  consChunk 288 0x80000000066ce800d0f3b034800000000043d4eba7e507cd8000000009de23e9239d20f3 <|
  consChunk 288 0x80000000041073c1bbca40fe80000000026a64885258161680000000026a697c6f9e56ab <|
  consChunk 288 0x80000000004f4b413ce11ea78000000003e11476bc30106c80000000005065bfda40e08b <|
  consChunk 288 0x800000000000000006dd7a2f80000000003d1b644ea798b3800000000259696fd7ae8d9e <|
  0x80000000000331c9a14be13d8000000000033161358915df800000000000000000b36c45

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3940` pass. -/
theorem node3940_first : firstCheck 3940 node3940 = true := by
  cega

/-- The fields `13` to `24` of the node `3940` pass. -/
theorem node3940_second : fieldsCheck 13 12 3940 node3940 = true := by
  cega

/-- The stored value of the node `3941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3941 : ℕ :=
  consChunk 288 0x7ffffffffffffe7c08061c4b7ffffffffffffe59e3e24f48800000000000019be97c1253 <|
  consChunk 288 0x7fffffffffffff19fe934e76800000000000010cd18eafd3800000000000013e9d90b386 <|
  consChunk 288 0x8000000000000099015a8c327fffffffffffffc1ea1a5bd780000000000000b6fa74550f <|
  consChunk 288 0x7fffffffffffffccca8fcf098000000000000058664358af7fffffffffffff8772a7a518 <|
  consChunk 288 0x800000000000003b97ef83a3800000000000001b1b23c9157fffffffffffffbc6a67eadb <|
  consChunk 288 0x8000000000000019c5eb50257fffffffffffffce4e9f4b6a7fffffffffffffffddb5ba43 <|
  consChunk 288 0x800000000000000581c633b67fffffffffffffdb490566ca800000000000001f78ee8e6f <|
  consChunk 288 0x800000000000001d91d75190800000000000000339f7d6f28000000000000025f526592b <|
  consChunk 288 0x80000001b1f1ecbda42eab66800000019c7c6456697825197ffffffffffffffd10181ef0 <|
  consChunk 288 0x80000000b2a3cad0f13a43d180000000f94da62afa41ff45800000016f9a767ff8794267 <|
  consChunk 288 0x8000000009c2f7060878632280000000545a5ff30eb27b028000000083d9ea8d7191cb38 <|
  consChunk 288 0x8000000014bc01eec971bd268000000025d78c0e7a7bb25e800000003bd521b4e391d0c5 <|
  consChunk 288 0x8000000001bdc7ac888f4e01800000000c85a5f3d0674bbe80000000071f98fa276340b6 <|
  consChunk 288 0x800000000653312597d9094e800000000040ed06a3d09f208000000009bbba958067ba30 <|
  consChunk 288 0x800000000401367cf421310b80000000025d71b53ce3304a80000000026196dd6babea0f <|
  consChunk 288 0x80000000004c90136b1e7e568000000003d13fd60f3192dd80000000004d2bb59958d893 <|
  consChunk 288 0x800000000000000006b559a480000000003b4d97cb78c46e80000000024f9ef6425f34e4 <|
  0x800000000003274a1ac354aa80000000000326e2eb1329be800000000000000000b11a4d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3941` pass. -/
theorem node3941_first : firstCheck 3941 node3941 = true := by
  cega

/-- The fields `13` to `24` of the node `3941` pass. -/
theorem node3941_second : fieldsCheck 13 12 3941 node3941 = true := by
  cega

/-- The stored value of the node `3942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3942 : ℕ :=
  consChunk 288 0x7ffffffffffffe839a294e8f7ffffffffffffe6243f02c1f8000000000000193ac59485a <|
  consChunk 288 0x7fffffffffffff1e26dae6ea8000000000000107d19cd7718000000000000138891d12a2 <|
  consChunk 288 0x80000000000000966ddd71547fffffffffffffc2fc25447280000000000000b3c784f8bc <|
  consChunk 288 0x7fffffffffffffcd8fb2f9e88000000000000057039c8c2d7fffffffffffff89659263aa <|
  consChunk 288 0x800000000000003aab78e43b800000000000001a742f36137fffffffffffffbd6ede0db2 <|
  consChunk 288 0x80000000000000197d4f8e377fffffffffffffcf322c443d80000000000000000e152793 <|
  consChunk 288 0x800000000000000545cf83897fffffffffffffdbd7c7a394800000000000001ec9c4e2d9 <|
  consChunk 288 0x800000000000001d0850da0980000000000000030f3731138000000000000025485c629c <|
  consChunk 288 0x80000001aa04296ddacc172f8000000194d946cb41458fd27ffffffffffffffd3051441e <|
  consChunk 288 0x80000000afb219a5483430dc80000000f506ca5a73deaa488000000169112904856ff991 <|
  consChunk 288 0x80000000099e04505fe20c518000000053151d1494e253898000000081c50a5d6f4e2ae3 <|
  consChunk 288 0x800000001474738c1de1238580000000255228eee6ac53d8800000003af91e63589cd026 <|
  consChunk 288 0x8000000001b26385c5737c4a800000000c5acc22d43f0bb2800000000707a0e77fe1c26f <|
  consChunk 288 0x80000000063945f62742351c80000000003e18bbd6492f0a800000000998f198e70536d3 <|
  consChunk 288 0x8000000003f1c81f0d5520da8000000002507c0939b0bb75800000000258b1ce7cb3fe6e <|
  consChunk 288 0x800000000049ce388052cda48000000003c13895df0758e6800000000049f54e6b046866 <|
  consChunk 288 0x8000000000000000068d82588000000000397448a103b669800000000245a9bc13a89763 <|
  0x8000000000031cc3c32b6eb18000000000031c5dd0f7e71a800000000000000000aec803

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3942` pass. -/
theorem node3942_first : firstCheck 3942 node3942 = true := by
  cega

/-- The fields `13` to `24` of the node `3942` pass. -/
theorem node3942_second : fieldsCheck 13 12 3942 node3942 = true := by
  cega

/-- The stored value of the node `3943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3943 : ℕ :=
  consChunk 288 0x7ffffffffffffe8b2e7035197ffffffffffffe6aa493f938800000000000018b6f7c1a71 <|
  consChunk 288 0x7fffffffffffff225445d3968000000000000102cd3d21aa80000000000001327138e07a <|
  consChunk 288 0x8000000000000093d50618587fffffffffffffc4101dfeca80000000000000b08f582457 <|
  consChunk 288 0x7fffffffffffffce576f6d7a80000000000000559cfe52d47fffffffffffff8b5d72356f <|
  consChunk 288 0x8000000000000039bc6e7a888000000000000019ce6441b97fffffffffffffbe76a49131 <|
  consChunk 288 0x8000000000000019329748a17fffffffffffffd016c1650e80000000000000003cb846c8 <|
  consChunk 288 0x80000000000000050abd48637fffffffffffffdc68350b4f800000000000001e1ae273a2 <|
  consChunk 288 0x800000000000001c7dbe58148000000000000002e5266cf680000000000000249a79fbdb <|
  consChunk 288 0x80000001a21129a1d71137b2800000018d32396fb42a21d27ffffffffffffffd50203a69 <|
  consChunk 288 0x80000000acbb5353f787814f80000000f0ba41b5bb52b25e800000016281a0614ea13007 <|
  consChunk 288 0x800000000978aef6611d37ab8000000051cca472d175a9bb800000007fabbcfbdb1c59d5 <|
  consChunk 288 0x80000000142c08a66a6062f18000000024cb2a493e7fb012800000003a1aa52c8cbd6a29 <|
  consChunk 288 0x8000000001a71837d90b906b800000000c2f74b7817a3fb58000000006ef5dbc1fcca299 <|
  consChunk 288 0x80000000061f291580a155c380000000003b58bf62ce74e7800000000975cbe930e508b7 <|
  consChunk 288 0x8000000003e22c20125dae568000000002438538801db04380000000024fbc6cf1d3543b <|
  consChunk 288 0x800000000047075c53b86e7c8000000003b1023295c13868800000000046c4007ab3eb7b <|
  consChunk 288 0x80000000000000000665f60080000000003790bc4f74173080000000023b8cb3256d4987 <|
  0x8000000000031237dd1e369c80000000000311d329ccd99f800000000000000000ac7569

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3943` pass. -/
theorem node3943_first : firstCheck 3943 node3943 = true := by
  cega

/-- The fields `13` to `24` of the node `3943` pass. -/
theorem node3943_second : fieldsCheck 13 12 3943 node3943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
