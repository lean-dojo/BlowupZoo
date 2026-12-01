/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0416
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3424` to `3431` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3424` to `3431`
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

* `node3424` to `node3431`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3424_first`, `_second` to `node3431_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3424`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3424 : ℕ :=
  consChunk 288 0x80000000000008a1d1dcf4a78000000000000e515103451f7ffffffffffff1188044e109 <|
  consChunk 288 0x800000000000043e25ec82077ffffffffffffc4d18a475707ffffffffffffbdbdcd1578d <|
  consChunk 288 0x7ffffffffffffe78dda9b9d280000000000001052db98b157ffffffffffffd2865523870 <|
  consChunk 288 0x80000000000000b8a84c7b157ffffffffffffe6277ecaefa80000000000001798103d37f <|
  consChunk 288 0x7fffffffffffff8e6996ccf57fffffffffffff5cf8170fd480000000000000fd1cc8043b <|
  consChunk 288 0x7fffffffffffffc2a7426d6680000000000000b4a1ea1321800000000000002f764cb359 <|
  consChunk 288 0x800000000000000d751c450380000000000000bc9644ef987fffffffffffff78b3551af3 <|
  consChunk 288 0x7fffffffffffffc2399ed8487fffffffffffffe2201f14247fffffffffffff8f94a52c7f <|
  consChunk 288 0x800000042efbe03364e97b8a80000004e17755c9e76d6b7e80000000000000306ef6af21 <|
  consChunk 288 0x800000008063ce287802d29d80000000df6da30c43a343f580000002283191aad0dd5993 <|
  consChunk 288 0x8000000006452e5dad86772c800000003f87037395a3443d800000006a34a30338d80793 <|
  consChunk 288 0x800000000d420aa585f6066580000000133bc093ce8874618000000021b56d7f54bd2da8 <|
  consChunk 288 0x80000000044167817242967080000000077cc523232e3a728000000003bfd1f5f03632b2 <|
  consChunk 288 0x80000000032a1e5c6bb998a180000000001231afe319450d800000000499ee2c145ea010 <|
  consChunk 288 0x800000000291e29a73f33ca880000000022d8e81f82550e48000000000b4e2364c894c02 <|
  consChunk 288 0x80000000000f805264df4e3c800000000299ca1db0401f6380000000003db9346f717c0e <|
  consChunk 288 0x80000000000000089cf4a53e80000000000e82d3f4e7d6028000000000b3ef5c279619cf <|
  0x80000000000c1a5d5a7ead9680000000000c25f9702c9a658000000000000000164a2828

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3424` pass. -/
theorem node3424_first : firstCheck 3424 node3424 = true := by
  cega

/-- The fields `13` to `24` of the node `3424` pass. -/
theorem node3424_second : fieldsCheck 13 12 3424 node3424 = true := by
  cega

/-- The stored value of the node `3425`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3425 : ℕ :=
  consChunk 288 0x80000000000008a3fd3fc4888000000000000e44d4a93c067ffffffffffff12389ead9bc <|
  consChunk 288 0x800000000000043acf8b98887ffffffffffffc4e4ca627237ffffffffffffbd5ac2d9fc1 <|
  consChunk 288 0x7ffffffffffffe75d213b72c8000000000000105e79e11d27ffffffffffffd2545bb4b99 <|
  consChunk 288 0x80000000000000b96aa637f87ffffffffffffe64689cbe948000000000000176cbdc27b7 <|
  consChunk 288 0x7fffffffffffff8c9852c2247fffffffffffff5cdcde6c9e80000000000000fffad2a53f <|
  consChunk 288 0x7fffffffffffffc4fbeb658580000000000000b305ddee43800000000000002f4d34a47b <|
  consChunk 288 0x800000000000000dd048409480000000000000bba2fedb7e7fffffffffffff7842e6d8bb <|
  consChunk 288 0x7fffffffffffffc282a724317fffffffffffffe423cca2ea7fffffffffffff8d304bf02e <|
  consChunk 288 0x80000004340c512206de37a880000004e657c0d77ac6f4758000000000000030570808f5 <|
  consChunk 288 0x80000000813227b7a9c359de80000000e13fa27a6c5e9c14800000022c4add56f89a844b <|
  consChunk 288 0x80000000065431b45f7fa90980000000400a16ac0a96ef21800000006abd43dba83088c2 <|
  consChunk 288 0x800000000d4dc3a80de17774800000001350e5e7cfa7f31780000000220438642e38696c <|
  consChunk 288 0x80000000044881b42f7c597f800000000791edf4dff60b3b8000000003c75d88c5c18195 <|
  consChunk 288 0x80000000032cc6e6de4d59f8800000000012492a8ccb39158000000004a762765feb31a7 <|
  consChunk 288 0x800000000292c9fbfc83a06f80000000022ee9af528aee3d8000000000b43c8ff24b394a <|
  consChunk 288 0x80000000000f7e03fd65b5d38000000002a403431df62c8280000000003de281403a2d3d <|
  consChunk 288 0x8000000000000008735dfb3d80000000000e7aacf2b85dc78000000000b5f5748d1d7bcd <|
  0x80000000000c1e1c8c1aa9bf80000000000c299bb41e145a80000000000000001611edf1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3425` pass. -/
theorem node3425_first : firstCheck 3425 node3425 = true := by
  cega

/-- The fields `13` to `24` of the node `3425` pass. -/
theorem node3425_second : fieldsCheck 13 12 3425 node3425 = true := by
  cega

/-- The stored value of the node `3426`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3426 : ℕ :=
  consChunk 288 0x80000000000008a6138ff05b8000000000000e3872f2aa327ffffffffffff12e8dbfff60 <|
  consChunk 288 0x8000000000000437762b894a7ffffffffffffc4f71451f407ffffffffffffbcf8b00936b <|
  consChunk 288 0x7ffffffffffffe72bf09b59f80000000000001069d3485ab7ffffffffffffd224182bba2 <|
  consChunk 288 0x80000000000000ba1a7abbc67ffffffffffffe6667f4cb9680000000000001742bb84667 <|
  consChunk 288 0x7fffffffffffff8ab644669a7fffffffffffff5cc2ef0b3d8000000000000102c5739cba <|
  consChunk 288 0x7fffffffffffffc7433b1c6280000000000000b179b58d16800000000000002f17fa72a8 <|
  consChunk 288 0x800000000000000e19d347dd80000000000000ba958ce3a07fffffffffffff77d68adc69 <|
  consChunk 288 0x7fffffffffffffc2b2b0c3687fffffffffffffe6271fc34f7fffffffffffff8ad7b45d5b <|
  consChunk 288 0x80000004391ca183c0aaffef80000004eb345b99eb7cabaf8000000000000030294e81ce <|
  consChunk 288 0x8000000082015b43a8a7891d80000000e3140344e8caddde800000023066847353bb9ba2 <|
  consChunk 288 0x80000000066345511c2ada8a80000000408d35f8e212aef7800000006b455b5f055540c9 <|
  consChunk 288 0x800000000d592043e85915e48000000013665b08e15cceae800000002253acce59652e52 <|
  consChunk 288 0x80000000044f9db41a6354608000000007a723a766c288878000000003cece94a7303543 <|
  consChunk 288 0x80000000032f935f65d2740680000000001260b00bf7d8498000000004b50ae518641ad5 <|
  consChunk 288 0x8000000002936bc7dac691e8800000000230421a61b6ac5d8000000000b3a6b937c62d54 <|
  consChunk 288 0x80000000000f7fcd35d94cfe8000000002ae45609cc0713280000000003e0db74f9044c3 <|
  consChunk 288 0x80000000000000084a9b68bb80000000000e6cc7acee63f28000000000b819b567665a20 <|
  0x80000000000c21d38112f51380000000000c2d35feed5c9c800000000000000015da24b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3426` pass. -/
theorem node3426_first : firstCheck 3426 node3426 = true := by
  cega

/-- The fields `13` to `24` of the node `3426` pass. -/
theorem node3426_second : fieldsCheck 13 12 3426 node3426 = true := by
  cega

/-- The stored value of the node `3427`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3427 : ℕ :=
  consChunk 288 0x80000000000008a814ce21d58000000000000e2c2b1738bb7ffffffffffff1398c1685e4 <|
  consChunk 288 0x80000000000004341a20743d7ffffffffffffc5086d795f77ffffffffffffbc9796e270d <|
  consChunk 288 0x7ffffffffffffe6fa52eb23f80000000000001074e6066bd7ffffffffffffd1f58723245 <|
  consChunk 288 0x80000000000000bab81a56667ffffffffffffe68752197c38000000000000171a0c29f29 <|
  consChunk 288 0x7fffffffffffff88c45bc0457fffffffffffff5caa39f45780000000000001057c3d04f3 <|
  consChunk 288 0x7fffffffffffffc97c63ca8880000000000000affd989082800000000000002ed6d5f49c <|
  consChunk 288 0x800000000000000e51c80ac780000000000000b96f0c72a47fffffffffffff776e4a00c0 <|
  consChunk 288 0x7fffffffffffffc2ca4e67127fffffffffffffe829124c547fffffffffffff888bce45da <|
  consChunk 288 0x800000043e2ccc20345158f680000004f00d2b3a73e9d4d7800000000000002fe62610a5 <|
  consChunk 288 0x8000000082d16e5126db30a880000000e4eac9c85c66d2468000000234848594222b82d2 <|
  consChunk 288 0x80000000067269262f778e098000000041105f6d66cbd074800000006bccee96bebbac6e <|
  consChunk 288 0x800000000d64232085d6715b80000000137c23b494b953278000000022a3cd72b6436090 <|
  consChunk 288 0x800000000456bb7d2e79ddf28000000007bc6428ff65648d8000000003d6245b1e7b8915 <|
  consChunk 288 0x80000000033284bf6c727dbb8000000000127815493c0d118000000004c2e846402a6ee3 <|
  consChunk 288 0x800000000293c92f5f3fb86b80000000023197b7b7d8849d8000000000b3218bd8cc6cd3 <|
  consChunk 288 0x80000000000f8635e2298d398000000002b88df7fddd2f9f80000000003e3ac2cfe81a23 <|
  consChunk 288 0x800000000000000822a8463180000000000e58e66045a81b8000000000ba5c686e266e52 <|
  0x80000000000c258262a146c180000000000c30c8793076ee800000000000000015a2cc02

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3427` pass. -/
theorem node3427_first : firstCheck 3427 node3427 = true := by
  cega

/-- The fields `13` to `24` of the node `3427` pass. -/
theorem node3427_second : fieldsCheck 13 12 3427 node3427 = true := by
  cega

/-- The stored value of the node `3428`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3428 : ℕ :=
  consChunk 288 0x80000000000008aa0157c9bc8000000000000e1ffcb163fc7ffffffffffff14484e7bab0 <|
  consChunk 288 0x8000000000000430bc01075d7ffffffffffffc518d690e897ffffffffffffbc377474473 <|
  consChunk 288 0x7ffffffffffffe6c84ed47778000000000000107fb1bb9ad7ffffffffffffd1c8a15b4a4 <|
  consChunk 288 0x80000000000000bb43f0300a7ffffffffffffe6a8f2beb00800000000000016f2b4fdc88 <|
  consChunk 288 0x7fffffffffffff86c36dbcee7fffffffffffff5c92af0c5180000000000001081ee90e59 <|
  consChunk 288 0x7fffffffffffffcba68ebd9380000000000000ae91b7c150800000000000002e89f8d829 <|
  consChunk 288 0x800000000000000e7842c71580000000000000b830b3af037fffffffffffff770a2afc3b <|
  consChunk 288 0x7fffffffffffffc2ca1703687fffffffffffffea28abc9607fffffffffffff864d715ce2 <|
  consChunk 288 0x80000004433ccfc4c43f6b6f80000004f4e238570cc4c7d2800000000000002f8def1a8f <|
  consChunk 288 0x8000000083a267bf410687f480000000e6c3fc403081958c8000000238a4e24ae2da2f60 <|
  consChunk 288 0x8000000006819d395739a00d80000000419391e5928e7ed7800000006c5403c718512e8a <|
  consChunk 288 0x800000000d6ecf3bb97e162780000000139243f7661a3b078000000022f49d7e306e52e7 <|
  consChunk 288 0x80000000045ddb0c7c39a5ac8000000007d1ad7c383085ec8000000003dd5e3ee4326a97 <|
  consChunk 288 0x8000000003359c013d1065128000000000128f314be47fab8000000004d0fb7fb40b606a <|
  consChunk 288 0x800000000293e3a33c1f4588800000000232ea7bd37a3e948000000000b2add458398721 <|
  consChunk 288 0x80000000000f91bee1d7ce088000000002c2da75ac62410180000000003e698f543d29a8 <|
  consChunk 288 0x8000000000000007fb80097680000000000e3ed7689ee4ea8000000000bcbde1da24d569 <|
  0x80000000000c29295c55676480000000000c34534dd465ab8000000000000000156be378

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3428` pass. -/
theorem node3428_first : firstCheck 3428 node3428 = true := by
  cega

/-- The fields `13` to `24` of the node `3428` pass. -/
theorem node3428_second : fieldsCheck 13 12 3428 node3428 = true := by
  cega

/-- The stored value of the node `3429`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3429 : ℕ :=
  consChunk 288 0x80000000000008abd9c92c1d8000000000000e13e79ff6cd7ffffffffffff14f77f07e8c <|
  consChunk 288 0x800000000000042d5c8f41dc7ffffffffffffc5284d305b27ffffffffffffbbd8424ac93 <|
  consChunk 288 0x7ffffffffffffe695e8ac2a38000000000000108a36fdffd7ffffffffffffd19d5d06bb2 <|
  consChunk 288 0x80000000000000bbbe7953f47ffffffffffffe6cb506154d800000000000016ccbcde5b2 <|
  consChunk 288 0x7fffffffffffff84b43dc6ff7fffffffffffff5c7c3cf53c800000000000010aad4e5648 <|
  consChunk 288 0x7fffffffffffffcdc0e3d80380000000000000ad3647a8ad800000000000002e3192c5ab <|
  consChunk 288 0x800000000000000e8d6d5c3480000000000000b6dbc9fcaa7fffffffffffff76aa32211f <|
  consChunk 288 0x7fffffffffffffc2b2a729fa7fffffffffffffec24fe15a07fffffffffffff841d60be9d <|
  consChunk 288 0x80000004484ca5e4b5ce3ed080000004f9b3856a1cee373d800000000000002f21110f4d <|
  consChunk 288 0x8000000084744dcd05137a9b80000000e89fa01f3ff2068f800000023cc799763a8614dc <|
  consChunk 288 0x800000000690e17c2a442360800000004216cbb6b814df7b800000006cdaa07613d55a5c <|
  consChunk 288 0x800000000d79277cf26848648000000013a8bfa5818296058000000023461fcdfbf53b95 <|
  consChunk 288 0x800000000464fc61e3d2f7808000000007e6fd722c6bd9558000000003e47ba38e7b8bbd <|
  consChunk 288 0x800000000338da0ecd65157f800000000012a5de117a19c28000000004df456ca2a06914 <|
  consChunk 288 0x800000000293bcb9af462adc8000000002343a5c33d9b8788000000000b24c4920354791 <|
  consChunk 288 0x80000000000fa2e1a52d16d48000000002cd28270166cf8180000000003e9a099cd53788 <|
  consChunk 288 0x8000000000000007d51e44ec80000000000e1e779c89390c8000000000bf3e7de59ea0c9 <|
  0x80000000000c2cc893d0e51780000000000c37d6a1d8e1d3800000000000000015356aa5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3429` pass. -/
theorem node3429_first : firstCheck 3429 node3429 = true := by
  cega

/-- The fields `13` to `24` of the node `3429` pass. -/
theorem node3429_second : fieldsCheck 13 12 3429 node3429 = true := by
  cega

/-- The stored value of the node `3430`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3430 : ℕ :=
  consChunk 288 0x80000000000008ad9ed23b048000000000000e07ebd99ed47ffffffffffff15a64da4e7f <|
  consChunk 288 0x8000000000000429fc97ca087ffffffffffffc536cdff5167ffffffffffffbb79f8d6512 <|
  consChunk 288 0x7ffffffffffffe6632418d818000000000000109476b94fe7ffffffffffffd173af99275 <|
  consChunk 288 0x80000000000000bc2838a1067ffffffffffffe6ee59e6359800000000000016a82ac7ef1 <|
  consChunk 288 0x7fffffffffffff82978b0a607fffffffffffff5c66d14edf800000000000010d27500ab2 <|
  consChunk 288 0x7fffffffffffffcfca937a1880000000000000abeb78dc8c800000000000002dcdd6b0ae <|
  consChunk 288 0x800000000000000e917a650c80000000000000b5719df14d7fffffffffffff764e6187ca <|
  consChunk 288 0x7fffffffffffffc284a3861c7fffffffffffffee1d20e7257fffffffffffff81fc503648 <|
  consChunk 288 0x800000044d5c3a5ea60263d780000004fe810684f9dd52f5800000000000002e9ffddaf1 <|
  consChunk 288 0x800000008547243e32cb328680000000ea7db784091bc65a8000000240eca21060b90537 <|
  consChunk 288 0x8000000006a035a77bc7abdf80000000429a09763b968e32800000006d60c79c2d9729a7 <|
  consChunk 288 0x800000000d832e5370fd59548000000013bf99dd0fffc6888000000023985631be4ac28a <|
  consChunk 288 0x80000000046c1f818ccd45b08000000007fc5169290ed9db8000000003eb7bcef2f7f273 <|
  consChunk 288 0x80000000033c3fb228091a15800000000012bbf9ae9dcddb8000000004edc6bad91e708f <|
  consChunk 288 0x80000000029356172302f938800000000235875033eb01168000000000b1fd82d6b4b167 <|
  consChunk 288 0x80000000000fba0f671ef7958000000002d774311f39c5a380000000003ecc216f7f84db <|
  consChunk 288 0x8000000000000007af7ea6c380000000000df7b439d5fe348000000000c1de9e08890531 <|
  0x80000000000c3060190994fa80000000000c3b528492e121800000000000000014ff6116

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3430` pass. -/
theorem node3430_first : firstCheck 3430 node3430 = true := by
  cega

/-- The fields `13` to `24` of the node `3430` pass. -/
theorem node3430_second : fieldsCheck 13 12 3430 node3430 = true := by
  cega

/-- The stored value of the node `3431`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3431 : ℕ :=
  consChunk 288 0x80000000000008af510779658000000000000dfc093c1fee7ffffffffffff1654b680530 <|
  consChunk 288 0x80000000000004269cced7b67ffffffffffffc5445712a5f7ffffffffffffbb1c9207920 <|
  consChunk 288 0x7ffffffffffffe63005d3f2c8000000000000109e71839f17ffffffffffffd14b8fb5bd5 <|
  consChunk 288 0x80000000000000bc81aa29157ffffffffffffe711ff296f880000000000001685044920b <|
  consChunk 288 0x7fffffffffffff806e1e80307fffffffffffff5c52594ab0800000000000010f8ccd4162 <|
  consChunk 288 0x7fffffffffffffd1c2e0b7d180000000000000aab16fadfb800000000000002d5f0023e0 <|
  consChunk 288 0x800000000000000e84a05ccb80000000000000b3f37abf957fffffffffffff75f6b9980e <|
  consChunk 288 0x7fffffffffffffc240bbd0e27ffffffffffffff0102d58be7fffffffffffff7feaea18db <|
  consChunk 288 0x80000004526b663ff57c4cbd80000005034a9c3849d7b3a1800000000000002e0b355291 <|
  consChunk 288 0x80000000861aeb09975f73b780000000ec5e3f5b5dd48707800000024513e7a7bb5cddc3 <|
  consChunk 288 0x8000000006af9921fff0a97080000000431d451d3c23525b800000006de678669bef25ed <|
  consChunk 288 0x800000000d8ce575251b66868000000013d6d4ae05410d158000000023eb40e245cfa2dd <|
  consChunk 288 0x8000000004734474c4555029800000000811a61ed5480e408000000003f25dd3489ab9de <|
  consChunk 288 0x80000000033fcd8af54b94f6800000000012d1677f9d46038000000004fc7fcf7175fdf1 <|
  consChunk 288 0x800000000292b15e2ef65ba4800000000236d1517c3b8ac68000000000b1c1f78951903c <|
  consChunk 288 0x80000000000fd7b018ec3b368000000002e1bb8ae676cbc180000000003effcb33214d83 <|
  consChunk 288 0x80000000000000078a9cf82e80000000000dca8c0d540aad8000000000c49ea670872c8e <|
  0x80000000000c33efe0393be880000000000c3ec6e99c4661800000000000000014c9c653

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3431` pass. -/
theorem node3431_first : firstCheck 3431 node3431 = true := by
  cega

/-- The fields `13` to `24` of the node `3431` pass. -/
theorem node3431_second : fieldsCheck 13 12 3431 node3431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
