/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0875
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7096` to `7103` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7096` to `7103`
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

* `node7096` to `node7103`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7096_first`, `_second` to `node7103_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7096`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7096 : ℕ :=
  consChunk 288 0x7fffffffffea3d60a4df8f357fffffffffdb178fb6125b95800000000018b25b67b87762 <|
  consChunk 288 0x7ffffffffff6db94359cba1b80000000000d9d6f7bc3dacb80000000000dd3972e80bce7 <|
  consChunk 288 0x8000000000060d8acb94cbdc7ffffffffffd136add2cb908800000000007ad09d78a0626 <|
  consChunk 288 0x7ffffffffffeb7f8f8c63d42800000000003ee836fd09ce17ffffffffffb9c1de1d8d317 <|
  consChunk 288 0x80000000000285bef4e5b0c0800000000001c0cc9481a9677ffffffffffd859c1acb3002 <|
  consChunk 288 0x8000000000009a6e45b3b8db7ffffffffffde005aad344d97fffffffffffacacbed54fc8 <|
  consChunk 288 0x80000000000064ba6b1af0d67ffffffffffe7fb652d3b6248000000000011faf79e48939 <|
  consChunk 288 0x800000000000f0445fb54602800000000000464dc369503c800000000001830c4164dac2 <|
  consChunk 288 0x800000a48a82b8de6ec433e08000004b1abd740c9b3ed6807ffffffffffffadcd9621ed3 <|
  consChunk 288 0x80000015c9eda410768b78cc8000001728414113ad7b065c800000379adca3761bb0ef40 <|
  consChunk 288 0x800000011ac3bdcf326b317480000006fbc86c5ac584ef2d8000000a162337dc36654ed6 <|
  consChunk 288 0x80000001b8a380c0cdad7fdc80000002621d9ec0c0f127668000000449f7f91bd5ca9982 <|
  consChunk 288 0x8000000060866043d2c041d580000000c444ef7b95556bf880000000442fbc2d656dccde <|
  consChunk 288 0x80000000884092313fbc4d638000000005cad9cb756f039a80000000b9200e1d9fbe588b <|
  consChunk 288 0x8000000044a93c86a99189dc800000002969eae997bd86c9800000000d6916e20e135d3f <|
  consChunk 288 0x80000000023ce9c9ab9a4d0a8000000042fcccd05dad07698000000007617c93fb3a434c <|
  consChunk 288 0x80000000000061cdaefc629d800000000070d31ad64258bd800000001e50e65f4bf6840a <|
  0x8000000000612a8f623bbee880000000005b6b935c379e10800000000000000a09bf8c24

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7096` pass. -/
theorem node7096_first : firstCheck 7096 node7096 = true := by
  cega

/-- The fields `13` to `24` of the node `7096` pass. -/
theorem node7096_second : fieldsCheck 13 12 7096 node7096 = true := by
  cega

/-- The stored value of the node `7097`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7097 : ℕ :=
  consChunk 288 0x7fffffffffea31cec39150817fffffffffdb1f1eb5bdedf18000000000188c75463a276d <|
  consChunk 288 0x7ffffffffff6d117d386108580000000000d9b26329b7ea580000000000ddcc444b45e08 <|
  consChunk 288 0x80000000000612ccb97c96287ffffffffffd0cd087d4b7c5800000000007a85907a5e809 <|
  consChunk 288 0x7ffffffffffeacafb69bef48800000000003ec1969677b367ffffffffffb9c1066ee4df2 <|
  consChunk 288 0x800000000002837e3ce51ec5800000000001c3e8bc900f0a7ffffffffffd8817d31ace7f <|
  consChunk 288 0x8000000000009a6e04de626c7ffffffffffddc02d7df4b857fffffffffffb22413a43008 <|
  consChunk 288 0x8000000000005f7b9ca0f70c7ffffffffffe83976f6918648000000000012292b141de2b <|
  consChunk 288 0x800000000000eea87f55afb2800000000000496c53403edb800000000001866d0a39bba3 <|
  consChunk 288 0x800000a83c90ad45e7d228608000004cd721a5520c9745207ffffffffffffba4e7844270 <|
  consChunk 288 0x80000016457d5c56d112468480000017a81cb18777be61a880000038ce6408f38c228aa0 <|
  consChunk 288 0x80000001204cdb6f1a93698e80000007235fac389b630be58000000a4d65ca27692e82a0 <|
  consChunk 288 0x80000001c203755089076169800000026f6c3628f5b330bb8000000461fbba5f5a8d70f3 <|
  consChunk 288 0x8000000062b125189363076180000000c87f26a4b86919ee800000004588b466b7582948 <|
  consChunk 288 0x800000008b6ea9b48b51fa7f8000000005ce0eafd67ff3d180000000bce22181e1eb5004 <|
  consChunk 288 0x8000000045f3493cbba98b24800000002a60f28e0d8f3646800000000db785877cb3f3a5 <|
  consChunk 288 0x800000000244339ca66da05e800000004495188a6fd7368e80000000076cd3e9e77841ae <|
  consChunk 288 0x80000000000062385f4e317e800000000070633774620cc4800000001eeb520b8a694da6 <|
  0x8000000000601365547ebd6580000000005a5983068f1701800000000000000a06e7980a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7097` pass. -/
theorem node7097_first : firstCheck 7097 node7097 = true := by
  cega

/-- The fields `13` to `24` of the node `7097` pass. -/
theorem node7097_second : fieldsCheck 13 12 7097 node7097 = true := by
  cega

/-- The stored value of the node `7098`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7098 : ℕ :=
  consChunk 288 0x7fffffffffea36bff76ba3d17fffffffffdb438d973ea062800000000018533742e858bb <|
  consChunk 288 0x7ffffffffff6cd9cc5cb137080000000000d8e67c4dcd46f80000000000ddb457400f36b <|
  consChunk 288 0x800000000006136a290d82e67ffffffffffd0888583218858000000000079dc61901419b <|
  consChunk 288 0x7ffffffffffea271f431f0b1800000000003e6a13b2c9f6f7ffffffffffb9f5b47a2cec3 <|
  consChunk 288 0x8000000000027f35a7ba8bb9800000000001c5a9204673b77ffffffffffd8c5b8b36a200 <|
  consChunk 288 0x8000000000009a15f59434527ffffffffffdd9a0323c33cc7fffffffffffb7c81bcab944 <|
  consChunk 288 0x8000000000005a070158b1a37ffffffffffe88ab114906ed800000000001249772d7ff3c <|
  consChunk 288 0x800000000000ec5f43a972348000000000004c32d181bef680000000000188a20c130c75 <|
  consChunk 288 0x800000abf4b41ce9dc2dbbc08000004e91b56a244dea90907ffffffffffffc57752d0db8 <|
  consChunk 288 0x80000016c2663a9196fefd108000001829b13c756b056ea08000003a0746d545b61f31d0 <|
  consChunk 288 0x8000000125f1fae865bb9988800000074b49643b51c453de8000000a85a4736fceecb7d6 <|
  consChunk 288 0x80000001cb75e21f579e20a7800000027ce26523cc661ac4800000047a65248f3c02b8cb <|
  consChunk 288 0x8000000064e7c5ee0a1e3e1980000000ccbd7a38e2be4ef48000000046f4a2cba8b415b4 <|
  consChunk 288 0x800000008ea9f08db2a07a478000000005cfc46b8388b41980000000c0ae76454620a1f3 <|
  consChunk 288 0x80000000473eb99f45fe184a800000002b5e87810d4ab72a800000000e06d0868ab819e4 <|
  consChunk 288 0x80000000024bdb988364940e8000000046332f4ea752884f800000000777174101ab22cd <|
  consChunk 288 0x800000000000628b8512aeeb80000000006ffd7aff1cc0dc800000001f87add5c557bda5 <|
  0x80000000005ecd2a52226e2180000000005de1cae778a378800000000000000a02e6d016

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7098` pass. -/
theorem node7098_first : firstCheck 7098 node7098 = true := by
  cega

/-- The fields `13` to `24` of the node `7098` pass. -/
theorem node7098_second : fieldsCheck 13 12 7098 node7098 = true := by
  cega

/-- The stored value of the node `7099`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7099 : ℕ :=
  consChunk 288 0x7fffffffffea4c625016b7cd7fffffffffdb85015808093280000000001806bb1322bceb <|
  consChunk 288 0x7ffffffffff6d13de345840e80000000000d772506d3990180000000000dcefb75a0d0aa <|
  consChunk 288 0x8000000000060f5410e077207ffffffffffd06a0c2e968058000000000078d4d72dbd457 <|
  consChunk 288 0x7ffffffffffe99529dbbc642800000000003de19f30996b37ffffffffffba604ebd8b5d4 <|
  consChunk 288 0x80000000000278e5d77b67ac800000000001c606b24bbffb7ffffffffffd92670c64f442 <|
  consChunk 288 0x8000000000009964b7133cb97ffffffffffdd8e6de2f31477fffffffffffbd91045e5ff8 <|
  consChunk 288 0x8000000000005463f09cdbff7ffffffffffe8eec6b42b2b180000000000125b7d92ca34b <|
  consChunk 288 0x800000000000e96aa96f49738000000000004e9d12e3b89c80000000000189a37062350e <|
  consChunk 288 0x800000afaefbd2408e05782080000050487b04ff93cc3d607ffffffffffffcf4d8521d77 <|
  consChunk 288 0x80000017402c3a646f0a385480000018ac7f2359fdc7da4c8000003b4466bf7e20bbb210 <|
  consChunk 288 0x800000012badd88c96f640b380000007735cc4c4c60df9b08000000abeab317b88ccd9d4 <|
  consChunk 288 0x80000001d4f1b7d11924cbe8800000028a727709bcf4290e80000004931da227f34bd76a <|
  consChunk 288 0x800000006728256998539aa380000000d0fbce77e357959b800000004872a86795aff380 <|
  consChunk 288 0x8000000091ef6ca09c7905148000000005d00486c75ba02980000000c4811683ee1aa276 <|
  consChunk 288 0x80000000488a0951af67037c800000002c61b80f5a3e224e800000000e56c4d003e9f882 <|
  consChunk 288 0x800000000253c55f82108a2e8000000047d5ac3933df9e7b80000000078041c886eb4d28 <|
  consChunk 288 0x80000000000062c6cfc3533580000000006fa2ec9101acf0800000002025424acee0e568 <|
  0x8000000000613f818aa54fb48000000000617722465af0e48000000000000009fe2cc9b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7099` pass. -/
theorem node7099_first : firstCheck 7099 node7099 = true := by
  cega

/-- The fields `13` to `24` of the node `7099` pass. -/
theorem node7099_second : fieldsCheck 13 12 7099 node7099 = true := by
  cega

/-- The stored value of the node `7100`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7100 : ℕ :=
  consChunk 288 0x7fffffffffea72c7eb9c1bf67fffffffffdbe36de0542bf4800000000017a73ab6b053f8 <|
  consChunk 288 0x7ffffffffff6dc09f85ac1cb80000000000d556060ded7b680000000000db7d94e13bebd <|
  consChunk 288 0x80000000000606834f01cda67ffffffffffd07241a29440f80000000000776f54d8bbb39 <|
  consChunk 288 0x7ffffffffffe9162855b8284800000000003d287adef3a6d7ffffffffffbb00e12f2763d <|
  consChunk 288 0x8000000000027092da38d0c6800000000001c4fcca5fa6ea7ffffffffffd9a374541105c <|
  consChunk 288 0x80000000000098595d87a0b77ffffffffffdd9dd2ae244cb7fffffffffffc376e4f69aca <|
  consChunk 288 0x8000000000004e99dc0a2d267ffffffffffe9654bb9165d680000000000125ef90cf6dfc <|
  consChunk 288 0x800000000000e5cdbd4ac3a880000000000050a7c18d7cbb800000000001896b704f9346 <|
  consChunk 288 0x800000b36777f0f0841bf3c080000051f982e878a618c9e07ffffffffffffd7daad45b25 <|
  consChunk 288 0x80000017be5219c68e270268800000193003dd633dfaba108000003c849c8603c726a530 <|
  consChunk 288 0x80000001317af093480a7fb7800000079b70d5fb3b128f928000000af8441ddffb96d336 <|
  consChunk 288 0x80000001de6de2af2d3278d680000002980e80a64433b23a80000004ac0df15e7e7b2792 <|
  consChunk 288 0x8000000069700f1cc0afd53f80000000d536068086683ed8800000004a01a82ccaa99b38 <|
  consChunk 288 0x80000000953c0af570cd27058000000005ced861cc4954ad80000000c85606d48d2198fd <|
  consChunk 288 0x8000000049d3b750e2938e3c800000002d69846729d871d7800000000ea72d191eff5793 <|
  consChunk 288 0x80000000025bd4010027a06b80000000497b1ee2e3e9e8498000000007884e5d070ca674 <|
  consChunk 288 0x80000000000062ea0ac6445180000000006f54df1a0b5f448000000020c356c819609026 <|
  0x800000000064aea3f6127f3b800000000064f828650fe78e8000000000000009f8b88fb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7100` pass. -/
theorem node7100_first : firstCheck 7100 node7100 = true := by
  cega

/-- The fields `13` to `24` of the node `7100` pass. -/
theorem node7100_second : fieldsCheck 13 12 7100 node7100 = true := by
  cega

/-- The stored value of the node `7101`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7101 : ℕ :=
  consChunk 288 0x7fffffffffeaa9e74ee1e3077fffffffffdc5e97092b9cc4800000000017350f55bbede0 <|
  consChunk 288 0x7ffffffffff6ee03dec3835180000000000d292d78f4fcdd80000000000d95e413ef2127 <|
  consChunk 288 0x800000000005f8f8933d4b007ffffffffffd0a188865b5d98000000000075acd77b521eb <|
  consChunk 288 0x7ffffffffffe8ab046aea9ff800000000003c3f3768b2cdf7ffffffffffbbd71eb519bb6 <|
  consChunk 288 0x8000000000026644105ca23a800000000001c289249298ee7ffffffffffda3c65d402b25 <|
  consChunk 288 0x80000000000096f372e53ebb7ffffffffffddc8690a4fa757fffffffffffc971d236b235 <|
  consChunk 288 0x80000000000048b03dcd51397ffffffffffe9edb65946755800000000001253bdaa60400 <|
  consChunk 288 0x800000000000e18c8e10205b80000000000052505f6a9baf80000000000187f659cc6a56 <|
  consChunk 288 0x800000b71a44dbe7da5105e080000053a2efdad770ba21c07ffffffffffffdf2c56122a0 <|
  consChunk 288 0x800000183c5abb5332d503ec80000019b3bbbd3ecb7fda148000003dc6bba74d46be90a0 <|
  consChunk 288 0x80000001375397944c682a7c80000007c35ce1c29caed6b68000000b32382b588fe5cbc8 <|
  consChunk 288 0x80000001e7e162c43941db3480000002a5a8884e9cf5839480000004c51e7214a79e9a8f <|
  consChunk 288 0x800000006bbd3fc277cb367780000000d9680de028e0e1de800000004ba04fba49bcf634 <|
  consChunk 288 0x80000000988cab18a7e572a38000000005cc48d6614ff50980000000cc2950c59bad7a8f <|
  consChunk 288 0x800000004b1a48c20926af85800000002e74e287c6597d20800000000ef7d25ce47528cf <|
  consChunk 288 0x800000000263eacc545ec06c800000004b22110e939fc99580000000078f375802b222eb <|
  consChunk 288 0x80000000000062f51d2d731680000000006f14ed6a67be38800000002161331eefd57adc <|
  0x8000000000681d4c9abacadb800000000068632d318415768000000000000009f22a4560

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7101` pass. -/
theorem node7101_first : firstCheck 7101 node7101 = true := by
  cega

/-- The fields `13` to `24` of the node `7101` pass. -/
theorem node7101_second : fieldsCheck 13 12 7101 node7101 = true := by
  cega

/-- The stored value of the node `7102`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7102 : ℕ :=
  consChunk 288 0x7fffffffffeaf19bfeabb9aa7fffffffffdcf6120f4fda53800000000016b0afdbc0aa33 <|
  consChunk 288 0x7ffffffffff70722b0f357a580000000000cf2b0b5ab9b1180000000000d69328d5dcc08 <|
  consChunk 288 0x800000000005e6bc37e919567ffffffffffd0f8015b9d53980000000000738ef0756a81f <|
  consChunk 288 0x7ffffffffffe854830d17e5b800000000003b26b19f97d587ffffffffffbce2635aa89bf <|
  consChunk 288 0x8000000000025a040c5b796a800000000001beabda52ba097ffffffffffdaf0bcd5944a6 <|
  consChunk 288 0x8000000000009532f757516b7ffffffffffde0e3b61237897fffffffffffcf79efbab092 <|
  consChunk 288 0x80000000000042ae878492107ffffffffffea8760eb35930800000000001239b8a005e71 <|
  consChunk 288 0x800000000000dcac1d383bd2800000000000539545aac17880000000000185428f72e5ec <|
  consChunk 288 0x800000bac3947611f5edb2408000005542fa48ff913b13a07ffffffffffffe553a1ca05f <|
  consChunk 288 0x80000018b9ca5a7687e6b9f88000001a37236699d9fe60388000003f0995b246dcf3e9e0 <|
  consChunk 288 0x800000013d3210d42fd1c64680000007eaf8cfa9379b80348000000b6c4fd0dd40a743f0 <|
  consChunk 288 0x80000001f14360980db5f59280000002b332a9b6ba3b5f6b80000004de376c29772db53d <|
  consChunk 288 0x800000006e0d6cac847268fa80000000dd8de11d75338dbe800000004d4d2050c56c7fb0 <|
  consChunk 288 0x800000009bde298245c34c4e8000000005c85de716bd5b7e80000000cff70bd0a87158b4 <|
  consChunk 288 0x800000004c5c4b3fe38f2288800000002f82c1e16ec9e931800000000f487c681ad1d542 <|
  consChunk 288 0x80000000026bee078b1bfce6800000004cc90bdbdfc1c6a3800000000794f6666d3bf3c8 <|
  consChunk 288 0x80000000000062e8093f719d80000000006ee4f30e0a86368000000021fe20ffb3139649 <|
  0x80000000006b9ae14c8c63ac80000000006bb699904b11a58000000000000009ea8861de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7102` pass. -/
theorem node7102_first : firstCheck 7102 node7102 = true := by
  cega

/-- The fields `13` to `24` of the node `7102` pass. -/
theorem node7102_second : fieldsCheck 13 12 7102 node7102 = true := by
  cega

/-- The stored value of the node `7103`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7103 : ℕ :=
  consChunk 288 0x7fffffffffeb49a7546cfa087fffffffffdda9476934fa958000000000161aaf56d0d28e <|
  consChunk 288 0x7ffffffffff727521783801a80000000000cb21e9dd047a780000000000d31eca7293a6a <|
  consChunk 288 0x800000000005cfde0a39cae87ffffffffffd1758b78a792c800000000007117bf83f5f76 <|
  consChunk 288 0x7ffffffffffe813436f260788000000000039e00f341bee67ffffffffffbe21b738d84f9 <|
  consChunk 288 0x8000000000024be06c4acacb800000000001b96755bdb0087ffffffffffdbbfc7d906cc0 <|
  consChunk 288 0x800000000000931861171dd07ffffffffffde6f27bcc3d917fffffffffffd5878123290f <|
  consChunk 288 0x8000000000003c9c11f4bbfa7ffffffffffeb318be11b05b800000000001210efebb80ec <|
  consChunk 288 0x800000000000d7324dbaad448000000000005475a1b5b6bf80000000000181508367dc76 <|
  consChunk 288 0x800000be5fb5c9d52f24d10080000056d7f2ce924c05e2207ffffffffffffea64f1e2a21 <|
  consChunk 288 0x80000019362790e8764117a88000001ab9b912e96eb33900800000404bfd29251a21fae0 <|
  consChunk 288 0x800000014310a1f00fcef79280000008121d73233e15a43c8000000ba653a170e9fe3e5e <|
  consChunk 288 0x80000001fa8b3e8846041f7e80000002c09f357cdd4e82f880000004f7414dadbcbea3e8 <|
  consChunk 288 0x80000000705e4a50e11c9e5e80000000e1a39545a70936c3800000004f0677c41f47a4ef <|
  consChunk 288 0x800000009f2d68e0f7a678798000000005c31e828c3deae580000000d3bb64d045f1cf45 <|
  consChunk 288 0x800000004d9856b7cfe99f988000000030920e9dc62b3a65800000000f98f26c7eec10ec <|
  consChunk 288 0x800000000273c3870ab73f4b800000004e6e9c68c799b36c800000000799846abe74841a <|
  consChunk 288 0x80000000000062c2ebce3e9c80000000006ec701d1aa32648000000022996d34187bbc12 <|
  0x80000000006efe7407eea63780000000006ef0ef11bace968000000000000009e1d9aba3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7103` pass. -/
theorem node7103_first : firstCheck 7103 node7103 = true := by
  cega

/-- The fields `13` to `24` of the node `7103` pass. -/
theorem node7103_second : fieldsCheck 13 12 7103 node7103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
