/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0563
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4600` to `4607` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4600` to `4607`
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

* `node4600` to `node4607`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4600_first`, `_second` to `node4607_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4600`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4600 : ℕ :=
  consChunk 288 0x7ffffffffffffa2120e38a5f7ffffffffffff6f27adc5ab0800000000000094d8bb5e655 <|
  consChunk 288 0x7ffffffffffffd6e19ace43a800000000000020f174a787780000000000002b2b67e078d <|
  consChunk 288 0x80000000000000fe57a1752e7fffffffffffff6bca8a26d98000000000000203a2b90933 <|
  consChunk 288 0x7fffffffffffff7da425d5a080000000000000f94fe48c287fffffffffffff33fb53a57e <|
  consChunk 288 0x8000000000000045e4ecbb20800000000000007d5f7b6d0d7fffffffffffff49b7592dd7 <|
  consChunk 288 0x800000000000001e6c629e757fffffffffffffba408a41c9800000000000000239cbdebb <|
  consChunk 288 0x800000000000000e65967ae97fffffffffffff8000ba355d800000000000007782729898 <|
  consChunk 288 0x7ffffffffffffffbf01408a57ffffffffffffff83a06945d800000000000005597d1d1c5 <|
  consChunk 288 0x80000002dd68af34e03cc98380000002dd07633390a1f3367ffffffffffffff9bc99b68c <|
  consChunk 288 0x800000007f8a548d21ddc16180000000fcf119408492b0438000000212e1b866f7e87662 <|
  consChunk 288 0x8000000006531ffc46f16a51800000003f71d51478c5121d800000005d50d019e84e2752 <|
  consChunk 288 0x800000000b3138ff8c2d4fe48000000012bd65cfd1907ca8800000002372edc89221934f <|
  consChunk 288 0x8000000003c0472edbfba497800000000762d52f5ae3ea9d80000000042a5034dba276db <|
  consChunk 288 0x800000000363acfa8063e0908000000000343c9347f9d7f4800000000519a5fc3274cf6a <|
  consChunk 288 0x80000000021b2361e196d49c8000000001f5383ccc6d7f0f80000000009a38aa1a650346 <|
  consChunk 288 0x800000000016d85509d4672380000000028e774084667341800000000027c32bb8cd1b0d <|
  consChunk 288 0x800000000000000766751cb080000000000b3144c2598ff28000000000e48bd8ff7b5b6e <|
  0x8000000000095326187143638000000000095b29c67ac13a800000000000000015304395

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4600` pass. -/
theorem node4600_first : firstCheck 4600 node4600 = true := by
  cega

/-- The fields `13` to `24` of the node `4600` pass. -/
theorem node4600_second : fieldsCheck 13 12 4600 node4600 = true := by
  cega

/-- The stored value of the node `4601`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4601 : ℕ :=
  consChunk 288 0x7ffffffffffffa14fbee53bb7ffffffffffff6d3a0ea97648000000000000974d5a84895 <|
  consChunk 288 0x7ffffffffffffd65aea59e7a80000000000002157cc9d02f80000000000002b649c31633 <|
  consChunk 288 0x80000000000000ff0ee845687fffffffffffff6b1e7bbaa48000000000000206dd518831 <|
  consChunk 288 0x7fffffffffffff7cf0e2690b80000000000000fd279d98b47fffffffffffff30538aebd1 <|
  consChunk 288 0x80000000000000452b423c63800000000000007e9cd3a5247fffffffffffff498372280d <|
  consChunk 288 0x8000000000000020052857f47fffffffffffffb8933e5c2580000000000000027b83d0a8 <|
  consChunk 288 0x800000000000000e7bf8dd5e7fffffffffffff7ded56e3a980000000000000791bcfd711 <|
  consChunk 288 0x7ffffffffffffffbfda9f4817ffffffffffffff8d61dcc5c8000000000000054543b89a2 <|
  consChunk 288 0x80000002ddfa6f0de40d422180000002daa9af8cf603b59c7ffffffffffffff974e43387 <|
  consChunk 288 0x800000007fad891cdebe1f5d80000000fd3db7adcab54b42800000021422b7d712ccc43e <|
  consChunk 288 0x8000000006540083b42fcf43800000003f9608c843f8491d800000005d99e6e56f2dcf2b <|
  consChunk 288 0x800000000b3f7851b46372eb8000000012c773e5e2a38e2080000000236f5bcbbe5792ec <|
  consChunk 288 0x8000000003c283297ad2b44580000000076236b87ff6112080000000042fa5fdba1a9d1c <|
  consChunk 288 0x80000000036482f46dd0d8c0800000000034608c6b11986f800000000516ddf490759a56 <|
  consChunk 288 0x8000000002207f2cfd512db18000000001f640f5da0a89bd80000000009b338af11bc4fb <|
  consChunk 288 0x8000000000172c75f13ba69380000000028d541ff70364238000000000276ee444d0880c <|
  consChunk 288 0x80000000000000078a9cf82e80000000000b19cbd5b938458000000000e377f4d1702c34 <|
  0x8000000000095cc40759734180000000000964df77290c6c80000000000000001568f3da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4601` pass. -/
theorem node4601_first : firstCheck 4601 node4601 = true := by
  cega

/-- The fields `13` to `24` of the node `4601` pass. -/
theorem node4601_second : fieldsCheck 13 12 4601 node4601 = true := by
  cega

/-- The stored value of the node `4602`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4602 : ℕ :=
  consChunk 288 0x7ffffffffffffa09222d8d8d7ffffffffffff6b4dd377f3c800000000000099c2d74a681 <|
  consChunk 288 0x7ffffffffffffd5d57b8ad89800000000000021bcc1bdc5d80000000000002b9a3b3d179 <|
  consChunk 288 0x80000000000000ffb48b5d047fffffffffffff6a7dd254808000000000000209f4126407 <|
  consChunk 288 0x7fffffffffffff7c4e093f458000000000000100f4f12e2b7fffffffffffff2ca83857f8 <|
  consChunk 288 0x80000000000000446eeec16d800000000000007fd49284817fffffffffffff49637e83ca <|
  consChunk 288 0x8000000000000021a60950837fffffffffffffb6de86a13b8000000000000002c67b2e3a <|
  consChunk 288 0x800000000000000e97ae11a57fffffffffffff7be8c8216e800000000000007ab28894f1 <|
  consChunk 288 0x7ffffffffffffffc1a4db2b87ffffffffffffff971f79f118000000000000052fd9a52ec <|
  consChunk 288 0x80000002de9c62820dae6ee780000002d8592c4dee3810b87ffffffffffffff935c68ab4 <|
  consChunk 288 0x800000007fd2a5b05c0d17e080000000fd8c1e6035d3ca8e80000002156a8fe8f67b9385 <|
  consChunk 288 0x800000000654e61677082654800000003fba8f10727fc8bd800000005de4bb8fbeb2b042 <|
  consChunk 288 0x800000000b4deca1a264e1958000000012d21f81522eab4280000000236c1a940d554802 <|
  consChunk 288 0x8000000003c4ce8e51ce67168000000007617b9bba4ae81e800000000434ebea8068da39 <|
  consChunk 288 0x8000000003657b825be29e028000000000347e361e1a463b80000000051428dfeac6503c <|
  consChunk 288 0x800000000225d9b6a7e4beb38000000001f750d290872b1c80000000009c48f299da2409 <|
  consChunk 288 0x80000000001785882d169fd180000000028c1bc62802a85c80000000002720147bcd58d9 <|
  consChunk 288 0x8000000000000007af7ea6c380000000000afec6549e3c0e8000000000e26a1b6693ff47 <|
  0x80000000000966906eeecb4c8000000000096ea100502dca800000000000000015a221ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4602` pass. -/
theorem node4602_first : firstCheck 4602 node4602 = true := by
  cega

/-- The fields `13` to `24` of the node `4602` pass. -/
theorem node4602_second : fieldsCheck 13 12 4602 node4602 = true := by
  cega

/-- The stored value of the node `4603`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4603 : ℕ :=
  consChunk 288 0x7ffffffffffff9fd95254b587ffffffffffff69630a57bba80000000000009c3923f183f <|
  consChunk 288 0x7ffffffffffffd5515ad4536800000000000022204a88ac080000000000002bcc355d3fb <|
  consChunk 288 0x8000000000000100485305167fffffffffffff69e8c4f376800000000000020ce6349de5 <|
  consChunk 288 0x7fffffffffffff7bbc0aa02c8000000000000104b72aa6997fffffffffffff28f9a7c83a <|
  consChunk 288 0x8000000000000043b03920748000000000000081069a71b77fffffffffffff4957ac6d62 <|
  consChunk 288 0x80000000000000234e979ecb7fffffffffffffb5227148f780000000000000031ad2d124 <|
  consChunk 288 0x800000000000000eb8c378417fffffffffffff79f3df4a92800000000000007c468ba65e <|
  consChunk 288 0x7ffffffffffffffc467d8bdf7ffffffffffffffa0d25b929800000000000005194309117 <|
  consChunk 288 0x80000002df4e4d2ab3ec937480000002d615a854b6550e467ffffffffffffff8ff5aea8c <|
  consChunk 288 0x800000007ff99bac6e29e22280000000fddc304d17150eba8000000216b9012b4ad8ed83 <|
  consChunk 288 0x800000000655cf9748ec104b800000003fdf5b496bb5a18f800000005e313da8c036679b <|
  consChunk 288 0x800000000b5c90c7398adc018000000012dd66ac254d2917800000002369258feb816c8c <|
  consChunk 288 0x8000000003c7290d9cd45633800000000760a2dacbe577a680000000043a2023dfb05354 <|
  consChunk 288 0x80000000036696dfe07487bc800000000034956f56ad65ee8000000005118695fa7264fa <|
  consChunk 288 0x80000000022b2f9afe9b7ab98000000001f867d661231bce80000000009d793c74900abd <|
  consChunk 288 0x800000000017e345b046eefd80000000028acefb30da91c5800000000026d706fbbf291d <|
  consChunk 288 0x8000000000000007d51e44ec80000000000ae01ea29860758000000000e1626f6e1423a8 <|
  0x80000000000971253bd4c7d8800000000009786e6c7be6be800000000000000015dbcdd0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4603` pass. -/
theorem node4603_first : firstCheck 4603 node4603 = true := by
  cega

/-- The fields `13` to `24` of the node `4603` pass. -/
theorem node4603_second : fieldsCheck 13 12 4603 node4603 = true := by
  cega

/-- The stored value of the node `4604`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4604 : ℕ :=
  consChunk 288 0x7ffffffffffff9f2566e8bfc7ffffffffffff6779c26081480000000000009eb031c6752 <|
  consChunk 288 0x7ffffffffffffd4ce95ca544800000000000022825c5c5f080000000000002bfa79b80c5 <|
  consChunk 288 0x8000000000000100c9f877727fffffffffffff695f8f9309800000000000020fb2e0b40a <|
  consChunk 288 0x7fffffffffffff7b3b5df81d80000000000001086d884ee07fffffffffffff2548347373 <|
  consChunk 288 0x8000000000000042ef601972800000000000008232cedb137fffffffffffff496030bc0b <|
  consChunk 288 0x8000000000000024fe59aa0c7fffffffffffffb35f136cb2800000000000000378a5eef5 <|
  consChunk 288 0x800000000000000edf46c7667fffffffffffff780f723fe4800000000000007dd7c941c4 <|
  consChunk 288 0x7ffffffffffffffc82b293157ffffffffffffffaa73c1be680000000000000501843ba12 <|
  consChunk 288 0x80000002e00ff900c4d0a40c80000002d3defcc2d65d7a937ffffffffffffff8d1b2f421 <|
  consChunk 288 0x8000000080225c80dc76bb6f80000000fe2dcfbbe60013ee80000002180dcce950d1f85f <|
  consChunk 288 0x800000000656bbf4ff1cccbd80000000400461533daa3929800000005e7f5d6fbbc43ac9 <|
  consChunk 288 0x800000000b6b5fc4f60cb7d08000000012e94779f4b2fb7e8000000023667857b28946c7 <|
  consChunk 288 0x8000000003c9924e447becf580000000075fabb312a34baa80000000043f40e48b2581ae <|
  consChunk 288 0x800000000367d542ffd15558800000000034a621a447362d80000000050ef6f305497bec <|
  consChunk 288 0x8000000002307d830ca16ce18000000001f985fd5d31e43280000000009ec4b06ac854a5 <|
  consChunk 288 0x800000000018456354dd30ae8000000002896e8ffec014b480000000002694083c3cf68c <|
  consChunk 288 0x8000000000000007fb80097680000000000abdcb75f313148000000000e061199742b5b3 <|
  0x8000000000097bb9f3e233518000000000098247c471370080000000000000001615f907

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4604` pass. -/
theorem node4604_first : firstCheck 4604 node4604 = true := by
  cega

/-- The fields `13` to `24` of the node `4604` pass. -/
theorem node4604_second : fieldsCheck 13 12 4604 node4604 = true := by
  cega

/-- The stored value of the node `4605`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4605 : ℕ :=
  consChunk 288 0x7ffffffffffff9e767a1bd127ffffffffffff65920a54b098000000000000a127f271b74 <|
  consChunk 288 0x7ffffffffffffd44d39f040a800000000000022e2ecb0e0f80000000000002c24f77b532 <|
  consChunk 288 0x80000000000001013936e2827fffffffffffff68e26c6e0f8000000000000212593ffe9f <|
  consChunk 288 0x7fffffffffffff7acc79c697800000000000010c17482ff57fffffffffffff2194398b16 <|
  consChunk 288 0x80000000000000422ca367ec8000000000000083591290dc7fffffffffffff497d3bd903 <|
  consChunk 288 0x8000000000000026b4d1e8587fffffffffffffb19484a26c8000000000000003e00f7faa <|
  consChunk 288 0x800000000000000f0b40f2fc7fffffffffffff763c54f7ab800000000000007f663178a3 <|
  consChunk 288 0x7ffffffffffffffccf60fbe27ffffffffffffffb3fcc95ca800000000000004e8a1ed2fa <|
  consChunk 288 0x80000002e0e141a684044d6880000002d1b517b69839a9f97ffffffffffffff8acdb872b <|
  consChunk 288 0x80000000804cdc7891a1e44d80000000fe80e274a40d99ee800000021968bd339a23359f <|
  consChunk 288 0x800000000657aa565ef87e0b800000004029974111548411800000005ecf0e5b058f1d2e <|
  consChunk 288 0x800000000b7a5545c5d6f7298000000012f5c0ad17c4ea118000000023640fa01f78af45 <|
  consChunk 288 0x8000000003cc09f371322ebc80000000075e95e7f8384de58000000004444ca4ceca66d2 <|
  consChunk 288 0x80000000036936f502df53a1800000000034b03ed89d7a8880000000050c79fed69adc51 <|
  consChunk 288 0x800000000235c0451c6129048000000001faab407c6117078000000000a02b8c690018da <|
  consChunk 288 0x800000000018ab9112b15627800000000287fb6d54971605800000000026576674bfc554 <|
  consChunk 288 0x800000000000000822a8463180000000000a97ce217538fa8000000000df664f0e48e2e8 <|
  0x800000000009864e7a65a92a8000000000098c2d0fa0b8b380000000000000001650a40f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4605` pass. -/
theorem node4605_first : firstCheck 4605 node4605 = true := by
  cega

/-- The fields `13` to `24` of the node `4605` pass. -/
theorem node4605_second : fieldsCheck 13 12 4605 node4605 = true := by
  cega

/-- The stored value of the node `4606`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4606 : ℕ :=
  consChunk 288 0x7ffffffffffff9dcca3fbf9d7ffffffffffff63abef3e9d48000000000000a3a05958c11 <|
  consChunk 288 0x7ffffffffffffd3cd53798da80000000000002341f2619e080000000000002c4b9f2c169 <|
  consChunk 288 0x800000000000010195dd0ed87fffffffffffff68718d23d88000000000000214d88ec9e9 <|
  consChunk 288 0x7fffffffffffff7a6fcb5626800000000000010fb3b53d857fffffffffffff1dde026baf <|
  consChunk 288 0x8000000000000041684d272e800000000000008479463e3a7fffffffffffff49aeee6b4d <|
  consChunk 288 0x80000000000000287186bcb37fffffffffffffafc2da5ba88000000000000004512f956d <|
  consChunk 288 0x800000000000000f3cb122c37fffffffffffff747b52de518000000000000080f1b2c2e9 <|
  consChunk 288 0x7ffffffffffffffd2cf8993d7ffffffffffffffbd66237d7800000000000004cea152a8e <|
  consChunk 288 0x80000002e1c21b9f2899e2c480000002cf98022f542e098c7ffffffffffffff890e08d66 <|
  consChunk 288 0x80000000807914e0c0f89d9680000000fed5551c408744ac800000021ac9aad77f370ff8 <|
  consChunk 288 0x8000000006589a39547997d980000000404ef68890dbf3fb800000005f2048dfc3336104 <|
  consChunk 288 0x800000000b896df2af44a64f800000001302d232062c06d2800000002361e9ec6b75b1bc <|
  consChunk 288 0x8000000003ce8fa284aceb5280000000075d61f0d26a67588000000004494239ba28f984 <|
  consChunk 288 0x80000000036abc661d123f9b800000000034b3be141ae0c980000000050a10098c59ed0f <|
  consChunk 288 0x80000000023af4fbb6504c4b8000000001fbd79a6fad740b8000000000a1ae0ce737d65c <|
  consChunk 288 0x8000000000191578a7d6bf89800000000286769eef12ba89800000000026217192abb6d8 <|
  consChunk 288 0x80000000000000084a9b68bb80000000000a6e30d96b2d6e8000000000de7257aa2bcb79 <|
  0x80000000000990e2b2f466bb800000000009961e54df71b18000000000000000168bcfa3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4606` pass. -/
theorem node4606_first : firstCheck 4606 node4606 = true := by
  cega

/-- The fields `13` to `24` of the node `4606` pass. -/
theorem node4606_second : fieldsCheck 13 12 4606 node4606 = true := by
  cega

/-- The stored value of the node `4607`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4607 : ℕ :=
  consChunk 288 0x7ffffffffffff9d27f9ec5ca7ffffffffffff61c77b431888000000000000a6195cbe145 <|
  consChunk 288 0x7ffffffffffffd34eec45f5e8000000000000239f66bbebd80000000000002c6e63bc9fc <|
  consChunk 288 0x8000000000000101dfdb97547fffffffffffff680d154d0f8000000000000217302aff5b <|
  consChunk 288 0x7fffffffffffff7a25b0276d80000000000001134231e7847fffffffffffff1a25bdfe18 <|
  consChunk 288 0x8000000000000040a2b95aa88000000000000085934755e07fffffffffffff49f5505d8f <|
  consChunk 288 0x800000000000002a3408ab197fffffffffffffadea241b188000000000000004cc2f6c75 <|
  consChunk 288 0x800000000000000f7388d66e7fffffffffffff72cd29805b80000000000000827a38f0b6 <|
  consChunk 288 0x7ffffffffffffffd9be558897ffffffffffffffc6a7ddc6c800000000000004b3884a89e <|
  consChunk 288 0x80000002e2b295f62a0cd17c80000002cd87dfe57ee010647ffffffffffffff87dcfe3a3 <|
  consChunk 288 0x8000000080a70514370c5d9b80000000ff2b1d0d2fe61ab2800000021c30800a02753c09 <|
  consChunk 288 0x8000000006598b7f416f10148000000040747c7375a50e7f800000005f730b1ad2844f5c <|
  consChunk 288 0x800000000b98a78e5221aef18000000013107d56d3a824ed80000000236007dc5380e10b <|
  consChunk 288 0x8000000003d123082d5f6ce780000000075c11012054379980000000044e20e182309218 <|
  consChunk 288 0x80000000036c663798a68ac5800000000034b098e647d6be800000000507b9b8d60b1634 <|
  consChunk 288 0x800000000240190ed673c7ec8000000001fd0b0bee88558e8000000000a34c725658eb9e <|
  consChunk 288 0x80000000001982bb2c3e96d0800000000284e1584e965c8a800000000025f27b12c79e70 <|
  consChunk 288 0x8000000000000008735dfb3d80000000000a41056b46448f8000000000dd85929f8e8cae <|
  0x8000000000099b768204db4c800000000009a2452b5ccb87800000000000000016c77c7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4607` pass. -/
theorem node4607_first : firstCheck 4607 node4607 = true := by
  cega

/-- The fields `13` to `24` of the node `4607` pass. -/
theorem node4607_second : fieldsCheck 13 12 4607 node4607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
