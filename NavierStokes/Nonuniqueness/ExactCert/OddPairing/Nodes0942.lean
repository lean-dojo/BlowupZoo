/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0930
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7536` to `7543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7536` to `7543`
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

* `node7536` to `node7543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7536_first`, `_second` to `node7543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7536 : ℕ :=
  consChunk 288 0x7ffffffffffffc47eb852f687ffffffffffffbe8113321fc800000000000037b70f4a43e <|
  consChunk 288 0x7ffffffffffffeaa79863a7a80000000000001b83935589180000000000002a0ffd625da <|
  consChunk 288 0x800000000000011a1261237d7fffffffffffff8b354a5cba80000000000001387657ed58 <|
  consChunk 288 0x7fffffffffffffc9c75138ed80000000000000682567cb2a7fffffffffffff4a35a8eaad <|
  consChunk 288 0x80000000000000737895d4778000000000000051ad672e507fffffffffffffa0a7cdba6f <|
  consChunk 288 0x8000000000000034e6c036b67fffffffffffffa96b1421f47ffffffffffffffe84d4e03f <|
  consChunk 288 0x8000000000000017df3f75d87fffffffffffffda84f58053800000000000002f0dbda539 <|
  consChunk 288 0x8000000000000035de79433d800000000000001a246b80518000000000000030e3a93724 <|
  consChunk 288 0x8000000512a7339bd2b724c080000005d79c4357edd7c68e8000000000000000a6d0b0a2 <|
  consChunk 288 0x80000000c93034f036642107800000018533ee10fcf95cfd800000034533f8db7771a7f2 <|
  consChunk 288 0x800000000a169039a1f2dac78000000059592072bbaa29d78000000085a925945be274c9 <|
  consChunk 288 0x800000000f4e6bc8e2eae750800000001fbf7d75bd41776b800000003e16e875ab9c33a2 <|
  consChunk 288 0x80000000064764a6b6a66c2e8000000009b777f1ab17e4d980000000047bdd898d615e79 <|
  consChunk 288 0x80000000060f84be822edda280000000002d90b266e760f9800000000977e94b5edf9bc1 <|
  consChunk 288 0x8000000002537dbff7d68ee98000000002007b81175b34da800000000184177067d7d272 <|
  consChunk 288 0x800000000040b39fdd959dc4800000000347f9575c8c67dc80000000005e70aca2d08250 <|
  consChunk 288 0x80000000000000017365433e800000000017e0719caf2e4980000000024fa2df77cf484a <|
  0x800000000008b14bc6c2e29e800000000008af62681578c480000000000000000818b53d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7536` pass. -/
theorem node7536_first : firstCheck 7536 node7536 = true := by
  cega

/-- The fields `13` to `24` of the node `7536` pass. -/
theorem node7536_second : fieldsCheck 13 12 7536 node7536 = true := by
  cega

/-- The stored value of the node `7537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7537 : ℕ :=
  consChunk 288 0x7ffffffffffffc59f4294f117ffffffffffffbfe8701b35380000000000003656f2d8384 <|
  consChunk 288 0x7ffffffffffffeb196c0fe0480000000000001b0832d84b2800000000000029596723a23 <|
  consChunk 288 0x800000000000011547e9c5ea7fffffffffffff8d7df4c9878000000000000131edf02a48 <|
  consChunk 288 0x7fffffffffffffcb1eaba2a580000000000000662a4615417fffffffffffff4cb5995261 <|
  consChunk 288 0x800000000000007109faed0f80000000000000503c3d9c737fffffffffffffa348f01ee0 <|
  consChunk 288 0x80000000000000349dd4431c7fffffffffffffaa9a3bd8147ffffffffffffffe6e03b9a8 <|
  consChunk 288 0x8000000000000017386f93c27fffffffffffffdaaa9360bc800000000000002e0c1bd259 <|
  consChunk 288 0x800000000000003484e696d7800000000000001a3b91bdea800000000000002f78c08640 <|
  consChunk 288 0x8000000516e35614b55cdd7880000005db3f824167ea3e5580000000000000000461e353 <|
  consChunk 288 0x80000000ca73f00aac1eac1c800000018792f511ec9c4daa8000000348fd7aceae705a0b <|
  consChunk 288 0x800000000a1fa1034ac36154800000005999f70662a5d4fb80000000863507d660720ec7 <|
  consChunk 288 0x800000000f660546a561affa800000001fff7e6413ffeb65800000003e6c53e621cab975 <|
  consChunk 288 0x8000000006504a92409f2a898000000009b8895b4768e8098000000004803fc8642c6560 <|
  consChunk 288 0x80000000061c44a26e51db8080000000002e7c00c9ea677580000000097e353dbd454423 <|
  consChunk 288 0x800000000259978a59261f9a8000000002012de19c59bccd800000000188f9c89eb009ec <|
  consChunk 288 0x800000000041e297ab439e9f800000000347842233f4017a80000000005dda059b3c9251 <|
  consChunk 288 0x80000000000000016ca4628280000000001822bd092a55ad8000000002513fc0ee19ead3 <|
  0x800000000008ba417c853779800000000008b85f3d6504bd800000000000000008049c90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7537` pass. -/
theorem node7537_first : firstCheck 7537 node7537 = true := by
  cega

/-- The fields `13` to `24` of the node `7537` pass. -/
theorem node7537_second : fieldsCheck 13 12 7537 node7537 = true := by
  cega

/-- The stored value of the node `7538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7538 : ℕ :=
  consChunk 288 0x7ffffffffffffc6be23d7d5c7ffffffffffffc14cd4743f3800000000000034fa6eff81f <|
  consChunk 288 0x7ffffffffffffeb8a4ef1ba780000000000001a8d5c9f7a7800000000000028a36af8786 <|
  consChunk 288 0x80000000000001107ee5a4267fffffffffffff8fc366ac21800000000000012b71812f03 <|
  consChunk 288 0x7fffffffffffffcc6fff144a80000000000000643610fa017fffffffffffff4f36232ec1 <|
  consChunk 288 0x800000000000006e9c053fd9800000000000004ecd145efc7fffffffffffffa5e13e2a47 <|
  consChunk 288 0x80000000000000344eeb3b797fffffffffffffabcd02e85e7ffffffffffffffe550c3a61 <|
  consChunk 288 0x80000000000000168f4d13637fffffffffffffdacec76b2b800000000000002d0d81a9c3 <|
  consChunk 288 0x80000000000000332b6661f2800000000000001a4c019842800000000000002e17682cb6 <|
  consChunk 288 0x800000051b19c7874723931d80000005ded8b9c5c4d3d8fe7fffffffffffffff635eab73 <|
  consChunk 288 0x80000000cbb8ff7c84e892ec8000000189f2db873c376798800000034cc560c72f07f684 <|
  consChunk 288 0x800000000a289a4e02ace8ea8000000059da5cd069252bec8000000086c1a32b1affb246 <|
  consChunk 288 0x800000000f7df82b9becfe5080000000203fb117687b8af4800000003ec10230aba7d69f <|
  consChunk 288 0x80000000065930a385a362318000000009b9b75af64324a4800000000484c4e10210e011 <|
  consChunk 288 0x800000000628f3ce197d07a180000000002f69e2064db4da80000000098435e40e2d590c <|
  consChunk 288 0x80000000025fd2d5f70d86d3800000000201e862e401566280000000018dd13c201f503e <|
  consChunk 288 0x8000000000430edcb4b2cad18000000003472bb83a53b02a80000000005d31cd0c8d5ea2 <|
  consChunk 288 0x8000000000000001660361868000000000186bcb36deb11c800000000252c151b045cd37 <|
  0x800000000008c31d0b885cf7800000000008c141d0e123a1800000000000000007f0a7d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7538` pass. -/
theorem node7538_first : firstCheck 7538 node7538 = true := by
  cega

/-- The fields `13` to `24` of the node `7538` pass. -/
theorem node7538_second : fieldsCheck 13 12 7538 node7538 = true := by
  cega

/-- The stored value of the node `7539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7539 : ℕ :=
  consChunk 288 0x7ffffffffffffc7db55940257ffffffffffffc2ae3c9fca4800000000000033a1832f70c <|
  consChunk 288 0x7ffffffffffffebfa402d59680000000000001a1312e2e91800000000000027ee0e47066 <|
  consChunk 288 0x800000000000010bb79a787a7fffffffffffff9205895d138000000000000125013cd8a4 <|
  consChunk 288 0x7fffffffffffffcdbb542484800000000000006248a92cf97fffffffffffff51b73df934 <|
  consChunk 288 0x800000000000006c2f04f100800000000000004d5fe8ec417fffffffffffffa870981d04 <|
  consChunk 288 0x8000000000000033fa0e99d57fffffffffffffad034d1ced7ffffffffffffffe3a0fb8a8 <|
  consChunk 288 0x8000000000000015e404b4d07fffffffffffffdaf1df6178800000000000002c11e5fc09 <|
  consChunk 288 0x8000000000000031d2541b72800000000000001a55b44e2d800000000000002cbf89c949 <|
  consChunk 288 0x800000051f4aa3cd42a8918d80000005e2680e936d12c88e7ffffffffffffffec4179ce8 <|
  consChunk 288 0x80000000ccff73305772a28b800000018c53b49c12688f8f80000003508bc44e662b2332 <|
  consChunk 288 0x800000000a317d6811ec01fb800000005a1a5ec74b1607d980000000874f06aef0e4844e <|
  consChunk 288 0x800000000f964642fa3db3c18000000020801684e40bd79f800000003f14f7a1d0f01863 <|
  consChunk 288 0x8000000006621678b6f15b2b8000000009bb06371e5f6e428000000004896dd0a42575dc <|
  consChunk 288 0x80000000063591e587b8d7b08000000000305a568f61e9a9800000000989eed8a4900039 <|
  consChunk 288 0x8000000002662f91358b9ba8800000000202ab60c55076c98000000001929c71ac1059b7 <|
  consChunk 288 0x80000000004437469de7f3d9800000000346f0e7c33f956980000000005c7838076cc2d5 <|
  consChunk 288 0x80000000000000015f81aef0800000000018bc3e33eea8648000000002542937137cd5d1 <|
  0x800000000008cbde7476e0c5800000000008ca0a2388b6e8800000000000000007dcd6d9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7539` pass. -/
theorem node7539_first : firstCheck 7539 node7539 = true := by
  cega

/-- The fields `13` to `24` of the node `7539` pass. -/
theorem node7539_second : fieldsCheck 13 12 7539 node7539 = true := by
  cega

/-- The stored value of the node `7540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7540 : ℕ :=
  consChunk 288 0x7ffffffffffffc8f6d353ff77ffffffffffffc40ca7325a48000000000000324c2cd45b5 <|
  consChunk 288 0x7ffffffffffffec69404cdaa8000000000000199956574b08000000000000273954b9e36 <|
  consChunk 288 0x8000000000000106f23d479e7fffffffffffff94444cf1d5800000000000011e9d417ad7 <|
  consChunk 288 0x7fffffffffffffcf00baf1b1800000000000006061e447ca7fffffffffffff5438ee0bcc <|
  consChunk 288 0x8000000000000069c3413470800000000000004bf4b794407fffffffffffffaaf6e96e21 <|
  consChunk 288 0x80000000000000339f453cb07fffffffffffffae3d0269917ffffffffffffffe1d2d9a46 <|
  consChunk 288 0x800000000000001536c5797a7fffffffffffffdb142cb2da800000000000002b193e0e08 <|
  consChunk 288 0x80000000000000307a063183800000000000001a58a86031800000000000002b7107b0b2 <|
  consChunk 288 0x8000000523760e88e4bef1a980000005e5edad4bcc432e127ffffffffffffffe26d9d7d5 <|
  consChunk 288 0x80000000ce475c327c3db0da800000018eb5963d97b7ebce800000035450c51dcba8b5a6 <|
  consChunk 288 0x800000000a3a4bcaf51a4f16800000005a5a0b39c46fefc58000000087dd428ce85307ca <|
  consChunk 288 0x800000000faef151c982b8c28000000020c0afeceef5bb2c800000003f6839b3a8e2c2fd <|
  consChunk 288 0x80000000066afbb52f110ea18000000009bc7a3ccd13304080000000048e3b8f8fccb5e5 <|
  consChunk 288 0x8000000006421eb1ea1ab8188000000000314d6d6497c2b080000000098f6405b6dee9e1 <|
  consChunk 288 0x80000000026cada6d26df139800000000203773c430c27df8000000001975a218c4ce8c8 <|
  consChunk 288 0x8000000000455a9d525030ce800000000346d47a539a711e80000000005bad7ad5c682da <|
  consChunk 288 0x8000000000000001591ebc2580000000001914b35fd24ab4800000000255791fd985ba3d <|
  0x800000000008d485be31cc7e800000000008d2b83c902368800000000000000007c92954

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7540` pass. -/
theorem node7540_first : firstCheck 7540 node7540 = true := by
  cega

/-- The fields `13` to `24` of the node `7540` pass. -/
theorem node7540_second : fieldsCheck 13 12 7540 node7540 = true := by
  cega

/-- The stored value of the node `7541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7541 : ℕ :=
  consChunk 288 0x7ffffffffffffca1099f4aff7ffffffffffffc5681419df8800000000000030fa68250e5 <|
  consChunk 288 0x7ffffffffffffecd750dc6d48000000000000192026a988b8000000000000268540d9584 <|
  consChunk 288 0x80000000000001022ef5e1f17fffffffffffff967fa6adbb8000000000000118459e8306 <|
  consChunk 288 0x7fffffffffffffd0404a4722800000000000005e818e8c017fffffffffffff56bb42163a <|
  consChunk 288 0x800000000000006758f97475800000000000004a8b7d2dfe7fffffffffffffad7427972a <|
  consChunk 288 0x80000000000000333e9344b37fffffffffffffaf7a0d3b4a7ffffffffffffffdfe825102 <|
  consChunk 288 0x800000000000001487c1b6317fffffffffffffdb36037b29800000000000002a237f7fdf <|
  consChunk 288 0x800000000000002f22cfa9c7800000000000001a54e277f7800000000000002a2bbec9ec <|
  consChunk 288 0x80000005279c2373f5bdcb8e80000005e969bc080beb31fb7ffffffffffffffd8bee25f8 <|
  consChunk 288 0x80000000cf90c7cc6c5e65778000000191189149dde0fad18000000358147c1c501cec96 <|
  consChunk 288 0x800000000a4306c899629c8e800000005a996f08fd3f79f680000000886c6447b794fa57 <|
  consChunk 288 0x800000000fc7fa7ffd7dc8198000000021017db10f260ab4800000003fbaccfb526073e9 <|
  consChunk 288 0x800000000673dff9acab581b8000000009be17495246d3ff8000000004932edbde876db0 <|
  consChunk 288 0x80000000064e99ed94938e988000000000324341ef52bd0580000000099499393a4afc49 <|
  consChunk 288 0x8000000002734cde9120a0378000000002044c5551edd4d380000000019c08fbaaca456e <|
  consChunk 288 0x800000000046779f3726fe55800000000346d71ad03b4d3f80000000005ad1d2e49450e7 <|
  consChunk 288 0x800000000000000152d9fd3380000000001975bf1fce9da6800000000256b2b4a76dc7ad <|
  0x800000000008dd12e9ea32dc800000000008db4c1d7adf60800000000000000007b59f0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7541` pass. -/
theorem node7541_first : firstCheck 7541 node7541 = true := by
  cega

/-- The fields `13` to `24` of the node `7541` pass. -/
theorem node7541_second : fieldsCheck 13 12 7541 node7541 = true := by
  cega

/-- The stored value of the node `7542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7542 : ℕ :=
  consChunk 288 0x7ffffffffffffcb28a69e7d17ffffffffffffc6c0837dd7180000000000002fac313290b <|
  consChunk 288 0x7ffffffffffffed4473cd181800000000000018a783362d1800000000000025d1d4e4a17 <|
  consChunk 288 0x80000000000000fd6de56f437fffffffffffff98b78e53cb8000000000000111fa5c4d42 <|
  consChunk 288 0x7fffffffffffffd17a1d629e800000000000005ca76ed5ca7fffffffffffff593e4de7ea <|
  consChunk 288 0x8000000000000064f068110f80000000000000492438a4f87fffffffffffffafe84f0359 <|
  consChunk 288 0x8000000000000032d7fb2d957fffffffffffffb0ba57ef547ffffffffffffffdde271d8e <|
  consChunk 288 0x8000000000000013d72f73657fffffffffffffdb57b86e21800000000000002930a21666 <|
  consChunk 288 0x800000000000002dcd01ffe0800000000000001a4a6d9c738000000000000028ef88fc69 <|
  consChunk 288 0x800000052bbce86a4f28c76b80000005ecdc4d4c3c9f82c87ffffffffffffffcf398aa2e <|
  consChunk 288 0x80000000d0dbbb669331da9e80000001937caac5f4023423800000035bd6efc8388beeb3 <|
  consChunk 288 0x800000000a4baf4184facfa4800000005ad89332feda4c6d8000000088fc7393200a929d <|
  consChunk 288 0x800000000fe161e1517514258000000021427e5394fba85a80000000400cb349c5fdcf76 <|
  consChunk 288 0x80000000067cc2dcc1d25e308000000009bfe068c02e1be0800000000498480fcd8da9df <|
  consChunk 288 0x80000000065b03156d088fd28000000000333bf7f103012580000000099991c4649a7807 <|
  consChunk 288 0x80000000027a0cc1c0ec75728000000002052b04d8d935fb8000000001a0a78dea02eba7 <|
  consChunk 288 0x8000000000478d0913c627e0800000000346f93efdee8e82800000000059e591e2f87b29 <|
  consChunk 288 0x80000000000000014cb2e8c7800000000019dfe87636f224800000000257d78a8dfe6e0b <|
  0x800000000008e58608f57fac800000000008e3c5d7efcbc6800000000000000007a237cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7542` pass. -/
theorem node7542_first : firstCheck 7542 node7542 = true := by
  cega

/-- The fields `13` to `24` of the node `7542` pass. -/
theorem node7542_second : fieldsCheck 13 12 7542 node7542 = true := by
  cega

/-- The stored value of the node `7543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7543 : ℕ :=
  consChunk 288 0x7ffffffffffffcc3ef5b22957ffffffffffffc815f4982da80000000000002e6184fdb2f <|
  consChunk 288 0x7ffffffffffffedb0aac17478000000000000182f6bd3d9d8000000000000251f13ba9e0 <|
  consChunk 288 0x80000000000000f8af2e88bd7fffffffffffff9aebfaf454800000000000010bbb85674e <|
  consChunk 288 0x7fffffffffffffd2ae50daa1800000000000005ad34bdc007fffffffffffff5bc223bde0 <|
  consChunk 288 0x800000000000006289c614168000000000000047beec103a7fffffffffffffb2535ed4bb <|
  consChunk 288 0x80000000000000326b7fdd4f7fffffffffffffb1fdca06057ffffffffffffffdbc32a0c9 <|
  consChunk 288 0x8000000000000013254803f67fffffffffffffdb799e2237800000000000002840a10369 <|
  consChunk 288 0x800000000000002c78eed16d800000000000001a395aa74b8000000000000027bc3fac8a <|
  consChunk 288 0x800000052fd8443d31a9188380000005f04557440c7702c17ffffffffffffffc5e192a24 <|
  consChunk 288 0x80000000d228321814e93da48000000195e1d7985b23117a800000035f980c9709bf8606 <|
  consChunk 288 0x800000000a5445741da6563b800000005b177b37a0e20abd80000000898d706ec88cecd9 <|
  consChunk 288 0x800000000ffb2637f4232496800000002183add9351b400880000000405dea6943cefd7a <|
  consChunk 288 0x800000000685a3e52070fde58000000009c1d79eb4f075a180000000049d870cc87b697b <|
  consChunk 288 0x800000000667594a3b16797f80000000003437b669eda72e80000000099e503beedfd334 <|
  consChunk 288 0x800000000280ec8954b5f9f1800000000206139837b78aae8000000001a53430b49a3521 <|
  consChunk 288 0x800000000048999e49ca975e8000000003473b195a1d298a800000000058e927830ceff1 <|
  consChunk 288 0x800000000000000146a8f81380000000001a53a53a0731d1800000000258e91a36ebaedc <|
  0x800000000008eddf2af325dc800000000008ec257bded84d8000000000000000078ef353

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7543` pass. -/
theorem node7543_first : firstCheck 7543 node7543 = true := by
  cega

/-- The fields `13` to `24` of the node `7543` pass. -/
theorem node7543_second : fieldsCheck 13 12 7543 node7543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
