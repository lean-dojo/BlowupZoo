/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0954
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7728` to `7735` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7728` to `7735`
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

* `node7728` to `node7735`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7728_first`, `_second` to `node7735_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7728`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7728 : ℕ :=
  consChunk 288 0x8000000000000095fb09dcdc800000000000009a3da823127fffffffffffff71e52c30df <|
  consChunk 288 0x80000000000000671e0bd7db7fffffffffffff85e7dfb1fe7fffffffffffff77b59b738e <|
  consChunk 288 0x7fffffffffffffcb54549f93800000000000001950f58a717fffffffffffffb5c3321b2a <|
  consChunk 288 0x800000000000000d951380c67fffffffffffffe5c463d7f18000000000000023d2fab197 <|
  consChunk 288 0x7fffffffffffffe92fd3715d7fffffffffffffec042ab308800000000000001742a7d401 <|
  consChunk 288 0x7ffffffffffffff67a8aba308000000000000016343edbdf8000000000000001aa0053ed <|
  consChunk 288 0x7ffffffffffffffd5dc45691800000000000000e9dce58a37ffffffffffffff3a1def01e <|
  consChunk 288 0x7ffffffffffffffa2fdb6e117ffffffffffffffecff253fa7ffffffffffffff46c5fd19d <|
  consChunk 288 0x80000004ffb262b7af5f5f7280000004f3ef6b98770445008000000000000000b97aed58 <|
  consChunk 288 0x800000018856c796f57312cc80000002737aa9fa232eed458000000400cf21c34e28c7e0 <|
  consChunk 288 0x800000000e0067a7bbaa3fa58000000081ec5ccea610d8e880000000f4606c4e40b6b914 <|
  consChunk 288 0x8000000018db8357e604b8aa800000002d640b804fa1bb84800000004ee32a59b44d0e04 <|
  consChunk 288 0x80000000066337f00c0edb9e800000000f6a8f0e9aebed0480000000081938054ff3bd94 <|
  consChunk 288 0x800000000cb73399afa95d0980000000008c6de08ee96ab4800000000dd253ac22fd5cca <|
  consChunk 288 0x8000000004a2c0bc913589ad80000000066633b3ae120fbe800000000187a0450280beb4 <|
  consChunk 288 0x80000000001e8296e48d72d78000000004be5ebcaad463d18000000000684ca03288a742 <|
  consChunk 288 0x800000000000000023a70a1080000000000d34f96f2567d18000000002240992ec1f3f89 <|
  0x800000000008d71a53a45592800000000008d6a298ac8457800000000000000002a7303d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7728` pass. -/
theorem node7728_first : firstCheck 7728 node7728 = true := by
  cega

/-- The fields `13` to `24` of the node `7728` pass. -/
theorem node7728_second : fieldsCheck 13 12 7728 node7728 = true := by
  cega

/-- The stored value of the node `7729`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7729 : ℕ :=
  consChunk 288 0x8000000000000092c11a9a0d80000000000000969794cc2b7fffffffffffff7599503ddc <|
  consChunk 288 0x8000000000000065fa890ac87fffffffffffff8794f9bcc27fffffffffffff7a1416e501 <|
  consChunk 288 0x7fffffffffffffcbef804d82800000000000001912a4151f7fffffffffffffb67e055aef <|
  consChunk 288 0x800000000000000d482223fa7fffffffffffffe6491c7378800000000000002341af39a4 <|
  consChunk 288 0x7fffffffffffffe987dc39557fffffffffffffec3f36d2d98000000000000016d1b91364 <|
  consChunk 288 0x7ffffffffffffff68a332fc78000000000000015f451cd958000000000000001a5052f7e <|
  consChunk 288 0x7ffffffffffffffd6b0cb703800000000000000e8c4e8ed77ffffffffffffff3c195f45b <|
  consChunk 288 0x7ffffffffffffffa4ec02bc37ffffffffffffffed5c6d6927ffffffffffffff47eea10fa <|
  consChunk 288 0x80000004fa1e68ffa47719e280000004edae93c34ccac2e58000000000000000ba4e57f2 <|
  consChunk 288 0x8000000188012faae4189b2b800000027219ff89b57550ff80000003fd4a1a5f4e9d77e9 <|
  consChunk 288 0x800000000e0330e5069a6fe68000000082055977d3fb23ef80000000f4729f6ef983f38e <|
  consChunk 288 0x8000000018c61e147af62f1f800000002d5014d43051c32c800000004ee0a7bd0ec27ec5 <|
  consChunk 288 0x80000000065922cb82ba36c3800000000f5ae74db68a352580000000081172a6cd16167a <|
  consChunk 288 0x800000000cb2952310723b9880000000008b0e2a1f8819f8800000000dc7cf488dd25065 <|
  consChunk 288 0x8000000004a7584dfa758afd800000000668d849a6f0978e800000000189322c51aad2ee <|
  consChunk 288 0x80000000001f148669724a378000000004c53f7eab19653780000000006984e2d664c447 <|
  consChunk 288 0x80000000000000002390e60280000000000d5c7a6e2f65418000000002265f11afbe2395 <|
  0x800000000008cfe8f053eac1800000000008cf70f18add77800000000000000002a43ea3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7729` pass. -/
theorem node7729_first : firstCheck 7729 node7729 = true := by
  cega

/-- The fields `13` to `24` of the node `7729` pass. -/
theorem node7729_second : fieldsCheck 13 12 7729 node7729 = true := by
  cega

/-- The stored value of the node `7730`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7730 : ℕ :=
  consChunk 288 0x800000000000008f8229e4058000000000000092ee5868137fffffffffffff794eae15d8 <|
  consChunk 288 0x8000000000000064d25dee117fffffffffffff8948237a137fffffffffffff7c78bcc459 <|
  consChunk 288 0x7fffffffffffffcc8b1940928000000000000018d3ab3bb57fffffffffffffb73b2c413a <|
  consChunk 288 0x800000000000000cfad0a86f7fffffffffffffe6ce16a8a78000000000000022b0999b36 <|
  consChunk 288 0x7fffffffffffffe9e19619c67fffffffffffffec7aee644a80000000000000165f82c39c <|
  consChunk 288 0x7ffffffffffffff69aa146b78000000000000015b2ead6288000000000000001a0564e72 <|
  consChunk 288 0x7ffffffffffffffd78f89d91800000000000000e7a64dba17ffffffffffffff3e214ec83 <|
  consChunk 288 0x7ffffffffffffffa6c961f847ffffffffffffffedc618bd37ffffffffffffff490fb843a <|
  consChunk 288 0x80000004f47e8d97db60f02080000004e764679d5a3dae868000000000000000baae24fe <|
  consChunk 288 0x8000000187a5b8cd502a57f68000000270b08c3e675023bf80000003f9b91b70ae2da4c2 <|
  consChunk 288 0x800000000e05e94ef5c9875680000000821d62da8b7eba6a80000000f481abfba855b6ca <|
  consChunk 288 0x8000000018b0c271b889d88c800000002d3c4427b698d310800000004ede1aa0a6a956b5 <|
  consChunk 288 0x80000000064f0224321ebe55800000000f4b041d4dd8504e800000000809a6eaf6322695 <|
  consChunk 288 0x800000000cad878001819022800000000089adaf39d53da9800000000dbcdd6478cb3d6a <|
  consChunk 288 0x8000000004abe8342921c00380000000066b424b2d604acc80000000018ab6c045fb9920 <|
  consChunk 288 0x80000000001fa759230399088000000004cc2e74b9926ff280000000006abab37aaf0b3d <|
  consChunk 288 0x8000000000000000237b3aa880000000000d8480489571c1800000000228cab9249d82c8 <|
  0x800000000008c8a91e81de10800000000008c830daf12777800000000000000002a14887

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7730` pass. -/
theorem node7730_first : firstCheck 7730 node7730 = true := by
  cega

/-- The fields `13` to `24` of the node `7730` pass. -/
theorem node7730_second : fieldsCheck 13 12 7730 node7730 = true := by
  cega

/-- The stored value of the node `7731`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7731 : ℕ :=
  consChunk 288 0x800000000000008c3e5b7e73800000000000008f4216f9737fffffffffffff7d0527f187 <|
  consChunk 288 0x8000000000000063a5821edb7fffffffffffff8b0154c3a17fffffffffffff7ee37481dd <|
  consChunk 288 0x7fffffffffffffcd272b454880000000000000189405665e7fffffffffffffb7fab6ff5b <|
  consChunk 288 0x800000000000000cad25e3237fffffffffffffe753495ea980000000000000221fba79ba <|
  consChunk 288 0x7fffffffffffffea3d0081dd7fffffffffffffecb74e81d78000000000000015ec0d5985 <|
  consChunk 288 0x7ffffffffffffff6abe2aec18000000000000015700535b780000000000000019bf8b20b <|
  consChunk 288 0x7ffffffffffffffd8781c8d8800000000000000e67fdf1077ffffffffffffff4035bcef1 <|
  consChunk 288 0x7ffffffffffffffa895b23737ffffffffffffffee3c1d8267ffffffffffffff4a2a09dcb <|
  consChunk 288 0x80000004eed2c390151842f180000004e110df6a35bf13f68000000000000000ba93553d <|
  consChunk 288 0x800000018744499d3fe738cd800000026f3e37fba0e2bca280000003f61c103949eada7e <|
  consChunk 288 0x800000000e088f347f0f739e80000000823469a261d693fd80000000f48d7a5a14fa96bc <|
  consChunk 288 0x80000000189b6fbbdd1f7ca6800000002d28955832d2e161800000004edb7a3fa260a81f <|
  consChunk 288 0x800000000644d63bccc78ba1800000000f3ae6e9f2d251eb800000000801d507c32f0b9f <|
  consChunk 288 0x800000000ca80966a199818d8000000000884c9168a2bbcf800000000db17e4f114eb43a <|
  consChunk 288 0x8000000004b06de3a8f6b71580000000066d70f73f8ee11d80000000018c2c93c98826d2 <|
  consChunk 288 0x8000000000203b4aa4300bfa8000000004d32a7d60c8651180000000006bee272cac4110 <|
  consChunk 288 0x8000000000000000236602c080000000000dad0d0715167980000000022b4bcb41325da8 <|
  0x800000000008c15af19101e6800000000008c0e2684cf0498000000000000000029e4e00

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7731` pass. -/
theorem node7731_first : firstCheck 7731 node7731 = true := by
  cega

/-- The fields `13` to `24` of the node `7731` pass. -/
theorem node7731_second : fieldsCheck 13 12 7731 node7731 = true := by
  cega

/-- The stored value of the node `7732`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7732 : ℕ :=
  consChunk 288 0x8000000000000088f597f3a2800000000000008b92b5ec967fffffffffffff80bcdc3bea <|
  consChunk 288 0x800000000000006273c564657fffffffffffff8cc0b1bd9d7fffffffffffff815457f5f2 <|
  consChunk 288 0x7fffffffffffffcdc3e0c534800000000000001853a12a897fffffffffffffb8bcd797f2 <|
  consChunk 288 0x800000000000000c5f1c836c7fffffffffffffe7d8bf977c80000000000000218ef86bce <|
  consChunk 288 0x7fffffffffffffea9a28b2fa7fffffffffffffecf45716ce800000000000001577511fd7 <|
  consChunk 288 0x7ffffffffffffff6be0dae6c80000000000000152b928eaa800000000000000197f4ba4b <|
  consChunk 288 0x7ffffffffffffffd969ef5c1800000000000000e54fc77147ffffffffffffff4256dc40c <|
  consChunk 288 0x7ffffffffffffffaa51395887ffffffffffffffeebe35e397ffffffffffffff4b3ee5170 <|
  consChunk 288 0x80000004e91adcaa549eabc180000004dab3d4eaa68da9558000000000000000b9f9ede0 <|
  consChunk 288 0x8000000186dcb9d707825dea800000026dc2d575f65cbfd080000003f272c5f43fce0131 <|
  consChunk 288 0x800000000e0b204dbb3240c180000000824a59317f2cf03080000000f495e8fd7374bb00 <|
  consChunk 288 0x80000000188623d83d29e91d800000002d1502611d9570fa800000004ed8bacb6fbd40a0 <|
  consChunk 288 0x80000000063a9f2a212fae8c800000000f2a8fded6f811708000000007f9fcafc2ab61f7 <|
  consChunk 288 0x800000000ca218f9237464ec800000000086eae3b229e33d800000000da5b159c3ac6faa <|
  consChunk 288 0x8000000004b4e6611fb5965580000000066f6369ff1a52c780000000018d91ef25700b67 <|
  consChunk 288 0x800000000020d097eb74fbb08000000004da323c6d8a283880000000006d1f4a010cfb51 <|
  consChunk 288 0x80000000000000002351391a80000000000dd62bf97d016a80000000022de17e7ef9295b <|
  0x800000000008b9fe7f74bff2800000000008b985af9c41598000000000000000029b7da7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7732` pass. -/
theorem node7732_first : firstCheck 7732 node7732 = true := by
  cega

/-- The fields `13` to `24` of the node `7732` pass. -/
theorem node7732_second : fieldsCheck 13 12 7732 node7732 = true := by
  cega

/-- The stored value of the node `7733`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7733 : ℕ :=
  consChunk 288 0x8000000000000085a7a26a538000000000000087dff326c27fffffffffffff84760f66d5 <|
  consChunk 288 0x80000000000000613cde6db07fffffffffffff8e867a6b0b7fffffffffffff83cba0bcec <|
  consChunk 288 0x7fffffffffffffce6177c3e78000000000000018126596337fffffffffffffb981d57d4c <|
  consChunk 288 0x800000000000000c10a76ffc7fffffffffffffe85e9144f88000000000000020fe293a68 <|
  consChunk 288 0x7fffffffffffffeaf9248a887fffffffffffffed3209c2ed8000000000000015013c24b5 <|
  consChunk 288 0x7ffffffffffffff6d13deb1e8000000000000014e57e9a9e80000000000000019454e6a5 <|
  consChunk 288 0x7ffffffffffffffda644bed4800000000000000e413cb61b7ffffffffffffff4484fd5f4 <|
  consChunk 288 0x7ffffffffffffffabfc839387ffffffffffffffef4bf09517ffffffffffffff4c4ff1fe0 <|
  consChunk 288 0x80000004e3569a1436b07ea380000004d44d129f0cd8d2618000000000000000b8e024d2 <|
  consChunk 288 0x80000001866ed9fd22012c7b800000026c3e2ce3949f1ba680000003eebcfae6596482a0 <|
  consChunk 288 0x800000000e0d9a18b14d8e3c80000000825f1ad13f2f476e80000000f49ad1ca78c768f7 <|
  consChunk 288 0x800000001870dc2e9be929fd800000002d0184cb9af4e3f0800000004ed5cf929c954acb <|
  consChunk 288 0x8000000006305ceab4c45527800000000f19fe91fb151b168000000007f21d68045441a4 <|
  consChunk 288 0x800000000c9bb4175b4d697a80000000008588a77890e537800000000d99756418e38c8c <|
  consChunk 288 0x8000000004b94e6c1718096a80000000067118ab05c3f7d280000000018ee4ee613e5ba4 <|
  consChunk 288 0x8000000000216778f625b7468000000004e14436a86038db80000000006e4e197b3decdd <|
  consChunk 288 0x8000000000000000233cd89c80000000000dffede36313698000000002308b0e31a04a01 <|
  0x800000000008b293e29cfeab800000000008b21acb5985768000000000000000029b55de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7733` pass. -/
theorem node7733_first : firstCheck 7733 node7733 = true := by
  cega

/-- The fields `13` to `24` of the node `7733` pass. -/
theorem node7733_second : fieldsCheck 13 12 7733 node7733 = true := by
  cega

/-- The stored value of the node `7734`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7734 : ℕ :=
  consChunk 288 0x800000000000008254369c8d80000000000000842984a1567fffffffffffff88310d89b3 <|
  consChunk 288 0x8000000000000060007f22457fffffffffffff9052f414017fffffffffffff86498e9929 <|
  consChunk 288 0x7fffffffffffffcf0032a5028000000000000017d0381fd47fffffffffffffba49fc7a3b <|
  consChunk 288 0x800000000000000bc1b7d8fe7fffffffffffffe8e4d9550480000000000000206d1eb237 <|
  consChunk 288 0x7fffffffffffffeb5a0b45287fffffffffffffed70686371800000000000001489ba7907 <|
  consChunk 288 0x7ffffffffffffff6e58fe89780000000000000149db44321800000000000000191240a85 <|
  consChunk 288 0x7ffffffffffffffdb666e2f1800000000000000e2c99a9357ffffffffffffff46c0732c6 <|
  consChunk 288 0x7ffffffffffffffad983547d7ffffffffffffffefe4c8f5e7ffffffffffffff4d5ef0c70 <|
  consChunk 288 0x80000004dd85c0e1abcc16b280000004cddc667aa6ce8eb18000000000000000b7452b16 <|
  consChunk 288 0x8000000185fa7cad170bd3d0800000026ab00915703ce3dc80000003eafa70d7024cdbda <|
  consChunk 288 0x800000000e0ffa42fb3ebcf7800000008272995bbf2c123180000000f49c1088f2713cda <|
  consChunk 288 0x80000000185b96a83b1b443d800000002cee17322f97d825800000004ed2ad576c834159 <|
  consChunk 288 0x8000000006260f70a9d39e6e800000000f0932d0a699be428000000007ea36e5b4daebbb <|
  consChunk 288 0x800000000c94d8c53bc1524a80000000008425cddc4705d5800000000d8cc9879bc35869 <|
  consChunk 288 0x8000000004bda2b6a9482ae78000000006728fc1e01cc8e680000000019023ac2cf167d3 <|
  consChunk 288 0x800000000022001c2f177c018000000004e85ef13cadb49880000000006f7a820c2a56aa <|
  consChunk 288 0x80000000000000002328dc4380000000000e2a64f9a2386780000000023347cc7b338139 <|
  0x800000000008ab1b37f5b02b800000000008aaa1d87b180d8000000000000000029b2472

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7734` pass. -/
theorem node7734_first : firstCheck 7734 node7734 = true := by
  cega

/-- The fields `13` to `24` of the node `7734` pass. -/
theorem node7734_second : fieldsCheck 13 12 7734 node7734 = true := by
  cega

/-- The stored value of the node `7735`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7735 : ℕ :=
  consChunk 288 0x800000000000007efb285a9a80000000000000806f39a00e7fffffffffffff8bee0a75eb <|
  consChunk 288 0x800000000000005ebe6a0f9c7fffffffffffff92265175157fffffffffffff88ce4c7c47 <|
  consChunk 288 0x7fffffffffffffcfa04813d780000000000000178d02ed0b7fffffffffffffbb158aa660 <|
  consChunk 288 0x800000000000000b7243a8987fffffffffffffe96bab267d800000000000001fdbb43533 <|
  consChunk 288 0x7fffffffffffffebbcedd3777fffffffffffffedaf739357800000000000001410beefcc <|
  consChunk 288 0x7ffffffffffffff6fb1c3c7080000000000000145423000880000000000000018e6b5b4f <|
  consChunk 288 0x7ffffffffffffffdc6f9ac06800000000000000e16f25da27ffffffffffffff4909762d9 <|
  consChunk 288 0x7ffffffffffffffaf24daaae7fffffffffffffff088415af7ffffffffffffff4e6d75e4b <|
  consChunk 288 0x80000004d7a82dd521fe4a2080000004c761b3f6f164cb1b8000000000000000b527dae4 <|
  consChunk 288 0x80000001857f7f9a6d81cb12800000026918442087bcee1380000003e72afeed4ba72f25 <|
  consChunk 288 0x800000000e123f097915e0db800000008284c4942ebb9a8280000000f49988fe5c2dc3f0 <|
  consChunk 288 0x800000001846528c206eab20800000002cdab683beb52c30800000004ecf4c54928fc551 <|
  consChunk 288 0x80000000061bb6bc9ff29b4e800000000ef82d5e7978b2ea8000000007e2495e7d0ddd6a <|
  consChunk 288 0x800000000c8d85902d90b127800000000082c23d4305e086800000000d7fadbdcb96de19 <|
  consChunk 288 0x8000000004c1e01ed3f123c6800000000673c7cc4843130f8000000001914c706b4e6b35 <|
  consChunk 288 0x8000000000229aa4debd69bb8000000004ef810e068e69ca800000000070a46057f0dbdf <|
  consChunk 288 0x800000000000000023153f2780000000000e55a1c31391528000000002361731f87b3605 <|
  0x800000000008a3949fb0832b800000000008a31af73cf65c8000000000000000029ae97f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7735` pass. -/
theorem node7735_first : firstCheck 7735 node7735 = true := by
  cega

/-- The fields `13` to `24` of the node `7735` pass. -/
theorem node7735_second : fieldsCheck 13 12 7735 node7735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
