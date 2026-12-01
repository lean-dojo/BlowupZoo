/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0610
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4976` to `4983` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4976` to `4983`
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

* `node4976` to `node4983`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4976_first`, `_second` to `node4983_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4976`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4976 : ℕ :=
  consChunk 288 0x80000000000859f93446148380000000000e7609126947277ffffffffff658fac44aa0b3 <|
  consChunk 288 0x800000000003833ce3f45bfb7ffffffffffabb43558be1d67ffffffffffaad37469f8c2b <|
  consChunk 288 0x7ffffffffffdb1b36b4eeb658000000000012f8d745d56077ffffffffffd0a0abc980503 <|
  consChunk 288 0x80000000000098911ce4b9287ffffffffffe8a31312705d6800000000001b93499b9225c <|
  consChunk 288 0x7ffffffffffefdd98b4a486d7fffffffffff4cba74a19757800000000000e6e668c854b9 <|
  consChunk 288 0x7fffffffffffd0dfb24a20ed800000000000c93799e0b749800000000000146425721662 <|
  consChunk 288 0x7fffffffffffde64208875e2800000000000a243cae6ad957fffffffffff89149062c557 <|
  consChunk 288 0x7fffffffffff9298156c4e917fffffffffffdda5f51c657f7fffffffffff7a978daeaf38 <|
  consChunk 288 0x8000002b7bb104b41efd24508000000e9e489718f1be41cc7ffffffffffffaf03d07abcc <|
  consChunk 288 0x800000063999d0f621ae0cc5800000071525de433d9bb61f80000011ecd504e259f12750 <|
  consChunk 288 0x80000000650d6833eed1e15480000001e37877261cd46c618000000351339018125178b0 <|
  consChunk 288 0x800000007c2954c156ea109380000000af8434a80a6d2b7e800000015f7e52347a50ea59 <|
  consChunk 288 0x80000000211751bde060e773800000002e053ee9d6bdbb408000000023101427bd8e7186 <|
  consChunk 288 0x800000002aaf31084eedc44880000000003cd0cb28f02a6580000000392cc37b654ab4e1 <|
  consChunk 288 0x8000000013daa86f4eb1ef1a800000000f1ba2b6ed9a78d880000000027ba7b2f0bf232a <|
  consChunk 288 0x80000000018c2271ba3b222b8000000014205f8e4482616180000000008b06244048f9bb <|
  consChunk 288 0x80000000000045704e223b868000000000075065684c612280000000094cdd345017cd42 <|
  0x80000000001d0979d18e896180000000001c93e7d12e28898000000000000009082d74d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4976` pass. -/
theorem node4976_first : firstCheck 4976 node4976 = true := by
  cega

/-- The fields `13` to `24` of the node `4976` pass. -/
theorem node4976_second : fieldsCheck 13 12 4976 node4976 = true := by
  cega

/-- The stored value of the node `4977`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4977 : ℕ :=
  consChunk 288 0x800000000008020aa5e8a0d480000000000dee1b688699777ffffffffff69fdaaa96054f <|
  consChunk 288 0x8000000000035b405a8869197ffffffffffaed4cc3e9ed007ffffffffffae63c38a2de81 <|
  consChunk 288 0x7ffffffffffdcb518167117180000000000121146cf7b3bb7ffffffffffd2485f82b2a97 <|
  consChunk 288 0x8000000000008e7c245a98c17ffffffffffe9887cefdd200800000000001a8e5cdca465e <|
  consChunk 288 0x7fffffffffff0799298a0cdd7fffffffffff54c15eef8ce1800000000000df8d96d4c6b7 <|
  consChunk 288 0x7fffffffffffd26048497b42800000000000c00f4f457afd80000000000015aa3d6caf80 <|
  consChunk 288 0x7fffffffffffddc97a9c3aa18000000000009d42d95c8e8f7fffffffffff8e9ff3550263 <|
  consChunk 288 0x7fffffffffff95d6c334c60d7fffffffffffe01dfaff00417fffffffffff8128af1555f3 <|
  consChunk 288 0x8000002d5c803c14c340fa688000000fa566ea45752b2fc47ffffffffffffb2b78073578 <|
  consChunk 288 0x800000067881b7ac88861e7a800000074dd1c516a8acf61e80000012777cf2e0a25753e4 <|
  consChunk 288 0x8000000066e10e706d03244b80000001f8c949a4c6dda4218000000367116abf86dc349b <|
  consChunk 288 0x80000000812c92f881f239ae80000000b64280a6bbc6e19b80000001696c99c92dc47b56 <|
  consChunk 288 0x8000000021daf385fbaa1d85800000003053275769a6c2f280000000228dc5bb910881e9 <|
  consChunk 288 0x800000002baa40c7aa59b294800000000040635812ef4fc4800000003b7ddcfa6fae8e04 <|
  consChunk 288 0x8000000014f0eaa428d2802a800000000f6255ec258127918000000002991cc927dddfed <|
  consChunk 288 0x80000000018197a38959dee48000000014800ca7c94949898000000000a101434ee161b6 <|
  consChunk 288 0x80000000000043feb4698bb78000000000075a4db8053ba58000000009c852cd96a41974 <|
  0x80000000001e08a1507d297180000000001d62cc094c018a8000000000000008ef6b850c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4977` pass. -/
theorem node4977_first : firstCheck 4977 node4977 = true := by
  cega

/-- The fields `13` to `24` of the node `4977` pass. -/
theorem node4977_second : fieldsCheck 13 12 4977 node4977 = true := by
  cega

/-- The stored value of the node `4978`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4978 : ℕ :=
  consChunk 288 0x800000000007a454caba8a5480000000000d5b30338db7c27ffffffffff6ef98821b679b <|
  consChunk 288 0x8000000000033109c645c0667ffffffffffb2355a61322e57ffffffffffb22e02979bfa2 <|
  consChunk 288 0x7ffffffffffde6759fde48b080000000000111f98db4a0aa7ffffffffffd416046c3925b <|
  consChunk 288 0x80000000000084593b96d72a7ffffffffffea806317634b4800000000001974ee5afae12 <|
  consChunk 288 0x7fffffffffff12258c6611f87fffffffffff5d32963d2a24800000000000d76fd9e5ccdf <|
  consChunk 288 0x7fffffffffffd404d098dfb6800000000000b6706e292ec180000000000016b3fe096f02 <|
  consChunk 288 0x7fffffffffffdd6ff17a9dd580000000000097abe08a21657fffffffffff946b51616582 <|
  consChunk 288 0x7fffffffffff9975ba95a3a27fffffffffffe29ab4fedb867fffffffffff8800d6ac6412 <|
  consChunk 288 0x8000002ef270c74ab07fb7088000001095095a27542d6ca07ffffffffffffb6b83a27b49 <|
  consChunk 288 0x80000006ad575b165492e9a0800000077a55b24d8f673af880000012e55ba28330556530 <|
  consChunk 288 0x80000000680524d1a4aacb3f800000020b1cb9a33fc63fc180000003774f0861794a6861 <|
  consChunk 288 0x8000000085620b9d4f3cfa6c80000000bbe4f0c8cf6b395c8000000171082cb240c3ab68 <|
  consChunk 288 0x8000000022669f04a1ada7cd80000000325ce06948b4e3498000000021d6563ce9851695 <|
  consChunk 288 0x800000002c5c02969a90a0cc800000000046ebc77d3d1f7f800000003d6fe24df02ed2b5 <|
  consChunk 288 0x8000000015e937f4e53664e0800000000f8fd8fded2c807e8000000002b37584ec7933c6 <|
  consChunk 288 0x800000000174542c65b340638000000014bc9edff0f3b7558000000000b96a7fcdc85a91 <|
  consChunk 288 0x8000000000004290d5c223c4800000000007678754bfd33d800000000a369e89fdfb8b1b <|
  0x80000000001ee28a33b4d4fb80000000001e15a9830f11d58000000000000008d5981dd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4978` pass. -/
theorem node4978_first : firstCheck 4978 node4978 = true := by
  cega

/-- The fields `13` to `24` of the node `4978` pass. -/
theorem node4978_second : fieldsCheck 13 12 4978 node4978 = true := by
  cega

/-- The stored value of the node `4979`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4979 : ℕ :=
  consChunk 288 0x80000000000741e43048a72d80000000000cbf0feb41cb5d7ffffffffff7471395da05d6 <|
  consChunk 288 0x800000000003050f191688ca7ffffffffffb5cb99a08c66f7ffffffffffb627333eaf889 <|
  consChunk 288 0x7ffffffffffe02d2f816063b8000000000010265322291087ffffffffffd603eba84f9fc <|
  consChunk 288 0x8000000000007a3eda5a10b97ffffffffffeb87d011d737380000000000184a560aaecc6 <|
  consChunk 288 0x7fffffffffff1d5e8798e8f67fffffffffff65f6e233d1a4800000000000cea814ea78ea <|
  consChunk 288 0x7fffffffffffd5c822cfe6a6800000000000ac75b675bfff8000000000001781ce8eb30e <|
  consChunk 288 0x7fffffffffffdd55c66bc610800000000000919191d693457fffffffffff9a6734f7e6ac <|
  consChunk 288 0x7fffffffffff9d69660d4b4b7fffffffffffe515eb6adf127fffffffffff8f0d49d7c5d0 <|
  consChunk 288 0x8000003036f5bd48968779c88000001168ef768c4790abac7ffffffffffffbaf38d5b6f3 <|
  consChunk 288 0x80000006d748639f1aff7a5a800000079a081346c41af1728000001334d60229591d1b14 <|
  consChunk 288 0x800000006876489d7cf68b7c800000021a2852730ddf7dd38000000381b16d337c5fd96f <|
  consChunk 288 0x8000000088b833d1fb70b0d480000000c055aaf9e9fd7bdf8000000176346b06ee6d6057 <|
  consChunk 288 0x8000000022b87960fc22cd1b80000000341a40f6bcf1bdab8000000020ed12093d6bbb6e <|
  consChunk 288 0x800000002cc235fd2b82c0d88000000000502f830bbe0713800000003efa929ffba6a294 <|
  consChunk 288 0x8000000016bf38c6373d4315800000000fa3a5a0a01ba52e8000000002ca596078a19932 <|
  consChunk 288 0x8000000001649d826620cfbb8000000014d57c63c9f607358000000000d3c46ea737bfe5 <|
  consChunk 288 0x8000000000004127321aaddd8000000000077a4d9e39259e800000000a95ec20e396e2b8 <|
  0x80000000001f96e64c37fa9b80000000001eab2b92bfd28a8000000000000008baf9df3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4979` pass. -/
theorem node4979_first : firstCheck 4979 node4979 = true := by
  cega

/-- The fields `13` to `24` of the node `4979` pass. -/
theorem node4979_second : fieldsCheck 13 12 4979 node4979 = true := by
  cega

/-- The stored value of the node `4980`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4980 : ℕ :=
  consChunk 288 0x800000000006dbc9b7d3bce180000000000c1b8df0e9e00a7ffffffffff7a51ece51ac02 <|
  consChunk 288 0x800000000002d7c75d4aa91c7ffffffffffb98d047e17ad87ffffffffffba442fa22b26d <|
  consChunk 288 0x7ffffffffffe201bca61a695800000000000f27fab4a50297ffffffffffd80c3bff20d96 <|
  consChunk 288 0x8000000000007042865b93bf7ffffffffffec9bba292c842800000000001711ff21d0465 <|
  consChunk 288 0x7fffffffffff2922ff2f8f2b7fffffffffff6ef6eeb373fa800000000000c552208a282d <|
  consChunk 288 0x7fffffffffffd7a4f51f99af800000000000a239f57a0f258000000000001814caada7ba <|
  consChunk 288 0x7fffffffffffdd78810f47ea8000000000008b0791118b0b7fffffffffffa0842d4afcf6 <|
  consChunk 288 0x7fffffffffffa1a58fbd0e507fffffffffffe789a8490d227fffffffffff963b7054cdc1 <|
  consChunk 288 0x800000312525bc20664609a0800000121d798a678697716c7ffffffffffffbf568ce1d8d <|
  consChunk 288 0x80000006f5b844eae369ae1480000007ac7db3e1124fbae08000001364e00f640c3929ec <|
  consChunk 288 0x80000000683456f360693ce18000000225b214c7b8224a1680000003861963424453375c <|
  consChunk 288 0x800000008b21e435182b62b080000000c384aac2236937dc8000000178e0662b62a49ec4 <|
  consChunk 288 0x8000000022cfb7b85a44a9c48000000035849a09be8ff621800000001fd60fa47ce822d4 <|
  consChunk 288 0x800000002cdc01ab702c3d2180000000005be4ff441b18c1800000004017b60499562b1d <|
  consChunk 288 0x80000000176f4450392a12a0800000000f9dabf0f97d05c08000000002dd7eedbb5f33c8 <|
  consChunk 288 0x800000000152c5216423b7858000000014cab4f378e982228000000000ef856b7f1562c7 <|
  consChunk 288 0x8000000000003fc22b6e186d800000000007951b2f865671800000000ae4ad2620be8c68 <|
  0x80000000002025af776d944880000000001f1c58f5687b4180000000000000089f542105

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4980` pass. -/
theorem node4980_first : firstCheck 4980 node4980 = true := by
  cega

/-- The fields `13` to `24` of the node `4980` pass. -/
theorem node4980_second : fieldsCheck 13 12 4980 node4980 = true := by
  cega

/-- The stored value of the node `4981`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4981 : ℕ :=
  consChunk 288 0x80000000000673168e5bac1080000000000b72816f6777e47ffffffffff80885628d9918 <|
  consChunk 288 0x800000000002a9a8ef8f9bc57ffffffffffbd6efe8d0419c7ffffffffffbe79d542fe6c0 <|
  consChunk 288 0x7ffffffffffe3e028f8fb5c7800000000000e270a79d1bda7ffffffffffda29088a8ec2f <|
  consChunk 288 0x800000000000667885e6b09f7ffffffffffedb90f451c7738000000000015cf5aea7f10b <|
  consChunk 288 0x7fffffffffff35516a2c32157fffffffffff781ba38a9fb7800000000000bb8a5f38e996 <|
  consChunk 288 0x7fffffffffffd995ef2e1f2c80000000000097d7a0ff52d2800000000000186ebc8efd2f <|
  consChunk 288 0x7fffffffffffddd4f9e9a70d800000000000842224d9494e7fffffffffffa6b307c30438 <|
  consChunk 288 0x7fffffffffffa61d91757a247fffffffffffe9f04f5225997fffffffffff9d791975c33f <|
  consChunk 288 0x80000031b9d2924c3eb4cbe080000012afbb8c8b72b5c4dc7ffffffffffffc3ce51b64a0 <|
  consChunk 288 0x8000000708431699011771d480000007b18b7e524a8fd8a8800000137501326216ec6a18 <|
  consChunk 288 0x80000000674264a7d54bd841800000022d918daab60853ce800000038483e48060c5dd48 <|
  consChunk 288 0x800000008c969a18fb02587d80000000c568099a2dea4e86800000017907222475f5b689 <|
  consChunk 288 0x8000000022aca0599337fbc2800000003696d794a4e455a9800000001e96151856bb848c <|
  consChunk 288 0x800000002ca9f2c16b03e96f800000000069b56e7f8f31208000000040c33db3d9bb494c <|
  consChunk 288 0x8000000017f675cc29baa9d7800000000f7e5137ec1df7ad8000000002ecacf98cbdfdfe <|
  consChunk 288 0x80000000013f262f00d3568b80000000149cfe0fcee1829280000000010c1accb94a6cf6 <|
  consChunk 288 0x8000000000003e6206555711800000000007ba8e58d8d49d800000000b21a2313cdef08b <|
  0x8000000000208f1d37076c8880000000001f68ef1b7958018000000000000008836dc38e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4981` pass. -/
theorem node4981_first : firstCheck 4981 node4981 = true := by
  cega

/-- The fields `13` to `24` of the node `4981` pass. -/
theorem node4981_second : fieldsCheck 13 12 4981 node4981 = true := by
  cega

/-- The stored value of the node `4982`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4982 : ℕ :=
  consChunk 288 0x80000000000608d822e6424780000000000ac5be2756000a7ffffffffff8700fb094340f <|
  consChunk 288 0x8000000000027b27bba18f227ffffffffffc166fd56dd7057ffffffffffc2bd2fe2d21ba <|
  consChunk 288 0x7ffffffffffe5c3b21cdb98f800000000000d25e9dd927c47ffffffffffdc5467c493eff <|
  consChunk 288 0x8000000000005cf398c10ba47ffffffffffeedcc0f6e16cc800000000001485d3750112f <|
  consChunk 288 0x7fffffffffff41c8578675df7fffffffffff814e7af37a34800000000000b16d4e66e544 <|
  consChunk 288 0x7fffffffffffdb95bd6ea6bb8000000000008d68742aa54b80000000000018921342fa68 <|
  consChunk 288 0x7fffffffffffde6768cd6b2f8000000000007cf5e37e72367ffffffffffface5082026b2 <|
  consChunk 288 0x7fffffffffffaac487534d7c7fffffffffffec44b3aee2ca7fffffffffffa4b4bf1ece4a <|
  consChunk 288 0x80000031f395322ef5bc87b0800000131d8b4a9801582a987ffffffffffffc8487b453cf <|
  consChunk 288 0x800000070ebef5576bbf990080000007a9468a86b70bcae6800000136554d3d78ac58c88 <|
  consChunk 288 0x8000000065a6a07d94ce31bb8000000231b0786337c4e95a800000037d09c72266ffb1ad <|
  consChunk 288 0x800000008d129909415608bf80000000c5fc1e52a5bfdad08000000176af8624104be814 <|
  consChunk 288 0x80000000225084f9f0592b3c80000000374d9697c5676c31800000001d3278cba642a9ba <|
  consChunk 288 0x800000002c2df2c48a8a895e8000000000793eea05ea669e8000000040fb555124e485bf <|
  consChunk 288 0x800000001852bc59b46463f3800000000f466bb18f21d3dc8000000002f7bb4b7a1bdb1c <|
  consChunk 288 0x80000000012a22d61d7daa2780000000144daae49d1faf08800000000128ec80ac0c2e10 <|
  consChunk 288 0x8000000000003d06eb2af9c9800000000007ed4803f151ef800000000b4be20a9fcc0896 <|
  0x800000000020d3a722d0dddb80000000001f9179b68f0b0a80000000000000086713fb85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4982` pass. -/
theorem node4982_first : firstCheck 4982 node4982 = true := by
  cega

/-- The fields `13` to `24` of the node `4982` pass. -/
theorem node4982_second : fieldsCheck 13 12 4982 node4982 = true := by
  cega

/-- The stored value of the node `4983`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4983 : ℕ :=
  consChunk 288 0x8000000000059e14345e3d9d80000000000a170d5577525b7ffffffffff8da881eebd8d2 <|
  consChunk 288 0x8000000000024cb3875c85997ffffffffffc56ab0b01d5657ffffffffffc703a34704164 <|
  consChunk 288 0x7ffffffffffe7a7bdd392638800000000000c26e3eb7ff587ffffffffffde888a62021a2 <|
  consChunk 288 0x80000000000053c4b947e80a7fffffffffff003d0645e2dd800000000001338be837c5f9 <|
  consChunk 288 0x7fffffffffff4e66f20ee4687fffffffffff8a79d4bffb7a800000000000a71717c98754 <|
  consChunk 288 0x7fffffffffffdd9f24529856800000000000830510b1290a8000000000001881d5ba415f <|
  consChunk 288 0x7fffffffffffdf2b76dc02b380000000000075975e9f0da77fffffffffffb30c1df3d21b <|
  consChunk 288 0x7fffffffffffaf8d83a4c7bf7fffffffffffee822afa83a17fffffffffffabddc4d2c020 <|
  consChunk 288 0x80000031d2cd5f2c0d61f91880000013658944a4ddf9d3987ffffffffffffccb3a6add3a <|
  consChunk 288 0x80000007093bdcce09b6c86280000007940277b8d48d419a8000001336871ca93ca5aa8c <|
  consChunk 288 0x80000000636a207cdf2a589f80000002320ae533f46f6bad800000036fdead47159e75c6 <|
  consChunk 288 0x800000008c96eb4f3f3b903b80000000c5437264a1b23f948000000171ebfc430c92b28f <|
  consChunk 288 0x8000000021bdb5f57d48830c8000000037a72ffe21396959800000001bb0fee5ae6ec596 <|
  consChunk 288 0x800000002b6b348bc2a2180f80000000008a1700ef97a07a8000000040c06493927369eb <|
  consChunk 288 0x800000001882e505491ea7d9800000000ef73b6e11d2cc7f8000000002fe93007c8e20b6 <|
  consChunk 288 0x80000000011421700866f8318000000013dea033ba4c761880000000014560f46f20428e <|
  consChunk 288 0x8000000000003bb0e7bb31de8000000000082fc7273d2e0b800000000b62de9456a0f927 <|
  0x800000000020f4085831f59280000000001f96c77303c500800000000000000849f240ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4983` pass. -/
theorem node4983_first : firstCheck 4983 node4983 = true := by
  cega

/-- The fields `13` to `24` of the node `4983` pass. -/
theorem node4983_second : fieldsCheck 13 12 4983 node4983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
