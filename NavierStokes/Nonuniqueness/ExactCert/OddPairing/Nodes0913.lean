/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0901
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7304` to `7311` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7304` to `7311`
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

* `node7304` to `node7311`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7304_first`, `_second` to `node7311_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7304`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7304 : ℕ :=
  consChunk 288 0x7fffffffffffe23bc02921837fffffffffffaac3f289445c8000000000004eac5f99ed05 <|
  consChunk 288 0x7fffffffffffee450ce57f3e800000000000184193d19cd48000000000000f7c305e00da <|
  consChunk 288 0x8000000000000bcf914abaec7ffffffffffffab0807195ed80000000000005a84d742f77 <|
  consChunk 288 0x7fffffffffffffb2eb65abca800000000000026f6d159fb47ffffffffffff70cb9de0bdc <|
  consChunk 288 0x8000000000000476dac65f7380000000000002658a3a0b847ffffffffffff9717db8719b <|
  consChunk 288 0x7ffffffffffffe7c407eadef7ffffffffffffcadda9063288000000000000002b3688137 <|
  consChunk 288 0x7ffffffffffffe09644d420a7ffffffffffffd9662283250800000000000022c954b7a7e <|
  consChunk 288 0x80000000000001c753e6c66e80000000000000d1c0001bfa80000000000002cbada08a7d <|
  consChunk 288 0x80000005730424dc307f6f50800000038c88c4b1fb8884007ffffffffffffd95ef547f36 <|
  consChunk 288 0x80000000b4715ce4ab36a49780000000c942f42a3f389a6580000001e8ab6566ee76cec0 <|
  consChunk 288 0x80000000083168f09263f4bf80000000315725fb6b83d2728000000062aa0181aaf8be8d <|
  consChunk 288 0x8000000009f0ec2779df576e800000001517ddc1fde55264800000002c6a4f4e96367678 <|
  consChunk 288 0x8000000003713d4996f0d3fa80000000095123ce19e8fd4a80000000037746e0862a9995 <|
  consChunk 288 0x800000000429cffd493887e180000000003ee39f7399a2d680000000051dc658f1ae1f5b <|
  consChunk 288 0x8000000002a2f9e998e1824b8000000001a0ecc0ef0f67628000000000a28ee52b1994ea <|
  consChunk 288 0x80000000003ddbd522267f84800000000263dfb1e22a925b800000000040dd913bf8db2f <|
  consChunk 288 0x80000000000000aac458134d80000000002c9e76b39e9a318000000000e54755d1141ade <|
  0x80000000001117c0391d1ad580000000001130c8d9545bac80000000000000007eedf1c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7304` pass. -/
theorem node7304_first : firstCheck 7304 node7304 = true := by
  cega

/-- The fields `13` to `24` of the node `7304` pass. -/
theorem node7304_second : fieldsCheck 13 12 7304 node7304 = true := by
  cega

/-- The stored value of the node `7305`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7305 : ℕ :=
  consChunk 288 0x7fffffffffffe33ae19ca8367fffffffffffad7904805a188000000000004cc97dbe1bab <|
  consChunk 288 0x7fffffffffffeebe876e54e7800000000000175b041900ef8000000000000ed55ba01990 <|
  consChunk 288 0x8000000000000b541f20a7767ffffffffffffaee9f11bf2580000000000005643f2a03f0 <|
  consChunk 288 0x7fffffffffffffce617ef2f780000000000002531dbf51a27ffffffffffff73a79f08ca0 <|
  consChunk 288 0x8000000000000462ab316f0c8000000000000250089f4d7d7ffffffffffff9b8bee4916d <|
  consChunk 288 0x7ffffffffffffe7ff8d4afbb7ffffffffffffcc4d83c429080000000000000162f65a7d4 <|
  consChunk 288 0x7ffffffffffffe10563891127ffffffffffffdc3d22f13a88000000000000224332831a0 <|
  consChunk 288 0x80000000000001be9f07a96380000000000000b3d9b97c4180000000000002ba9d9f2256 <|
  consChunk 288 0x800000056a3a5155994e75e380000003895f1093a19cec9b7ffffffffffffd9beb580b50 <|
  consChunk 288 0x80000000b38f5310dc7825f480000000c8f2493e3c4a7fa980000001e89c73fdc43a49b3 <|
  consChunk 288 0x8000000008211c1de2c583b280000000312e61065ad9da158000000062c7ec166cee02f1 <|
  consChunk 288 0x8000000009e07ab143fd1a7980000000152e8295df61d3a9800000002c36efc89f6e9f35 <|
  consChunk 288 0x80000000036f1738c1b3510780000000094536bb575c8c1c80000000037013b76b73508c <|
  consChunk 288 0x800000000427794dcab3687f80000000003df01ea045c5bc800000000526cc142e0cf44e <|
  consChunk 288 0x80000000029bfd426a56a81b8000000001a12ce03a0443bc8000000000a01ddce9a4ba2b <|
  consChunk 288 0x80000000003c4cc810b899b6800000000267fe27eb042f8d80000000003f6b19832a7857 <|
  consChunk 288 0x80000000000000a65948af8c80000000002cb6b5f002d4e78000000000e41321c3c6da71 <|
  0x800000000011060ab9b648178000000000111f30447ccfca80000000000000007cc19b3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7305` pass. -/
theorem node7305_first : firstCheck 7305 node7305 = true := by
  cega

/-- The fields `13` to `24` of the node `7305` pass. -/
theorem node7305_second : fieldsCheck 13 12 7305 node7305 = true := by
  cega

/-- The stored value of the node `7306`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7306 : ℕ :=
  consChunk 288 0x7fffffffffffe42ebf7d1d5f7fffffffffffb013e7b30b3f8000000000004af7c33056b7 <|
  consChunk 288 0x7fffffffffffef3391603821800000000000167dbdd305d08000000000000e368af3c638 <|
  consChunk 288 0x8000000000000add5730033c7ffffffffffffb2a15d093388000000000000524750454cb <|
  consChunk 288 0x7fffffffffffffe7f11780c1800000000000023947f4a8167ffffffffffff7670d133a60 <|
  consChunk 288 0x800000000000044e836dff40800000000000023b9dfce2187ffffffffffff9fdcf469e52 <|
  consChunk 288 0x7ffffffffffffe84e938f8327ffffffffffffcda7bedf1128000000000000028c753e5d1 <|
  consChunk 288 0x7ffffffffffffe18206ea7907ffffffffffffdef794f9207800000000000021c2670f26f <|
  consChunk 288 0x80000000000001b6fd682ef7800000000000009713bf497280000000000002a97979ca16 <|
  consChunk 288 0x80000005616be172fb1b951080000003863db90554c3c3357ffffffffffffda2fc63cf89 <|
  consChunk 288 0x80000000b2aa66bdacb8801e80000000c89e2823650e4de980000001e881ccb2287902d7 <|
  consChunk 288 0x800000000810d9c9e1ac5d348000000031058a49026a55738000000062e3749b057c8768 <|
  consChunk 288 0x8000000009d06b45d7e21903800000001544d0fbc90ea4e8800000002c01ff53be93d63c <|
  consChunk 288 0x80000000036ce7cb320dbbc88000000009389b8ad28e6d6a800000000368d548c6df07cb <|
  consChunk 288 0x8000000004254eb5681ee88b80000000003cffeacb7b5d1a80000000052fb1aeee1be3d1 <|
  consChunk 288 0x800000000294bfa514a413a48000000001a16bc08749378e80000000009dbbc6b50a0ed6 <|
  consChunk 288 0x80000000003ac47ee607cb7580000000026c070ceec2566680000000003df7a17fcc5947 <|
  consChunk 288 0x80000000000000a20e6c9f5280000000002cc26dcbd813ff8000000000e30a0e450013d0 <|
  0x800000000010f3faa934f4f18000000000110d398fce400c80000000000000007ab2f288

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7306` pass. -/
theorem node7306_first : firstCheck 7306 node7306 = true := by
  cega

/-- The fields `13` to `24` of the node `7306` pass. -/
theorem node7306_second : fieldsCheck 13 12 7306 node7306 = true := by
  cega

/-- The stored value of the node `7307`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7307 : ℕ :=
  consChunk 288 0x7fffffffffffe517b169b7f27fffffffffffb29563a06e0180000000000049369d56ec6d <|
  consChunk 288 0x7fffffffffffefa449f97cc680000000000015a978e2d6188000000000000d9f7a4c8f04 <|
  consChunk 288 0x8000000000000a6b1b78e6757ffffffffffffb62f83c641d80000000000004e8c0ca3bdf <|
  consChunk 288 0x7fffffffffffffffab0c899b8000000000000221ca14e4467ffffffffffff7927c3b3a95 <|
  consChunk 288 0x800000000000043a6403f5d4800000000000022840dcc2727ffffffffffffa40b3483dfc <|
  consChunk 288 0x7ffffffffffffe8afb21e8167ffffffffffffceed92c9b51800000000000003a7c8cb2a1 <|
  consChunk 288 0x7ffffffffffffe20b25af4847ffffffffffffe1957dae21380000000000002146c21021a <|
  consChunk 288 0x80000000000001b05bfb3ed6800000000000007b72e649e68000000000000298424da699 <|
  consChunk 288 0x800000055899f80d45f1e8838000000383253185bbf7f2847ffffffffffffdab106e97e7 <|
  consChunk 288 0x80000000b1c2bd3e6dee6b4980000000c846ab54bfacee0380000001e85bb18dc5749904 <|
  consChunk 288 0x800000000800a2c204f220898000000030dca94c2e7e45458000000062fc9dd4f7a7efa5 <|
  consChunk 288 0x8000000009c0bf0f2da4d36a80000000155ac25ef380a6f5800000002bcb8ad42f6f4947 <|
  consChunk 288 0x80000000036aaff13b52480f80000000092b57684253bc578000000003618d9f92bce5e1 <|
  consChunk 288 0x8000000004234fd117b4170780000000003c1395621c9670800000000538722435090c50 <|
  consChunk 288 0x80000000028d45bfad47b2ab8000000001a1a979f8c8258380000000009b68af728c1794 <|
  consChunk 288 0x800000000039443ec971afa680000000026ff6ced170fe5080000000003c83436ea3c4aa <|
  consChunk 288 0x800000000000009de2ce8d8480000000002cc0e71b2274be8000000000e22c2776bc4c9c <|
  0x800000000010e194a834dd3c800000000010fae97db5c3d4800000000000000078a98356

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7307` pass. -/
theorem node7307_first : firstCheck 7307 node7307 = true := by
  cega

/-- The fields `13` to `24` of the node `7307` pass. -/
theorem node7307_second : fieldsCheck 13 12 7307 node7307 = true := by
  cega

/-- The stored value of the node `7308`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7308 : ℕ :=
  consChunk 288 0x7fffffffffffe5f60fe4d4e47fffffffffffb4fe3f3a27d580000000000047857b2ad9c7 <|
  consChunk 288 0x7ffffffffffff010d15f278d80000000000014ddecdcf5668000000000000d0fe551077f <|
  consChunk 288 0x80000000000009fd4d239f9a7ffffffffffffb995a1cdc6680000000000004b0f4905105 <|
  consChunk 288 0x8000000000000015a084376f800000000000020c83092e207ffffffffffff7bcd0cbed6b <|
  consChunk 288 0x80000000000004264d712d6c8000000000000215e7d842bd7ffffffffffffa817079e3ad <|
  consChunk 288 0x7ffffffffffffe921856077e7ffffffffffffd0203097edd800000000000004b50b5682d <|
  consChunk 288 0x7ffffffffffffe29fbebf2657ffffffffffffe416f727e15800000000000020d01374925 <|
  consChunk 288 0x80000000000001aaa7e6851e8000000000000060fb05ce308000000000000286f9a92490 <|
  consChunk 288 0x800000054fc5b8a8aed95a25800000038015efe7d0285d147ffffffffffffdb4156951a2 <|
  consChunk 288 0x80000000b0d87db004f2eadd80000000c7ebf161addde8d380000001e82a6d26a41cb6ec <|
  consChunk 288 0x8000000007f077f5013c4c278000000030b3c6f12566163a8000000063136cd72962c401 <|
  consChunk 288 0x8000000009b1779cf52af10680000000157050a864bc40a8800000002b93a01adb57e6f1 <|
  consChunk 288 0x800000000368709c48a29f2380000000091d6fdebbbf093080000000035a3ee13ca85ec5 <|
  consChunk 288 0x8000000004217c434c8ff1e880000000003b2ba2ed7fdd2a80000000054108917845656e <|
  consChunk 288 0x80000000028594610d37cebe8000000001a1e627eb6b485180000000009924bedb8f3533 <|
  consChunk 288 0x800000000037cd322d339810800000000273c9e9b01dd55580000000003b0e1ddf4d5507 <|
  consChunk 288 0x8000000000000099d58019d780000000002cb1866e04f7818000000000e1796a379f054a <|
  0x800000000010cedd34655416800000000010e844acbf73d5800000000000000076a55f86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7308` pass. -/
theorem node7308_first : firstCheck 7308 node7308 = true := by
  cega

/-- The fields `13` to `24` of the node `7308` pass. -/
theorem node7308_second : fieldsCheck 13 12 7308 node7308 = true := by
  cega

/-- The stored value of the node `7309`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7309 : ℕ :=
  consChunk 288 0x7fffffffffffe6ca32f7659d7fffffffffffb74f3f64456d80000000000045e3ce7b473c <|
  consChunk 288 0x7ffffffffffff07947a07bc4800000000000141ad21b97548000000000000c87887fd0ca <|
  consChunk 288 0x8000000000000993cd542e027ffffffffffffbcd4f2025aa800000000000047ce38dc60d <|
  consChunk 288 0x8000000000000029e28c41ce80000000000001f952cdd4567ffffffffffff7e613eba3c5 <|
  consChunk 288 0x80000000000004124083b8708000000000000204899a543f7ffffffffffffac00d1099ad <|
  consChunk 288 0x7ffffffffffffe9a2b3e8aa97ffffffffffffd140be6ce94800000000000005b45e45587 <|
  consChunk 288 0x7ffffffffffffe33ed7327f57ffffffffffffe67c2b4e6788000000000000205e2b682c9 <|
  consChunk 288 0x80000000000001a5cea4ae778000000000000047aedd58d38000000000000275a1a2aa3f <|
  consChunk 288 0x8000000546f04fdfc234e60e800000037d10726b368b74bf7ffffffffffffdbdf96e72db <|
  consChunk 288 0x80000000afebd2fd2d46dfb980000000c78e1e8e8e9c11d580000001e7ee55b72ecc5b92 <|
  consChunk 288 0x8000000007e05a945d6f442e80000000308aede7e2539e38800000006327ea48a3150cba <|
  consChunk 288 0x8000000009a297007b6b74f080000000158576b6a610abd5800000002b5a4e97ddb102f5 <|
  consChunk 288 0x8000000003662ac08e7e201980000000090eeb0fef595489800000000352eb53ae5f6d44 <|
  consChunk 288 0x80000000041fd3c3bdd696ce80000000003a4889aa97d0c4800000000549705ba76f5a29 <|
  consChunk 288 0x80000000027db081a55786ef8000000001a221eb17c21fcf800000000096f0318be5b447 <|
  consChunk 288 0x800000000036606496788afd8000000002777cf52fe5cb5780000000003998594f98dbe4 <|
  consChunk 288 0x8000000000000095e599b26080000000002c93c834ee168c8000000000e0f1c8cd2a993e <|
  0x800000000010bbd8a825e2bc800000000010d54f973859a5800000000000000074a6a80e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7309` pass. -/
theorem node7309_first : firstCheck 7309 node7309 = true := by
  cega

/-- The fields `13` to `24` of the node `7309` pass. -/
theorem node7309_second : fieldsCheck 13 12 7309 node7309 = true := by
  cega

/-- The stored value of the node `7310`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7310 : ℕ :=
  consChunk 288 0x7fffffffffffe79470fcda7c7fffffffffffb98925a2041c80000000000044510d099548 <|
  consChunk 288 0x7ffffffffffff0ddcbd8527a800000000000135fe2b21d288000000000000c062231a05c <|
  consChunk 288 0x800000000000092e7de4b8ab7ffffffffffffbfeea91238e800000000000044c62d718ca <|
  consChunk 288 0x800000000000003c81c39f5f80000000000001e81ae9a6c07ffffffffffff80e4decd84b <|
  consChunk 288 0x80000000000003fe3ea85bd680000000000001f41ce1c79c7ffffffffffffafc8f721f1f <|
  consChunk 288 0x7ffffffffffffea31f2fb5ff7ffffffffffffd2505462f9a800000000000006a5ec07c6d <|
  consChunk 288 0x7ffffffffffffe3e7789381f7ffffffffffffe8c54f27c7980000000000001ff0da5851d <|
  consChunk 288 0x80000000000001a1be24303e800000000000002f8fff392880000000000002643ceadd61 <|
  consChunk 288 0x800000053e1af80e502eb751800000037a1542f35c56e9847ffffffffffffdc8aaec2aff <|
  consChunk 288 0x80000000aefcece3d36f74d280000000c72d5d3e381930f780000001e7a7ce21b46b96dc <|
  consChunk 288 0x8000000007d04c24196c1d418000000030622ab8179a46b180000000633a22fee59c271a <|
  consChunk 288 0x8000000009941fc7b0116b9e80000000159a30a449dd84b1800000002b1fa7aeef084c0d <|
  consChunk 288 0x800000000363df55c02e78348000000008ffcfd03f26f15980000000034b9558d1169893 <|
  consChunk 288 0x80000000041e5626be05bbfb8000000000396ab1a523ecb6800000000551a546e5269dd4 <|
  consChunk 288 0x8000000002759f42c1eef0818000000001a25cea83227948800000000094cb4ff554761e <|
  consChunk 288 0x800000000034fec0494be9e280000000027b0cad7080a5e4800000000038222e48ea4db8 <|
  consChunk 288 0x8000000000000092123a6cff80000000002c673cd63cf0c88000000000e0952da027c914 <|
  0x800000000010a88b39584346800000000010c20e9205adc2800000000000000072ad7ef6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7310` pass. -/
theorem node7310_first : firstCheck 7310 node7310 = true := by
  cega

/-- The fields `13` to `24` of the node `7310` pass. -/
theorem node7310_second : fieldsCheck 13 12 7310 node7310 = true := by
  cega

/-- The stored value of the node `7311`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7311 : ℕ :=
  consChunk 288 0x7fffffffffffe8551dcd32f47fffffffffffbbacaf250a0e80000000000042ccb1498fdb <|
  consChunk 288 0x7ffffffffffff13e7b9666d080000000000012acdb1335708000000000000b8b73486b16 <|
  consChunk 288 0x80000000000008cd41e416827ffffffffffffc2e3f241b45800000000000041f49d91806 <|
  consChunk 288 0x800000000000004d8e1f47d980000000000001d8bebaf1d87ffffffffffff83585eb0355 <|
  consChunk 288 0x80000000000003ea4a1b3da680000000000001e49884325f7ffffffffffffb36fde4c3ce <|
  consChunk 288 0x7ffffffffffffeace09968047ffffffffffffd34ffa8c15f80000000000000789e939e05 <|
  consChunk 288 0x7ffffffffffffe498afd588d7ffffffffffffeaf29f6f9a480000000000001f87f10114f <|
  consChunk 288 0x800000000000019e64df27eb80000000000000189ec76d698000000000000252ced3dcb3 <|
  consChunk 288 0x800000053546f938f0a09575800000037724f6a73f1b65227ffffffffffffdd418c38501 <|
  consChunk 288 0x80000000ae0bffc0c8c7caf080000000c6c9dd08e4a5a3cf80000001e757449637d45106 <|
  consChunk 288 0x8000000007c04e75323b37eb8000000030398b5a42cca55d80000000634a27c61dde82d2 <|
  consChunk 288 0x80000000098614d89525a0588000000015ae7bcd002f6fed800000002ae3be9a10b296a0 <|
  consChunk 288 0x8000000003618f568a1337e58000000008f025a0955cf70f8000000003443f6098d4139b <|
  consChunk 288 0x80000000041d035a87a03032800000000038927633ac94f7800000000559a37c01f424c5 <|
  consChunk 288 0x80000000026d65e392249be38000000001a2975301c4c17c800000000092b66485855558 <|
  consChunk 288 0x800000000033a90e14fab70480000000027e75f64f2c261d800000000036abea8aa35520 <|
  consChunk 288 0x800000000000008e5a87e0c280000000002c2b85e4dfc4cb8000000000e0637b9c329c7a <|
  0x80000000001094f8f7dfc937800000000010ae85cb2975a9800000000000000070ba2b6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7311` pass. -/
theorem node7311_first : firstCheck 7311 node7311 = true := by
  cega

/-- The fields `13` to `24` of the node `7311` pass. -/
theorem node7311_second : fieldsCheck 13 12 7311 node7311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
