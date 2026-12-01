/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0086
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `784` to `791` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `784` to `791`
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

* `node0784` to `node0791`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0784_first`, `_second` to `node0791_first`, `_second`: the two tests of a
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

/-- The stored value of the node `784`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0784 : ℕ :=
  consChunk 288 0x80000000000005643ac76c418000000000002427d0f0d3af7fffffffffffef9c8744659a <|
  consChunk 288 0x80000000000002b00d584d097ffffffffffff5c0dd6869d27ffffffffffffb82b3d598f0 <|
  consChunk 288 0x7ffffffffffffb6dd08326b3800000000000031450abbb597ffffffffffffd9c6bc94394 <|
  consChunk 288 0x80000000000001e595432adc7ffffffffffffec31b4f970e80000000000000ce011a34f6 <|
  consChunk 288 0x8000000000000058a5c654c67ffffffffffffefb3db675ef80000000000002436463c9ab <|
  consChunk 288 0x7fffffffffffff4e6f43993f8000000000000131777791218000000000000049fd6cb9dd <|
  consChunk 288 0x7fffffffffffffd379aeae07800000000000015a54b4749f7fffffffffffff476eaa9cd8 <|
  consChunk 288 0x7ffffffffffffe817b62f7ff7fffffffffffff612485e63f800000000000006025becd54 <|
  consChunk 288 0x80000000020423ccebeeab4580000000048136a47cf973a97fffffffffffffb6a8b1bb9a <|
  consChunk 288 0x800000000102f09577e072f480000000009c83c6191808328000000000107060085cd1f8 <|
  consChunk 288 0x800000000007e2993997bf3780000000001292a4826a0cd7800000000056e04021dae0a1 <|
  consChunk 288 0x800000000004a4dfa4a8d3f480000000003dea8b08fd335b80000000003f97bbef1cd149 <|
  consChunk 288 0x80000000000281ba3a20b3ba80000000000e8a6b76bbf4e0800000000034840e5d3348d2 <|
  consChunk 288 0x800000000007e40a4fa089c1800000000009330823b305a0800000000017966116d5384e <|
  consChunk 288 0x800000000008b2d19b0d5d8b80000000000d977a274d5e7680000000001e312cb94d9615 <|
  consChunk 288 0x80000000000b8159b1b225178000000000184ae0e14732ff80000000000a8a87364ef478 <|
  consChunk 288 0x800000000000031784034cc980000000000b08461539d6548000000000115019691a0322 <|
  0x800000000000d991e6ceb7d5800000000001055cbbc9f9dd8000000000000001550d397f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `784` pass. -/
theorem node0784_first : firstCheck 784 node0784 = true := by
  cega

/-- The fields `13` to `24` of the node `784` pass. -/
theorem node0784_second : fieldsCheck 13 12 784 node0784 = true := by
  cega

/-- The stored value of the node `785`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0785 : ℕ :=
  consChunk 288 0x8000000000000584d783f05180000000000024f817fbf73e7fffffffffffeed7291a858b <|
  consChunk 288 0x80000000000002c9cbbebacb7ffffffffffff59a83e0a9337ffffffffffffb3e51dff375 <|
  consChunk 288 0x7ffffffffffffb655b62932c800000000000032e6a5cf0427ffffffffffffd7acca6b701 <|
  consChunk 288 0x80000000000001e8772202a37ffffffffffffead8336309180000000000000dded44c2dd <|
  consChunk 288 0x8000000000000054dc9d84907ffffffffffffef58a4da22f8000000000000244e8bb5855 <|
  consChunk 288 0x7fffffffffffff4a3af8b4a7800000000000014665dbb54380000000000000455dfd3242 <|
  consChunk 288 0x7fffffffffffffd19c9907e18000000000000153a59b0bf57fffffffffffff4814e78da2 <|
  consChunk 288 0x7ffffffffffffe7a7ba148f87fffffffffffff6267ad522080000000000000553453e972 <|
  consChunk 288 0x80000000020a2c098066260a80000000048644603c062da47fffffffffffffb4c8e7af06 <|
  consChunk 288 0x8000000001045932c62edb06800000000099b18bea583bfa8000000000115baab59e9858 <|
  consChunk 288 0x80000000000833fc8d84fcb2800000000012201687f4d13d80000000005aa2d4c2cbad68 <|
  consChunk 288 0x800000000004bd773cf3378b80000000003f442852d28daa80000000003dba28efc09efb <|
  consChunk 288 0x8000000000028947dadc370a80000000000e2e9600d2b4a9800000000034e2bb5eb03ccb <|
  consChunk 288 0x80000000000757b9c6d6a239800000000008dfc7166cb7168000000000183406e7add12c <|
  consChunk 288 0x800000000007db43e1016e7f80000000000dab8e94b2c89c80000000001f2ddc03b3df62 <|
  consChunk 288 0x80000000000bcadae28e3daf800000000017ad1a14b6bf7480000000000adf410edd1fd2 <|
  consChunk 288 0x800000000000032d641fd13480000000000b60f0e3725c81800000000011e37158720fc4 <|
  0x800000000000da2012f2724280000000000109a7cf68195580000000000000015b542c57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `785` pass. -/
theorem node0785_first : firstCheck 785 node0785 = true := by
  cega

/-- The fields `13` to `24` of the node `785` pass. -/
theorem node0785_second : fieldsCheck 13 12 785 node0785 = true := by
  cega

/-- The stored value of the node `786`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0786 : ℕ :=
  consChunk 288 0x80000000000005a6d7f877f780000000000025cc7f3c92ee7fffffffffffee0b3b8d8e34 <|
  consChunk 288 0x80000000000002e52e8fdf477ffffffffffff573f7c96ce47ffffffffffffaf7f42401ce <|
  consChunk 288 0x7ffffffffffffb5cd5f88a7d8000000000000348f177295b7ffffffffffffd58c2ee98bb <|
  consChunk 288 0x80000000000001eaedefeb8f7ffffffffffffe97ff295fec80000000000000ef15729bdf <|
  consChunk 288 0x8000000000000050413a2bdd7ffffffffffffeefcfd624168000000000000246c07df9bd <|
  consChunk 288 0x7fffffffffffff46a77da3ec800000000000015b7cc849148000000000000040af680dc0 <|
  consChunk 288 0x7fffffffffffffd01959a02c800000000000014d15c5d5877fffffffffffff48daa3d4e3 <|
  consChunk 288 0x7ffffffffffffe74317fba6a7fffffffffffff6378bac11e80000000000000497415d78a <|
  consChunk 288 0x80000000021042aebb3835c280000000048b5646e4a76c4d7fffffffffffffb332c6687b <|
  consChunk 288 0x800000000105aa2fc46c67d2800000000096d8013267cd3c800000000012569430b9cc1e <|
  consChunk 288 0x8000000000088a0149a45a3c800000000011c742b229e53380000000005e7446585e0b93 <|
  consChunk 288 0x800000000004f0d138adb3e080000000004087b516fa945880000000003bce7b6abe82b7 <|
  consChunk 288 0x8000000000029098f588943580000000000de37d01f257af8000000000352f6b789b34e7 <|
  consChunk 288 0x800000000006d9a5a77f9cc48000000000088d6c8f2b1dfa800000000018c0a5f7c14579 <|
  consChunk 288 0x80000000000716ba6fbc8feb80000000000dbf65d4dbcd6180000000002020bfc80a05a0 <|
  consChunk 288 0x80000000000c1c87ad372919800000000016fa67b4ab0ab980000000000b2fa96a3fc809 <|
  consChunk 288 0x8000000000000343d22d6f9980000000000bb52cacd2c90980000000001269fc0c63e533 <|
  0x800000000000daad9657bc9a8000000000010dfe0a74d456800000000000000161a71561

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `786` pass. -/
theorem node0786_first : firstCheck 786 node0786 = true := by
  cega

/-- The fields `13` to `24` of the node `786` pass. -/
theorem node0786_second : fieldsCheck 13 12 786 node0786 = true := by
  cega

/-- The stored value of the node `787`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0787 : ℕ :=
  consChunk 288 0x80000000000005ca4d94ca8f80000000000026a5128403877fffffffffffed388ec305b6 <|
  consChunk 288 0x80000000000003024936c59a7ffffffffffff54d383b43e37ffffffffffffaaf90718e54 <|
  consChunk 288 0x7ffffffffffffb54352260a88000000000000363e5c4af907ffffffffffffd36543912c6 <|
  consChunk 288 0x80000000000001ecfaa51e7a7ffffffffffffe8297d3ee13800000000000010181b6c485 <|
  consChunk 288 0x800000000000004ad1c946597ffffffffffffeea0ea94d728000000000000248fb17ef6f <|
  consChunk 288 0x7fffffffffffff43b8549ccf8000000000000170b4f554b4800000000000003bf8237944 <|
  consChunk 288 0x7fffffffffffffcef1715f348000000000000146b67c4bf77fffffffffffff49c0259f5e <|
  consChunk 288 0x7ffffffffffffe6e9f83b2177fffffffffffff644cf7541f800000000000003ceb2d2eb8 <|
  consChunk 288 0x80000000021667673e3906a88000000004906b66cf75b68a7fffffffffffffb1e10b0393 <|
  consChunk 288 0x800000000106e2e7b741cf8b800000000093f780bdb32397800000000013613b31823e79 <|
  consChunk 288 0x800000000008e4a61bf2968280000000001189214f73ea5e8000000000625388f09783fa <|
  consChunk 288 0x8000000000053edff1d43b26800000000041b3b8da910147800000000039d610c4586ee1 <|
  consChunk 288 0x80000000000297a39c8ab79a80000000000daa891a3dd2e4800000000035698117c2be15 <|
  consChunk 288 0x8000000000066a32c01cfc778000000000083c9ac2e914e58000000000193b4ea3afa9cc <|
  consChunk 288 0x800000000006672e95ba414180000000000dd2f810874b5280000000002107e71a069ac7 <|
  consChunk 288 0x80000000000c76a5ec9b26c080000000001633ef35efdbc080000000000b7b189b5e1f0a <|
  consChunk 288 0x800000000000035ad0c554eb80000000000c04ea940b5419800000000012e206ab918bf6 <|
  0x800000000000db3a64796e12800000000001125f4d5b3af0800000000000000168055e6e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `787` pass. -/
theorem node0787_first : firstCheck 787 node0787 = true := by
  cega

/-- The fields `13` to `24` of the node `787` pass. -/
theorem node0787_second : fieldsCheck 13 12 787 node0787 = true := by
  cega

/-- The stored value of the node `788`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0788 : ℕ :=
  consChunk 288 0x80000000000005ef4673ff2a8000000000002781d9a27f3d7fffffffffffec5ef5e6f53c <|
  consChunk 288 0x80000000000003212c947aa97ffffffffffff526475e48cc7ffffffffffffa6520064fb5 <|
  consChunk 288 0x7ffffffffffffb4b6f70bc66800000000000037f45f4ff4a7ffffffffffffd13892ee8df <|
  consChunk 288 0x80000000000001ee9d9750e17ffffffffffffe6d57c57fe680000000000001153791feff <|
  consChunk 288 0x80000000000000448e82b0147ffffffffffffee44704f32d800000000000024ba71218ed <|
  consChunk 288 0x7fffffffffffff41712efaef80000000000001860647a14b80000000000000373fa802b8 <|
  consChunk 288 0x7fffffffffffffce253e469d800000000000014098a8eab07fffffffffffff4ac5950709 <|
  consChunk 288 0x7ffffffffffffe69c7593a5a7fffffffffffff64d90a6f0f800000000000002fa1494b3d <|
  consChunk 288 0x80000000021c9948caa48b9d800000000495839bf79803d87fffffffffffffb0cded4e44 <|
  consChunk 288 0x8000000001080261b5c1b72f80000000009110abb75bfaca8000000000147bce718e777d <|
  consChunk 288 0x80000000000943e26de86b2380000000001166a8a595ba138000000000663fb1a3f558cf <|
  consChunk 288 0x800000000005a772d638c9e5800000000042c6e7299e9cc0800000000037d23c60fc533e <|
  consChunk 288 0x8000000000029e5ddd17464380000000000d850bb0213d428000000000359064cd478404 <|
  consChunk 288 0x80000000000609b1656e73fb800000000007edf7154f996c800000000019a33c5cb00d2d <|
  consChunk 288 0x800000000005ce6f5522e02d80000000000de63d3a4cd7c0800000000021e1610a9cfd33 <|
  consChunk 288 0x80000000000cd95ff28472e28000000000155b0b0650cf4d80000000000bc0f1428b295c <|
  consChunk 288 0x80000000000003726283093f80000000000c5033e988ad1480000000001349fd9c6786d4 <|
  0x800000000000dbc66f82087c80000000000116cb64957e3e80000000000000016e6e69b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `788` pass. -/
theorem node0788_first : firstCheck 788 node0788 = true := by
  cega

/-- The fields `13` to `24` of the node `788` pass. -/
theorem node0788_second : fieldsCheck 13 12 788 node0788 = true := by
  cega

/-- The stored value of the node `789`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0789 : ℕ :=
  consChunk 288 0x8000000000000615cd336f8b8000000000002862d82cb5637fffffffffffeb7e47548859 <|
  consChunk 288 0x8000000000000341e6d9a0da7ffffffffffff4ff2a8c967e7ffffffffffffa189fc07bc3 <|
  consChunk 288 0x7ffffffffffffb427d3ee88f800000000000039b0f99153c7ffffffffffffcf06db00857 <|
  consChunk 288 0x80000000000001efd676a4897ffffffffffffe584b81f954800000000000012a39cd0336 <|
  consChunk 288 0x800000000000003d79c5cae77ffffffffffffede7908f06c800000000000024ed1fb9739 <|
  consChunk 288 0x7fffffffffffff3fd5e71eb8800000000000019b67d1b39d80000000000000328e75a477 <|
  consChunk 288 0x7fffffffffffffcdb3e9e87c800000000000013accbe02217fffffffffffff4beafb249f <|
  consChunk 288 0x7ffffffffffffe65a9c742a57fffffffffffff651106c49e80000000000000219fa76730 <|
  consChunk 288 0x800000000222d6efa19f4a2280000000049a9f69e02ec1087fffffffffffffaff3262d03 <|
  consChunk 288 0x800000000109075ffbdd784280000000008e24595f2f3fd3800000000015a68ed940bc96 <|
  consChunk 288 0x800000000009a7a67ce8da7380000000001160c77f7af88f80000000006a37f13f253480 <|
  consChunk 288 0x8000000000062a3400bc9893800000000043c01c39ad0e0b800000000035c44f35e37c0a <|
  consChunk 288 0x800000000002a4bdc34955f780000000000d743ea637fb21800000000035a38846fc0675 <|
  consChunk 288 0x800000000005b85b463237ff800000000007a2286f2cc300800000000019f7d60ca11737 <|
  consChunk 288 0x8000000000054e1dc17fe48b80000000000df92d4d2a3c22800000000022ab420d70a58d <|
  consChunk 288 0x80000000000d44c23f615a7080000000001471474f68c18780000000000c00a1fb3743f5 <|
  consChunk 288 0x800000000000038a8a0486f280000000000c972a481bea1d800000000013a0720c96c577 <|
  0x800000000000dc51a7dbff608000000000011b41ff011d96800000000000000174e2316c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `789` pass. -/
theorem node0789_first : firstCheck 789 node0789 = true := by
  cega

/-- The fields `13` to `24` of the node `789` pass. -/
theorem node0789_second : fieldsCheck 13 12 789 node0789 = true := by
  cega

/-- The stored value of the node `790`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0790 : ℕ :=
  consChunk 288 0x800000000000063de9a9645780000000000029480e1040497fffffffffffea965bdd69e8 <|
  consChunk 288 0x8000000000000364840944f57ffffffffffff4d7e9bde87e7ffffffffffff9ca0f952129 <|
  consChunk 288 0x7ffffffffffffb39583bd63c80000000000003b73f5896ae7ffffffffffffccd10652818 <|
  consChunk 288 0x80000000000001f0a48d321c7ffffffffffffe43812bbca5800000000000014088cd843e <|
  consChunk 288 0x800000000000003597ed052b7ffffffffffffed8a4b6c5e8800000000000025288a66406 <|
  consChunk 288 0x7fffffffffffff3eea4320c480000000000001b0cffec578800000000000002dedf4f0f2 <|
  consChunk 288 0x7fffffffffffffcd9b7642b4800000000000013562c9fedf7fffffffffffff4d3042e6c2 <|
  consChunk 288 0x7ffffffffffffe624697b0dc7fffffffffffff64e8971ee88000000000000012f0fc5173 <|
  consChunk 288 0x8000000002291eb324faf6d780000000049fbfaebccdb7637fffffffffffffaf49e1d18d <|
  consChunk 288 0x800000000109f07f03ac60ea80000000008b337c628de041800000000016e1ccd06078d9 <|
  consChunk 288 0x80000000000a0fdcb7229aa0800000000011785fae6b0da580000000006e3b854cc12428 <|
  consChunk 288 0x800000000006c6a78c8a4b0e8000000000449e54211b53d2800000000033ada3ce640b7f <|
  consChunk 288 0x800000000002aab95aad146180000000000d794423ca608d800000000035a26adb56712b <|
  consChunk 288 0x80000000000576519b987b9b80000000000759d52931de6580000000001a38ac4059202d <|
  consChunk 288 0x800000000004e7a96b33387880000000000e0bc07c551e4d80000000002363ab1076bcc4 <|
  consChunk 288 0x80000000000db8b98695dbd7800000000013785dad97948c80000000000c39a6b3f5a3fc <|
  consChunk 288 0x80000000000003a349ea65c480000000000cda07986695cc800000000013e41f7f330ac0 <|
  0x800000000000dcdbfc0a76008000000000011fc2ae07105580000000000000017b5fada9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `790` pass. -/
theorem node0790_first : firstCheck 790 node0790 = true := by
  cega

/-- The fields `13` to `24` of the node `790` pass. -/
theorem node0790_second : fieldsCheck 13 12 790 node0790 = true := by
  cega

/-- The stored value of the node `791`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0791 : ℕ :=
  consChunk 288 0x8000000000000667a258eb028000000000002a3178da2b1e7fffffffffffe9a70d52cda1 <|
  consChunk 288 0x80000000000003890f0b1c947ffffffffffff4b08e57f37b7ffffffffffff9797165d17c <|
  consChunk 288 0x7ffffffffffffb2ffa7a5e5680000000000003d3d1556bbb7ffffffffffffca981d20c24 <|
  consChunk 288 0x80000000000001f1073696e27ffffffffffffe2f07d79d208000000000000158235345d4 <|
  consChunk 288 0x800000000000002ceee2cf3a7ffffffffffffed2c9f2f8988000000000000256d7a9d422 <|
  consChunk 288 0x7fffffffffffff3eb18925d780000000000001c634e148cc80000000000000296839b62c <|
  consChunk 288 0x7fffffffffffffcdd8e4cc6080000000000001306ab3e2b27fffffffffffff4e953b1ffe <|
  consChunk 288 0x7ffffffffffffe5f9c7558f07fffffffffffff64534594a38000000000000003a144dc21 <|
  consChunk 288 0x80000000022f6ee81e2924bf8000000004a4e5407d2a45727fffffffffffffaecaa06f82 <|
  consChunk 288 0x80000000010abc5d940348de8000000000883f03ec0cf36a8000000000182de0d89c4dcb <|
  consChunk 288 0x80000000000a7c6c174d203c800000000011ae41c2ef1acf80000000007249a27f994e56 <|
  consChunk 288 0x8000000000077c2cdb861079800000000045609efd9b339b8000000000318fabba2dd42c <|
  consChunk 288 0x800000000002b046ae31c7f780000000000d9525b0527ad68000000000358c9ee364853a <|
  consChunk 288 0x800000000005439c0a2c7f0080000000000715a0c405c6b380000000001a6575f33964f6 <|
  consChunk 288 0x8000000000049c4c803154d180000000000e1def4ad9666980000000002408d1a4f1a44c <|
  consChunk 288 0x80000000000e351128745ee180000000001272303bee1cb280000000000c6b89c72144aa <|
  consChunk 288 0x80000000000003bca4d81c3180000000000d191ddf3649d580000000001413f11ba8736e <|
  0x800000000000dd6558d40357800000000001244ce8e2702f8000000000000001820b4023

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `791` pass. -/
theorem node0791_first : firstCheck 791 node0791 = true := by
  cega

/-- The fields `13` to `24` of the node `791` pass. -/
theorem node0791_second : fieldsCheck 13 12 791 node0791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
