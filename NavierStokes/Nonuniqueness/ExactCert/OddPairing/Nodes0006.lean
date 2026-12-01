/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `48` to `55` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `48` to `55`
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

* `node0048` to `node0055`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0048_first`, `_second` to `node0055_first`, `_second`: the two tests of a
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

/-- The stored value of the node `48`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0048 : ℕ :=
  consChunk 288 0x800000000000000867bfc4be8000000000000008bc63ee1e7ffffffffffffff7fa192657 <|
  consChunk 288 0x8000000000000006d3cf21d67ffffffffffffff8d84c87fa7ffffffffffffff854f0fe7e <|
  consChunk 288 0x7ffffffffffffffa060fee468000000000000002162c71387ffffffffffffff9c2c2607c <|
  consChunk 288 0x80000000000000036d79cd5c7ffffffffffffffb8f70b20c80000000000000058612bdab <|
  consChunk 288 0x7ffffffffffffffcc2683b2f80000000000000049ae624cf8000000000000003dac90851 <|
  consChunk 288 0x7ffffffffffffffbb813a8dc7ffffffffffffffffef0a26b7ffffffffffffffc67d88c0e <|
  consChunk 288 0x8000000000000003c35fefa180000000000000027dec23f1800000000000000214fb91f0 <|
  consChunk 288 0x7fffffffffffffff89db47d88000000000000003294e53097fffffffffffffff609ab5ea <|
  consChunk 288 0x800000000063e3cd9a125029800000000054526a7c30a0b87ffffffffffffffd5904c3ea <|
  consChunk 288 0x800000000044523023995edf80000000004e544c5415626580000000005e6f463053f770 <|
  consChunk 288 0x800000000005ce9dde77b97d8000000000341a775d7a454080000000003e4fa417353e8d <|
  consChunk 288 0x80000000001aaeedb63784d38000000000290a9580833b0a80000000002fec755048af13 <|
  consChunk 288 0x80000000001ca3ba556fec77800000000014613644d1d16e80000000000fdc694689ae9d <|
  consChunk 288 0x80000000000097cc13909a7380000000001165439793932480000000000eb03beb943a7d <|
  consChunk 288 0x80000000000994d432b13105800000000005e0445a57a4f08000000000191a2adb34a8d9 <|
  consChunk 288 0x80000000000df5ef0eaec241800000000001c83e9f8ec50d800000000013314efbbee1f8 <|
  consChunk 288 0x800000000000000002fc561080000000000a140e6dfaa64280000000000193c698c4e804 <|
  0x80000000000014a27133173980000000000014e670eeb22480000000000000000072070f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `48` pass. -/
theorem node0048_first : firstCheck 48 node0048 = true := by
  cega

/-- The fields `13` to `24` of the node `48` pass. -/
theorem node0048_second : fieldsCheck 13 12 48 node0048 = true := by
  cega

/-- The stored value of the node `49`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0049 : ℕ :=
  consChunk 288 0x8000000000000008b8ea7f878000000000000009128c2f0b7ffffffffffffff7aa20c34e <|
  consChunk 288 0x80000000000000070ed402f97ffffffffffffff8978713b27ffffffffffffff80cf717c9 <|
  consChunk 288 0x7ffffffffffffff9d9192e8c80000000000000022690960c7ffffffffffffff98fd817d6 <|
  consChunk 288 0x8000000000000003822116d07ffffffffffffffb74ec2c248000000000000005abc85cba <|
  consChunk 288 0x7ffffffffffffffcb6d6081a8000000000000004bfad83e78000000000000003ec7ab724 <|
  consChunk 288 0x7ffffffffffffffba809bb387ffffffffffffffff59d70657ffffffffffffffc556f87ec <|
  consChunk 288 0x8000000000000003cf9b68d180000000000000027cb68ec1800000000000000220092c61 <|
  consChunk 288 0x7fffffffffffffff93c486b580000000000000032b072da57fffffffffffffff6a532497 <|
  consChunk 288 0x800000000067b2c58b10d8298000000000579b9a023c96137ffffffffffffffd5c2bd952 <|
  consChunk 288 0x8000000000467e2f8b64f01280000000005105eb33560d6d800000000061e244159719f9 <|
  consChunk 288 0x800000000005f04d4846229b800000000035672c6e6d1f6d8000000000401881d908d897 <|
  consChunk 288 0x80000000001aed68c888ab46800000000029a911cd4e363f800000000030e414a7817452 <|
  consChunk 288 0x80000000001d51ff5139fb2c80000000001462428f3e835d80000000001001dc491f8fed <|
  consChunk 288 0x800000000000a9dc446c48ff8000000000116c8ba399b22a80000000000e9d2aa310c4f2 <|
  consChunk 288 0x800000000009602a3d03ba19800000000005e5890990d503800000000018eee5b65204af <|
  consChunk 288 0x80000000000d91042a5452d8800000000001d5f4d3aad830800000000012f6b23389920b <|
  consChunk 288 0x8000000000000000031a57e1800000000009b39a3236ec0e800000000001a656f7c3b45c <|
  0x8000000000001508b7bd0673800000000000154e132b832e8000000000000000007460b9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `49` pass. -/
theorem node0049_first : firstCheck 49 node0049 = true := by
  cega

/-- The fields `13` to `24` of the node `49` pass. -/
theorem node0049_second : fieldsCheck 13 12 49 node0049 = true := by
  cega

/-- The stored value of the node `50`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0050 : ℕ :=
  consChunk 288 0x80000000000000090b51922880000000000000096a2a25767ffffffffffffff758b92fb8 <|
  consChunk 288 0x80000000000000074a2ba6ba7ffffffffffffff85622f45d7ffffffffffffff7c412b0ec <|
  consChunk 288 0x7ffffffffffffff9ac78d3bb800000000000000236e730e27ffffffffffffff95ceb4a4f <|
  consChunk 288 0x800000000000000396246a3e7ffffffffffffffb5b404cb78000000000000005d0d6fcde <|
  consChunk 288 0x7ffffffffffffffcac7f19688000000000000004e44e10a68000000000000003fd0103e1 <|
  consChunk 288 0x7ffffffffffffffb998f07ab7fffffffffffffffeb957cca7ffffffffffffffc43fb62e8 <|
  consChunk 288 0x8000000000000003da571767800000000000000279d1d82680000000000000022a8978f6 <|
  consChunk 288 0x7fffffffffffffff9e99b0ca80000000000000032ae0376b7fffffffffffffff751c394c <|
  consChunk 288 0x80000000006b913d9400a6ba80000000005af3bbc63fc1b27ffffffffffffffd6130a992 <|
  consChunk 288 0x800000000048aa220b4909f8800000000053bc5f736dbffd800000000065601e39a68bef <|
  consChunk 288 0x80000000000610d4d73462c1800000000036abff2e1a32f0800000000041dcd84e59e66a <|
  consChunk 288 0x80000000001b20c79b5c72aa80000000002a3a01695ad220800000000031d004e30c9cba <|
  consChunk 288 0x80000000001dfb82c2cebb0380000000001458edcf3d3d0e80000000001020d8a0beea40 <|
  consChunk 288 0x800000000000bdbd3bc0f5888000000000116b50d0ce505880000000000e825c38e75e1f <|
  consChunk 288 0x80000000000927e9a654daf0800000000005e80ba76bd12b800000000018b61f99bf9010 <|
  consChunk 288 0x80000000000d246758b34c1f800000000001e649b1c82af9800000000012b1353e45dd0e <|
  consChunk 288 0x80000000000000000338d0ab8000000000094e9362db7c25800000000001bba2c491ef37 <|
  0x80000000000015758210223080000000000015bc3846957c80000000000000000076ba1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `50` pass. -/
theorem node0050_first : firstCheck 50 node0050 = true := by
  cega

/-- The fields `13` to `24` of the node `50` pass. -/
theorem node0050_second : fieldsCheck 13 12 50 node0050 = true := by
  cega

/-- The stored value of the node `51`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0051 : ℕ :=
  consChunk 288 0x80000000000000095eecc7598000000000000009c337761f7ffffffffffffff705e72afa <|
  consChunk 288 0x800000000000000785c825ce7ffffffffffffff8142bf1ba7ffffffffffffff77a4db12d <|
  consChunk 288 0x7ffffffffffffff98040288a8000000000000002472a9deb7ffffffffffffff92a0b2da8 <|
  consChunk 288 0x8000000000000003a977c2457ffffffffffffffb427d81b38000000000000005f52c7685 <|
  consChunk 288 0x7ffffffffffffffca3713dec800000000000000508bd823b80000000000000040c4bdaaf <|
  consChunk 288 0x7ffffffffffffffb8cb36da67fffffffffffffffe0d5d30e7ffffffffffffffc338931b2 <|
  consChunk 288 0x8000000000000003e3861a2580000000000000027533a0a8800000000000000234748263 <|
  consChunk 288 0x7fffffffffffffffaa5912ad800000000000000328ce9a697fffffffffffffff80f77a68 <|
  consChunk 288 0x80000000006f7e4ec8ab646480000000005e5a1db0f143c57ffffffffffffffd681ac45f <|
  consChunk 288 0x80000000004ad4fdccc41d8e80000000005676a51a029343800000000068e7cd8a8eca37 <|
  consChunk 288 0x8000000000063016bffc7918800000000037e7f7b01c7caa8000000000439b93f1b0662c <|
  consChunk 288 0x80000000001b48a6db80094d80000000002abcaa8b6e7e7a800000000032af5b560ca160 <|
  consChunk 288 0x80000000001ea007ab6699fc800000000014451d48c2864f800000000010392db989a0a5 <|
  consChunk 288 0x800000000000d38590327ad9800000000011618f4b663f6880000000000e5fe1166db029 <|
  consChunk 288 0x800000000008ec9994cf2e93800000000005e7cd1f93f0b48000000000187018940965e0 <|
  consChunk 288 0x80000000000cb0d3a4511153800000000001f976526ef7cd8000000000126136b5564fd2 <|
  consChunk 288 0x80000000000000000357bea6800000000008e5c1094af8f3800000000001d3d1ffbe7adc <|
  0x80000000000015e827700ee48000000000001630377ea463800000000000000000791337

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `51` pass. -/
theorem node0051_first : firstCheck 51 node0051 = true := by
  cega

/-- The fields `13` to `24` of the node `51` pass. -/
theorem node0051_second : fieldsCheck 13 12 51 node0051 = true := by
  cega

/-- The stored value of the node `52`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0052 : ℕ :=
  consChunk 288 0x8000000000000009b3a62019800000000000000a1d9f544c7ffffffffffffff6b1bd65df <|
  consChunk 288 0x8000000000000007c19220b77ffffffffffffff7d1b855b57ffffffffffffff72fbdd609 <|
  consChunk 288 0x7ffffffffffffff9548787998000000000000002575273527ffffffffffffff8f74ef016 <|
  consChunk 288 0x8000000000000003bc0c71957ffffffffffffffb2ab8aa47800000000000000618b0c4a1 <|
  consChunk 288 0x7ffffffffffffffc9bbd1ffd80000000000000052cf2456780000000000000041a47b00e <|
  consChunk 288 0x7ffffffffffffffb8188233d7fffffffffffffffd5598a017ffffffffffffffc24268c9a <|
  consChunk 288 0x8000000000000003eb1bc45880000000000000026ed0349780000000000000023dc33cec <|
  consChunk 288 0x7fffffffffffffffb70154a8800000000000000324c7f3767fffffffffffffff8de7642d <|
  consChunk 288 0x80000000007378e0a88ec5e7800000000061cde38cc54f397ffffffffffffffd70f100d0 <|
  consChunk 288 0x80000000004cfdae3d40cf9a800000000059339de0abb41280000000006c78210fc810c2 <|
  consChunk 288 0x8000000000064df9f3b512728000000000391a338ebdc0f480000000004553a7dae72e50 <|
  consChunk 288 0x80000000001b64dbaf17fa0280000000002b308bc287e5638000000000338157eb9bdf9e <|
  consChunk 288 0x80000000001f3f55cffa435a80000000001426f97f8d02808000000000104ac314d38824 <|
  consChunk 288 0x800000000000eb6e354d26798000000000114f50c746c6f380000000000e360ad770be83 <|
  consChunk 288 0x800000000008aefeda46ec8d800000000005e4d206fc84f18000000000181d427e9e0eb9 <|
  consChunk 288 0x80000000000c3722cdd9a4948000000000020fcfcb16cb9a800000000012072c31923473 <|
  consChunk 288 0x8000000000000000037720098000000000087a021d15d0c8800000000001ef16819016a2 <|
  0x800000000000165ebd25067980000000000016a826169b6c8000000000000000007b6c0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `52` pass. -/
theorem node0052_first : firstCheck 52 node0052 = true := by
  cega

/-- The fields `13` to `24` of the node `52` pass. -/
theorem node0052_second : fieldsCheck 13 12 52 node0052 = true := by
  cega

/-- The stored value of the node `53`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0053 : ℕ :=
  consChunk 288 0x800000000000000a095c1b0c800000000000000a7940ce827ffffffffffffff65c5a5635 <|
  consChunk 288 0x8000000000000007fd6a935b7ffffffffffffff78ee700ec7ffffffffffffff6e482a519 <|
  consChunk 288 0x7ffffffffffffff9296cd18a8000000000000002675415a27ffffffffffffff8c4d4174c <|
  consChunk 288 0x8000000000000003cdd1d78d7ffffffffffffffb1409fb5b80000000000000063b476368 <|
  consChunk 288 0x7ffffffffffffffc957573a6800000000000000550e38a7e800000000000000426de769e <|
  consChunk 288 0x7ffffffffffffffb781f11a87fffffffffffffffc91a34f17ffffffffffffffc15e12a45 <|
  consChunk 288 0x8000000000000003f10bf98a8000000000000002669b1e758000000000000002466f9347 <|
  consChunk 288 0x7fffffffffffffffc491570780000000000000031ec2ae407fffffffffffffff9bef1c19 <|
  consChunk 288 0x8000000000777f8892e2758d8000000000654de6e497e9447ffffffffffffffd7bb932b0 <|
  consChunk 288 0x80000000004f230851bd721180000000005bf1ff68d445cd8000000000700fa202325681 <|
  consChunk 288 0x8000000000066a699e84e2e780000000003a41e2ece4872d800000000047040653b40530 <|
  consChunk 288 0x80000000001b75748508719f80000000002b955d1940351b800000000034456481e70ffa <|
  consChunk 288 0x80000000001fd939eda5ea8d800000000013feee729894828000000000105599de05deb9 <|
  consChunk 288 0x80000000000105cef90289c780000000001134aecb7a6f4d80000000000e056b80798af7 <|
  consChunk 288 0x80000000000870199b6adbcd800000000005df22666c8ea4800000000017be4313a0ea22 <|
  consChunk 288 0x80000000000bb84cbd64fa4d80000000000229c46ba481c9800000000011a3a3777c0478 <|
  consChunk 288 0x80000000000000000396f3098000000000080c4c20ac272d8000000000020daa4c22f441 <|
  0x80000000000016d688e05911800000000000172149ba33ff8000000000000000007dc499

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `53` pass. -/
theorem node0053_first : firstCheck 53 node0053 = true := by
  cega

/-- The fields `13` to `24` of the node `53` pass. -/
theorem node0053_second : fieldsCheck 13 12 53 node0053 = true := by
  cega

/-- The stored value of the node `54`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0054 : ℕ :=
  consChunk 288 0x800000000000000a5fe6bbea800000000000000ad5f401777ffffffffffffff605e33b84 <|
  consChunk 288 0x8000000000000008392e816a7ffffffffffffff74bdb6ef07ffffffffffffff698c10663 <|
  consChunk 288 0x7ffffffffffffff8ff1082f080000000000000027723d6107ffffffffffffff892bb52f3 <|
  consChunk 288 0x8000000000000003deb6a0cf7ffffffffffffffafe8afebb80000000000000065cd1d6e1 <|
  consChunk 288 0x7ffffffffffffffc90ad7e80800000000000000574892f3d800000000000000431f9527d <|
  consChunk 288 0x7ffffffffffffffb7089ccb57fffffffffffffffbc10cb5a7ffffffffffffffc08c65384 <|
  consChunk 288 0x8000000000000003f54ba32080000000000000025c882c7f80000000000000024e744822 <|
  consChunk 288 0x7fffffffffffffffd307c9f6800000000000000316b680cf7fffffffffffffffab11c66a <|
  consChunk 288 0x80000000007b90754f79efc2800000000068d8a16ecaa7e77ffffffffffffffd8877c672 <|
  consChunk 288 0x80000000005143c1c049e8e580000000005eb047fc768056800000000073ac82456c29c0 <|
  consChunk 288 0x8000000000068553b629cb6280000000003b5e4140463d4b800000000048ab98868397da <|
  consChunk 288 0x80000000001b7aae941e3c2e80000000002beb05df97a177800000000034fb0bad0e7b70 <|
  consChunk 288 0x8000000000206d859bac9c5f800000000013cd9e6d7d355780000000001059c9c817dee8 <|
  consChunk 288 0x800000000001231355808ed480000000001111d342e272cd80000000000dcec77f15f3f5 <|
  consChunk 288 0x8000000000083115fe320fc2800000000005d6c944e2d57f80000000001753ed23790480 <|
  consChunk 288 0x80000000000b3561b6bf17c480000000000247d1f6d413a9800000000011374096d085b6 <|
  consChunk 288 0x800000000000000003b735dc8000000000079da5302ac89e8000000000022fca8711d7de <|
  0x800000000000174ca609b2b08000000000001798bdcb668c800000000000000000801ce0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `54` pass. -/
theorem node0054_first : firstCheck 54 node0054 = true := by
  cega

/-- The fields `13` to `24` of the node `54` pass. -/
theorem node0054_second : fieldsCheck 13 12 54 node0054 = true := by
  cega

/-- The stored value of the node `55`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0055 : ℕ :=
  consChunk 288 0x800000000000000ab71e54c6800000000000000b33912b3e7ffffffffffffff5ae7d4f9f <|
  consChunk 288 0x800000000000000874bbc0387ffffffffffffff708b875127ffffffffffffff64c9d661b <|
  consChunk 288 0x7ffffffffffffff8d591ff9b800000000000000286b661537ffffffffffffff861246532 <|
  consChunk 288 0x8000000000000003eeaa53837ffffffffffffffaea5413cc80000000000000067d32d78f <|
  consChunk 288 0x7ffffffffffffffc8d77441d800000000000000597db881280000000000000043b82b2f5 <|
  consChunk 288 0x7ffffffffffffffb6ad85a0f7fffffffffffffffae36d9a57ffffffffffffffbfce24cf0 <|
  consChunk 288 0x8000000000000003f7d127eb8000000000000002508cb5a0800000000000000255ccb178 <|
  consChunk 288 0x7fffffffffffffffe26294be80000000000000030c9ced777fffffffffffffffbb519ebc <|
  consChunk 288 0x80000000007fa9a91d08a10280000000006c6c5f5e399a627ffffffffffffffd972f5806 <|
  consChunk 288 0x8000000000535e8f4b5007118000000000616ce6f7c09e4b8000000000774cd1e5ded5e5 <|
  consChunk 288 0x8000000000069ea9723615df80000000003c6ea03df481bf80000000004a49538cc1661d <|
  consChunk 288 0x80000000001b74e9d6e736d080000000002c3195b0aa9b3e800000000035a1f9e0e3a3f0 <|
  consChunk 288 0x800000000020fc0f05dd91c480000000001393cf66f16be2800000000010577cc30edfb8 <|
  consChunk 288 0x80000000000143ab6c7bbda1800000000010e6f7b1ca3f5880000000000d930125d6573e <|
  consChunk 288 0x800000000007f3348d30b119800000000005cbd437999c67800000000016df33f099477c <|
  consChunk 288 0x80000000000aaf8093e648948000000000026a779a08fc8b800000000010c2b991ff61a9 <|
  consChunk 288 0x800000000000000003d7e6b88000000000072f1aa755201f80000000000255b07d42d746 <|
  0x80000000000017be968d1ce9800000000000180c04309bc88000000000000000008274e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `55` pass. -/
theorem node0055_first : firstCheck 55 node0055 = true := by
  cega

/-- The fields `13` to `24` of the node `55` pass. -/
theorem node0055_second : fieldsCheck 13 12 55 node0055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
