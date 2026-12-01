/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0927
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7512` to `7519` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7512` to `7519`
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

* `node7512` to `node7519`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7512_first`, `_second` to `node7519_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7512`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7512 : ℕ :=
  consChunk 288 0x7ffffffffffffa7e96e5f3b77ffffffffffff99a75c07a7280000000000005cce0eaac90 <|
  consChunk 288 0x7ffffffffffffdefc44cf9fe8000000000000278bdfc096b80000000000003b8fea5f06d <|
  consChunk 288 0x800000000000018b8c2747527fffffffffffff51d2b15d5880000000000001e05b07ace3 <|
  consChunk 288 0x7fffffffffffffa2826714ad80000000000000a0d21ed2817fffffffffffff0f3f61dcb2 <|
  consChunk 288 0x80000000000000ab2d8fb4248000000000000076671c481b7fffffffffffff5919243f52 <|
  consChunk 288 0x80000000000000352d89d56f7fffffffffffff923c54014f7ffffffffffffffd39bb97a2 <|
  consChunk 288 0x8000000000000023036c811e7fffffffffffffd2056380b5800000000000004ab94f0ad7 <|
  consChunk 288 0x80000000000000521033761180000000000000110924ede0800000000000005dbe1985bf <|
  consChunk 288 0x80000004a84344563041325c8000000575dcb5112ac537dd800000000000000e4bb0e17a <|
  consChunk 288 0x80000000acb02ce343b4d08a800000014e03661e81f9493480000002e9d9fa293054e166 <|
  consChunk 288 0x8000000009247f60c5aa92de8000000052c4f5bcf986943680000000797e906bf0a7af71 <|
  consChunk 288 0x800000000d89bcff30e0a80d800000001a24fad6986edbd1800000003574614e9ac65488 <|
  consChunk 288 0x800000000576dcaa2bb7a1e48000000009a631ecdaa49c21800000000439b2cd90683511 <|
  consChunk 288 0x8000000004d9a4ce556d953b80000000001b8e89236357cc8000000008805a8b88e89d54 <|
  consChunk 288 0x8000000001ecf175c32d39738000000001f6e70b85b0bb7a800000000111f83cb9e889f6 <|
  consChunk 288 0x800000000028f5675a0af10080000000036c3a49859b54058000000000583ac353d9570a <|
  consChunk 288 0x8000000000000002416d627d80000000001336ffce4a0e7a8000000001fee2fc0b71f6b5 <|
  0x800000000008f3b7c9af195a800000000008f25f5470f6e980000000000000000a782fa3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7512` pass. -/
theorem node7512_first : firstCheck 7512 node7512 = true := by
  cega

/-- The fields `13` to `24` of the node `7512` pass. -/
theorem node7512_second : fieldsCheck 13 12 7512 node7512 = true := by
  cega

/-- The stored value of the node `7513`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7513 : ℕ :=
  consChunk 288 0x7ffffffffffffa92597f5fda7ffffffffffff9b4c7653b3380000000000005b1b95c3087 <|
  consChunk 288 0x7ffffffffffffdf81a88a363800000000000027085220b1380000000000003ad45322b52 <|
  consChunk 288 0x8000000000000186fade8d847fffffffffffff544559fc1780000000000001d909920c03 <|
  consChunk 288 0x7fffffffffffffa469567b61800000000000009e122c79f87fffffffffffff11aba03793 <|
  consChunk 288 0x80000000000000a913699c6f8000000000000074ccc146e17fffffffffffff5c531bafb2 <|
  consChunk 288 0x80000000000000355fc775d27fffffffffffff92fba0f6347ffffffffffffffd6f1a7794 <|
  consChunk 288 0x8000000000000022c5db5afb7fffffffffffffd2b0cf787c800000000000004970278b81 <|
  consChunk 288 0x800000000000005133de952880000000000000119f11d420800000000000005b815d6d18 <|
  consChunk 288 0x80000004accfa30a2e29316b800000057a4a6c187f4296cc800000000000000de6a73018 <|
  consChunk 288 0x80000000adcb94c289e36a1f80000001503972a9e948348980000002eda0d50a35298eef <|
  consChunk 288 0x80000000092f68a6f4e8ae5280000000530ff297f51af5a78000000079f647816ca7b32b <|
  consChunk 288 0x800000000d9800c1b66f0001800000001a5b80755b0755688000000035d4781e479d9b01 <|
  consChunk 288 0x80000000057f34f9904ad9818000000009a7945940960b3080000000043b184dfce957d0 <|
  consChunk 288 0x8000000004e61f3f31f9da9f80000000001c1a9cc49220bf80000000088e5fc11be05ece <|
  consChunk 288 0x8000000001ef664f57537b288000000001f71c27bfc94a808000000001162f19b8511f4e <|
  consChunk 288 0x8000000000299e6ba6bd51f280000000036a3ff348ca9412800000000059215433dd7276 <|
  consChunk 288 0x800000000000000236e4d89380000000001387093c8b4f7080000000020403387a837677 <|
  0x800000000008ee8fb8481f2f800000000008ed3b66bdeff180000000000000000a5aa023

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7513` pass. -/
theorem node7513_first : firstCheck 7513 node7513 = true := by
  cega

/-- The fields `13` to `24` of the node `7513` pass. -/
theorem node7513_second : fieldsCheck 13 12 7513 node7513 = true := by
  cega

/-- The stored value of the node `7514`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7514 : ℕ :=
  consChunk 288 0x7ffffffffffffaa6115593f67ffffffffffff9cef60898398000000000000596c6472025 <|
  consChunk 288 0x7ffffffffffffe006575937480000000000002684f1b669b80000000000003a189796d1e <|
  consChunk 288 0x8000000000000182641668e77fffffffffffff56b798909b80000000000001d1bd292660 <|
  consChunk 288 0x7fffffffffffffa64a9c6459800000000000009b5ba4ea897fffffffffffff1418387f48 <|
  consChunk 288 0x80000000000000a6f220acac800000000000007333d2a9377fffffffffffff5f8975f7d3 <|
  consChunk 288 0x80000000000000358ecad9787fffffffffffff93bfd4ee607ffffffffffffffda0c61422 <|
  consChunk 288 0x800000000000002282896bde7fffffffffffffd352a43245800000000000004829e31518 <|
  consChunk 288 0x80000000000000504d8d87f2800000000000001232151cbf80000000000000594b315457 <|
  consChunk 288 0x80000004b15ae9315b02cf1a800000057eb136c4a21c5ca0800000000000000d7b9fbd18 <|
  consChunk 288 0x80000000aee8ff35fd0048ed800000015271f2fe7a69627380000002f169598e40f8c0b2 <|
  consChunk 288 0x80000000093a42a9a3ce708080000000535a8ace28b8426b800000007a6ef213b8a16475 <|
  consChunk 288 0x800000000da6af1603e16246800000001a92960b63c08d658000000036346678fe1fea5c <|
  consChunk 288 0x80000000058797b0bab48af08000000009a8d3ac43761e3380000000043c9821dbef21c6 <|
  consChunk 288 0x8000000004f2af99161f2f2680000000001cac4405fc4d7280000000089c18887c79ab87 <|
  consChunk 288 0x8000000001f206a5532ec1298000000001f753f972bf358c80000000011a781207b3d57f <|
  consChunk 288 0x80000000002a4f2c5a7f30138000000003684221ba95239f800000000059fe47401f6be3 <|
  consChunk 288 0x80000000000000022c8db65c800000000013d27f567685b8800000000208fe21d4723907 <|
  0x800000000008e95e1690437b800000000008e80dddf9ba9880000000000000000a3d53c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7514` pass. -/
theorem node7514_first : firstCheck 7514 node7514 = true := by
  cega

/-- The fields `13` to `24` of the node `7514` pass. -/
theorem node7514_second : fieldsCheck 13 12 7514 node7514 = true := by
  cega

/-- The stored value of the node `7515`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7515 : ℕ :=
  consChunk 288 0x7ffffffffffffab9bdd9abef7ffffffffffff9e9013fcb00800000000000057c07c02b10 <|
  consChunk 288 0x7ffffffffffffe08a4fbc17b80000000000002601c0b36018000000000000395cbdd60d0 <|
  consChunk 288 0x800000000000017dc8065c737fffffffffffff592952848b80000000000001ca760f0ef6 <|
  consChunk 288 0x7fffffffffffffa8262a523a8000000000000098ae6d82527fffffffffffff16854458a1 <|
  consChunk 288 0x80000000000000a4c9fd75ff80000000000000719c51d9367fffffffffffff62bbec3d3f <|
  consChunk 288 0x8000000000000035ba5700197fffffffffffff9488fdf8da7ffffffffffffffdcec55d72 <|
  consChunk 288 0x8000000000000022398145ca7fffffffffffffd3eb38f63b8000000000000046e67ddddb <|
  consChunk 288 0x800000000000004f5d99d38a8000000000000012c1e21b7680000000000000571bdfad3e <|
  consChunk 288 0x80000004b5e516df02322a1980000005831122e6ef2e63af800000000000000d0ade616d <|
  consChunk 288 0x80000000b00873ad3afe36568000000154acef15486bd70480000002f5338fd9e55edbc7 <|
  consChunk 288 0x8000000009450dfea5d5e6ca8000000053a4c6a184c1204a800000007ae899b863a4d982 <|
  consChunk 288 0x800000000db5c97fce8faae0800000001aca3b8ab7e8cc878000000036942c2b61284df7 <|
  consChunk 288 0x800000000590049632d3fc5f8000000009a9f44ffa02e83880000000043e33bfa875a705 <|
  consChunk 288 0x8000000004ff54d69a2b389d80000000001d43652f891c848000000008a984b90fdf34bd <|
  consChunk 288 0x8000000001f4d255e99ae70f8000000001f78ec7a2de5c9680000000011ed2e29ce1aed2 <|
  consChunk 288 0x80000000002b07e979d50879800000000366438a5594e53180000000005ad0acda279452 <|
  consChunk 288 0x800000000000000222671312800000000014197246b8176080000000020dd2f5c68e69e0 <|
  0x800000000008e42358b4412b800000000008e2d72e83b6f080000000000000000a2049de

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7515` pass. -/
theorem node7515_first : firstCheck 7515 node7515 = true := by
  cega

/-- The fields `13` to `24` of the node `7515` pass. -/
theorem node7515_second : fieldsCheck 13 12 7515 node7515 = true := by
  cega

/-- The stored value of the node `7516`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7516 : ℕ :=
  consChunk 288 0x7ffffffffffffacd5e80fc737ffffffffffffa02e8a278af80000000000005617dda975d <|
  consChunk 288 0x7ffffffffffffe10d90ac40b8000000000000257ec0ebcc9800000000000038a0cbb1ffc <|
  consChunk 288 0x800000000000017926de25777fffffffffffff5b9a70210480000000000001c3347da060 <|
  consChunk 288 0x7fffffffffffffa9fbf7fdb380000000000000960a63905e7fffffffffffff18f2e47277 <|
  consChunk 288 0x80000000000000a29b445a9880000000000000700642f4637fffffffffffff65ea3f967f <|
  consChunk 288 0x8000000000000035e22bee8d7fffffffffffff95572971307ffffffffffffffdf91be7f7 <|
  consChunk 288 0x8000000000000021ead48dba7fffffffffffffd47ae9ef0d8000000000000045a5f72016 <|
  consChunk 288 0x800000000000004e646105e180000000000000134e32bc218000000000000054f3ae8587 <|
  consChunk 288 0x80000004ba6e1132cef1954b80000005876a25f71d5a9c35800000000000000c94a607f7 <|
  consChunk 288 0x80000000b129f0c4392b1b588000000156ea6144351de8c980000002f8ff69cd9be92331 <|
  consChunk 288 0x80000000094fcab26654d1b68000000053eea9a0c51977f3800000007b6341408d93d6a3 <|
  consChunk 288 0x800000000dc550436516ec0d800000001b026ecdf7b3aaf58000000036f3c5a5334d14bf <|
  consChunk 288 0x8000000005987b62811667e28000000009aaf9d2e2cc554580000000043fec273bea73cc <|
  consChunk 288 0x80000000050c0d9a58e4d18680000000001ddfe83c9359058000000008b6a39f6e9e1d50 <|
  consChunk 288 0x8000000001f7c90915a282478000000001f7ccd0b02b9fd78000000001233f183c3a4e43 <|
  consChunk 288 0x80000000002bc8d63ae0d584800000000364469dac530e8280000000005b97a1caba6eb7 <|
  consChunk 288 0x800000000000000218700a9e8000000000145bff16026f3e80000000021280fb787e0575 <|
  0x800000000008dedfeb0dd02f800000000008dd97c4e6e80780000000000000000a0381c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7516` pass. -/
theorem node7516_first : firstCheck 7516 node7516 = true := by
  cega

/-- The fields `13` to `24` of the node `7516` pass. -/
theorem node7516_second : fieldsCheck 13 12 7516 node7516 = true := by
  cega

/-- The stored value of the node `7517`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7517 : ℕ :=
  consChunk 288 0x7ffffffffffffae0f2b857ed7ffffffffffffa1cabbd2e2a800000000000054728b4d138 <|
  consChunk 288 0x7ffffffffffffe1901913aa0800000000000024fbf46ff8f800000000000037e4c760f28 <|
  consChunk 288 0x800000000000017480cc28117fffffffffffff5e0ada131580000000000001bbf8adace7 <|
  consChunk 288 0x7fffffffffffffabcc00d13780000000000000936f609fc77fffffffffffff1b613b2a08 <|
  consChunk 288 0x80000000000000a066388beb800000000000006e71ad6c9c7fffffffffffff691435a4b6 <|
  consChunk 288 0x80000000000000360608962c7fffffffffffff962a61d6fa7ffffffffffffffe1fca9d1d <|
  consChunk 288 0x8000000000000021969b6e077fffffffffffffd50215e52480000000000000446851d9f0 <|
  consChunk 288 0x800000000000004d6245b4198000000000000013d6c706be8000000000000052d2e13ef4 <|
  consChunk 288 0x80000004bef59df768a0c91f800000058bbc188bb5aa0dfe800000000000000c19390347 <|
  consChunk 288 0x80000000b24d6b7341da61b680000001592a349aa8dff61280000002fcccbf8548707f53 <|
  consChunk 288 0x80000000095a783139ccc46680000000543831d65d42a13b800000007bdee3e9dc5c8061 <|
  consChunk 288 0x800000000dd5425929d17035800000001b3b2b70257082a78000000037532b6f0ff70396 <|
  consChunk 288 0x8000000005a0fbbd16da4c5c8000000009abe6c5c92a2dab800000000441c1d7c0f4b29c <|
  consChunk 288 0x800000000518d82343be230e80000000001e81b31d55f29f8000000008c373db5a982cb0 <|
  consChunk 288 0x8000000001faea2fd459d1178000000001f80e48374c8530800000000127bc0a9e5a69be <|
  consChunk 288 0x80000000002c921881dfe9478000000003624d7f12556f3580000000005c525791fdf044 <|
  consChunk 288 0x80000000000000020ea7bd718000000000149a4aac90d6438000000002170780c159eae5 <|
  0x800000000008d99405bd9d81800000000008d84fd973fe02800000000000000009e6fae3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7517` pass. -/
theorem node7517_first : firstCheck 7517 node7517 = true := by
  cega

/-- The fields `13` to `24` of the node `7517` pass. -/
theorem node7517_second : fieldsCheck 13 12 7517 node7517 = true := by
  cega

/-- The stored value of the node `7518`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7518 : ℕ :=
  consChunk 288 0x7ffffffffffffaf479d99a4e7ffffffffffffa364a06cad2800000000000052d08823e15 <|
  consChunk 288 0x7ffffffffffffe211e749e71800000000000024795e1716580000000000003728b812e2b <|
  consChunk 288 0x800000000000016fd6043ecf7fffffffffffff607a76e82380000000000001b4c2de33fd <|
  consChunk 288 0x7fffffffffffffad9640e1858000000000000090dd3f60387fffffffffffff1dd0669b3e <|
  consChunk 288 0x800000000000009e2b1f7f3c800000000000006cde9be45e7fffffffffffff6c3994886b <|
  consChunk 288 0x800000000000003625ad86f47fffffffffffff9702acdb227ffffffffffffffe42d14cb5 <|
  consChunk 288 0x80000000000000213cf31ecf7fffffffffffffd5811bb10d80000000000000432d94b148 <|
  consChunk 288 0x800000000000004c57afe29080000000000000145b63cf808000000000000050b9b9e6fc <|
  consChunk 288 0x80000004c37b662c6642495e800000059006b836d1ed4ac4800000000000000b98da08fa <|
  consChunk 288 0x80000000b372d0570c45d7d1800000015b6c468bbf929c0580000003009b5173decbc466 <|
  consChunk 288 0x80000000096515542fbc3bfa80000000548158303bac46b6800000007c5b763776f39045 <|
  consChunk 288 0x800000000de59da6a3743308800000001b746b1d7192f35a8000000037b2527a32de72b2 <|
  consChunk 288 0x8000000005a9853c73327a5f8000000009acbcd346c702de800000000443b4e02db3bbf8 <|
  consChunk 288 0x800000000525b255b44a999a80000000001f28a6165ca1f08000000008cff36b23cd784c <|
  consChunk 288 0x8000000001fe350f6954ac9c8000000001f85357721519c080000000012c48df2c4cad06 <|
  consChunk 288 0x80000000002d63c8ca3cf3be8000000003605a0909ea918380000000005d001958e8f97e <|
  consChunk 288 0x8000000000000002050d5072800000000014d47e657344c980000000021b65dd2c0f7e47 <|
  0x800000000008d43f9ac1d6d6800000000008d2ff5e57da96800000000000000009cab489

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7518` pass. -/
theorem node7518_first : firstCheck 7518 node7518 = true := by
  cega

/-- The fields `13` to `24` of the node `7518` pass. -/
theorem node7518_second : fieldsCheck 13 12 7518 node7518 = true := by
  cega

/-- The stored value of the node `7519`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7519 : ℕ :=
  consChunk 288 0x7ffffffffffffb07f32607957ffffffffffffa4fc2db6e7c80000000000005131d8feb33 <|
  consChunk 288 0x7ffffffffffffe292f8b763f800000000000023f701d9c628000000000000366ca64989b <|
  consChunk 288 0x800000000000016b26c546d37fffffffffffff62e9291e4b80000000000001ad9359dd82 <|
  consChunk 288 0x7fffffffffffffaf5ab21db0800000000000008e53dfff547fffffffffffff20407b8b64 <|
  consChunk 288 0x800000000000009bea43fe40800000000000006b4d1b4e6e7fffffffffffff6f5a1f2df7 <|
  consChunk 288 0x800000000000003640dfc9157fffffffffffff97e00a1c667ffffffffffffffe6230bd30 <|
  consChunk 288 0x8000000000000020ddfbda9f7fffffffffffffd5f857f9238000000000000041f5c90132 <|
  consChunk 288 0x800000000000004b450cae9e8000000000000014dbd0ea4e800000000000004ea879d974 <|
  consChunk 288 0x80000004c7fefef5f033556d800000059449af65efcff264800000000000000b13cd8bbe <|
  consChunk 288 0x80000000b49a06cd5e622acc800000015db06b9062fff80c80000003046acfaf3c5f9950 <|
  consChunk 288 0x80000000096fa08edec505dc8000000054ca120b3ecad0ac800000007cd8e8454a7b1d1f <|
  consChunk 288 0x800000000df65f70be6ba779800000001bae264cc02cb0d98000000038112d3b8e06c990 <|
  consChunk 288 0x8000000005b217698458b5c88000000009ad7d0b4e32a1f5800000000445c50683f55dbf <|
  consChunk 288 0x80000000053299d7b224556c80000000001fd4992dd117ab8000000008dc1fe29a0011b7 <|
  consChunk 288 0x800000000201a8d6504efebe8000000001f89c20088ad450800000000130e49305d8e0e2 <|
  consChunk 288 0x80000000002e3df22337b5ce80000000035e6ddd3eadb14080000000005da04c7bfb48b0 <|
  consChunk 288 0x8000000000000001fb9fecdc8000000000150ac6f7dc493480000000021f9b7a399ee66e <|
  0x800000000008cee26df89298800000000008cda6179dfe23800000000000000009aeae1b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7519` pass. -/
theorem node7519_first : firstCheck 7519 node7519 = true := by
  cega

/-- The fields `13` to `24` of the node `7519` pass. -/
theorem node7519_second : fieldsCheck 13 12 7519 node7519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
