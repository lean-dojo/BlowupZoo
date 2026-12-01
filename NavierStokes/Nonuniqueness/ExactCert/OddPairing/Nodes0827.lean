/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0815
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6616` to `6623` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6616` to `6623`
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

* `node6616` to `node6623`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6616_first`, `_second` to `node6623_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6616`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6616 : ℕ :=
  consChunk 288 0x7fffffffffffffe85ba660b47fffffffffffffd356a3249c8000000000000008f1499d41 <|
  consChunk 288 0x7ffffffffffffff307c0a76a800000000000000da22e06cf800000000000001426cf241f <|
  consChunk 288 0x8000000000000007c9379cb77ffffffffffffffbb7e3bbef8000000000000007f7e22a61 <|
  consChunk 288 0x7ffffffffffffffe016837e18000000000000004b1e217e77ffffffffffffffaea59dcaa <|
  consChunk 288 0x80000000000000033456116f800000000000000238e9fa727ffffffffffffffd3e7684b1 <|
  consChunk 288 0x8000000000000000d69ef4007ffffffffffffffdb8b64bc67fffffffffffffffa436533d <|
  consChunk 288 0x80000000000000007858f1a97ffffffffffffffe1c8e544580000000000000019e24f6fb <|
  consChunk 288 0x8000000000000001632049d380000000000000003b55fd7080000000000000019a6e914e <|
  consChunk 288 0x80000000005116c385c8f3cf800000000005ce5a9bfd35537ffffffffffffffff91e4dfc <|
  consChunk 288 0x80000000000765518c1289a280000000000f75708fb94d84800000000014f36a17d13b62 <|
  consChunk 288 0x800000000000aed22ab0b9908000000000029316537e78e080000000000640809177d072 <|
  consChunk 288 0x800000000000ce8aed7f89358000000000010afca8395b5a80000000000242a494848a49 <|
  consChunk 288 0x80000000000030ff107789e38000000000005200ecd0d75480000000000027368b69cc70 <|
  consChunk 288 0x800000000000355ff0334cfc80000000000001578179baab8000000000005e645747f50c <|
  consChunk 288 0x80000000000020a792abe43c8000000000001a26c26d282b8000000000000847f7b44b7d <|
  consChunk 288 0x80000000000000948a26cf8b8000000000001ae0fc8fcba880000000000001edf6965bc6 <|
  consChunk 288 0x800000000000000088275e48800000000000000bbc31c16d800000000000120dee1342f1 <|
  0x8000000000008bcd224fd2dd80000000000022dda5c7ecc080000000000000002adbfde7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6616` pass. -/
theorem node6616_first : firstCheck 6616 node6616 = true := by
  cega

/-- The fields `13` to `24` of the node `6616` pass. -/
theorem node6616_second : fieldsCheck 13 12 6616 node6616 = true := by
  cega

/-- The stored value of the node `6617`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6617 : ℕ :=
  consChunk 288 0x7fffffffffffffe80a8e60f57fffffffffffffd2bb471372800000000000000912b361d6 <|
  consChunk 288 0x7ffffffffffffff2da8bf725800000000000000dd0e9d66980000000000000146ce5695c <|
  consChunk 288 0x8000000000000007e448693c7ffffffffffffffba86e2bb7800000000000000812f7068a <|
  consChunk 288 0x7ffffffffffffffdfa4621ea8000000000000004c23bc0ce7ffffffffffffffad8edb10e <|
  consChunk 288 0x80000000000000033fa7dfb880000000000000024097501a7ffffffffffffffd353a9dad <|
  consChunk 288 0x8000000000000000d9546cf77ffffffffffffffdb0e3ff217fffffffffffffffa30fc4ee <|
  consChunk 288 0x80000000000000007a09f91e7ffffffffffffffe15d25be98000000000000001a3ab26d5 <|
  consChunk 288 0x80000000000000016801463f80000000000000003c2020ee80000000000000019fdd67ea <|
  consChunk 288 0x8000000000522a39407d7006800000000005e47c2ffa55807ffffffffffffffff9181b44 <|
  consChunk 288 0x8000000000077e66ceae567b80000000000fa9f759681a528000000000153a6318e00f3c <|
  consChunk 288 0x800000000000b13817dfa8b18000000000029bce6bc2e13c80000000000655c81ffcb1ce <|
  consChunk 288 0x800000000000d14af1f667648000000000010e8819e5ba608000000000024a556ad77eb4 <|
  consChunk 288 0x80000000000031a4c705785a8000000000005317d860ae5b80000000000027bf07bc42a1 <|
  consChunk 288 0x80000000000036151729a1c6800000000000015c12dd2dfb8000000000005fa8a5048bbf <|
  consChunk 288 0x8000000000002118a4b5eaeb8000000000001a7ed66bf2408000000000000864c6894433 <|
  consChunk 288 0x8000000000000096732b076f8000000000001b3c1163dfdb80000000000001f4a719ee5b <|
  consChunk 288 0x80000000000000008a33c247800000000000000bfe62727d800000000000124b9cce60e2 <|
  0x8000000000008c4650031bd0800000000000231a3fd6ffd180000000000000002ae492c5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6617` pass. -/
theorem node6617_first : firstCheck 6617 node6617 = true := by
  cega

/-- The fields `13` to `24` of the node `6617` pass. -/
theorem node6617_second : fieldsCheck 13 12 6617 node6617 = true := by
  cega

/-- The stored value of the node `6618`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6618 : ℕ :=
  consChunk 288 0x7fffffffffffffe7b8d7aa437fffffffffffffd21e4fcb4a8000000000000009342f29d3 <|
  consChunk 288 0x7ffffffffffffff2ad136fff800000000000000dffe58e7b8000000000000014b38686ff <|
  consChunk 288 0x8000000000000007ff6dc51e7ffffffffffffffb98dbedb180000000000000082e189e91 <|
  consChunk 288 0x7ffffffffffffffdf329f07d8000000000000004d29a49fd7ffffffffffffffac7862777 <|
  consChunk 288 0x80000000000000034afc2c8c8000000000000002485fb94f7ffffffffffffffd2c0c54aa <|
  consChunk 288 0x8000000000000000dbf659537ffffffffffffffda90bf3247fffffffffffffffa1d56cc4 <|
  consChunk 288 0x80000000000000007bcf95d57ffffffffffffffe0f17bef28000000000000001a944a88a <|
  consChunk 288 0x80000000000000016cec926480000000000000003cfba0078000000000000001a5502c2a <|
  consChunk 288 0x8000000000533facd4e41819800000000005fa935a1873e57ffffffffffffffff9061474 <|
  consChunk 288 0x800000000007976e84712aa880000000000fde95451e477f800000000015818152740f42 <|
  consChunk 288 0x800000000000b39df8b036b0800000000002a473c226a7548000000000066b02f8df5d02 <|
  consChunk 288 0x800000000000d4028112e16180000000000112066ec3a1bc80000000000251f64948f4c1 <|
  consChunk 288 0x800000000000324cd3427f118000000000005428d8c33b978000000000002844ad85c894 <|
  consChunk 288 0x80000000000036c8f9d80b2780000000000001612a2bea9680000000000060e89c767f00 <|
  consChunk 288 0x8000000000002187c9c505058000000000001ad82b071d6a800000000000088007e28850 <|
  consChunk 288 0x8000000000000098a77187998000000000001b969605a28380000000000001fbe682d39d <|
  consChunk 288 0x80000000000000008c48214d800000000000000c4c94267080000000000012896b11b269 <|
  0x8000000000008cbfec001d6a800000000000235746f7e2a480000000000000002aed2b7b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6618` pass. -/
theorem node6618_first : firstCheck 6618 node6618 = true := by
  cega

/-- The fields `13` to `24` of the node `6618` pass. -/
theorem node6618_second : fieldsCheck 13 12 6618 node6618 = true := by
  cega

/-- The stored value of the node `6619`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6619 : ℕ :=
  consChunk 288 0x7fffffffffffffe7666ea92a7fffffffffffffd17fa60f8d800000000000000955ce6484 <|
  consChunk 288 0x7ffffffffffffff27f483a96800000000000000e2f3095528000000000000014fac42a02 <|
  consChunk 288 0x80000000000000081ab38b7f7ffffffffffffffb892840d8800000000000000849534d2b <|
  consChunk 288 0x7ffffffffffffffdec0e83488000000000000004e305fafe7ffffffffffffffab6193386 <|
  consChunk 288 0x80000000000000035659076280000000000000025043538a7ffffffffffffffd22e4e614 <|
  consChunk 288 0x8000000000000000de88f1c07ffffffffffffffda12acf3e7fffffffffffffffa089c639 <|
  consChunk 288 0x80000000000000007da7ab767ffffffffffffffe085a5d598000000000000001aef18c58 <|
  consChunk 288 0x800000000000000171e371de80000000000000003de647118000000000000001aac91c5d <|
  consChunk 288 0x800000000054575d2b38cec480000000000610b28e832fa57ffffffffffffffff8ea0d1a <|
  consChunk 288 0x800000000007b076cb57aa988000000000101360c8042fa4800000000015c8e212aac27a <|
  consChunk 288 0x800000000000b605184c44b0800000000002ad0d2bd7d52a800000000006803d688fb526 <|
  consChunk 288 0x800000000000d6b428c2ec11800000000001157b3c5ede47800000000002598d3c3d8a6a <|
  consChunk 288 0x80000000000032f7314d3b58800000000000553549cb359d80000000000028c82e3e2245 <|
  consChunk 288 0x800000000000377c1dad7ae98000000000000166b775adae8000000000006225803e4676 <|
  consChunk 288 0x80000000000021f5836a97e68000000000001b32bd259791800000000000089a01a1bea7 <|
  consChunk 288 0x800000000000009b1d865fe88000000000001bf0c9e1ed1e8000000000000203a3c4f49f <|
  consChunk 288 0x80000000000000008e649c28800000000000000ca5bfc36d80000000000012c77369a87f <|
  0x8000000000008d39df45f2598000000000002394af90674480000000000000002af5d744

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6619` pass. -/
theorem node6619_first : firstCheck 6619 node6619 = true := by
  cega

/-- The fields `13` to `24` of the node `6619` pass. -/
theorem node6619_second : fieldsCheck 13 12 6619 node6619 = true := by
  cega

/-- The stored value of the node `6620`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6620 : ℕ :=
  consChunk 288 0x7fffffffffffffe7132c4ae47fffffffffffffd0df1e8a51800000000000000977b4f2bb <|
  consChunk 288 0x7ffffffffffffff2510bf621800000000000000e5eeaab02800000000000001542c1b03f <|
  consChunk 288 0x800000000000000836328d9d7ffffffffffffffb79498df7800000000000000864c1313d <|
  consChunk 288 0x7ffffffffffffffde4e8fd3c8000000000000004f39060257ffffffffffffffaa49163b7 <|
  consChunk 288 0x800000000000000361cb405d80000000000000025841e6cb7ffffffffffffffd19b5ab36 <|
  consChunk 288 0x8000000000000000e11587757ffffffffffffffd99398e877fffffffffffffff9f326235 <|
  consChunk 288 0x80000000000000007f8d61d97ffffffffffffffe01917a6d8000000000000001b4b19a34 <|
  consChunk 288 0x800000000000000176e8512780000000000000003edb21a38000000000000001b04cf2f2 <|
  consChunk 288 0x80000000005571d03952182380000000000626fc8b5d92997ffffffffffffffff8c81f92 <|
  consChunk 288 0x800000000007c99f752733fc800000000010488bca2cf37a80000000001610c64c0100dd <|
  consChunk 288 0x800000000000b87048b827f6800000000002b5aa4ef4be9980000000000695930ad499bd <|
  consChunk 288 0x800000000000d965bc76d05480000000000118eeb960c7b58000000000026127ff031e43 <|
  consChunk 288 0x80000000000033a3d0196dde80000000000056405091d6ce800000000000294b1a4c8910 <|
  consChunk 288 0x800000000000382fb3320c65800000000000016c94887ec780000000000063622c31bce9 <|
  consChunk 288 0x8000000000002262f6b94df08000000000001b8e81eaac0280000000000008b357c22f2d <|
  consChunk 288 0x800000000000009dbf03e4d98000000000001c4b3f1027b8800000000000020bb74adc55 <|
  consChunk 288 0x80000000000000009089542f800000000000000d06f85b578000000000001305f02d3249 <|
  0x8000000000008db41783ff8e80000000000023d270fc03b780000000000000002afea166

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6620` pass. -/
theorem node6620_first : firstCheck 6620 node6620 = true := by
  cega

/-- The fields `13` to `24` of the node `6620` pass. -/
theorem node6620_second : fieldsCheck 13 12 6620 node6620 = true := by
  cega

/-- The stored value of the node `6621`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6621 : ℕ :=
  consChunk 288 0x7fffffffffffffe6bedd917c7fffffffffffffd03c8187ef80000000000000099a11e1e5 <|
  consChunk 288 0x7ffffffffffffff22236bb05800000000000000e8f3d96ed80000000000000158bad51a2 <|
  consChunk 288 0x8000000000000008520b91b57ffffffffffffffb6933453c80000000000000088084df3f <|
  consChunk 288 0x7ffffffffffffffdddaafe4a80000000000000050450ba967ffffffffffffffa92d2454b <|
  consChunk 288 0x80000000000000036d63ceb48000000000000002605b02e27ffffffffffffffd106b2259 <|
  consChunk 288 0x8000000000000000e3a88f557ffffffffffffffd912eeadd7fffffffffffffff9dd6b7f2 <|
  consChunk 288 0x8000000000000000817a2fed7ffffffffffffffdfab184908000000000000001ba846978 <|
  consChunk 288 0x80000000000000017bfe4e2e80000000000000003fd388da8000000000000001b5e1f170 <|
  consChunk 288 0x8000000000568fb8f842b2e48000000000063d9d2956980e7ffffffffffffffff8a5cfae <|
  consChunk 288 0x800000000007e31378acbd9a8000000000107e597f099b7b8000000000165985626309e5 <|
  consChunk 288 0x800000000000bae34ee9738e800000000002be605ebe77d3800000000006ab2918fbaa7a <|
  consChunk 288 0x800000000000dc1f1c2f12c68000000000011c6c0335e10480000000000268d91e5002cc <|
  consChunk 288 0x8000000000003452966702a9800000000000574e3106604c80000000000029cf8c285a15 <|
  consChunk 288 0x80000000000038e556a6f45a80000000000001728c9866bd80000000000064a27b84b1a5 <|
  consChunk 288 0x80000000000022d1ae67ea798000000000001beb69bce63a80000000000008cce8d0795a <|
  consChunk 288 0x80000000000000a06cf5a2328000000000001ca6bc016f8a8000000000000213eb082ea6 <|
  consChunk 288 0x800000000000000092b66b46800000000000000d6bccac1580000000000013452fa9e109 <|
  0x8000000000008e2e943490f380000000000024108af6ccc780000000000000002b078af1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6621` pass. -/
theorem node6621_first : firstCheck 6621 node6621 = true := by
  cega

/-- The fields `13` to `24` of the node `6621` pass. -/
theorem node6621_second : fieldsCheck 13 12 6621 node6621 = true := by
  cega

/-- The stored value of the node `6622`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6622 : ℕ :=
  consChunk 288 0x7fffffffffffffe6694ddc3a7fffffffffffffcf97957ddc8000000000000009bd159c99 <|
  consChunk 288 0x7ffffffffffffff1f29f46eb800000000000000ec0548e5f8000000000000015d5b6d354 <|
  consChunk 288 0x80000000000000086e60833b7ffffffffffffffb58d8682080000000000000089cc226aa <|
  consChunk 288 0x7ffffffffffffffdd645a9648000000000000005155f24767ffffffffffffffa80be5fb2 <|
  consChunk 288 0x8000000000000003793445978000000000000002688e29ae7ffffffffffffffd06f11178 <|
  consChunk 288 0x8000000000000000e64ef6517ffffffffffffffd89014b1a7fffffffffffffff9c7e874d <|
  consChunk 288 0x80000000000000008367491b7ffffffffffffffdf3ae819f8000000000000001c069839a <|
  consChunk 288 0x8000000000000001812898a9800000000000000040c8947a8000000000000001bb8e9291 <|
  consChunk 288 0x800000000057b1d32016d9a880000000000654c008834d827ffffffffffffffff888db47 <|
  consChunk 288 0x800000000007fcffd85b9b3c800000000010b5104c91c280800000000016a37ad85d23bb <|
  consChunk 288 0x800000000000bd6217a80e24800000000002c745948a50c8800000000006c12687989e28 <|
  consChunk 288 0x800000000000dee884cfa2258000000000011ffebb5cee4380000000000270b402b7055d <|
  consChunk 288 0x8000000000003503698925a8800000000000586362bac9768000000000002a57b44b4a71 <|
  consChunk 288 0x800000000000399eb808cf6b800000000000017867682be280000000000065ea75277ad0 <|
  consChunk 288 0x800000000000234345f1bfa28000000000001c49644a49aa80000000000008e79d674fbe <|
  consChunk 288 0x80000000000000a306544a2a8000000000001d0411207be6800000000000021c05fe57e0 <|
  consChunk 288 0x800000000000000094ec03e0800000000000000dcf1b85ef8000000000001385839e89ab <|
  0x8000000000008ea959ba2fe3800000000000244effc7c95e80000000000000002b1091e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6622` pass. -/
theorem node6622_first : firstCheck 6622 node6622 = true := by
  cega

/-- The fields `13` to `24` of the node `6622` pass. -/
theorem node6622_second : fieldsCheck 13 12 6622 node6622 = true := by
  cega

/-- The stored value of the node `6623`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6623 : ℕ :=
  consChunk 288 0x7fffffffffffffe61251ad027fffffffffffffcef02a18218000000000000009e0e7ae02 <|
  consChunk 288 0x7ffffffffffffff1c2238fac800000000000000ef2532e9980000000000000162105c5f9 <|
  consChunk 288 0x80000000000000088b4d4c197ffffffffffffffb482e33a78000000000000008b9967a0e <|
  consChunk 288 0x7ffffffffffffffdceaccffc800000000000000526cf75317ffffffffffffffa6e3d7d6b <|
  consChunk 288 0x8000000000000003854b1b0d800000000000000270dafd397ffffffffffffffcfd36df6a <|
  consChunk 288 0x8000000000000000e913523d7ffffffffffffffd80a8c9e87fffffffffffffff9b30259b <|
  consChunk 288 0x8000000000000000854f1e707ffffffffffffffdec7e9a698000000000000001c6608aa1 <|
  consChunk 288 0x80000000000000018669cc76800000000000000041b49f618000000000000001c1582b7d <|
  consChunk 288 0x800000000058d8bc8c4f8ee38000000000066c872fb33f537ffffffffffffffff875f9ee <|
  consChunk 288 0x8000000000081789ff270263800000000010ecead8234628800000000016eef2e0f39b76 <|
  consChunk 288 0x800000000000bfefe1d73064800000000002d06c6606bfe3800000000006d7abafe97537 <|
  consChunk 288 0x800000000000e1c8c967f97980000000000123b084370faf80000000000278c8c32aa6a7 <|
  consChunk 288 0x80000000000035b634937e2a8000000000005983998224088000000000002ae56001be2c <|
  consChunk 288 0x8000000000003a5d3df9b759800000000000017df5c3a469800000000000673d6d623991 <|
  consChunk 288 0x80000000000023b910acec3b8000000000001ca864bc13a8800000000000090435d75b4c <|
  consChunk 288 0x80000000000000a56f5ffd718000000000001d63ebd570488000000000000223d8e19dd9 <|
  consChunk 288 0x8000000000000000972a4103800000000000000e2c4a7b3680000000000013c72fb937eb <|
  0x8000000000008f2479e79055800000000000248dd961d1ea80000000000000002b19ab3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6623` pass. -/
theorem node6623_first : firstCheck 6623 node6623 = true := by
  cega

/-- The fields `13` to `24` of the node `6623` pass. -/
theorem node6623_second : fieldsCheck 13 12 6623 node6623 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
