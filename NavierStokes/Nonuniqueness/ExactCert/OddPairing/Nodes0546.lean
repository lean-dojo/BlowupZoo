/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0534
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4368` to `4375` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4368` to `4375`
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

* `node4368` to `node4375`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4368_first`, `_second` to `node4375_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4368`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4368 : ℕ :=
  consChunk 288 0x800000000000038c6b716774800000000000040550a853617ffffffffffffc00c99b0560 <|
  consChunk 288 0x80000000000001be6b74c3877ffffffffffffdd31e3707d17ffffffffffffd3f82834618 <|
  consChunk 288 0x7ffffffffffffef5f8d5ecca800000000000006e875201447ffffffffffffeb20e5cf90d <|
  consChunk 288 0x8000000000000052778f56e47fffffffffffff6c0a2cf6d680000000000000ca8f00d358 <|
  consChunk 288 0x7fffffffffffff9684e073167fffffffffffffaf8ba8d99180000000000000714e4f57c2 <|
  consChunk 288 0x7fffffffffffffda21895235800000000000005f79f10b858000000000000011891e70be <|
  consChunk 288 0x7ffffffffffffff4daf99638800000000000003c66cd57487fffffffffffffc4965f72bf <|
  consChunk 288 0x7fffffffffffffd204a46e257ffffffffffffff927026c5a7fffffffffffffc3183a0a4d <|
  consChunk 288 0x8000000690ca2c691656908a8000000740097d34d369e70a8000000000000006266c4610 <|
  consChunk 288 0x8000000130891350037bf5638000000229059ed181ed9247800000044ec36c323daf3ea9 <|
  consChunk 288 0x800000000c4e3b5247c3cfde800000006d19fa2ecc69371e80000000bc5d290105b6648f <|
  consChunk 288 0x8000000019a3f831cc454a55800000002eaa1b341c2ccb8d800000004c3715a649c1c093 <|
  consChunk 288 0x8000000008b43810b8e09416800000000e13cfee6ad912f780000000073f4c4011b610f8 <|
  consChunk 288 0x80000000080d1357bbf4764480000000004f2d15bf253b4c800000000b074ffd6a1c79b2 <|
  consChunk 288 0x80000000039feded68d03ae88000000002de5bdad73c01da80000000018350ef8ba034f2 <|
  consChunk 288 0x8000000000127ae6ba3fd039800000000426aeab419fd81880000000002ac7a1ac1f1281 <|
  consChunk 288 0x80000000000000002bfbc7678000000000163966b44593158000000002dc02a354ebd3d7 <|
  0x800000000008363d461bae5a8000000000083674fbab7d4780000000000000000318f787

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4368` pass. -/
theorem node4368_first : firstCheck 4368 node4368 = true := by
  cega

/-- The fields `13` to `24` of the node `4368` pass. -/
theorem node4368_second : fieldsCheck 13 12 4368 node4368 = true := by
  cega

/-- The stored value of the node `4369`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4369 : ℕ :=
  consChunk 288 0x80000000000003946dd0dafb800000000000041039bea9b37ffffffffffffbf4b6933c3d <|
  consChunk 288 0x80000000000001c1563215407ffffffffffffdcf8e2c92387ffffffffffffd3a6f99edac <|
  consChunk 288 0x7ffffffffffffef3ea79bc9c800000000000006f58d5a47f7ffffffffffffeafb09506be <|
  consChunk 288 0x8000000000000052f8b72cc57fffffffffffff6af18ca0c380000000000000cc19c4bca7 <|
  consChunk 288 0x7fffffffffffff95d3bd8f517fffffffffffffaed21fa52280000000000000721a704ace <|
  consChunk 288 0x7fffffffffffffd9cc7db43480000000000000600a08c98e800000000000001187964792 <|
  consChunk 288 0x7ffffffffffffff4bea7adda800000000000003cdd9360457fffffffffffffc447919778 <|
  consChunk 288 0x7fffffffffffffd1a23854717ffffffffffffff9049696fa7fffffffffffffc29561ec4e <|
  consChunk 288 0x800000068bf2d619ee206cf4800000073c5f5b357ea12fd68000000000000006465f5d5f <|
  consChunk 288 0x800000012ed5f91c0219afb580000002261950046e49ffb2800000044a1f15fe214f8b67 <|
  consChunk 288 0x800000000c42ca63387db809800000006cad33212d6915be80000000bb7009fb4a31b443 <|
  consChunk 288 0x800000001984c9561b121e43800000002e7d545f20b13486800000004bf68b59a22e37fd <|
  consChunk 288 0x8000000008a9bf04a66ef652800000000dfcc07465efe34f800000000734445c4b6826a8 <|
  consChunk 288 0x8000000007fff045ee37a7e180000000004e99776654b918800000000af4b0614a2e248f <|
  consChunk 288 0x80000000039d95cf3f1f876b8000000002daab97f4c11dfa8000000001832d8e43d8173c <|
  consChunk 288 0x800000000012bd27db4f4c7f80000000042546c8cf1bcb4880000000002ab489f862d29b <|
  consChunk 288 0x80000000000000002c4c09f3800000000016e07da68db9c68000000002dc87255b52c649 <|
  0x8000000000083585a5eee9bd80000000000835bed85e00bd8000000000000000031a9cbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4369` pass. -/
theorem node4369_first : firstCheck 4369 node4369 = true := by
  cega

/-- The fields `13` to `24` of the node `4369` pass. -/
theorem node4369_second : fieldsCheck 13 12 4369 node4369 = true := by
  cega

/-- The stored value of the node `4370`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4370 : ℕ :=
  consChunk 288 0x800000000000039c4bcc37cd800000000000041afe7d042a7ffffffffffffbe8c340b2ab <|
  consChunk 288 0x80000000000001c4332e83087ffffffffffffdcc12b3a20a7ffffffffffffd35798edbe4 <|
  consChunk 288 0x7ffffffffffffef1e50385428000000000000070272c84467ffffffffffffead5c4ff443 <|
  consChunk 288 0x8000000000000053762eb4187fffffffffffff69df897b6380000000000000cd9bfe0f85 <|
  consChunk 288 0x7fffffffffffff9525a516357fffffffffffffae1c4063858000000000000072e27c1d8a <|
  consChunk 288 0x7fffffffffffffd977ee43f38000000000000060977551f580000000000000118461e885 <|
  consChunk 288 0x7ffffffffffffff4a18d6e89800000000000003d52994bf47fffffffffffffc3f9ee2b13 <|
  consChunk 288 0x7fffffffffffffd1427b742d7ffffffffffffff8e148a42f7fffffffffffffc214e67bfe <|
  consChunk 288 0x800000068713e1e30cce6ec28000000738ab71362973e3f080000000000000066659e8fc <|
  consChunk 288 0x800000012d24dafd96fba36480000002232ea9d63a9d49d1800000044578d2108dbb5b23 <|
  consChunk 288 0x800000000c375d99e9e9b117800000006c40c51c3efd273a80000000ba84294cc48a681a <|
  consChunk 288 0x800000001965700ec409be5e800000002e504d3a49ea7164800000004bb5d46196eaa992 <|
  consChunk 288 0x80000000089f4414ee1d51e7800000000de5c0fbd701a778800000000729354e67f23801 <|
  consChunk 288 0x8000000007f2fa6e9219630080000000004e09a0182362ca800000000ae247b7d85b518b <|
  consChunk 288 0x80000000039b32356109057c8000000002d70a0f6d01cbcf80000000018310e5a5f915d4 <|
  consChunk 288 0x800000000013078141220b51800000000423e03cb3c7f6bc80000000002aa2c4a759c145 <|
  consChunk 288 0x80000000000000002c9e727d800000000017897ae15add4a8000000002dcff553d763618 <|
  0x80000000000834c571185c10800000000008350020e5781e8000000000000000031c38b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4370` pass. -/
theorem node4370_first : firstCheck 4370 node4370 = true := by
  cega

/-- The fields `13` to `24` of the node `4370` pass. -/
theorem node4370_second : fieldsCheck 13 12 4370 node4370 = true := by
  cega

/-- The stored value of the node `4371`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4371 : ℕ :=
  consChunk 288 0x80000000000003a4057c4e1680000000000004259edff4a97ffffffffffffbdcefb07e39 <|
  consChunk 288 0x80000000000001c702b01fe17ffffffffffffdc8ab80dfe37ffffffffffffd30a028e7df <|
  consChunk 288 0x7ffffffffffffeefe85bb8be8000000000000070f263bd677ffffffffffffeab1161a9b5 <|
  consChunk 288 0x8000000000000053f01231747fffffffffffff68d402479b80000000000000cf15c44066 <|
  consChunk 288 0x7fffffffffffff947a71b3137fffffffffffffad6a0e707b8000000000000073a69e9ceb <|
  consChunk 288 0x7fffffffffffffd923d478048000000000000061224b757e80000000000000117f79f17b <|
  consChunk 288 0x7ffffffffffffff483a8f2f9800000000000003dc5dd25ac7fffffffffffffc3ad6b2b42 <|
  consChunk 288 0x7fffffffffffffd0e56666ce7ffffffffffffff8bd23039c7fffffffffffffc196cc20c4 <|
  consChunk 288 0x80000006822e02854d92ab298000000734ee5fe1951f636c800000000000000686468abc <|
  consChunk 288 0x800000012b75f206d074133b8000000220460caf8c974ad98000000440d13c08bb1483f6 <|
  consChunk 288 0x800000000c2bf747c39f47eb800000006bd4c4111e17a3c980000000b999a9440bab2fe0 <|
  consChunk 288 0x800000001945f5c0f283d869800000002e23133ec5ff9d02800000004b75013d6dac51b2 <|
  consChunk 288 0x800000000894c7c80590c146800000000dced8a04372505d80000000071e2297f4f3a721 <|
  consChunk 288 0x8000000007e632c98fdf33fa80000000004d7d49fe3cb147800000000ad01a5b844dd3cb <|
  consChunk 288 0x800000000398c3bffcb883268000000002d3772f49a9b221800000000182fa902514d511 <|
  consChunk 288 0x80000000001359f6968f47928000000004227c689942cde880000000002a927fe47bb2ce <|
  consChunk 288 0x80000000000000002cf30e0280000000001833d48134387e8000000002dd6a65a4885458 <|
  0x80000000000833fcdec1e17680000000000834390d40bcb78000000000000000031dcb42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4371` pass. -/
theorem node4371_first : firstCheck 4371 node4371 = true := by
  cega

/-- The fields `13` to `24` of the node `4371` pass. -/
theorem node4371_second : fieldsCheck 13 12 4371 node4371 = true := by
  cega

/-- The stored value of the node `4372`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4372 : ℕ :=
  consChunk 288 0x80000000000003ab9adab0b780000000000004301ac2cab77ffffffffffffbd13c0fc5f3 <|
  consChunk 288 0x80000000000001c9c4e6b1a97ffffffffffffdc55860f0107ffffffffffffd2be3499a92 <|
  consChunk 288 0x7ffffffffffffeedf47bde8f8000000000000071ba81ada97ffffffffffffea8cfb15a66 <|
  consChunk 288 0x8000000000000054667774537fffffffffffff67cee0439e80000000000000d08720ed8c <|
  consChunk 288 0x7fffffffffffff93d206b6cb7fffffffffffffacbb8e3d8a800000000000007466fa6b1d <|
  consChunk 288 0x7fffffffffffffd8d02ff1898000000000000061aa99f66c800000000000001178d9e6b4 <|
  consChunk 288 0x7ffffffffffffff464f6f407800000000000003e3756da367fffffffffffffc36200433d <|
  consChunk 288 0x7fffffffffffffd08af387ad7ffffffffffffff8982f09c17fffffffffffffc11b1b0219 <|
  consChunk 288 0x800000067d41a7b5e0e7aef280000007312887285adec3a88000000000000006a610df4d <|
  consChunk 288 0x8000000129c960fecad0b547800000021d5fb6aac0d00f53800000043c28b90406dec745 <|
  consChunk 288 0x800000000c2098a66981cced800000006b693a8924e1536380000000b8b09d17268958e1 <|
  consChunk 288 0x800000001926604a83d75d7f800000002df5ae643efcc78a800000004b341b0d741e51b3 <|
  consChunk 288 0x80000000088a4aa3476992cc800000000db80c1e331b602a8000000007130e7c965ba554 <|
  consChunk 288 0x8000000007d9998513c182bb80000000004cf44d1c5ac1cb800000000abe2ad4d8134a46 <|
  consChunk 288 0x8000000003964ab7bf74fd7b8000000002cff2dd55b3eb44800000000182e9cb00303c0f <|
  consChunk 288 0x800000000013b48a6f70cfe38000000004211c5715316d3f80000000002a83ed36e688ad <|
  consChunk 288 0x80000000000000002d49e9b2800000000018df0849510f858000000002ddc75583adc2d7 <|
  0x800000000008332beb513b0d800000000008336999657c8d8000000000000000031f5457

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4372` pass. -/
theorem node4372_first : firstCheck 4372 node4372 = true := by
  cega

/-- The fields `13` to `24` of the node `4372` pass. -/
theorem node4372_second : fieldsCheck 13 12 4372 node4372 = true := by
  cega

/-- The stored value of the node `4373`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4373 : ℕ :=
  consChunk 288 0x80000000000003b30baad432800000000000043a71c747dc7ffffffffffffbc5a8c31e22 <|
  consChunk 288 0x80000000000001cc79dc8fbb7ffffffffffffdc219496f147ffffffffffffd2743009b09 <|
  consChunk 288 0x7ffffffffffffeec0979a84780000000000000727f819aae7ffffffffffffea697461bc2 <|
  consChunk 288 0x8000000000000054d9697fb37fffffffffffff66d01e50da80000000000000d1f006a180 <|
  consChunk 288 0x7fffffffffffff932c55510c7fffffffffffffac10c6a22f800000000000007523a315ba <|
  consChunk 288 0x7fffffffffffffd87d09852a80000000000000623065b495800000000000001170813e01 <|
  consChunk 288 0x7ffffffffffffff445722fca800000000000003ea6f4a7997fffffffffffffc317a85f0c <|
  consChunk 288 0x7fffffffffffffd033214ade7ffffffffffffff872741c2f7fffffffffffffc0a1e21243 <|
  consChunk 288 0x80000006784eedac234d0c27800000072d59f717b179e5dc8000000000000006c5a637bf <|
  consChunk 288 0x80000001281f2e11986b20e3800000021a7bba14cbdb92fb80000004377f694a45b56e6a <|
  consChunk 288 0x800000000c15418cb546476b800000006afe271caf87fe9680000000b7c904b1e2160f99 <|
  consChunk 288 0x800000001906b11e21d02d61800000002dc81fb12141f17b800000004af321a2a16efc54 <|
  consChunk 288 0x80000000087fcd1deb9b3ac8800000000da15d4a6079a2fb800000000707f9b2d16cc64e <|
  consChunk 288 0x8000000007cd2dd23353b68080000000004c6ea5e4683c30800000000aac797db9c9dec8 <|
  consChunk 288 0x800000000393c6f2e646681c8000000002cc7cea75bb5137800000000182dd6cf288297a <|
  consChunk 288 0x800000000014173f05b181fc80000000041fc09af03aa09780000000002a7742f7c8e895 <|
  consChunk 288 0x80000000000000002da312f18000000000198a9cc616f2748000000002de14dde1b3cb11 <|
  0x80000000000832525b9d7bf080000000000832918a2733b580000000000000000320d3d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4373` pass. -/
theorem node4373_first : firstCheck 4373 node4373 = true := by
  cega

/-- The fields `13` to `24` of the node `4373` pass. -/
theorem node4373_second : fieldsCheck 13 12 4373 node4373 = true := by
  cega

/-- The stored value of the node `4374`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4374 : ℕ :=
  consChunk 288 0x80000000000003ba576f53428000000000000444a34a22fd7ffffffffffffbba36719da6 <|
  consChunk 288 0x80000000000001cf216fc75d7ffffffffffffdbeee60bd8c7ffffffffffffd22bf94b3b8 <|
  consChunk 288 0x7ffffffffffffeea278bcba780000000000000734151c6487ffffffffffffea4684c8308 <|
  consChunk 288 0x800000000000005548e6b4127fffffffffffff65d7cc005380000000000000d3504cd8bf <|
  consChunk 288 0x7fffffffffffff92895ece707fffffffffffffab69c19d3b8000000000000075dc9a93dd <|
  consChunk 288 0x7fffffffffffffd82a74665e8000000000000062b3a7eabb80000000000000116673a482 <|
  consChunk 288 0x7ffffffffffffff425135e92800000000000003f14999e237fffffffffffffc2ce629393 <|
  consChunk 288 0x7fffffffffffffcfddf36d847ffffffffffffff84bf783b87fffffffffffffc02b387ae9 <|
  consChunk 288 0x8000000673559f04e399ee98800000072982723cef747b488000000000000006e4f5cb82 <|
  consChunk 288 0x80000001267742c0ead9f715800000021799fd80b4960eb78000000432d5290f8f426e42 <|
  consChunk 288 0x800000000c09f071e676d6db800000006a937c8af6df270a80000000b6e2ccbf2684b34c <|
  consChunk 288 0x8000000018e6e559346e7822800000002d9a61524df9e303800000004ab20b9c07e884f9 <|
  consChunk 288 0x8000000008754f972826e446800000000d8acb2b12b9602d8000000006fce36c9fef08a6 <|
  consChunk 288 0x8000000007c0ede7bc40bde380000000004bec735b3bbe82800000000a9b049aa40cff33 <|
  consChunk 288 0x80000000039137d7e3d6f8228000000002c9150aeb9d539a800000000182d3f3bd0e2826 <|
  consChunk 288 0x8000000000148214dc860e2f80000000041e69464ecc664c80000000002a6cbcb6b282cf <|
  consChunk 288 0x80000000000000002dfe975980000000001a36202d9191498000000002de516eab1739e6 <|
  0x800000000008316fd153925080000000000831b0812f275280000000000000000322499b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4374` pass. -/
theorem node4374_first : firstCheck 4374 node4374 = true := by
  cega

/-- The fields `13` to `24` of the node `4374` pass. -/
theorem node4374_second : fieldsCheck 13 12 4374 node4374 = true := by
  cega

/-- The stored value of the node `4375`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4375 : ℕ :=
  consChunk 288 0x80000000000003c17d6dad97800000000000044eae66d9aa7ffffffffffffbaee60144f8 <|
  consChunk 288 0x80000000000001d1bb5501a37ffffffffffffdbbd7faeb597ffffffffffffd1e59807bef <|
  consChunk 288 0x7ffffffffffffee84f0794688000000000000073ffd45aa77ffffffffffffea243141296 <|
  consChunk 288 0x8000000000000055b4e1df6b7fffffffffffff64e60bdd1480000000000000d4a7b227b9 <|
  consChunk 288 0x7fffffffffffff91e93361687fffffffffffffaac68c5ce3800000000000007691d2b4b3 <|
  consChunk 288 0x7fffffffffffffd7d88d34088000000000000063344ede8b80000000000000115ab870e6 <|
  consChunk 288 0x7ffffffffffffff403d1b949800000000000003f801e884d7fffffffffffffc2863228f0 <|
  consChunk 288 0x7fffffffffffffcf8b72bd837ffffffffffffff824bcee987fffffffffffffbfb73d1999 <|
  consChunk 288 0x800000066e5548738609c40b8000000725a180f607d2ecb2800000000000000703f05a6b <|
  consChunk 288 0x8000000124d172077356cf468000000214ba45526c80c971800000042e29a003d092daea <|
  consChunk 288 0x800000000bfea2bddd52a070800000006a292468b37337c080000000b5fdd2dfbacb2d76 <|
  consChunk 288 0x8000000018c6f6cd74df56ec800000002d6c68342d912303800000004a70c88a042743a1 <|
  consChunk 288 0x80000000086ad2519247c337800000000d7452abc85a45af8000000006f1c9b511827630 <|
  consChunk 288 0x8000000007b4d739bb3e049f80000000004b6ded32f8339d800000000a89c8e22f90c560 <|
  consChunk 288 0x80000000038e9c7cdf5e8bdf8000000002c5bad526d8275a800000000182cba54dab6831 <|
  consChunk 288 0x800000000014f507a5aec3f080000000041d15fbbf2c38a880000000002a649a6a0f5368 <|
  consChunk 288 0x80000000000000002e5c84b780000000001ae1256a4da1cd8000000002de7b3bb137723b <|
  0x8000000000083083e411cf4480000000000830c61617f21d80000000000000000323b590

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4375` pass. -/
theorem node4375_first : firstCheck 4375 node4375 = true := by
  cega

/-- The fields `13` to `24` of the node `4375` pass. -/
theorem node4375_second : fieldsCheck 13 12 4375 node4375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
