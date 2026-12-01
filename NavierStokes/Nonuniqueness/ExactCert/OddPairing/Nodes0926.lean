/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0914
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7408` to `7415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7408` to `7415`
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

* `node7408` to `node7415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7408_first`, `_second` to `node7415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7408 : ℕ :=
  consChunk 288 0x7ffffffffffff43442139b227fffffffffffee1fd2cd5674800000000000146343fcb625 <|
  consChunk 288 0x7ffffffffffffa715eb091dc800000000000051d1eb223ea800000000000067daade37b0 <|
  consChunk 288 0x800000000000023f2b24affb7ffffffffffffec1b27af38280000000000003ff78ae44c5 <|
  consChunk 288 0x7fffffffffffff0b738629ec80000000000002394abefe717ffffffffffffdda04222b43 <|
  consChunk 288 0x80000000000000a43b10e9048000000000000112cb2e19117ffffffffffffed42ef1589f <|
  consChunk 288 0x80000000000000a9a52a06327fffffffffffff2ef5f4b2f67ffffffffffffffb1533961d <|
  consChunk 288 0x8000000000000033c0a9802e7ffffffffffffeffecec668c80000000000000fde6af7a7b <|
  consChunk 288 0x800000000000003ac539d39f80000000000000220cc4840f8000000000000066d9ee31f9 <|
  consChunk 288 0x800000035debb11243cb54d08000000392dc2a05551c16b680000000000000043892d7cf <|
  consChunk 288 0x800000006fe87437a695926880000000b71a52101f9adbce80000001d14cf4f397c7f14e <|
  consChunk 288 0x800000000518d4e75871408e8000000031e88228099a0f0f800000005e6226feacc551e3 <|
  consChunk 288 0x800000000b837e2987b3da1480000000136146b647807620800000001a1c86326b0cd702 <|
  consChunk 288 0x80000000034cc294e3c7ffca8000000004f99974bbf412d48000000002f3db718617cc0f <|
  consChunk 288 0x8000000003c4d3db1dbf9921800000000018bf372273341980000000039d70a41be71570 <|
  consChunk 288 0x8000000001eb391ec2d7c65d8000000001cebc52780920438000000000ee2bdb639234fd <|
  consChunk 288 0x8000000000128c9921425aeb800000000174bc708619d6a5800000000036d8379ffd8a3d <|
  consChunk 288 0x80000000000000100f04ed9980000000000ceed0035cc9758000000000f9631b8d6dde83 <|
  0x80000000000a34f091859cf180000000000a2f8b3bfcd5308000000000000000207c6df9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7408` pass. -/
theorem node7408_first : firstCheck 7408 node7408 = true := by
  cega

/-- The fields `13` to `24` of the node `7408` pass. -/
theorem node7408_second : fieldsCheck 13 12 7408 node7408 = true := by
  cega

/-- The stored value of the node `7409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7409 : ℕ :=
  consChunk 288 0x7ffffffffffff439bbb1db267fffffffffffee3b42f1d64480000000000014362e207c32 <|
  consChunk 288 0x7ffffffffffffa789d7704568000000000000519ec769c89800000000000067f9e2e835e <|
  consChunk 288 0x80000000000002410266671f7ffffffffffffec0f92e66c080000000000003ff7a3d10af <|
  consChunk 288 0x7fffffffffffff0a286595b2800000000000023612e29c337ffffffffffffdde9c514926 <|
  consChunk 288 0x80000000000000a4ff091f228000000000000111f05c34237ffffffffffffed185f26611 <|
  consChunk 288 0x80000000000000a69b4e34087fffffffffffff31b3b1fc0c7ffffffffffffff929854c8e <|
  consChunk 288 0x800000000000003281157c687ffffffffffffeff97525c1d80000000000000fbf003b980 <|
  consChunk 288 0x80000000000000382049f365800000000000002256952470800000000000006aa15905a7 <|
  consChunk 288 0x800000035e005c63caab52fb8000000396462ede17bd332b8000000000000002e412f3ce <|
  consChunk 288 0x800000006fdd137d2703dc5080000000b79fe74f34b2b74380000001d2598eb05c367938 <|
  consChunk 288 0x80000000051cdf4f331b9de28000000032241eb1775b39f1800000005e6b96a01cb8ec7d <|
  consChunk 288 0x800000000b8e3545bdb11edb80000000134f009b996727a3800000001a27ac00bc458229 <|
  consChunk 288 0x80000000034f35beb693808a800000000501f5559fbcf8818000000002fa295eacbe784e <|
  consChunk 288 0x8000000003befdac6cc93299800000000018be2d6087be9f80000000039b0aad8bf6a39e <|
  consChunk 288 0x8000000001f1e065cee514228000000001cf61470e3a46e68000000000ed2750d547db7c <|
  consChunk 288 0x800000000012e213e0cbec04800000000176fe2bed12e6f080000000003691314724b569 <|
  consChunk 288 0x800000000000000fbdd77a1680000000000cd21f31f830b38000000000f5d519e949be38 <|
  0x80000000000a33b34bd46e3f80000000000a2e6504e35f16800000000000000020121a40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7409` pass. -/
theorem node7409_first : firstCheck 7409 node7409 = true := by
  cega

/-- The fields `13` to `24` of the node `7409` pass. -/
theorem node7409_second : fieldsCheck 13 12 7409 node7409 = true := by
  cega

/-- The stored value of the node `7410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7410 : ℕ :=
  consChunk 288 0x7ffffffffffff43f77ad823e7fffffffffffee56a1a062ad800000000000140965e8daac <|
  consChunk 288 0x7ffffffffffffa7fe283b8f48000000000000516ace41e0a80000000000006815a655b3b <|
  consChunk 288 0x8000000000000242ccf8661a7ffffffffffffec04d54e0ae80000000000003ff53ae38ff <|
  consChunk 288 0x7fffffffffffff08f8c12ed58000000000000232c907dc1a7ffffffffffffde321c5858a <|
  consChunk 288 0x80000000000000a5d31c8c8280000000000001110f0648f87ffffffffffffecef15ed02a <|
  consChunk 288 0x80000000000000a390af95217fffffffffffff3462371b6c7ffffffffffffff751f7c6ff <|
  consChunk 288 0x800000000000003144978d007ffffffffffffeff690ad9ec80000000000000f9f98afcc1 <|
  consChunk 288 0x8000000000000035a07dfbdf80000000000000228a1dfe21800000000000006e60cfbc15 <|
  consChunk 288 0x800000035e2cc631dc092dd48000000399bd90e1e342696580000000000000019978d7ee <|
  consChunk 288 0x800000006fd55033ea027abf80000000b82a754dd7cf5b0880000001d36ff10515edad50 <|
  consChunk 288 0x8000000005211f3cfc8e61a1800000003260bd83b56589bb800000005e762b7a4c3f5505 <|
  consChunk 288 0x800000000b98b030e6ebad8e80000000133d1931b1acc838800000001a343c81367171a3 <|
  consChunk 288 0x800000000351b5442dc7f7ea80000000050ab5164e6ae87180000000030084b8c160c0e4 <|
  consChunk 288 0x8000000003b9273e312c9396800000000018c2039f7b6a2980000000039901a5d320d018 <|
  consChunk 288 0x8000000001f87c92f8ac1c398000000001d00662b179203a8000000000ec040ca5a81fdd <|
  consChunk 288 0x800000000013354d7987d0a380000000017981298b21e5ab8000000000364464f28d9acf <|
  consChunk 288 0x800000000000000f6e6837d280000000000cb667a9401b1c8000000000f2578954a940e6 <|
  0x80000000000a326f518b543780000000000a2d379531a1da80000000000000001fa8d053

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7410` pass. -/
theorem node7410_first : firstCheck 7410 node7410 = true := by
  cega

/-- The fields `13` to `24` of the node `7410` pass. -/
theorem node7410_second : fieldsCheck 13 12 7410 node7410 = true := by
  cega

/-- The stored value of the node `7411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7411 : ℕ :=
  consChunk 288 0x7ffffffffffff4457655fccf7fffffffffffee71f1a2fc9780000000000013dce8df6a81 <|
  consChunk 288 0x7ffffffffffffa872e624ac780000000000005135f223e8d8000000000000682df520b4b <|
  consChunk 288 0x80000000000002448a28eff07ffffffffffffebfaf09016e80000000000003ff054b113a <|
  consChunk 288 0x7fffffffffffff07e429d5a4800000000000022f6dc4204e7ffffffffffffde7951ebcd9 <|
  consChunk 288 0x80000000000000a6b64431d980000000000001102746ea607ffffffffffffecc71bedabe <|
  consChunk 288 0x80000000000000a0862f865c7fffffffffffff37018d5ee27ffffffffffffff58e47a42b <|
  consChunk 288 0x80000000000000300bc4e6557ffffffffffffeff6155944280000000000000f8034f5ea9 <|
  consChunk 288 0x8000000000000033458b4a3c8000000000000022a83f2af880000000000000721722899a <|
  consChunk 288 0x800000035e70a1e75cf6e710800000039d420fbee57b265f8000000000000000595067eb <|
  consChunk 288 0x800000006fd11fea0e68232580000000b8b9f21fb01c24e480000001d4900a721243c2c1 <|
  consChunk 288 0x800000000525938cf5c3350a80000000329e56d8323c6738800000005e81e0f2211bed48 <|
  consChunk 288 0x800000000ba2ec373a0c532480000000132b931716d2b7c1800000001a42337ab33fe3b1 <|
  consChunk 288 0x800000000354411e1ae38d9c800000000513d6776a60daad800000000306ebac5f69a03c <|
  consChunk 288 0x8000000003b3527e474fc9a9800000000018ca94496a5b53800000000397557084c657a4 <|
  consChunk 288 0x8000000001ff09f9a7e1183a8000000001d0ab8f89c0f8ac8000000000eac31ef89e41bb <|
  consChunk 288 0x80000000001385b8511d044a80000000017c453915cc8369800000000035f270ee63ed3c <|
  consChunk 288 0x800000000000000f20ac740a80000000000c9c0067f7c3f18000000000eeec0659ad79fc <|
  0x80000000000a3124a597a32980000000000a2c02f33254ee80000000000000001f408ed7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7411` pass. -/
theorem node7411_first : firstCheck 7411 node7411 = true := by
  cega

/-- The fields `13` to `24` of the node `7411` pass. -/
theorem node7411_second : fieldsCheck 13 12 7411 node7411 = true := by
  cega

/-- The stored value of the node `7412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7412 : ℕ :=
  consChunk 288 0x7ffffffffffff44bb8451ef47fffffffffffee8d35f351ac80000000000013b0b44f0da7 <|
  consChunk 288 0x7ffffffffffffa8e81df3d6a8000000000000510021a5ee680000000000006842c7c7c40 <|
  consChunk 288 0x8000000000000246391180477ffffffffffffebf1e78ad5580000000000003fe8f1d10d3 <|
  consChunk 288 0x7fffffffffffff06ea4d1401800000000000022c017d54207ffffffffffffdebf7308fc0 <|
  consChunk 288 0x80000000000000a7a75d2797800000000000010f393bf6967ffffffffffffeca07b8022f <|
  consChunk 288 0x800000000000009d7c8ce7517fffffffffffff3991d265557ffffffffffffff3de1e32bf <|
  consChunk 288 0x800000000000002ed739a1fa7ffffffffffffeff7f82c16580000000000000f60d5d93bd <|
  consChunk 288 0x80000000000000310f1801e68000000000000022b1e891de8000000000000075c3216e60 <|
  consChunk 288 0x800000035ecb9256bb6655ff80000003a0d35a9707d0ccd27fffffffffffffff240dcf8e <|
  consChunk 288 0x800000006fd0748210b91e4a80000000b94e4efc1360691a80000001d5b9bea030e74d48 <|
  consChunk 288 0x80000000052a3aee72f7d0fa8000000032dce0c103a8dd4f800000005e8eaead4efbdca2 <|
  consChunk 288 0x800000000bace609de1a7b0180000000131a6fd6ac24a9ef800000001a518bbc916051da <|
  consChunk 288 0x800000000356d93f7a03adb780000000051d56e75778a3b980000000030d5c2da4649beb <|
  consChunk 288 0x8000000003ad8133913fcf3d800000000018d7b4ac55a24880000000039605c05cac5366 <|
  consChunk 288 0x80000000020584c37f8487e88000000001d150b146ccd1a48000000000e96590e16470ec <|
  consChunk 288 0x800000000013d2d11e5c97d880000000017f4a14bc3ec73e8000000000359bf6998f6b69 <|
  consChunk 288 0x800000000000000ed499c52c80000000000c833941cbac218000000000eb940e0a8737aa <|
  0x80000000000a2fd313b87a6f80000000000a2ac6eded13c980000000000000001ed95468

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7412` pass. -/
theorem node7412_first : firstCheck 7412 node7412 = true := by
  cega

/-- The fields `13` to `24` of the node `7412` pass. -/
theorem node7412_second : fieldsCheck 13 12 7412 node7412 = true := by
  cega

/-- The stored value of the node `7413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7413 : ℕ :=
  consChunk 288 0x7ffffffffffff4523e3e640b7fffffffffffeea8719be3718000000000001384c5635409 <|
  consChunk 288 0x7ffffffffffffa95ddece57f800000000000050c9493925180000000000006854142b074 <|
  consChunk 288 0x8000000000000247d8adf1337ffffffffffffebe9bdcb41d80000000000003fdf106185a <|
  consChunk 288 0x7fffffffffffff060aea730a8000000000000228847b00697ffffffffffffdf048ede25b <|
  consChunk 288 0x80000000000000a8a534f184800000000000010e45055a3b7ffffffffffffec7b3feec9c <|
  consChunk 288 0x800000000000009a746dfcbb7fffffffffffff3c133191007ffffffffffffff24117f22a <|
  consChunk 288 0x800000000000002da7933c8d7ffffffffffffeffc2eb405780000000000000f417c3d2c9 <|
  consChunk 288 0x800000000000002efcbd15048000000000000022a813ed4a800000000000007963a05ccf <|
  consChunk 288 0x800000035f3d3389569b2b5580000003a4711874ff711cb37ffffffffffffffdfa125160 <|
  consChunk 288 0x800000006fd33f05a319087980000000b9e77c3ba90ac5db80000001d6eced5489165fa9 <|
  consChunk 288 0x80000000052f140ec46c821e80000000331c5092175c5180800000005e9c8ad8fa73f6cc <|
  consChunk 288 0x800000000bb69a2b2c69da5d800000001309b0a2e647f71c800000001a624019bf405c2e <|
  consChunk 288 0x8000000003597d991409e74380000000052733bd8ef1bce1800000000313d41606d51b0f <|
  consChunk 288 0x8000000003a7b519eaacd917800000000018e935edbcb02e800000000395124646f39e55 <|
  consChunk 288 0x80000000020be907975c58528000000001d1f5a8a6db02868000000000e7ec73744ad0af <|
  consChunk 288 0x8000000000141c1e03f7eaa08000000001828f6d1b792a69800000000035419689ffe937 <|
  consChunk 288 0x800000000000000e8a2608ad80000000000c6c5a56af2fdd8000000000e85104e40de349 <|
  0x80000000000a2e7a35c45dbd80000000000a2983226c632080000000000000001e7846d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7413` pass. -/
theorem node7413_first : firstCheck 7413 node7413 = true := by
  cega

/-- The fields `13` to `24` of the node `7413` pass. -/
theorem node7413_second : fieldsCheck 13 12 7413 node7413 = true := by
  cega

/-- The stored value of the node `7414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7414 : ℕ :=
  consChunk 288 0x7ffffffffffff459090360ae7fffffffffffeec3a78e4c05800000000000135919527907 <|
  consChunk 288 0x7ffffffffffffa9d437f52d580000000000005091557d4c580000000000006861d00371a <|
  consChunk 288 0x800000000000024967fb41017ffffffffffffebe276d8d6b80000000000003fd2ae0cc12 <|
  consChunk 288 0x7fffffffffffff0545c537608000000000000224f6fccd2a7ffffffffffffdf48b4d69dd <|
  consChunk 288 0x80000000000000a9ae99cf87800000000000010d4ac3758c7ffffffffffffec57744788f <|
  consChunk 288 0x80000000000000976e6d905e7fffffffffffff3e85db67007ffffffffffffff0b6cd207c <|
  consChunk 288 0x800000000000002c7d693be27fffffffffffff002ae5f2c180000000000000f2229064a3 <|
  consChunk 288 0x800000000000002d0e08e35d80000000000000228bbcfde2800000000000007cf77ca702 <|
  consChunk 288 0x800000035fc525ed9119448c80000003a81af26b9d3009227ffffffffffffffcdbb29080 <|
  consChunk 288 0x800000006fd972a77ed8a68c80000000ba856d84dd5a3baa80000001d8297a2c28ae35f8 <|
  consChunk 288 0x8000000005341dc474ad572180000000335c9c74d033a0f9800000005eab6cc222a7a9ed <|
  consChunk 288 0x800000000bc0056d87ef9ff18000000012f95720489fb970800000001a744c618c1ce845 <|
  consChunk 288 0x80000000035c2e1df3a949d48000000005316a783ac3c04780000000031a51485257cb42 <|
  consChunk 288 0x8000000003a1f00046756f08800000000018fee5a5a9660c8000000003947add09675b58 <|
  consChunk 288 0x80000000021232e766e6c5038000000001d29a57996a082c8000000000e658f1a4caf511 <|
  consChunk 288 0x800000000014612d7950b59880000000018614f4acd6c362800000000034e3ecf95ff041 <|
  consChunk 288 0x800000000000000e414760fd80000000000c57a373db8bda8000000000e5243deffb210f <|
  0x80000000000a2d1989e6c10680000000000a283711fbab0680000000000000001e232908

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7414` pass. -/
theorem node7414_first : firstCheck 7414 node7414 = true := by
  cega

/-- The fields `13` to `24` of the node `7414` pass. -/
theorem node7414_second : fieldsCheck 13 12 7414 node7414 = true := by
  cega

/-- The stored value of the node `7415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7415 : ℕ :=
  consChunk 288 0x7ffffffffffff46019278d487fffffffffffeededa789c7e800000000000132dad882a3f <|
  consChunk 288 0x7ffffffffffffaa4b3678fb680000000000005058359e61e8000000000000686bf366db7 <|
  consChunk 288 0x800000000000024ae616d9377ffffffffffffebdc157cb3c80000000000003fc3ca19633 <|
  consChunk 288 0x7fffffffffffff049a95cc22800000000000022159514fe77ffffffffffffdf8bf2d916a <|
  consChunk 288 0x80000000000000aac26b5347800000000000010c4a957b6b7ffffffffffffec35222515e <|
  consChunk 288 0x80000000000000946b28588d7fffffffffffff40e9fcd0cc7fffffffffffffef3eda6eaa <|
  consChunk 288 0x800000000000002b5945b12d7fffffffffffff00b6bcd1d580000000000000f02dd02bab <|
  consChunk 288 0x800000000000002b4281ecf880000000000000225dd99aef80000000000000807da26f89 <|
  consChunk 288 0x8000000360631877886ea50480000003abd09d2ddfcc98807ffffffffffffffbc93cfa96 <|
  consChunk 288 0x800000006fe3074d2c3ac24080000000bb281d406267c03e80000001d96f53744a8c1396 <|
  consChunk 288 0x8000000005395731a4fceea880000000339dbccf8e10aeba800000005ebb4f2fcec8c677 <|
  consChunk 288 0x800000000bc925696444b92f8000000012e9661285883b1f800000001a87ae20bbeb5590 <|
  consChunk 288 0x80000000035eeac7b4b6fc8d80000000053bf8ef25d0c623800000000320d1d34db76ed3 <|
  consChunk 288 0x80000000039c33e212eb8b1b800000000019188dfa4ffb4d8000000003943fa8559845e4 <|
  consChunk 288 0x8000000002185eabd775c89e8000000001d33ea51858bcd38000000000e4ac60863395a3 <|
  consChunk 288 0x800000000014a1957ba8045f800000000189da6821e6f8e6800000000034838f240a27f0 <|
  consChunk 288 0x800000000000000df9f4337e80000000000c454b569f04bd8000000000e20f007e56446f <|
  0x80000000000a2bb089a54e8d80000000000a26e2392ced0080000000000000001dcec0a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7415` pass. -/
theorem node7415_first : firstCheck 7415 node7415 = true := by
  cega

/-- The fields `13` to `24` of the node `7415` pass. -/
theorem node7415_second : fieldsCheck 13 12 7415 node7415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
