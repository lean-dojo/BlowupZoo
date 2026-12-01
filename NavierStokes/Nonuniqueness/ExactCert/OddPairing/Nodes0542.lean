/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0530
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4336` to `4343` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4336` to `4343`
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

* `node4336` to `node4343`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4336_first`, `_second` to `node4343_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4336`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4336 : ℕ :=
  consChunk 288 0x800000000000024b995bfa40800000000000026abab5ed017ffffffffffffdb6e441c644 <|
  consChunk 288 0x8000000000000146710ecb387ffffffffffffe6cd81f6b7b7ffffffffffffe178c0f9a41 <|
  consChunk 288 0x7fffffffffffff46752294c7800000000000004ed061e80e7fffffffffffff0ef8353076 <|
  consChunk 288 0x800000000000003aedbecb2c7fffffffffffff9b46153c47800000000000008ad4af924b <|
  consChunk 288 0x7fffffffffffffb3a331c2c87fffffffffffffcd37253334800000000000004ef7a89da2 <|
  consChunk 288 0x7fffffffffffffe5571ed74d8000000000000047c3939508800000000000000eaa05a6b1 <|
  consChunk 288 0x7ffffffffffffff783afa8ef800000000000002b84ab96057fffffffffffffd11366185d <|
  consChunk 288 0x7fffffffffffffe2813751e47ffffffffffffffbc9da153b7fffffffffffffd631a7a104 <|
  consChunk 288 0x80000007173dc66ca227475a800000079d48f8a3b625986880000000000000031eceb9f4 <|
  consChunk 288 0x8000000169f23a844b9631188000000287755b3a2b07c1cb80000004dae2d7b41fa7177b <|
  consChunk 288 0x800000000dc31ceb432e7575800000007b599634fbb5c03780000000dc3f42459c8b466f <|
  consChunk 288 0x800000001cfb5b2cfe7cbc7480000000338658c138a244f48000000053ca2384fb07d009 <|
  consChunk 288 0x8000000009f90e72902a840b8000000010d314bd17ca2102800000000879c933e4bd9c33 <|
  consChunk 288 0x800000000a136feac89789a08000000000691d96c0c81970800000000d9d84058055e597 <|
  consChunk 288 0x8000000003e8ad266317dabf80000000037b30174b207fb58000000001a5b70fa2dad7ea <|
  consChunk 288 0x800000000014882779abc4b9800000000448747e3d507f3080000000002d0ea519c30278 <|
  consChunk 288 0x8000000000000000255bb0b280000000000c3865438041e48000000002c645955229a409 <|
  0x800000000008399a15b83d6f80000000000839a462207409800000000000000002d39ef4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4336` pass. -/
theorem node4336_first : firstCheck 4336 node4336 = true := by
  cega

/-- The fields `13` to `24` of the node `4336` pass. -/
theorem node4336_second : fieldsCheck 13 12 4336 node4336 = true := by
  cega

/-- The stored value of the node `4337`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4337 : ℕ :=
  consChunk 288 0x8000000000000257339037cb8000000000000278f8f7d48c7ffffffffffffda81296b6e6 <|
  consChunk 288 0x800000000000014aea0f2cc17ffffffffffffe66f8d8e3ab7ffffffffffffe0f69406161 <|
  consChunk 288 0x7fffffffffffff439cb949d0800000000000004ff094676d7fffffffffffff0ba0c03558 <|
  consChunk 288 0x800000000000003bdc5640c07fffffffffffff9980759115800000000000008d24b9e68e <|
  consChunk 288 0x7fffffffffffffb28248bc677fffffffffffffcc215bc53080000000000000504b083d4c <|
  consChunk 288 0x7fffffffffffffe4f8b69c0b8000000000000048ae79027a800000000000000ed4190fc1 <|
  consChunk 288 0x7ffffffffffffff76f814059800000000000002c140466fe7fffffffffffffd099879d19 <|
  consChunk 288 0x7fffffffffffffe1ebc468b27ffffffffffffffbbd077fb57fffffffffffffd5925d60b8 <|
  consChunk 288 0x8000000713b9224a6af85036800000079b2274acb4365e5880000000000000032ddccea3 <|
  consChunk 288 0x800000016814fe76255dce4180000002848825db3d843ea980000004d6d753a63876dd50 <|
  consChunk 288 0x800000000db716dd0141979d800000007ae16ddb0e792f1480000000db2f75fb184f761b <|
  consChunk 288 0x800000001ce57824a6bc968a8000000033653c07ed4236f780000000539078b8cdce9b08 <|
  consChunk 288 0x8000000009ef6640441431b48000000010bf843adaab40e58000000008716f33bb6d9ff7 <|
  consChunk 288 0x800000000a006da170de9293800000000068270ad70be941800000000d883ce765e5c4fc <|
  consChunk 288 0x8000000003e57a09cfd7bf1c800000000374eb404f63a4108000000001a37a1f12d41cc6 <|
  consChunk 288 0x80000000001464fa9c4064b9800000000447df2a7a90721e80000000002cfcb0cbfeb8bb <|
  consChunk 288 0x8000000000000000257d622780000000000c313189a48bed8000000002c6deed5ccf7726 <|
  0x8000000000083a1418b9211f8000000000083a1fbdc5e480800000000000000002d636c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4337` pass. -/
theorem node4337_first : firstCheck 4337 node4337 = true := by
  cega

/-- The fields `13` to `24` of the node `4337` pass. -/
theorem node4337_second : fieldsCheck 13 12 4337 node4337 = true := by
  cega

/-- The stored value of the node `4338`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4338 : ℕ :=
  consChunk 288 0x8000000000000262b84ff5428000000000000287257adba77ffffffffffffd994e0b1d18 <|
  consChunk 288 0x800000000000014f57b74ff17ffffffffffffe6129e2ba9d7ffffffffffffe075a8c5aac <|
  consChunk 288 0x7fffffffffffff40c89984ab80000000000000510ed2cca57fffffffffffff084fe80001 <|
  consChunk 288 0x800000000000003cc80fdbc27fffffffffffff97bec487c9800000000000008f70d455ef <|
  consChunk 288 0x7fffffffffffffb1653a47487fffffffffffffcb0dad9a0580000000000000519a6963bd <|
  consChunk 288 0x7fffffffffffffe49ae6fb868000000000000049962eed5b800000000000000efd435fed <|
  consChunk 288 0x7ffffffffffffff75b844369800000000000002ca2df9ae77fffffffffffffd02140ce95 <|
  consChunk 288 0x7fffffffffffffe1568541f27ffffffffffffffbaffe0d147fffffffffffffd4f2e05301 <|
  consChunk 288 0x800000071026aef050bfc2a28000000798ed3d19d6a2273480000000000000033d706066 <|
  consChunk 288 0x80000001663821673c4e7aa580000002819904ea2b3cfe1b80000004d2c3e5296ff4a9ea <|
  consChunk 288 0x800000000dab148eb40f4e29800000007a6990d3719b505680000000da206818979de1b9 <|
  consChunk 288 0x800000001ccf2db34d640bdd800000003343a7b6d76c35238000000053568bc88b0679c7 <|
  consChunk 288 0x8000000009e5b2cbc54b65648000000010abacce85005dbd800000000868f2ea293ad290 <|
  consChunk 288 0x8000000009ed8f25bb2a57368000000000673270ff907f11800000000d72dd624a95240c <|
  consChunk 288 0x8000000003e26529bb6adb0280000000036ec031f2b105ec8000000001a14e00f45cdbba <|
  consChunk 288 0x80000000001440120e834cfb8000000004474395667e994a80000000002cebe52bd4264c <|
  consChunk 288 0x8000000000000000259ffd6c80000000000c2dd33425542a8000000002c777340cb0d781 <|
  0x8000000000083a837f40d70e8000000000083a907e459206800000000000000002d8c877

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4338` pass. -/
theorem node4338_first : firstCheck 4338 node4338 = true := by
  cega

/-- The fields `13` to `24` of the node `4338` pass. -/
theorem node4338_second : fieldsCheck 13 12 4338 node4338 = true := by
  cega

/-- The stored value of the node `4339`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4339 : ℕ :=
  consChunk 288 0x800000000000026e26b2adc180000000000002953f399ad87ffffffffffffd8a979c7243 <|
  consChunk 288 0x8000000000000153b9ab84d17ffffffffffffe5b6bb761747ffffffffffffdff609ee281 <|
  consChunk 288 0x7fffffffffffff3df914fe9e80000000000000522b01a82a7fffffffffffff0505f8ba20 <|
  consChunk 288 0x800000000000003db0c82e977fffffffffffff96014265ed8000000000000091b8adb148 <|
  consChunk 288 0x7fffffffffffffb04c1e363d7fffffffffffffc9fc2db4228000000000000052e5a3bee0 <|
  consChunk 288 0x7fffffffffffffe43db5449a800000000000004a7aa943e8800000000000000f25820af5 <|
  consChunk 288 0x7ffffffffffffff747afce6d800000000000002d3130c7307fffffffffffffcfaa93d96b <|
  consChunk 288 0x7fffffffffffffe0c19d80c47ffffffffffffffba2b0002e7fffffffffffffd453495cf5 <|
  consChunk 288 0x800000070c864e2274e4a2538000000796a92fa74e3fef6c80000000000000034d936c8d <|
  consChunk 288 0x80000001645b9313ce81278d800000027ea7e928d46f8a9f80000004cea877f60f9813c8 <|
  consChunk 288 0x800000000d9f148b006ab3918000000079f1f2eab9aee53d80000000d9120876074aed6c <|
  consChunk 288 0x800000001cb87921102fcbc680000000332196844c7a2a2c80000000531c53ad09072df9 <|
  consChunk 288 0x8000000009dbf42516006c8b8000000010978de2312d9818800000000860536f67e9ad5f <|
  consChunk 288 0x8000000009dad4a04fce9e4e8000000000663fea621f12bc800000000d5d6663267a917e <|
  consChunk 288 0x8000000003df6c779550c26b800000000368ae5f694dfc7380000000019f32e969345091 <|
  consChunk 288 0x80000000001419a494778fd6800000000446a075dc88f3f580000000002cdc180532d098 <|
  consChunk 288 0x800000000000000025c389eb80000000000c2eacbc37388a8000000002c80eb8001aac10 <|
  0x8000000000083ae858c778118000000000083af6b3147cf9800000000000000002db5401

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4339` pass. -/
theorem node4339_first : firstCheck 4339 node4339 = true := by
  cega

/-- The fields `13` to `24` of the node `4339` pass. -/
theorem node4339_second : fieldsCheck 13 12 4339 node4339 = true := by
  cega

/-- The stored value of the node `4340`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4340 : ℕ :=
  consChunk 288 0x80000000000002797e0c494080000000000002a3456df2d97ffffffffffffd7bf00b9b0d <|
  consChunk 288 0x80000000000001580fb916407ffffffffffffe55bea34e447ffffffffffffdf77bef4c39 <|
  consChunk 288 0x7fffffffffffff3b2e5f7284800000000000005345114df97fffffffffffff01c31c9380 <|
  consChunk 288 0x800000000000003e966884c67fffffffffffff94481b007b8000000000000093fc0e5c9e <|
  consChunk 288 0x7fffffffffffffaf36fd18757fffffffffffffc8ecec341380000000000000542ca07904 <|
  consChunk 288 0x7fffffffffffffe3e11df763800000000000004b5be652ee800000000000000f4ccec83f <|
  consChunk 288 0x7ffffffffffffff733fd4195800000000000002dbef4bb127fffffffffffffcf357f8326 <|
  consChunk 288 0x7fffffffffffffe02d2b462d7ffffffffffffffb951291fb7fffffffffffffd3b3aa630e <|
  consChunk 288 0x8000000708d83f2ba0f08df7800000079456829250c96b1a80000000000000035e4d089e <|
  consChunk 288 0x80000001627f659c6cc11530800000027bb4f6a9ad6b53ef80000004ca8546600db918b6 <|
  consChunk 288 0x800000000d9316f4d399ae9b80000000797a95f3efb84b2b80000000d8045e4e358d4def <|
  consChunk 288 0x800000001ca15c6ed4e3b0a68000000032ff0a60f8ba96108000000052e1d18788779a00 <|
  consChunk 288 0x8000000009d22a71529638f68000000010832a4cbff6966c8000000008579197c511d7c8 <|
  consChunk 288 0x8000000009c83f7cdb26a8418000000000654f734fd90f65800000000d47db8d4c74f217 <|
  consChunk 288 0x8000000003dc8e9143475a89800000000362b5579750fd8c80000000019d299eb26b742a <|
  consChunk 288 0x800000000013f1e6e292c6b9800000000445f5032e03694b80000000002ccd1fbf6643cb <|
  consChunk 288 0x800000000000000025e80f3780000000000c34126bd5ff3d8000000002c8a5fb0fa75b5a <|
  0x8000000000083b42e39f20198000000000083b529a81b622800000000000000002ddd946

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4340` pass. -/
theorem node4340_first : firstCheck 4340 node4340 = true := by
  cega

/-- The fields `13` to `24` of the node `4340` pass. -/
theorem node4340_second : fieldsCheck 13 12 4340 node4340 = true := by
  cega

/-- The stored value of the node `4341`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4341 : ℕ :=
  consChunk 288 0x8000000000000284bdf543a280000000000002b13799b9947ffffffffffffd6d57d48db0 <|
  consChunk 288 0x800000000000015c59db98f97ffffffffffffe5022befd9a7ffffffffffffdefacb9fd63 <|
  consChunk 288 0x7fffffffffffff38688abc9880000000000000545cff58a77ffffffffffffefe87575b91 <|
  consChunk 288 0x800000000000003f78e863a57fffffffffffff9293633dac80000000000000963adb8ae7 <|
  consChunk 288 0x7fffffffffffffae25ce75157fffffffffffffc7dff5d89980000000000000556f5c3e85 <|
  consChunk 288 0x7fffffffffffffe38513c80e800000000000004c39f017c7800000000000000f731f4687 <|
  consChunk 288 0x7ffffffffffffff720686f93800000000000002e4c32ba297fffffffffffffcec1fe9276 <|
  consChunk 288 0x7fffffffffffffdf994644db7ffffffffffffffb871e3af87fffffffffffffd3140d26ae <|
  consChunk 288 0x80000007051d17896ac1e3c58000000791f5bd3d11d079e880000000000000036fa122a8 <|
  consChunk 288 0x8000000160a3cb62fc1c91138000000278c0817cfc612e8d80000004c65ad3c8731ea52b <|
  consChunk 288 0x800000000d871d6ae54d214380000000790388d0e32a07ca80000000d6f786bbd01ce380 <|
  consChunk 288 0x800000001c89de00b713bcd18000000032dc0bf5129489228000000052a70fe5a7ba6937 <|
  consChunk 288 0x8000000009c855f404e8d97e80000000106e880dbdeda6dd80000000084eafd4cedeacc8 <|
  consChunk 288 0x8000000009b5d25035ce539380000000006460ea1a30979c800000000d3242fa6f5b7236 <|
  consChunk 288 0x8000000003d9caab80211c2580000000035cd4cc53f5e78080000000019b3360e53c9b76 <|
  consChunk 288 0x800000000013c909a765755280000000044540f3a9aad24480000000002cbed116fb1674 <|
  consChunk 288 0x8000000000000000260d950b80000000000c3e4a3524855e8000000002c93db35d4a25fa <|
  0x8000000000083b9386c7189a8000000000083ba49b898689800000000000000002e0582e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4341` pass. -/
theorem node4341_first : firstCheck 4341 node4341 = true := by
  cega

/-- The fields `13` to `24` of the node `4341` pass. -/
theorem node4341_second : fieldsCheck 13 12 4341 node4341 = true := by
  cega

/-- The stored value of the node `4342`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4342 : ℕ :=
  consChunk 288 0x800000000000028fe643e1b280000000000002bf157fa1527ffffffffffffd5ecf351f3e <|
  consChunk 288 0x800000000000016098381e237ffffffffffffe4a97f436957ffffffffffffde7f3064e5b <|
  consChunk 288 0x7fffffffffffff35a78a8c21800000000000005572d538487ffffffffffffefb528a9ae2 <|
  consChunk 288 0x8000000000000040584c03927fffffffffffff90e31b8ca08000000000000098751418b4 <|
  consChunk 288 0x7fffffffffffffad187aa2347fffffffffffffc6d554384e8000000000000056ade5262c <|
  consChunk 288 0x7fffffffffffffe32980dbab800000000000004d14db09f7800000000000000f9865c355 <|
  consChunk 288 0x7ffffffffffffff70cef2ce3800000000000002ed8fb371c7fffffffffffffce50081592 <|
  consChunk 288 0x7fffffffffffffdf0600463f7ffffffffffffffb78ce3ddf7fffffffffffffd274742255 <|
  consChunk 288 0x800000070155a8d179990eed800000078f879f219697fee280000000000000038190de14 <|
  consChunk 288 0x800000015ec90ddd31afb8368000000275caffe6631c84fe80000004c229d72583a5af58 <|
  consChunk 288 0x800000000d7b2a98c10003d480000000788ce3a3c41a58dc80000000d5ebae719111aa3e <|
  consChunk 288 0x800000001c720754913f0f548000000032b8a8a85ef69cdf80000000526c1ffa467b2d4a <|
  consChunk 288 0x8000000009be7711a9932e65800000001059af5b19b141db800000000845b1bcf6f68723 <|
  consChunk 288 0x8000000009a3907a8820ef3e800000000063741c8af7ee12800000000d1ca47113a71ff8 <|
  consChunk 288 0x8000000003d72059e49a8ead8000000003570c9199be558080000000019951b3b49b65d0 <|
  consChunk 288 0x8000000000139f3a5ef161928000000004448464d632eb3380000000002cb0fdbc533d37 <|
  consChunk 288 0x80000000000000002634234c80000000000c4d8e3b2afd568000000002c9d6becfe512b9 <|
  0x8000000000083bdab675ab038000000000083bed2a5f3c59800000000000000002e2d0a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4342` pass. -/
theorem node4342_first : firstCheck 4342 node4342 = true := by
  cega

/-- The fields `13` to `24` of the node `4342` pass. -/
theorem node4342_second : fieldsCheck 13 12 4342 node4342 = true := by
  cega

/-- The stored value of the node `4343`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4343 : ℕ :=
  consChunk 288 0x800000000000029af6f7f5b380000000000002ccdf0dec837ffffffffffffd505641762e <|
  consChunk 288 0x8000000000000164cb0f59fe7ffffffffffffe451e0d66827ffffffffffffde04eb7e251 <|
  consChunk 288 0x7fffffffffffff32eb3ed3f6800000000000005686a41f3a7ffffffffffffef824814386 <|
  consChunk 288 0x800000000000004134a019d07fffffffffffff8f3736c488800000000000009aaac7badc <|
  consChunk 288 0x7fffffffffffffac0edfcf557fffffffffffffc5cd0ea88a8000000000000057e854f402 <|
  consChunk 288 0x7fffffffffffffe2ce49f9ee800000000000004decc29faf800000000000000fbc9264cd <|
  consChunk 288 0x7ffffffffffffff6f9905a1c800000000000002f656455c17fffffffffffffcddf907839 <|
  consChunk 288 0x7fffffffffffffde736700707ffffffffffffffb6a1f90767fffffffffffffd1d4dd3276 <|
  consChunk 288 0x80000006fd82d99e4025bc00800000078d0cfaa41b4782168000000000000003941b75a7 <|
  consChunk 288 0x800000015cef7f6dd8d7df6e8000000272d4f531d3e705de80000004bdf31a6b60094518 <|
  consChunk 288 0x800000000d6f418e32cab750800000007816c20518d3d7d380000000d4e10818c09b74e6 <|
  consChunk 288 0x800000001c59e30cdbb9284f800000003294efa35c3bd44a8000000052311568f505730c <|
  consChunk 288 0x8000000009b48e4aed60da8a800000001044a936ae118c1480000000083c9b543a7973c9 <|
  consChunk 288 0x8000000009917d9af3e90e7180000000006288d91373435a800000000d07083efe32402b <|
  consChunk 288 0x8000000003d48f42021fb49a8000000003515c94eb438e25800000000197861705d64278 <|
  consChunk 288 0x80000000001374a6ad313972800000000443bfb28a93c34780000000002ca374502878d6 <|
  consChunk 288 0x8000000000000000265bc20480000000000c621145bac83d8000000002ca720b4640d06a <|
  0x8000000000083c18e1b6bcbd8000000000083c2cb60bbf60800000000000000002e5428c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4343` pass. -/
theorem node4343_first : firstCheck 4343 node4343 = true := by
  cega

/-- The fields `13` to `24` of the node `4343` pass. -/
theorem node4343_second : fieldsCheck 13 12 4343 node4343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
