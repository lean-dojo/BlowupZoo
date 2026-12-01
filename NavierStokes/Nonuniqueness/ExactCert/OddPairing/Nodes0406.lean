/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0394
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3248` to `3255` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3248` to `3255`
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

* `node3248` to `node3255`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3248_first`, `_second` to `node3255_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3248`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3248 : ℕ :=
  consChunk 288 0x80000000000002a34ebf95168000000000000179dc9a9eb57ffffffffffff807ab0eda96 <|
  consChunk 288 0x80000000000001f87b5ed1907fffffffffffff79f1d0e9fe7fffffffffffff7e16f3e1e4 <|
  consChunk 288 0x7ffffffffffffec4fcaae8b78000000000000009a6c7bcb580000000000000d81e6cdd2d <|
  consChunk 288 0x80000000000000cb9386900480000000000000e6f7ffe3dc8000000000000092b9a36395 <|
  consChunk 288 0x7fffffffffffff6e72a57d447fffffffffffff8f2d407f83800000000000008be1266f44 <|
  consChunk 288 0x80000000000000135e4da4a17ffffffffffffecabab7e9227ffffffffffffffe666458d0 <|
  consChunk 288 0x8000000000000066b8daa3e380000000000000dfb8b68d217ffffffffffffed3b6bf8be6 <|
  consChunk 288 0x7fffffffffffffb598f025f1800000000000003b1784b29780000000000000b9e6a0046e <|
  consChunk 288 0x800000031db4710923e6db10800000029e700c070a69987180000000000000f10545954f <|
  consChunk 288 0x80000000564a5423e86d3c898000000078c56148b6891b4b80000001397e2e8c488ac7cc <|
  consChunk 288 0x80000000048e7c9e4410474f80000000199d3abebbe944d180000000482ae860ccdacdb3 <|
  consChunk 288 0x800000000483aedd5af031f08000000011964ba8f72c505d8000000015cb6921c254e213 <|
  consChunk 288 0x80000000023235dfb963b9bc8000000005c610a284a2baf5800000000154ec2f90672b1c <|
  consChunk 288 0x80000000024d47269b38e60880000000002908e11f23683480000000034e0c81078d14d9 <|
  consChunk 288 0x80000000017299c032829a778000000001f3451c923d000680000000003ad0b8e970e83a <|
  consChunk 288 0x800000000038323be577803f8000000000ec032a2c55fd1d80000000003c47db61f567dc <|
  consChunk 288 0x80000000000001fccbae746780000000005770f5f935fe96800000000108dea5e8b177ed <|
  0x800000000009cc08672739a48000000000099ccdd28b764f8000000000000000fbce875f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3248` pass. -/
theorem node3248_first : firstCheck 3248 node3248 = true := by
  cega

/-- The fields `13` to `24` of the node `3248` pass. -/
theorem node3248_second : fieldsCheck 13 12 3248 node3248 = true := by
  cega

/-- The stored value of the node `3249`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3249 : ℕ :=
  consChunk 288 0x80000000000002047abd1cd1800000000000019e29415c657ffffffffffff7dfbe01e83b <|
  consChunk 288 0x80000000000001a3202f54027fffffffffffff80ee2ba58f7fffffffffffffd425317316 <|
  consChunk 288 0x7ffffffffffffed80749137f80000000000000062a41567a80000000000000edd632c156 <|
  consChunk 288 0x80000000000000bf9a5d1afe80000000000000e1f273d85b8000000000000068685f0daf <|
  consChunk 288 0x7fffffffffffff7c0428cc737fffffffffffff9c196b8222800000000000007bad55f1cc <|
  consChunk 288 0x8000000000000010eaea97047ffffffffffffeca68de2a9180000000000000052d2cf862 <|
  consChunk 288 0x800000000000005c11cbc4bc80000000000000d41c04f06c7ffffffffffffee7c19013ce <|
  consChunk 288 0x7fffffffffffffc4fa908462800000000000003d3ea4eed380000000000000b5a1a8242f <|
  consChunk 288 0x800000031219110a88bb1de4800000029b85d406656e2f7780000000000000e49fc4a227 <|
  consChunk 288 0x800000005498c2f8ba2f5f7d8000000075db500b9eb1164a8000000130f8c6e33cdcfd59 <|
  consChunk 288 0x80000000046f9e360187d6b780000000191f0f695bd1a9f2800000004636263e1f2987ea <|
  consChunk 288 0x8000000004719d04d9bebaa380000000112770aa66087c2c8000000015487aa5151b3339 <|
  consChunk 288 0x80000000022463ddc521d6ee80000000059d851f74a34b998000000001495f60d0ec9cb0 <|
  consChunk 288 0x80000000024065f2f5f20ad380000000002a5cc8590b9ed680000000033db19d927f38cc <|
  consChunk 288 0x80000000016747e8d709b4f48000000001e97655803f76bc80000000003a8e78fef7a2e1 <|
  consChunk 288 0x8000000000375b52687b60aa8000000000e90788566e9e2580000000003bc66dbfac032e <|
  consChunk 288 0x80000000000001eed6425a868000000000577270ad901c0c800000000100557c12183413 <|
  0x8000000000098617a7597a04800000000009562c2a0cc5058000000000000000f6de1eec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3249` pass. -/
theorem node3249_first : firstCheck 3249 node3249 = true := by
  cega

/-- The fields `13` to `24` of the node `3249` pass. -/
theorem node3249_second : fieldsCheck 13 12 3249 node3249 = true := by
  cega

/-- The stored value of the node `3250`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3250 : ℕ :=
  consChunk 288 0x800000000000017a48a900ad80000000000001d7c50314097ffffffffffff7ad637cfbc4 <|
  consChunk 288 0x8000000000000157f49606857fffffffffffff7f345f6249800000000000001e90d83a35 <|
  consChunk 288 0x7ffffffffffffee5ab65199e800000000000000501d34de480000000000000ff5fc4f922 <|
  consChunk 288 0x80000000000000b56def4d7b80000000000000dbe105a3688000000000000042ab974446 <|
  consChunk 288 0x7fffffffffffff8800ce6a7a7fffffffffffffa761286f2f800000000000006ea37d3348 <|
  consChunk 288 0x800000000000000e4d95a67b7ffffffffffffecb5df7448a800000000000000c23ee1d18 <|
  consChunk 288 0x8000000000000051cd41784d80000000000000ca522869cc7ffffffffffffefa63327e98 <|
  consChunk 288 0x7fffffffffffffd2f7fbf804800000000000003e8118fbed80000000000000b0c5f27dd2 <|
  consChunk 288 0x80000003076093182a32b8898000000298ead75d66f4486280000000000000d87f303164 <|
  consChunk 288 0x800000005309756c7eb57fda800000007321ca13ef6f92c08000000128fcb2ef875fbc51 <|
  consChunk 288 0x800000000453055ec5c2983c8000000018aa1c4e0b7bcc2280000000445f07f9de3b6a57 <|
  consChunk 288 0x80000000046109438b90372a8000000010be09dd1aab34d98000000014cfeae17eb0bf3d <|
  consChunk 288 0x80000000021780f3fb2e8ea7800000000577d1871c02d6b280000000013edf8e9a6a74ff <|
  consChunk 288 0x80000000023477f6eee00e8880000000002baf2bc5a2ff8880000000032dffeb7856726b <|
  consChunk 288 0x80000000015cda1d20c1bdc98000000001e02c6d8ec38f6080000000003a58d6547125f6 <|
  consChunk 288 0x800000000036a9908452851b8000000000e63eefa41cbd5480000000003b2b1d69dff20a <|
  consChunk 288 0x80000000000001e142426daa800000000057521587c006948000000000f84ebf9e895a41 <|
  0x80000000000942960d84cbf18000000000091205f12836138000000000000000f1fbe231

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3250` pass. -/
theorem node3250_first : firstCheck 3250 node3250 = true := by
  cega

/-- The fields `13` to `24` of the node `3250` pass. -/
theorem node3250_second : fieldsCheck 13 12 3250 node3250 = true := by
  cega

/-- The stored value of the node `3251`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3251 : ℕ :=
  consChunk 288 0x80000000000001031294b86080000000000002244997949d7ffffffffffff771e6c86cd6 <|
  consChunk 288 0x8000000000000116384885747fffffffffffff75b080fe65800000000000005e581e64ee <|
  consChunk 288 0x7ffffffffffffeee6bba82628000000000000005ed64d02a800000000000010d29652b06 <|
  consChunk 288 0x80000000000000acddc8c6a380000000000000d4f4078ba88000000000000021370b9ff6 <|
  consChunk 288 0x7fffffffffffff927fc0cd7d7fffffffffffffb128c0791780000000000000648384465c <|
  consChunk 288 0x800000000000000b9b4c8b637ffffffffffffecd73932429800000000000001340a31086 <|
  consChunk 288 0x8000000000000047f37c8cc580000000000000c2375b39bc7fffffffffffff0bb37df0f9 <|
  consChunk 288 0x7fffffffffffffdfb11937b4800000000000003eedfea88180000000000000ab60c369d0 <|
  consChunk 288 0x80000002fd7a7611378c451c800000029699b585c0c1c37380000000000000ccacfc8faa <|
  consChunk 288 0x800000005199faecf10f3ab7800000007095fd56ac90a7c1800000012182564caefbbaf2 <|
  consChunk 288 0x80000000043886c9054a01fe80000000183dcb0ba9eda1e18000000042a40b235d0543e7 <|
  consChunk 288 0x800000000451d7cd78a95c6b800000001059da3c0c7fc34e80000000146104abf8f4a959 <|
  consChunk 288 0x80000000020b7ee8056a826e800000000554cdef178e368580000000013556e162bded64 <|
  consChunk 288 0x8000000002296cab95dd510a80000000002cfe635d31291f80000000031ef0a64a974e46 <|
  consChunk 288 0x80000000015343ad90c999198000000001d761322f16b25c80000000003a2e57d3b222e7 <|
  consChunk 288 0x8000000000361aea1ce9d5f78000000000e3a555c056c97c80000000003a77964f2bf287 <|
  consChunk 288 0x80000000000001d40d66817b8000000000571090b3c104858000000000f0c2c5d8565dd6 <|
  0x8000000000090177f116d597800000000008d04cbe32493e8000000000000000ed28129a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3251` pass. -/
theorem node3251_first : firstCheck 3251 node3251 = true := by
  cega

/-- The fields `13` to `24` of the node `3251` pass. -/
theorem node3251_second : fieldsCheck 13 12 3251 node3251 = true := by
  cega

/-- The stored value of the node `3252`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3252 : ℕ :=
  consChunk 288 0x800000000000009d4fb6cf1180000000000002817e94cf567ffffffffffff72e77762af6 <|
  consChunk 288 0x80000000000000dd387e7e637fffffffffffff653c19270f80000000000000946619a566 <|
  consChunk 288 0x7ffffffffffffef2c110dcae8000000000000008b1f66ee480000000000001179715386b <|
  consChunk 288 0x80000000000000a5bd8454ef80000000000000cd55eed1358000000000000003c4701327 <|
  consChunk 288 0x7fffffffffffff9b95becb827fffffffffffffb9921f9dda800000000000005d116f75ab <|
  consChunk 288 0x8000000000000008e63928087ffffffffffffed0870c08a2800000000000001a792166b5 <|
  consChunk 288 0x800000000000003e8bfc8e6d80000000000000bba994b7047fffffffffffff1bc8e22397 <|
  consChunk 288 0x7fffffffffffffeb4387d4d9800000000000003e94ed523d80000000000000a57d9c0e0c <|
  consChunk 288 0x80000002f4574c3bc23571e780000002948d754572c92fa880000000000000c131992a5e <|
  consChunk 288 0x8000000050480a262be3d8d5800000006e353f7a6ded0276800000011a827aa8d3d539e9 <|
  consChunk 288 0x80000000041ff9e19920d1fb8000000017d98ef44d725261800000004103bfe7f1319bd4 <|
  consChunk 288 0x800000000443ef61dfc3bdda800000000ffaa7a11ab8fcd18000000013fb1cdc23d8d8b4 <|
  consChunk 288 0x80000000020050503f137302800000000534539e7db92f0080000000012cb0f035ad0f5e <|
  consChunk 288 0x80000000021f34c8f63e433780000000002e48cf618b5d7d8000000003107d9c8823c355 <|
  consChunk 288 0x80000000014a77e9130b0a558000000001cf0ebdbfc7174780000000003a0df734490c85 <|
  consChunk 288 0x800000000035ad1f4eebab258000000000e1371aad24d559800000000039ada6107a9800 <|
  consChunk 288 0x80000000000001c7356d855b800000000056aec4180b007b8000000000e9aa6fce9990df <|
  0x800000000008c2aceb3ab129800000000008b7ce35d8469e8000000000000000e8831593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3252` pass. -/
theorem node3252_first : firstCheck 3252 node3252 = true := by
  cega

/-- The fields `13` to `24` of the node `3252` pass. -/
theorem node3252_second : fieldsCheck 13 12 3252 node3252 = true := by
  cega

/-- The stored value of the node `3253`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3253 : ℕ :=
  consChunk 288 0x800000000000004792595bb180000000000002ed566f121e7ffffffffffff6e42b91790d <|
  consChunk 288 0x80000000000000ac4ed197bb7fffffffffffff4e9f9bba9280000000000000c194428a2f <|
  consChunk 288 0x7ffffffffffffef31b1826ef800000000000000d193ce7dd800000000000011f0395f947 <|
  consChunk 288 0x800000000000009fe4719ac880000000000000c52bf5816d7fffffffffffffea12c48555 <|
  consChunk 288 0x7fffffffffffffa3557df9fd7fffffffffffffc0bcf133ff800000000000005814ff94aa <|
  consChunk 288 0x80000000000000063df7afa87ffffffffffffed479310c9a8000000000000021c33d453c <|
  consChunk 288 0x80000000000000359d6f1f4880000000000000b68862f52b7fffffffffffff2ab87892b3 <|
  consChunk 288 0x7ffffffffffffff5cab7c021800000000000003d85cbff87800000000000009f267b330b <|
  consChunk 288 0x80000002ebe8af80dac409d38000000292c17fcb15c8ad8d80000000000000b6147ed968 <|
  consChunk 288 0x800000004f117fa9c69f18a5800000006bfd0c8827687dfe8000000113f64c2443de4954 <|
  consChunk 288 0x80000000040938bbdf5632a380000000177ce4af3e52e78d800000003f7cc8a58cea08f9 <|
  consChunk 288 0x8000000004373928e4cdafa2800000000fa03ababb7a014280000000139d9220ce98cd6e <|
  consChunk 288 0x8000000001f5e889ec5e9e168000000005163d2212da0855800000000124dab7faea97d3 <|
  consChunk 288 0x800000000215c234712a765e80000000002f8cd9caae0011800000000302a12b36d6136a <|
  consChunk 288 0x8000000001426a2e370d58f28000000001c72f74743325c5800000000039f716393c8d1a <|
  consChunk 288 0x8000000000355dc182b151e18000000000def10432a0c09f800000000038cf3600e02bce <|
  consChunk 288 0x80000000000001bab81dc57a8000000000562dc4d1784ddd8000000000e2ff25e34012d2 <|
  0x800000000008a07905f71e07800000000008be62b5b239c68000000000000000e408aa99

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3253` pass. -/
theorem node3253_first : firstCheck 3253 node3253 = true := by
  cega

/-- The fields `13` to `24` of the node `3253` pass. -/
theorem node3253_second : fieldsCheck 13 12 3253 node3253 = true := by
  cega

/-- The stored value of the node `3254`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3254 : ℕ :=
  consChunk 288 0x80000000000000008565732b8000000000000365eb2704487ffffffffffff694022ceb10 <|
  consChunk 288 0x8000000000000082dfcc684b7fffffffffffff329431bef380000000000000e6ac4f0870 <|
  consChunk 288 0x7ffffffffffffeefe189b3e28000000000000012f120f03a8000000000000123c1ab6006 <|
  consChunk 288 0x800000000000009b2d19666580000000000000bc96eb200e7fffffffffffffd3e570885c <|
  consChunk 288 0x7fffffffffffffa9d02eb7787fffffffffffffc6c6ba5a57800000000000005559279719 <|
  consChunk 288 0x8000000000000003aff98b3c7ffffffffffffed92dddb837800000000000002914fea4da <|
  consChunk 288 0x800000000000002d2d91146580000000000000b2b4ab6aec7fffffffffffff38961403c4 <|
  consChunk 288 0x7fffffffffffffff6008f395800000000000003bd0980d1380000000000000986428e1c1 <|
  consChunk 288 0x80000002e4213485e09463fe8000000291319a79acbbac9a80000000000000ab5c4a7b19 <|
  consChunk 288 0x800000004df45c54494efc148000000069eb059b04182a27800000010dd7559554448595 <|
  consChunk 288 0x8000000003f41ff6499ff2ed80000000172751daa173fd2a800000003e0dd96ab88fc288 <|
  consChunk 288 0x80000000042ba08c2523169e800000000f4a5f0305bd3132800000001347ccb61cd4d5cd <|
  consChunk 288 0x8000000001ec3bafb4f984d08000000004fa66566573ce8880000000011dc291bc014d31 <|
  consChunk 288 0x80000000020d07ee22d47ff2800000000030c8f891ab93d38000000002f55639a6779eae <|
  consChunk 288 0x80000000013b0df963d39c0c8000000001bfbe012b1ebf36800000000039e973bddfb9e1 <|
  consChunk 288 0x8000000000352a39f48628ff8000000000dcd0393effce57800000000037de45205ff824 <|
  consChunk 288 0x80000000000001ae934528258000000000558ed7eea23e278000000000dcbad218348810 <|
  0x800000000008a62ac5c8d5da800000000008c43f15ba69358000000000000000df9a9f80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3254` pass. -/
theorem node3254_first : firstCheck 3254 node3254 = true := by
  cega

/-- The fields `13` to `24` of the node `3254` pass. -/
theorem node3254_second : fieldsCheck 13 12 3254 node3254 = true := by
  cega

/-- The stored value of the node `3255`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3255 : ℕ :=
  consChunk 288 0x7fffffffffffffc6e9d1692080000000000003e97ae6ea6e7ffffffffffff63ee608db73 <|
  consChunk 288 0x8000000000000060595dce3f7fffffffffffff11c59cdd7080000000000001046a28a5af <|
  consChunk 288 0x7ffffffffffffee97560d645800000000000001a0b35151480000000000001261d773264 <|
  consChunk 288 0x800000000000009774b573cb80000000000000b3b414aeac7fffffffffffffc10349bdfb <|
  consChunk 288 0x7fffffffffffffaf160b275e7fffffffffffffcbcaf2eaee8000000000000054ab71d089 <|
  consChunk 288 0x800000000000000147f39bc97ffffffffffffede8b8b9980800000000000003064dca197 <|
  consChunk 288 0x8000000000000025410ab1dc80000000000000b01061d6957fffffffffffff45744ed2af <|
  consChunk 288 0x80000000000000081aef09ef80000000000000398525ec9380000000000000913e840321 <|
  consChunk 288 0x80000002dcf45c864da7f7dc800000028fd9df87f15d39e680000000000000a10edcddeb <|
  consChunk 288 0x800000004ceec3635c8f557e8000000067fcef70ff1807ea80000001081f7c8c31d51fc5 <|
  consChunk 288 0x8000000003e08e98bc2653518000000016d864a26aaf7157800000003cb5b754b83de925 <|
  consChunk 288 0x80000000042113087ebabe91800000000ef8e2b0f89165e88000000012f93df8af3820d8 <|
  consChunk 288 0x8000000001e33e9071ea540f8000000004e0ac65d908e0f680000000011758271c561c27 <|
  consChunk 288 0x800000000204f9fcd7d9fd79800000000031fbb0c5cdbd778000000002e8983373518684 <|
  consChunk 288 0x80000000013456ef631d50688000000001b8b552305a5fa9800000000039e5209e1c8112 <|
  consChunk 288 0x8000000000350fd18f57cefb8000000000dad23c9f26a226800000000036dce2297b7dc3 <|
  consChunk 288 0x80000000000001a2c4b96744800000000054d36e92aa7e4f8000000000d6d7d927cbc2d7 <|
  0x800000000008ab2b9794a4f4800000000008c96887e498458000000000000000db3934d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3255` pass. -/
theorem node3255_first : firstCheck 3255 node3255 = true := by
  cega

/-- The fields `13` to `24` of the node `3255` pass. -/
theorem node3255_second : fieldsCheck 13 12 3255 node3255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
