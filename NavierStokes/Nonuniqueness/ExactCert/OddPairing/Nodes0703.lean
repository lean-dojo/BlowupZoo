/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0691
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5624` to `5631` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5624` to `5631`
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

* `node5624` to `node5631`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5624_first`, `_second` to `node5631_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5624`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5624 : ℕ :=
  consChunk 288 0x80000000000000001016a52580000000000000003341de317fffffffffffffff5c05f774 <|
  consChunk 288 0x80000000000000000962ecaa7ffffffffffffffff0f66f347fffffffffffffffef4a7564 <|
  consChunk 288 0x7ffffffffffffffffaa9f6708000000000000000075561dc7ffffffffffffffff819da8b <|
  consChunk 288 0x800000000000000002e8e5c27ffffffffffffffffd3015c1800000000000000005fe9ed7 <|
  consChunk 288 0x7ffffffffffffffffdb8ded47ffffffffffffffffdeeac7e800000000000000002f093a2 <|
  consChunk 288 0x7fffffffffffffffff36325b8000000000000000029789e47ffffffffffffffffff987dd <|
  consChunk 288 0x7fffffffffffffffffa4aae2800000000000000001973a2e7ffffffffffffffffed488ba <|
  consChunk 288 0x7ffffffffffffffffeef7a6e7fffffffffffffffffc8ec087ffffffffffffffffe5a0195 <|
  consChunk 288 0x800000000000ecd0c84234e180000000002b3fcf97a6fb227fffffffffffffffffddea92 <|
  consChunk 288 0x80000000000001aeb6091a84800000000000048ea4536bc88000000000000d3b7e4afb66 <|
  consChunk 288 0x80000000000003cba04e22c28000000000000003ad0c8ecd800000000000009857a8c085 <|
  consChunk 288 0x8000000000000013ec8201e0800000000000001acc6435418000000000000061166c7643 <|
  consChunk 288 0x80000000000000001984f36f8000000000000001fd2ce2cc8000000000000001c4f64a73 <|
  consChunk 288 0x8000000000000000774c17938000000000000000afea36318000000000000001af134f2a <|
  consChunk 288 0x80000000000000000809b22a8000000000000002a146ae2280000000000000001ad3a4e5 <|
  consChunk 288 0x8000000000000000ad392117800000000000000037f501ee8000000000000002e49731f9 <|
  consChunk 288 0x800000000000000006d691d680000000000000007116ddf58000000000000000e8b1b336 <|
  0x8000000000006610ff9f5695800000000000150a9d65eed180000000000000000fd9d882

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5624` pass. -/
theorem node5624_first : firstCheck 5624 node5624 = true := by
  cega

/-- The fields `13` to `24` of the node `5624` pass. -/
theorem node5624_second : fieldsCheck 13 12 5624 node5624 = true := by
  cega

/-- The stored value of the node `5625`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5625 : ℕ :=
  consChunk 288 0x80000000000000000fd5baca8000000000000000326571be7fffffffffffffff5ec02121 <|
  consChunk 288 0x8000000000000000093db3e67ffffffffffffffff133d9d47fffffffffffffffef8f31c1 <|
  consChunk 288 0x7ffffffffffffffffabe3b2280000000000000000736d4137ffffffffffffffff838ed55 <|
  consChunk 288 0x800000000000000002dd8c8f7ffffffffffffffffd3a27c5800000000000000005e74a7a <|
  consChunk 288 0x7ffffffffffffffffdc12f4c7ffffffffffffffffdf7c0da800000000000000002e5b285 <|
  consChunk 288 0x7fffffffffffffffff386bfb8000000000000000028d20ce7ffffffffffffffffff8f618 <|
  consChunk 288 0x7fffffffffffffffffa6d222800000000000000001916ccf7ffffffffffffffffed9b0af <|
  consChunk 288 0x7ffffffffffffffffef3d15a7fffffffffffffffffca81fd7ffffffffffffffffe609599 <|
  consChunk 288 0x800000000000eb2e39db0f3580000000002af62ca7ee99347fffffffffffffffffddf7a6 <|
  consChunk 288 0x80000000000001ac4b2e59878000000000000485a04e43328000000000000d27114d8ec5 <|
  consChunk 288 0x80000000000003c561cd0a10800000000000000394d3147d8000000000000096f7a956b6 <|
  consChunk 288 0x8000000000000013bb0920dd800000000000001aab5ac56580000000000000603ec2d653 <|
  consChunk 288 0x800000000000000019019b738000000000000001fb15123e8000000000000001c30bb89d <|
  consChunk 288 0x80000000000000007669f5eb8000000000000000ae87d0908000000000000001a8418d82 <|
  consChunk 288 0x80000000000000000765622880000000000000029bebc45b80000000000000001ab6641b <|
  consChunk 288 0x8000000000000000ac777a438000000000000000375589648000000000000002df429af4 <|
  consChunk 288 0x800000000000000006b8b7748000000000000000709a29b68000000000000000e63cc471 <|
  0x80000000000065dfa65f048580000000000014f56df086fc80000000000000000fc70369

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5625` pass. -/
theorem node5625_first : firstCheck 5625 node5625 = true := by
  cega

/-- The fields `13` to `24` of the node `5625` pass. -/
theorem node5625_second : fieldsCheck 13 12 5625 node5625 = true := by
  cega

/-- The stored value of the node `5626`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5626 : ℕ :=
  consChunk 288 0x80000000000000000f7da2e280000000000000003173cbb27fffffffffffffff6186e3ed <|
  consChunk 288 0x80000000000000000905e9017ffffffffffffffff1848baf7fffffffffffffffefe8a878 <|
  consChunk 288 0x7ffffffffffffffffae2221480000000000000000712bb447ffffffffffffffff86882ad <|
  consChunk 288 0x800000000000000002cb436e7ffffffffffffffffd4f6fd1800000000000000005c23e1f <|
  consChunk 288 0x7ffffffffffffffffdd1aa427ffffffffffffffffe004f7b800000000000000002d1426a <|
  consChunk 288 0x7fffffffffffffffff40e2478000000000000000027e55267ffffffffffffffffffc3331 <|
  consChunk 288 0x7fffffffffffffffffa595cf8000000000000000018608af7ffffffffffffffffede728d <|
  consChunk 288 0x7ffffffffffffffffef98c7c7fffffffffffffffffc8b0bb7ffffffffffffffffe6a21c7 <|
  consChunk 288 0x800000000000e98f117e9f9680000000002aace923593ef97fffffffffffffffffe0ca6d <|
  consChunk 288 0x80000000000001a9be653168800000000000047cb457202d8000000000000d1268cb99af <|
  consChunk 288 0x80000000000003bf2487ffa6800000000000000370011ae180000000000000959200a95a <|
  consChunk 288 0x800000000000001385d33b4c800000000000001a7e2844b1800000000000005f62a56622 <|
  consChunk 288 0x8000000000000000187ec0388000000000000001f3e173ed8000000000000001be5c50b7 <|
  consChunk 288 0x80000000000000007468080c8000000000000000ac8685d380000000000000019e9258b9 <|
  consChunk 288 0x8000000000000000052b585280000000000000029699d45c8000000000000000189c50ae <|
  consChunk 288 0x8000000000000000ab14948a80000000000000003632a0998000000000000002d9900bae <|
  consChunk 288 0x8000000000000000069b530b80000000000000006fab975e8000000000000000e3ba9b97 <|
  0x80000000000065ae9b6c0f6580000000000014e069e9bfb580000000000000000fb42567

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5626` pass. -/
theorem node5626_first : firstCheck 5626 node5626 = true := by
  cega

/-- The fields `13` to `24` of the node `5626` pass. -/
theorem node5626_second : fieldsCheck 13 12 5626 node5626 = true := by
  cega

/-- The stored value of the node `5627`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5627 : ℕ :=
  consChunk 288 0x80000000000000000f13638380000000000000003071f81f7fffffffffffffff64559ad8 <|
  consChunk 288 0x800000000000000008bf87367ffffffffffffffff1e451e87ffffffffffffffff05257e6 <|
  consChunk 288 0x7ffffffffffffffffb1256a8800000000000000006ea547d7ffffffffffffffff8a5125c <|
  consChunk 288 0x800000000000000002b3887f7ffffffffffffffffd6d8e1e80000000000000000592671e <|
  consChunk 288 0x7ffffffffffffffffde894c07ffffffffffffffffe086e0b800000000000000002b5493f <|
  consChunk 288 0x7fffffffffffffffff4e45768000000000000000026c1915800000000000000000027143 <|
  consChunk 288 0x7fffffffffffffffffa1abb1800000000000000001763c2c7ffffffffffffffffee2e096 <|
  consChunk 288 0x7fffffffffffffffff005f6f7fffffffffffffffffc42e3b7ffffffffffffffffe760303 <|
  consChunk 288 0x800000000000e7f3ca7af6b280000000002a63fe713890147fffffffffffffffffe5ce17 <|
  consChunk 288 0x80000000000001a72542a19a800000000000047410f39e2d8000000000000cfd9b3dbb09 <|
  consChunk 288 0x80000000000003b8e646730f80000000000000035120e2838000000000000094435fe0eb <|
  consChunk 288 0x800000000000001354b38fae800000000000001a4e673680800000000000005e93d44a24 <|
  consChunk 288 0x8000000000000000181770d38000000000000001ec37dbfa8000000000000001b9593053 <|
  consChunk 288 0x800000000000000072afde368000000000000000aa7c4eec800000000000000195e3ba7a <|
  consChunk 288 0x800000000000000003187f2780000000000000029171a9718000000000000000163e41ba <|
  consChunk 288 0x8000000000000000a96889748000000000000000355c05158000000000000002d3fe2333 <|
  consChunk 288 0x8000000000000000067e62f380000000000000006e8927bc8000000000000000e19143d9 <|
  0x800000000000657de501bfed80000000000014cb93cee0a080000000000000000fa13caf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5627` pass. -/
theorem node5627_first : firstCheck 5627 node5627 = true := by
  cega

/-- The fields `13` to `24` of the node `5627` pass. -/
theorem node5627_second : fieldsCheck 13 12 5627 node5627 = true := by
  cega

/-- The stored value of the node `5628`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5628 : ℕ :=
  consChunk 288 0x80000000000000000ea013e380000000000000002f692d407fffffffffffffff6723bf7a <|
  consChunk 288 0x80000000000000000871c2c07ffffffffffffffff24b923d7ffffffffffffffff0c41208 <|
  consChunk 288 0x7ffffffffffffffffb48d5da800000000000000006bfe0207ffffffffffffffff8e8380c <|
  consChunk 288 0x800000000000000002990b7d7ffffffffffffffffd9039a58000000000000000055d1176 <|
  consChunk 288 0x7ffffffffffffffffe02ceb07ffffffffffffffffe104279800000000000000002957017 <|
  consChunk 288 0x7fffffffffffffffff5e37e480000000000000000258228e8000000000000000000a3f81 <|
  consChunk 288 0x7fffffffffffffffff9c597e800000000000000001642a5f7ffffffffffffffffee71a88 <|
  consChunk 288 0x7fffffffffffffffff07bea97fffffffffffffffffbe419b7ffffffffffffffffe8311ce <|
  consChunk 288 0x800000000000e65c86b7b2a680000000002a1b693b45b55e7fffffffffffffffffebf698 <|
  consChunk 288 0x80000000000001a49357132b800000000000046bd301ad3d8000000000000ce8c0d9522a <|
  consChunk 288 0x80000000000003b2a697a67b8000000000000003475d93b780000000000000932073d292 <|
  consChunk 288 0x80000000000000132e637a9d800000000000001a2592a0de800000000000005de02fc98d <|
  consChunk 288 0x800000000000000017d0b9a48000000000000001e8b86a418000000000000001b6733764 <|
  consChunk 288 0x80000000000000007257dfbe8000000000000000a91e7f1d800000000000000191b98eb9 <|
  consChunk 288 0x800000000000000002cc6cc880000000000000028c76429c800000000000000015811bd4 <|
  consChunk 288 0x8000000000000000a7f3cea680000000000000003558e7118000000000000002cf1f81d8 <|
  consChunk 288 0x80000000000000000661e58580000000000000006d8c8f1a8000000000000000dfeb0667 <|
  0x800000000000654d321dd8f480000000000014b6cb7aeedb80000000000000000f8e6288

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5628` pass. -/
theorem node5628_first : firstCheck 5628 node5628 = true := by
  cega

/-- The fields `13` to `24` of the node `5628` pass. -/
theorem node5628_second : fieldsCheck 13 12 5628 node5628 = true := by
  cega

/-- The stored value of the node `5629`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5629 : ℕ :=
  consChunk 288 0x80000000000000000e2ed1d480000000000000002e64b7c17fffffffffffffff69e6db47 <|
  consChunk 288 0x800000000000000008256aed7ffffffffffffffff2b100287ffffffffffffffff133d2e7 <|
  consChunk 288 0x7ffffffffffffffffb7e478480000000000000000696204c7ffffffffffffffff92a2290 <|
  consChunk 288 0x8000000000000000027f13757ffffffffffffffffdb2362e80000000000000000528b77d <|
  consChunk 288 0x7ffffffffffffffffe1c86577ffffffffffffffffe17fa958000000000000000027630ed <|
  consChunk 288 0x7fffffffffffffffff6dd5d98000000000000000024488fe80000000000000000011dcda <|
  consChunk 288 0x7fffffffffffffffff972be38000000000000000015270577ffffffffffffffffeeb4694 <|
  consChunk 288 0x7fffffffffffffffff0efecf7fffffffffffffffffb879d27ffffffffffffffffe8fe498 <|
  consChunk 288 0x800000000000e4c8f42a5a63800000000029d329e78c99187ffffffffffffffffff1fcba <|
  consChunk 288 0x80000000000001a208d26a3f8000000000000463ee5983ec8000000000000cd3dab3786c <|
  consChunk 288 0x80000000000003ac65bdd0628000000000000003524f363f800000000000009225fdafef <|
  consChunk 288 0x8000000000000013132e3f00800000000000001a04f097dd800000000000005d46f9f0d5 <|
  consChunk 288 0x80000000000000001794ea168000000000000001ea26b2aa8000000000000001b60d80f5 <|
  consChunk 288 0x8000000000000000733e85518000000000000000a8b168fc80000000000000019269c57a <|
  consChunk 288 0x800000000000000004765d3e80000000000000028787c990800000000000000016e5ec80 <|
  consChunk 288 0x8000000000000000a6f03a47800000000000000035f9c2328000000000000002cb29ffea <|
  consChunk 288 0x80000000000000000645d91f80000000000000006cdfc12e8000000000000000de963e3d <|
  0x800000000000651c71abfecd80000000000014a20a35343380000000000000000f7b9ac1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5629` pass. -/
theorem node5629_first : firstCheck 5629 node5629 = true := by
  cega

/-- The fields `13` to `24` of the node `5629` pass. -/
theorem node5629_second : fieldsCheck 13 12 5629 node5629 = true := by
  cega

/-- The stored value of the node `5630`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5630 : ℕ :=
  consChunk 288 0x80000000000000000dca4fc180000000000000002d6f7c4c7fffffffffffffff6c94dbd4 <|
  consChunk 288 0x800000000000000007e2fa1e7ffffffffffffffff30ba89f7ffffffffffffffff197f4cd <|
  consChunk 288 0x7ffffffffffffffffbab9bac8000000000000000066fbd567ffffffffffffffff9634bf1 <|
  consChunk 288 0x80000000000000000268c6517ffffffffffffffffdce7ae3800000000000000004fb9540 <|
  consChunk 288 0x7ffffffffffffffffe320f3b7ffffffffffffffffe1fc2218000000000000000025bdabc <|
  consChunk 288 0x7fffffffffffffffff7a5817800000000000000002334f89800000000000000000179a9a <|
  consChunk 288 0x7fffffffffffffffff939f6d80000000000000000143920f7ffffffffffffffffeef890e <|
  consChunk 288 0x7fffffffffffffffff157a717fffffffffffffffffb456137ffffffffffffffffe9b1f49 <|
  consChunk 288 0x800000000000e3386614aaa08000000000298b445fa5c9327ffffffffffffffffff6a602 <|
  consChunk 288 0x800000000000019f7450707a800000000000045c33e71a1e8000000000000cbed7f3a765 <|
  consChunk 288 0x80000000000003a62493950f8000000000000003623c894680000000000000913a7e2f76 <|
  consChunk 288 0x8000000000000012fc7152dc8000000000000019e4c91972800000000000005cb8bd065b <|
  consChunk 288 0x800000000000000017451cff8000000000000001ecd7dd5e8000000000000001b631b1f6 <|
  consChunk 288 0x8000000000000000742a99388000000000000000a8cf5189800000000000000194cb8b27 <|
  consChunk 288 0x800000000000000006b021eb8000000000000002827ca1a380000000000000001921cb85 <|
  consChunk 288 0x8000000000000000a621ec188000000000000000368220bd8000000000000002c7c7e93b <|
  consChunk 288 0x8000000000000000062a3c2480000000000000006c5c90dc8000000000000000dd2e1c00 <|
  0x80000000000064eb9db10dd5800000000000148d4d921ddc80000000000000000f68e6f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5630` pass. -/
theorem node5630_first : firstCheck 5630 node5630 = true := by
  cega

/-- The fields `13` to `24` of the node `5630` pass. -/
theorem node5630_second : fieldsCheck 13 12 5630 node5630 = true := by
  cega

/-- The stored value of the node `5631`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5631 : ℕ :=
  consChunk 288 0x80000000000000000d7a847e80000000000000002c919a777fffffffffffffff6f26473e <|
  consChunk 288 0x800000000000000007b0c09c7ffffffffffffffff354e19a7ffffffffffffffff1e94692 <|
  consChunk 288 0x7ffffffffffffffffbcb91328000000000000000064eb27a7ffffffffffffffff98e19c2 <|
  consChunk 288 0x800000000000000002587ab27ffffffffffffffffde148bb800000000000000004da4f88 <|
  consChunk 288 0x7ffffffffffffffffe40ad557ffffffffffffffffe27b97980000000000000000249a324 <|
  consChunk 288 0x7fffffffffffffffff81ad7680000000000000000225f5a78000000000000000001a3962 <|
  consChunk 288 0x7fffffffffffffffff92ce62800000000000000001396f427ffffffffffffffffef3fca3 <|
  consChunk 288 0x7fffffffffffffffff1ab5d27fffffffffffffffffb2f30f7ffffffffffffffffea3be81 <|
  consChunk 288 0x800000000000e1aa1683062b80000000002943bf2d7e27dd7ffffffffffffffffff90896 <|
  consChunk 288 0x800000000000019cc5e0541580000000000004546f2b7f638000000000000ca9b35bdb30 <|
  consChunk 288 0x800000000000039fe57428e2800000000000000364a5eddc800000000000009040584368 <|
  consChunk 288 0x8000000000000012e16b9d928000000000000019bb802987800000000000005c221b6482 <|
  consChunk 288 0x800000000000000016d2aa148000000000000001ebdb10198000000000000001b44357fb <|
  consChunk 288 0x800000000000000073d531828000000000000000a8b5f74e800000000000000194af2d0d <|
  consChunk 288 0x800000000000000007a57b3d80000000000000027d442b2d80000000000000001a32f7f2 <|
  consChunk 288 0x8000000000000000a50eb01a8000000000000000364780f18000000000000002c4527821 <|
  consChunk 288 0x8000000000000000060f0cf780000000000000006bb187568000000000000000db6af4b2 <|
  0x80000000000064babcdb37868000000000001478980e768980000000000000000f56453a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5631` pass. -/
theorem node5631_first : firstCheck 5631 node5631 = true := by
  cega

/-- The fields `13` to `24` of the node `5631` pass. -/
theorem node5631_second : fieldsCheck 13 12 5631 node5631 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
