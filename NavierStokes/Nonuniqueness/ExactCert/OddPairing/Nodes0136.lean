/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0124
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1088` to `1095` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1088` to `1095`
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

* `node1088` to `node1095`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1088_first`, `_second` to `node1095_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1088`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1088 : ℕ :=
  consChunk 288 0x8000000000000231ccea8e158000000000000888615b7fdf7ffffffffffff6ac20dd7fef <|
  consChunk 288 0x800000000000010880a5b5167ffffffffffffdbdccb826877ffffffffffffdd1045133e7 <|
  consChunk 288 0x7fffffffffffff6fe042cd7f800000000000006fa37129e67ffffffffffffe851f4349a9 <|
  consChunk 288 0x8000000000000063ad8fe5ff7fffffffffffffe69483221f800000000000010c5a9e87a0 <|
  consChunk 288 0x8000000000000003c16f49287fffffffffffffae599021df80000000000000aff920675c <|
  consChunk 288 0x7fffffffffffffb306622045800000000000007d4bdb591880000000000000031706dc55 <|
  consChunk 288 0x8000000000000009b4d9a3517ffffffffffffff5222f4d5d7fffffffffffffc7dd98178e <|
  consChunk 288 0x7ffffffffffffffddcda2b6f7ffffffffffffff8038c18987fffffffffffff9c9c83163e <|
  consChunk 288 0x800000000006115c365ecd9b80000000000a95a78b1a97268000000000000013f01253aa <|
  consChunk 288 0x800000000001685deeaac912800000000001b6c9bc42df5d80000000000275ccf8737464 <|
  consChunk 288 0x8000000000015700e00bf195800000000001a40339a45c5280000000000137da13df41e9 <|
  consChunk 288 0x800000000000f1089686955c800000000000d266c49ee008800000000000904a154d30e3 <|
  consChunk 288 0x80000000000003f26ad9bd928000000000014e501dff3f828000000000007124a2c522ac <|
  consChunk 288 0x800000000000338881ee671e80000000000021ad33ae32498000000000012f024b271446 <|
  consChunk 288 0x800000000000ddd44049f030800000000000083e4abbfe21800000000000c39de2dd75bf <|
  consChunk 288 0x800000000000250a05a573ef800000000000620652af48198000000000001d29203fe6b5 <|
  consChunk 288 0x80000000000000f6c366296780000000000066c9df41c02d8000000000004f36ca0779ce <|
  0x8000000000005cf7123a1e768000000000006471dd3d932480000000000000018f80d2d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1088` pass. -/
theorem node1088_first : firstCheck 1088 node1088 = true := by
  cega

/-- The fields `13` to `24` of the node `1088` pass. -/
theorem node1088_second : fieldsCheck 13 12 1088 node1088 = true := by
  cega

/-- The stored value of the node `1089`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1089 : ℕ :=
  consChunk 288 0x8000000000000221e023113c800000000000084bbce4f7e57ffffffffffff6eeda4429fe <|
  consChunk 288 0x800000000000010138669a9b7ffffffffffffdce176e74747ffffffffffffde0656f642e <|
  consChunk 288 0x7fffffffffffff73eb25c68f800000000000006c8e78ccdc7ffffffffffffe8fc154e7e0 <|
  consChunk 288 0x80000000000000615bb05aa17fffffffffffffe79eb8cbe88000000000000104f741f025 <|
  consChunk 288 0x8000000000000003fbd106787fffffffffffffb083dc632d80000000000000ab129497f9 <|
  consChunk 288 0x7fffffffffffffb53663a992800000000000007a22fe8e338000000000000002b2b07737 <|
  consChunk 288 0x8000000000000009c31b191c7ffffffffffffff5214c90b57fffffffffffffc96429e9f6 <|
  consChunk 288 0x7ffffffffffffffe2f980d687ffffffffffffff8061898fd7fffffffffffff9f1a1060f3 <|
  consChunk 288 0x800000000005df794cf38a4580000000000a42718ba740fc80000000000000137bb5628d <|
  consChunk 288 0x8000000000015cb06f2f715d800000000001a81b1c04e3518000000000026118fed0f110 <|
  consChunk 288 0x8000000000014c7aab78d1e08000000000019750bed470a58000000000012def4ebeb45b <|
  consChunk 288 0x800000000000ebc7d93d7801800000000000ccda6ca0b7d08000000000008c0ef037aa82 <|
  consChunk 288 0x80000000000003d1e3173a408000000000014428574cb9398000000000006c51d4e32a9e <|
  consChunk 288 0x80000000000032fff409e4fe8000000000001ffc594bcb19800000000001286733965762 <|
  consChunk 288 0x800000000000d9256a2b8b1b800000000000080df9de6471800000000000bd508f0f72d7 <|
  consChunk 288 0x80000000000022eeef2aab9980000000000060475dd180ea8000000000001c9f39e90022 <|
  consChunk 288 0x80000000000000efe286f94480000000000062bffef4a01e8000000000004dce6d77da86 <|
  0x8000000000005ce50b2e00f380000000000062cdcc54168080000000000000018f9a3a64

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1089` pass. -/
theorem node1089_first : firstCheck 1089 node1089 = true := by
  cega

/-- The fields `13` to `24` of the node `1089` pass. -/
theorem node1089_second : fieldsCheck 13 12 1089 node1089 = true := by
  cega

/-- The stored value of the node `1090`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1090 : ℕ :=
  consChunk 288 0x8000000000000212735ae97280000000000008110e3ec0d97ffffffffffff72f75479599 <|
  consChunk 288 0x80000000000000fa2bf8ce557ffffffffffffdddde9811e17ffffffffffffdef48c6cb44 <|
  consChunk 288 0x7fffffffffffff77d435499b80000000000000699421498b7ffffffffffffe9a0f77a2df <|
  consChunk 288 0x800000000000005f17b893b57fffffffffffffe89be5402980000000000000fdcc66ab2f <|
  consChunk 288 0x80000000000000042f81097f7fffffffffffffb29d71933f80000000000000a65114c35d <|
  consChunk 288 0x7fffffffffffffb7567d81b080000000000000770fa001b18000000000000002548e6a5e <|
  consChunk 288 0x8000000000000009cccd8a1b7ffffffffffffff5250000ff7fffffffffffffcaded7ba11 <|
  consChunk 288 0x7ffffffffffffffe7bbd24aa7ffffffffffffff80a0e2c597fffffffffffffa187a20107 <|
  consChunk 288 0x800000000005af0544aa260d800000000009f1b1bdb9c4ce800000000000001309e384f5 <|
  consChunk 288 0x800000000001516c8c9c934680000000000199dd80d026f58000000000024d1f417c5439 <|
  consChunk 288 0x800000000001423f0f51ec2a8000000000018b058e344907800000000001244a8bfaf0b3 <|
  consChunk 288 0x800000000000e691e108d245800000000000c772b682048c80000000000087eb9a9faaec <|
  consChunk 288 0x80000000000003b2b28f534b8000000000013a4eb2124e3f80000000000067b4525c65ec <|
  consChunk 288 0x80000000000032735e78dea18000000000001e62011864b680000000000121ddab3cfed7 <|
  consChunk 288 0x800000000000d47e6cf3e32d80000000000007de3de6dac9800000000000b7347e2c0e71 <|
  consChunk 288 0x80000000000020f18c5026f68000000000005e87b079c6248000000000001c1a3b8a5c47 <|
  consChunk 288 0x80000000000000e93a7502598000000000005eddf34deb0a8000000000004c63d62e81e8 <|
  0x8000000000005cd1b7baaba080000000000061327ae5537680000000000000018fb44a93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1090` pass. -/
theorem node1090_first : firstCheck 1090 node1090 = true := by
  cega

/-- The fields `13` to `24` of the node `1090` pass. -/
theorem node1090_second : fieldsCheck 13 12 1090 node1090 = true := by
  cega

/-- The stored value of the node `1091`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1091 : ℕ :=
  consChunk 288 0x8000000000000203835d5b9980000000000007d84405b3f37ffffffffffff76e04348537 <|
  consChunk 288 0x80000000000000f35a31ba317ffffffffffffded25d9b7d67ffffffffffffdfdb1d885ff <|
  consChunk 288 0x7fffffffffffff7b9bcd92e88000000000000066b3af60187ffffffffffffea40bbfbdda <|
  consChunk 288 0x800000000000005ce1b4bd0f7fffffffffffffe98c039deb80000000000000f6d8d19377 <|
  consChunk 288 0x80000000000000045c7701137fffffffffffffb4a6e8f31a80000000000000a1b3e0cf57 <|
  consChunk 288 0x7fffffffffffffb966d2c8408000000000000074115bf8148000000000000001fc18a53b <|
  consChunk 288 0x8000000000000009d26ee9b07ffffffffffffff52d3746d17fffffffffffffcc4e0d4182 <|
  consChunk 288 0x7ffffffffffffffec19f5e727ffffffffffffff80f896f877fffffffffffffa3e574a7ca <|
  consChunk 288 0x80000000000580061c1b896d800000000009a3430792621680000000000000129a73ff31 <|
  consChunk 288 0x80000000000146882da847878000000000018c14c57e045180000000000239cf57ca1403 <|
  consChunk 288 0x800000000001384d7d21abc38000000000017f188f1532138000000000011aeee953dac8 <|
  consChunk 288 0x800000000000e16a089acaef800000000000c22b64dd63a780000000000083e277cd777d <|
  consChunk 288 0x8000000000000394c491824280000000000130be66e5423780000000000063494dd5bbe1 <|
  consChunk 288 0x80000000000031e27a8b445c8000000000001cdce74b2e918000000000011b685ca0e7ad <|
  consChunk 288 0x800000000000cfe147022f9080000000000007af1ceff9c9800000000000b14776af1937 <|
  consChunk 288 0x8000000000001f104e054beb8000000000005cc7651d154f8000000000001b99653e9290 <|
  consChunk 288 0x80000000000000e2c918349f8000000000005b22815b6fca8000000000004af7ba29cbb4 <|
  0x8000000000005cbc827b3a608000000000005f9f907671f580000000000000018fcf83d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1091` pass. -/
theorem node1091_first : firstCheck 1091 node1091 = true := by
  cega

/-- The fields `13` to `24` of the node `1091` pass. -/
theorem node1091_second : fieldsCheck 13 12 1091 node1091 = true := by
  cega

/-- The stored value of the node `1092`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1092 : ℕ :=
  consChunk 288 0x80000000000001f50d40fa9780000000000007a14dcd39527ffffffffffff7aa98762197 <|
  consChunk 288 0x80000000000000ecc2175d4a7ffffffffffffdfbf089c21e7ffffffffffffe0ba3d1d31e <|
  consChunk 288 0x7fffffffffffff7f422b381a8000000000000063ec8002e27ffffffffffffeadb8089af1 <|
  consChunk 288 0x800000000000005ab9ba2ae37fffffffffffffea6ef83bb280000000000000f01b7247d1 <|
  consChunk 288 0x80000000000000048297926f7fffffffffffffb6a0d708f8800000000000009d3a53f461 <|
  consChunk 288 0x7fffffffffffffbb677c24f7800000000000007127d9dd8f8000000000000001a8c70706 <|
  consChunk 288 0x8000000000000009d47d59867ffffffffffffff539f08d2f7fffffffffffffcdb233b5fd <|
  consChunk 288 0x7fffffffffffffff018c361b7ffffffffffffff816aa28ea7fffffffffffffa633beb7ff <|
  consChunk 288 0x800000000005528202280a7280000000000957002632979480000000000000122d378359 <|
  consChunk 288 0x8000000000013bf9396be3b38000000000017ec5073788488000000000022718dfc3a520 <|
  consChunk 288 0x8000000000012ea577a44e8c8000000000017380913fc35880000000000111dfd07527e8 <|
  consChunk 288 0x800000000000dc53cbd5a7fd800000000000bd000ddeb3058000000000007ff6171438b5 <|
  consChunk 288 0x80000000000003780768667e8000000000012772941582578000000000005f0e1571e69b <|
  consChunk 288 0x800000000000314cf5ed566b8000000000001b6bd3c63339800000000001150a0420e489 <|
  consChunk 288 0x800000000000cb4ff7beb15880000000000007809d1d7a51800000000000ab87269b7078 <|
  consChunk 288 0x8000000000001d49b9b8a5a88000000000005b068a50afcf8000000000001b1bf9aee505 <|
  consChunk 288 0x80000000000000dc8c6ecc01800000000000578c78e9a33d800000000000498acc1d5837 <|
  0x8000000000005ca5284446658000000000005e14c918cd0580000000000000018fec1f5e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1092` pass. -/
theorem node1092_first : firstCheck 1092 node1092 = true := by
  cega

/-- The fields `13` to `24` of the node `1092` pass. -/
theorem node1092_second : fieldsCheck 13 12 1092 node1092 = true := by
  cega

/-- The stored value of the node `1093`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1093 : ℕ :=
  consChunk 288 0x80000000000001e70e0b2c00800000000000076c1bc53f287ffffffffffff7e542f97376 <|
  consChunk 288 0x80000000000000e6629bf5a27ffffffffffffe0a41fc6c5b7ffffffffffffe1921d834a6 <|
  consChunk 288 0x7fffffffffffff82c7a59b5780000000000000613df1fec97ffffffffffffeb71631edad <|
  consChunk 288 0x80000000000000589fcd88d87fffffffffffffeb44bb300480000000000000e9933207db <|
  consChunk 288 0x8000000000000004a1d2ac257fffffffffffffb88bca7ac78000000000000098e3c3493a <|
  consChunk 288 0x7fffffffffffffbd589da069800000000000006e52bb1d2980000000000000015a1fa0dd <|
  consChunk 288 0x8000000000000009d36a91907ffffffffffffff54b26de5f7fffffffffffffcf0bb0995e <|
  consChunk 288 0x7fffffffffffffff3bcce78d7ffffffffffffff81f874af67fffffffffffffa872bc7a37 <|
  consChunk 288 0x800000000005267b52ced3b08000000000090cc7d19bdd478000000000000011c2013d64 <|
  consChunk 288 0x80000000000131b70495822a80000000000171f0d27cc93980000000000214edb918100b <|
  consChunk 288 0x8000000000012546363734c080000000000168359ffa37ec800000000001091fa9e15377 <|
  consChunk 288 0x800000000000d75212879fe4800000000000b7ece8fa21628000000000007c287a1a86c6 <|
  consChunk 288 0x800000000000035c6be71f2d8000000000011e66d55d7a368000000000005b00225500e5 <|
  consChunk 288 0x80000000000030b294db3eb48000000000001a0d9de0bb908000000000010ec4e59c836f <|
  consChunk 288 0x800000000000c6cc33ca67108000000000000752c377478f800000000000a5f15f51423c <|
  consChunk 288 0x8000000000001b9c664cb9ce80000000000059453adf49c88000000000001aa14e5045ea <|
  consChunk 288 0x80000000000000d6828c4778800000000000541aa87b8731800000000000481daff34c36 <|
  0x8000000000005c8be1ca23608000000000005c91f30926888000000000000001900a12f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1093` pass. -/
theorem node1093_first : firstCheck 1093 node1093 = true := by
  cega

/-- The fields `13` to `24` of the node `1093` pass. -/
theorem node1093_second : fieldsCheck 13 12 1093 node1093 = true := by
  cega

/-- The stored value of the node `1094`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1094 : ℕ :=
  consChunk 288 0x80000000000001d98263197c80000000000007389e68928e7ffffffffffff81e147ede51 <|
  consChunk 288 0x80000000000000e03a63cb187ffffffffffffe181dc4c4207ffffffffffffe262f4c1221 <|
  consChunk 288 0x7fffffffffffff862cdfd358800000000000005ea75210d57ffffffffffffec02854a24a <|
  consChunk 288 0x800000000000005693cda2a27fffffffffffffec0d7c316e80000000000000e33ec8bfc6 <|
  consChunk 288 0x8000000000000004ba3d99717fffffffffffffba684af7528000000000000094af608d78 <|
  consChunk 288 0x7fffffffffffffbf3a790a19800000000000006b918cc20d80000000000000010fc25a98 <|
  consChunk 288 0x8000000000000009cf9177cc7ffffffffffffff560c0ad457fffffffffffffd05ae4851d <|
  consChunk 288 0x7fffffffffffffff70aa5f0f7ffffffffffffff82a2516b37fffffffffffffaaa2ba2b1f <|
  consChunk 288 0x800000000004fbeda7c3991c800000000008c480074fedc9800000000000001158af0405 <|
  consChunk 288 0x80000000000127bb6e660c2a8000000000016597c559fb4d8000000000020343bce79a07 <|
  consChunk 288 0x8000000000011c2e60d37d1a8000000000015d320f9d712480000000000100aede10abb2 <|
  consChunk 288 0x800000000000d266a200eb3d800000000000b2ef782639e8800000000000787a86067a50 <|
  consChunk 288 0x8000000000000341e4a0f6a48000000000011597c082652c800000000000571d274596f8 <|
  consChunk 288 0x80000000000030134e5c198180000000000018c130961e63800000000001089a5f3b0945 <|
  consChunk 288 0x800000000000c25728eaca03800000000000072592fb7ed1800000000000a0844944a225 <|
  consChunk 288 0x8000000000001a06f9d460b48000000000005783b13fcd238000000000001a28da04bb96 <|
  consChunk 288 0x80000000000000d0a9986dc780000000000050cbd3ea1c9880000000000046b0f136ef67 <|
  0x8000000000005bc3ce8c483e8000000000005b1728f23770800000000000000190280ac0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1094` pass. -/
theorem node1094_first : firstCheck 1094 node1094 = true := by
  cega

/-- The fields `13` to `24` of the node `1094` pass. -/
theorem node1094_second : fieldsCheck 13 12 1094 node1094 = true := by
  cega

/-- The stored value of the node `1095`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1095 : ℕ :=
  consChunk 288 0x80000000000001cc66639ba78000000000000706c643191d7ffffffffffff8551dcac494 <|
  consChunk 288 0x80000000000000da47a114357ffffffffffffe2587dd353d7ffffffffffffe32cff441cf <|
  consChunk 288 0x7fffffffffffff8972e5f85a800000000000005c27cd7cd67ffffffffffffec8f0e4a2fd <|
  consChunk 288 0x8000000000000054956727197fffffffffffffecc9b8680680000000000000dd1ca125d6 <|
  consChunk 288 0x8000000000000004cc2372e87fffffffffffffbc36d8790c80000000000000909c2745b6 <|
  consChunk 288 0x7fffffffffffffc10d79134a8000000000000068e3bed5768000000000000000c96f8ab0 <|
  consChunk 288 0x8000000000000009c93018607ffffffffffffff57a8429c97fffffffffffffd1a02a3e27 <|
  consChunk 288 0x7fffffffffffffffa0701f127ffffffffffffff8366f6f3d7fffffffffffffacc419d271 <|
  consChunk 288 0x800000000004d2cc8b5856f58000000000087e17c56c86e78000000000000010f12ef467 <|
  consChunk 288 0x8000000000011e036f220e3880000000000159b5e7799ec9800000000001f21592d50138 <|
  consChunk 288 0x800000000001135bf197243a80000000000152730b9c8b7b800000000000f88b543c96f9 <|
  consChunk 288 0x800000000000cd91d191ada9800000000000ae06e78fa1ec80000000000074ebb9e95e60 <|
  consChunk 288 0x800000000000032864f375688000000000010d032c4e5ef280000000000053631a28c286 <|
  consChunk 288 0x8000000000002f6f5c52da6d80000000000017858ddd0212800000000001028aaf5c71f8 <|
  consChunk 288 0x800000000000bdf15e03abbf80000000000006f90c1736228000000000009b3e84952ed8 <|
  consChunk 288 0x8000000000001888284fdc9780000000000055c25241f3a480000000000019b23ebcd6d2 <|
  consChunk 288 0x80000000000000caffce5f0a8000000000004d9eaf85091b8000000000004544fd7a19b9 <|
  0x8000000000005afa40df93be80000000000059a3f8110908800000000000000190471adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1095` pass. -/
theorem node1095_first : firstCheck 1095 node1095 = true := by
  cega

/-- The fields `13` to `24` of the node `1095` pass. -/
theorem node1095_second : fieldsCheck 13 12 1095 node1095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
