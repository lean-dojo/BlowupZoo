/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0439
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3608` to `3615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3608` to `3615`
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

* `node3608` to `node3615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3608_first`, `_second` to `node3615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3608 : ℕ :=
  consChunk 288 0x80000000000004b62039fcaf800000000000056e227209e07ffffffffffffa9354b6b025 <|
  consChunk 288 0x80000000000001fce1fb5fac7ffffffffffffd6557d4cb1d7ffffffffffffc7f3e1c504e <|
  consChunk 288 0x7ffffffffffffebacf59a38e80000000000000810ebc7dad7ffffffffffffe8286f9ddff <|
  consChunk 288 0x80000000000000674510e7d27fffffffffffff3f48abd49b8000000000000106f6f58c10 <|
  consChunk 288 0x7fffffffffffff88a006dde97fffffffffffff94fd6096898000000000000087ad695359 <|
  consChunk 288 0x7fffffffffffffd7ab231888800000000000006cdbb3f7de800000000000001c81781626 <|
  consChunk 288 0x7ffffffffffffff9a55a22e880000000000000487bd45fa97fffffffffffffbe77ecaed9 <|
  consChunk 288 0x7fffffffffffffc1886235447ffffffffffffffd1e5692557fffffffffffffb1e3e663b1 <|
  consChunk 288 0x800000065175860795e85d9f80000006749eebbcc13815a880000000000000070c251fc8 <|
  consChunk 288 0x800000014673205f21306c8f800000026219d85113ceea16800000048a863cd5f6573af2 <|
  consChunk 288 0x800000000c2457a81784d7a4800000006c4b376de1611f5880000000bd21e00f7cc33f61 <|
  consChunk 288 0x800000001c15516bb56930f58000000034e3f4fd8dc625d6800000005069c086b3cf9ed1 <|
  consChunk 288 0x800000000950e0be00fa92de800000000d999f71c7a57ef480000000080ae0313a033099 <|
  consChunk 288 0x8000000008923fc26f42ad1f8000000000d014bb60a14fd0800000000a8c7c720dfdfb47 <|
  consChunk 288 0x8000000003fd34257dcb85fe800000000312db43991c39758000000001454d4bbaebbbc9 <|
  consChunk 288 0x800000000012b9060c3550308000000004ecf6fbe6ad0df5800000000031cbf4d828fd4a <|
  consChunk 288 0x80000000000000005168736980000000001033be6feef7c38000000003174325c0f31291 <|
  0x80000000000c5a507ec86d2f80000000000c5b9498b70d5a80000000000000000330f7a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3608` pass. -/
theorem node3608_first : firstCheck 3608 node3608 = true := by
  cega

/-- The fields `13` to `24` of the node `3608` pass. -/
theorem node3608_second : fieldsCheck 13 12 3608 node3608 = true := by
  cega

/-- The stored value of the node `3609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3609 : ℕ :=
  consChunk 288 0x80000000000004aaedc07eff800000000000055f88e0fce37ffffffffffffaa2b9cc2701 <|
  consChunk 288 0x80000000000001f953be52b37ffffffffffffd69e93dd5b17ffffffffffffc864cbe2e8e <|
  consChunk 288 0x7ffffffffffffebdf3275192800000000000007fe37c04197ffffffffffffe85ac8d895e <|
  consChunk 288 0x8000000000000066b49a3f167fffffffffffff40c77daec98000000000000104871d17c9 <|
  consChunk 288 0x7fffffffffffff894b25c3ca7fffffffffffff95f996ae4b8000000000000086e89b75fc <|
  consChunk 288 0x7fffffffffffffd839e7d83d800000000000006c2b4656ce800000000000001c77c17184 <|
  consChunk 288 0x7ffffffffffffff9ae58900c800000000000004790d114407fffffffffffffbedf95196f <|
  consChunk 288 0x7fffffffffffffc204a813eb7ffffffffffffffd4f9e324e7fffffffffffffb2d37dc65d <|
  consChunk 288 0x800000065175fda6b8a3a8db8000000673d8ade236c36a1a8000000000000006bed9a51f <|
  consChunk 288 0x8000000147b44e9cbda3dd608000000263c554ff60231cb7800000048bdc7ed53806e109 <|
  consChunk 288 0x800000000c249a62589c8f07800000006c62ce9c9d73b61480000000bdbdefb508c81166 <|
  consChunk 288 0x800000001c32acb68d67e6228000000034ec6b89532fa570800000005056e1017d81c637 <|
  consChunk 288 0x8000000009523a0d759df42d800000000db25d203becfffd800000000818a85be18fef88 <|
  consChunk 288 0x8000000008988e9393c257348000000000d1a0b6b619bd2d800000000a995d16891d0dde <|
  consChunk 288 0x8000000003f570637d51d632800000000317357fa811b0af80000000014165ae01c88f7f <|
  consChunk 288 0x80000000001317b7491783e88000000004ea8b47452eaa86800000000031bb7e6822ddac <|
  consChunk 288 0x8000000000000000503ac9fb80000000000f3509d8342cc980000000031b932b41bca130 <|
  0x80000000000c5763fcab26ba80000000000c58a2316740a080000000000000000331ddf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3609` pass. -/
theorem node3609_first : firstCheck 3609 node3609 = true := by
  cega

/-- The fields `13` to `24` of the node `3609` pass. -/
theorem node3609_second : fieldsCheck 13 12 3609 node3609 = true := by
  cega

/-- The stored value of the node `3610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3610 : ℕ :=
  consChunk 288 0x800000000000049fb4b8f00a8000000000000550ee1a7ae07ffffffffffffab21dcb27ba <|
  consChunk 288 0x80000000000001f5c1a28b467ffffffffffffd6e835bf5447ffffffffffffc8d651d2928 <|
  consChunk 288 0x7ffffffffffffec115d7a08d800000000000007eb8f4e85a7ffffffffffffe88d1655088 <|
  consChunk 288 0x8000000000000066209ad8a47fffffffffffff424b1264c8800000000000010214a3e2e6 <|
  consChunk 288 0x7fffffffffffff89f68231957fffffffffffff96f70a05aa8000000000000086208c38ee <|
  consChunk 288 0x7fffffffffffffd8c57170c2800000000000006b7c126d87800000000000001c6bc42864 <|
  consChunk 288 0x7ffffffffffffff9b604389e8000000000000046a806fc747fffffffffffffbf4696341f <|
  consChunk 288 0x7fffffffffffffc28536c2027ffffffffffffffd7e100dd07fffffffffffffb3c46f8162 <|
  consChunk 288 0x80000006516d47130129445180000006730a68848bfab1c68000000000000006737e5d1b <|
  consChunk 288 0x8000000148f4d19d3bed5ef180000002656cedd367b00ed8800000048d2a9ae4c6be6594 <|
  consChunk 288 0x800000000c24e4c301004edb800000006c7ae9276d1c21d080000000be5ab8d67b889740 <|
  consChunk 288 0x800000001c4f52b29e39ed738000000034f38c0d63a54f4f8000000050436574821957f8 <|
  consChunk 288 0x800000000953719529febc18800000000dcb491083aa8fbc80000000082657b9cba561bf <|
  consChunk 288 0x80000000089f1993bf4136828000000000d31b2895b8b2d4800000000aa6a7964f2b97be <|
  consChunk 288 0x8000000003ed9d021885f16880000000031ba5751e04f99780000000013da126d69ea26a <|
  consChunk 288 0x8000000000137c916a5b4caa8000000004e7c2489c78beb0800000000031aa79be60bf33 <|
  consChunk 288 0x80000000000000004f13aabd80000000000e477092b10adb80000000031fb7b133b59b35 <|
  0x80000000000c546ee702cba180000000000c55a743b7252680000000000000000332c22f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3610` pass. -/
theorem node3610_first : firstCheck 3610 node3610 = true := by
  cega

/-- The fields `13` to `24` of the node `3610` pass. -/
theorem node3610_second : fieldsCheck 13 12 3610 node3610 = true := by
  cega

/-- The stored value of the node `3611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3611 : ℕ :=
  consChunk 288 0x800000000000049474a9f27c800000000000054251976cd27ffffffffffffac1813259e9 <|
  consChunk 288 0x80000000000001f22b333dc07ffffffffffffd73269904337ffffffffffffc9487a096fe <|
  consChunk 288 0x7ffffffffffffec437abb53e800000000000007d8f0514897ffffffffffffe8bf5e6c215 <|
  consChunk 288 0x800000000000006588f662e27fffffffffffff43d387b89480000000000000ff9f6b4db8 <|
  consChunk 288 0x7fffffffffffff8aa268113e7fffffffffffff97f5ba8ce0800000000000008554fc18fa <|
  consChunk 288 0x7fffffffffffffd94de158d4800000000000006acde9456c800000000000001c5d9d0114 <|
  consChunk 288 0x7ffffffffffffff9bc6f814f8000000000000045c179953b7fffffffffffffbfacfd8381 <|
  consChunk 288 0x7fffffffffffffc30a0c78d97ffffffffffffffda9b7cf947fffffffffffffb4b69f0e72 <|
  consChunk 288 0x80000006515b948d464d8f0780000006723450dafb5cba4480000000000000062a25cc0a <|
  consChunk 288 0x800000014a34ad2d5cad6055800000026710ac3c005e871f800000048e70b02a38947248 <|
  consChunk 288 0x800000000c2538286daecec6800000006c93908a6fb619ac80000000bef842151adc1ed1 <|
  consChunk 288 0x800000001c6b40d634efcfc18000000034f95c19311f358480000000502f5a396aab78dd <|
  consChunk 288 0x800000000954876e8d9b1fe6800000000de46096ac9b5764800000000833ec8d38cb43c2 <|
  consChunk 288 0x8000000008a5e225884a28ae8000000000d4838bfbc940c4800000000ab45bff7c12c03a <|
  consChunk 288 0x8000000003e5beabb88170e68000000003202b31cd8f5a6a80000000013a00b3b24d666d <|
  consChunk 288 0x800000000013e6ade2f7aa118000000004e49db2b1472f65800000000031990da5306048 <|
  consChunk 288 0x80000000000000004df2f65a80000000000d6b14c416eb5c800000000323adaeb349c3bc <|
  0x80000000000c51716731aea080000000000c52a3f8f09e00800000000000000003339fa5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3611` pass. -/
theorem node3611_first : firstCheck 3611 node3611 = true := by
  cega

/-- The fields `13` to `24` of the node `3611` pass. -/
theorem node3611_second : fieldsCheck 13 12 3611 node3611 = true := by
  cega

/-- The stored value of the node `3612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3612 : ℕ :=
  consChunk 288 0x80000000000004892d3231158000000000000533b2e9d32a7ffffffffffffad0e4687216 <|
  consChunk 288 0x80000000000001ee900d25d27ffffffffffffd77d34bd09f7ffffffffffffc9bb49adfec <|
  consChunk 288 0x7ffffffffffffec758d80d96800000000000007c658f7c627ffffffffffffe8f1a68d159 <|
  consChunk 288 0x8000000000000064ed96fd607fffffffffffff4560f1b5cf80000000000000fd275fe003 <|
  consChunk 288 0x7fffffffffffff8b4f1c2c8a7fffffffffffff98f5a7ac57800000000000008485b49101 <|
  consChunk 288 0x7fffffffffffffd9d3560d8b800000000000006a209f852c800000000000001c4d66b16f <|
  consChunk 288 0x7ffffffffffffff9c1ae28888000000000000044dd2ecd487fffffffffffffc012d7cbda <|
  consChunk 288 0x7fffffffffffffc3932324fd7ffffffffffffffdd2a408947fffffffffffffb5a9ed048e <|
  consChunk 288 0x8000000651413e1cf1fa65da800000067156c0ecbd3697358000000000000005e2def3a5 <|
  consChunk 288 0x800000014b73f158435ba0f18000000268b0ac941530f098800000048faefc496761a958 <|
  consChunk 288 0x800000000c2596a4474a2d1e800000006cacd40c6287e69080000000bf969aaefde8d84c <|
  consChunk 288 0x800000001c8676d962f25e5c8000000034fde50fe3b786db80000000501ad090f77d4dd9 <|
  consChunk 288 0x8000000009557bb2f872c228800000000dfda22bc0ede79a80000000084165c9813b8bdd <|
  consChunk 288 0x8000000008acea03ec8c0c7a8000000000d5d94d14fa8b06800000000ac27b2542dd192d <|
  consChunk 288 0x8000000003ddda5ef3be9c20800000000324c6bc5878e58680000000013685783a3d4166 <|
  consChunk 288 0x800000000014552a0596e8eb8000000004e11fad378e44b48000000000318760c93ff1f5 <|
  consChunk 288 0x80000000000000004cd88dfd80000000000c9fff8db4e0988000000003277245e74b95ce <|
  0x80000000000c4e6bc8fa2b8480000000000c4f989cbdd92380000000000000000334730a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3612` pass. -/
theorem node3612_first : firstCheck 3612 node3612 = true := by
  cega

/-- The fields `13` to `24` of the node `3612` pass. -/
theorem node3612_second : fieldsCheck 13 12 3612 node3612 = true := by
  cega

/-- The stored value of the node `3613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3613 : ℕ :=
  consChunk 288 0x800000000000047dde25cb41800000000000052511dbda1d7ffffffffffffae0479e8ab4 <|
  consChunk 288 0x80000000000001eaeff28d487ffffffffffffd7c89a1dc767ffffffffffffca2ec304474 <|
  consChunk 288 0x7ffffffffffffeca797579d2800000000000007b3c81fab67ffffffffffffe923f22f8f8 <|
  consChunk 288 0x80000000000000644e73372d7fffffffffffff46f350df0080000000000000faac85efac <|
  consChunk 288 0x7fffffffffffff8bfcd4f4957fffffffffffff99f6cedfb18000000000000083b2904980 <|
  consChunk 288 0x7fffffffffffffda55e69243800000000000006974127f91800000000000001c3b380aef <|
  consChunk 288 0x7ffffffffffffff9c5d67ce78000000000000043fb33fc6b7fffffffffffffc0782f6044 <|
  consChunk 288 0x7fffffffffffffc4206da1ab7ffffffffffffffdf8e79b3a7fffffffffffffb69e333eb4 <|
  consChunk 288 0x80000006511eaf9d0d2a8ff880000006707225b7a5e4a77480000000000000059db4204d <|
  consChunk 288 0x800000014cb2b54f6436d0a0800000026a4d15fc039db02c8000000490e5cd72b83fe2dc <|
  consChunk 288 0x800000000c2602af6f96938f800000006cc6c63fdf64272180000000c035d6eac11ed9c4 <|
  consChunk 288 0x800000001ca0f5cca34ccec48000000035013293b1143026800000005005dc7a02dd0a05 <|
  consChunk 288 0x8000000009564e8214e873de800000000e170cec6114beeb80000000084ec2c95a2a2107 <|
  consChunk 288 0x8000000008b4331b36c10d358000000000d71bd048952e7d800000000ad10645d9e1467a <|
  consChunk 288 0x8000000003d5f54099755bd780000000032978163e186a6480000000013330a25b878608 <|
  consChunk 288 0x800000000014c72ac80bd8f88000000004dd4ab5e3f06db7800000000031759bad5fa110 <|
  consChunk 288 0x80000000000000004bc4535a80000000000be624e1dab06a80000000032b02bbeddfb769 <|
  0x80000000000c4b5e6c77e6a880000000000c4c858f2287f4800000000000000003353a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3613` pass. -/
theorem node3613_first : firstCheck 3613 node3613 = true := by
  cega

/-- The fields `13` to `24` of the node `3613` pass. -/
theorem node3613_second : fieldsCheck 13 12 3613 node3613 = true := by
  cega

/-- The stored value of the node `3614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3614 : ℕ :=
  consChunk 288 0x800000000000047287a0177c80000000000005166e82b0ad7ffffffffffffaefaabe2e08 <|
  consChunk 288 0x80000000000001e74ad733c57ffffffffffffd81499211047ffffffffffffcaa2e47b592 <|
  consChunk 288 0x7ffffffffffffecd997849c7800000000000007a13d8c6b17ffffffffffffe9564234378 <|
  consChunk 288 0x8000000000000063ab9181897fffffffffffff488a8c7c1c80000000000000f82f00fe77 <|
  consChunk 288 0x7fffffffffffff8cabb64baa7fffffffffffff9af92ac21e8000000000000082db7fd2e8 <|
  consChunk 288 0x7fffffffffffffdad59fe2eb8000000000000068c82b3f08800000000000001c272307f2 <|
  consChunk 288 0x7ffffffffffffff9c901e93c80000000000000431ba0c6797fffffffffffffc0dd0afe63 <|
  consChunk 288 0x7fffffffffffffc4b1d606227ffffffffffffffe1c9a66837fffffffffffffb793428db9 <|
  consChunk 288 0x8000000650f45256764e8606800000066f86e919286ee33d80000000000000055aaa545a <|
  consChunk 288 0x800000014df110a9a9f75008800000026be60fbe03599e0780000004921570b5131fb9f8 <|
  consChunk 288 0x800000000c267ec677f29da0800000006ce179c1d35da2b580000000c0d60b5711996005 <|
  consChunk 288 0x800000001cbabee73bd285ec800000003503507b94f5d151800000004ff091ec13a5800a <|
  consChunk 288 0x80000000095700093925441c800000000e309fea9e720e6a80000000085c02ec2396db3c <|
  consChunk 288 0x8000000008bbbf5330eec94f8000000000d84a7d3a1b0815800000000adffe911224f382 <|
  consChunk 288 0x8000000003ce1463390e694d80000000032e3f3e6967c8668000000001300348cfa5c8e7 <|
  consChunk 288 0x8000000000153be03e366e898000000004d9217a0622a64880000000003163eb6f781241 <|
  consChunk 288 0x80000000000000004ab628a880000000000b3d675193388e80000000032e5c6d434c9389 <|
  0x80000000000c4849b0a1a46d80000000000c496b2efdaf7780000000000000000335f3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3614` pass. -/
theorem node3614_first : firstCheck 3614 node3614 = true := by
  cega

/-- The fields `13` to `24` of the node `3614` pass. -/
theorem node3614_second : fieldsCheck 13 12 3614 node3614 = true := by
  cega

/-- The stored value of the node `3615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3615 : ℕ :=
  consChunk 288 0x80000000000004672a05efd48000000000000507c9411ac67ffffffffffffaff0d66e8c1 <|
  consChunk 288 0x80000000000001e3a0e18ea07ffffffffffffd8612db3c0f7ffffffffffffcb17a88f923 <|
  consChunk 288 0x7ffffffffffffed0b8af8d5a8000000000000078eb9ec53e7ffffffffffffe98894d576f <|
  consChunk 288 0x800000000000006305085b6d7fffffffffffff4a2672409c80000000000000f5af143e2d <|
  consChunk 288 0x7fffffffffffff8d5bd132f17fffffffffffff9bfcb2c16c80000000000000820089eaf8 <|
  consChunk 288 0x7fffffffffffffdb5284dee980000000000000681cdeea4b800000000000001c1134e9fe <|
  consChunk 288 0x7ffffffffffffff9cb4cb7a280000000000000423e974c997fffffffffffffc1416d76a1 <|
  consChunk 288 0x7fffffffffffffc5473d671d7ffffffffffffffe3dd909ab7fffffffffffffb888e278f2 <|
  consChunk 288 0x8000000650c2771452105ec4800000066e955c55eec5129b800000000000000519c171d8 <|
  consChunk 288 0x800000014f2f147470e0662a800000026d7bb69182ecdf2880000004933e20762d0b3a78 <|
  consChunk 288 0x800000000c270d0471205343800000006cfcfdebaff0e61780000000c17747e81da21add <|
  consChunk 288 0x800000001cd3d250c4bc25eb80000000350448c620ae61f6800000004fdb021114036400 <|
  consChunk 288 0x800000000957908a2eab74a7800000000e4a59792ef9aaf6800000000869252ffeb0a26d <|
  consChunk 288 0x8000000008c39056520e99b28000000000d964cb5e3b35fc800000000aef64a9daf7ff9a <|
  consChunk 288 0x8000000003c63c9024d5b3c18000000003331c33afa9662580000000012cfe4b81db3a80 <|
  consChunk 288 0x800000000015b2884dfbfa048000000004d4a6b0e383ac368000000000315284b33ed1fe <|
  consChunk 288 0x800000000000000049adf0a380000000000aa59b20f4f8908000000003317cc1dc269181 <|
  0x80000000000c452ddd03e6a780000000000c4649c3c43fb8800000000000000003369f85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3615` pass. -/
theorem node3615_first : firstCheck 3615 node3615 = true := by
  cega

/-- The fields `13` to `24` of the node `3615` pass. -/
theorem node3615_second : fieldsCheck 13 12 3615 node3615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
