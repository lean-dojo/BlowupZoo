/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0169
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1448` to `1455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1448` to `1455`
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

* `node1448` to `node1455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1448_first`, `_second` to `node1455_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1448 : ℕ :=
  consChunk 288 0x800000000000000095fb495f800000000000000331ee59657ffffffffffffffd276b244e <|
  consChunk 288 0x80000000000000007a1cac2d7fffffffffffffff59a4c9ff7fffffffffffffff1b0e8af8 <|
  consChunk 288 0x7fffffffffffffffb91fc0ca800000000000000041b0a56d7fffffffffffffffa003f963 <|
  consChunk 288 0x800000000000000021c02cf07fffffffffffffffdbce6694800000000000000043bb5a75 <|
  consChunk 288 0x7fffffffffffffffe44ea8637fffffffffffffffe62d3832800000000000000021964a2f <|
  consChunk 288 0x7ffffffffffffffff7864bb280000000000000001ebfcfd17fffffffffffffffffadd3d6 <|
  consChunk 288 0x7ffffffffffffffffc59324f8000000000000000129cf3ad7ffffffffffffffff0439830 <|
  consChunk 288 0x7ffffffffffffffff25efab97ffffffffffffffffc20ddfe7fffffffffffffffec7bbbde <|
  consChunk 288 0x800000000000000099163a9280000000000000008a0429377fffffffffffffffff4e1b97 <|
  consChunk 288 0x80000000000000005a36b33380000000000000006d15940680000000000000008dbe232d <|
  consChunk 288 0x800000000000000006fb849c80000000000000003b13ce8680000000000000004d37396c <|
  consChunk 288 0x8000000000000000179fcffb8000000000000000249a6c778000000000000000300d46af <|
  consChunk 288 0x8000000000000000004468cf800000000000000010e8bf45800000000000000008f2f782 <|
  consChunk 288 0x80000000000000000489758d80000000000000000207b00380000000000000000c822f85 <|
  consChunk 288 0x8000000000000000060573068000000000000000005b9a4b8000000000000000064e1552 <|
  consChunk 288 0x800000000000000001a5daa58000000000000000026efa42800000000000000001879590 <|
  consChunk 288 0x8000000000000000547957ab8000000000000000010dec06800000000000000000ff9779 <|
  0x80000000000000027baa7f8c80000000000002c35275a57080000000000000000492044a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1448` pass. -/
theorem node1448_first : firstCheck 1448 node1448 = true := by
  cega

/-- The fields `13` to `24` of the node `1448` pass. -/
theorem node1448_second : fieldsCheck 13 12 1448 node1448 = true := by
  cega

/-- The stored value of the node `1449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1449 : ℕ :=
  consChunk 288 0x800000000000000093d0ce7e800000000000000325e0096a7ffffffffffffffd32292504 <|
  consChunk 288 0x8000000000000000785906b07fffffffffffffff5c0f91927fffffffffffffff1e65524d <|
  consChunk 288 0x7fffffffffffffffba236f0b800000000000000040bb3a0e7fffffffffffffffa165b8e1 <|
  consChunk 288 0x800000000000000021440ef17fffffffffffffffdc5113eb800000000000000042c2eab8 <|
  consChunk 288 0x7fffffffffffffffe4b2d3f67fffffffffffffffe68f49b38000000000000000211cc7ac <|
  consChunk 288 0x7ffffffffffffffff7a2da2780000000000000001e4de3057fffffffffffffffffad1f9b <|
  consChunk 288 0x7ffffffffffffffffc68c05080000000000000001259cef47ffffffffffffffff07f59d9 <|
  consChunk 288 0x7ffffffffffffffff291a6c97ffffffffffffffffc3166fb7fffffffffffffffecc3e3d0 <|
  consChunk 288 0x80000000000000006d9dcb5a8000000000000000613803f97fffffffffffffffff4f37ae <|
  consChunk 288 0x800000000000000045ce84fd800000000000000052105a21800000000000000067716310 <|
  consChunk 288 0x800000000000000005bb3cec800000000000000030571a3080000000000000003d6f048e <|
  consChunk 288 0x8000000000000000147700a680000000000000001f33a1e380000000000000002819eca6 <|
  consChunk 288 0x8000000000000000001b681680000000000000000ed5539a800000000000000007d3ff89 <|
  consChunk 288 0x800000000000000003810b508000000000000000020b141a80000000000000000adab8ab <|
  consChunk 288 0x800000000000000005351bc0800000000000000000222bb1800000000000000005db2af0 <|
  consChunk 288 0x800000000000000001aadb0d800000000000000001b7ea8080000000000000000191ddc3 <|
  consChunk 288 0x80000000000000005338f01080000000000000000111e1408000000000000000008e7f32 <|
  0x80000000000000027521d99480000000000002bdf242e0d5800000000000000004894610

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1449` pass. -/
theorem node1449_first : firstCheck 1449 node1449 = true := by
  cega

/-- The fields `13` to `24` of the node `1449` pass. -/
theorem node1449_second : fieldsCheck 13 12 1449 node1449 = true := by
  cega

/-- The stored value of the node `1450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1450 : ℕ :=
  consChunk 288 0x8000000000000000915cf9aa800000000000000319abba4c7ffffffffffffffd3d0c5dd2 <|
  consChunk 288 0x8000000000000000765b6bab7fffffffffffffff5eb5820c7fffffffffffffff21f91460 <|
  consChunk 288 0x7fffffffffffffffbb59202380000000000000003fb51ec97fffffffffffffffa2fb9dde <|
  consChunk 288 0x800000000000000020b1cdc57fffffffffffffffdcf83fa18000000000000000419ea1b1 <|
  consChunk 288 0x7fffffffffffffffe5318b4e7fffffffffffffffe6ee97c9800000000000000020843b19 <|
  consChunk 288 0x7ffffffffffffffff7d4272d80000000000000001dce4a0e7fffffffffffffffffb9408d <|
  consChunk 288 0x7ffffffffffffffffc6cbe31800000000000000012047b617ffffffffffffffff0b91c01 <|
  consChunk 288 0x7ffffffffffffffff2c8756b7ffffffffffffffffc36482b7fffffffffffffffed155e3c <|
  consChunk 288 0x800000000000000037a5dcc3800000000000000030b2e02b7fffffffffffffffff59b19c <|
  consChunk 288 0x80000000000000002618119180000000000000002b8dea3e80000000000000003566f269 <|
  consChunk 288 0x8000000000000000033ce99580000000000000001bd673b98000000000000000224ec998 <|
  consChunk 288 0x80000000000000000c2d880a800000000000000012393c3d800000000000000016f21f2e <|
  consChunk 288 0x800000000000000000045c4a800000000000000008e4843a800000000000000004a4c1da <|
  consChunk 288 0x800000000000000001e7033e800000000000000001503be7800000000000000006756e01 <|
  consChunk 288 0x8000000000000000031ed4de800000000000000000031ff18000000000000000039c7211 <|
  consChunk 288 0x80000000000000000117fe42800000000000000000dc540180000000000000000104b380 <|
  consChunk 288 0x800000000000000051fd3c07800000000000000000afe4ec800000000000000000367501 <|
  0x80000000000000022019959480000000000002b8bc893d4380000000000000000480987a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1450` pass. -/
theorem node1450_first : firstCheck 1450 node1450 = true := by
  cega

/-- The fields `13` to `24` of the node `1450` pass. -/
theorem node1450_second : fieldsCheck 13 12 1450 node1450 = true := by
  cega

/-- The stored value of the node `1451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1451 : ℕ :=
  consChunk 288 0x80000000000000008eb080b680000000000000030d61a6587ffffffffffffffd4805581a <|
  consChunk 288 0x8000000000000000743118d77fffffffffffffff6188a8717fffffffffffffff25baf182 <|
  consChunk 288 0x7fffffffffffffffbcb5b0db80000000000000003ea26c927fffffffffffffffa4b9e540 <|
  consChunk 288 0x8000000000000000200e69237fffffffffffffffddbbf297800000000000000040583fcc <|
  consChunk 288 0x7fffffffffffffffe5c502897fffffffffffffffe74b74fe80000000000000001fd364a7 <|
  consChunk 288 0x7ffffffffffffffff815cb4080000000000000001d442af87fffffffffffffffffcf7c8a <|
  consChunk 288 0x7ffffffffffffffffc67959c800000000000000011a0ea5c7ffffffffffffffff0f124df <|
  consChunk 288 0x7ffffffffffffffff30270427ffffffffffffffffc31e9667fffffffffffffffed6e0c3a <|
  consChunk 288 0x800000000000000022feb5d780000000000000001fd62de67fffffffffffffffff6b91c3 <|
  consChunk 288 0x800000000000000014bf87a8800000000000000018cdd1278000000000000000203daace <|
  consChunk 288 0x8000000000000000018a248080000000000000000e1dc5f8800000000000000011cbda60 <|
  consChunk 288 0x80000000000000000578f8a580000000000000000834cf8180000000000000000a8ee3aa <|
  consChunk 288 0x800000000000000000120e8f800000000000000003e64bb5800000000000000001fbf1a4 <|
  consChunk 288 0x80000000000000000107d1eb8000000000000000006fb84f800000000000000002e1ddb8 <|
  consChunk 288 0x8000000000000000017217f480000000000000000017a9178000000000000000016561b5 <|
  consChunk 288 0x80000000000000000064954c8000000000000000008e65b8800000000000000000538aa8 <|
  consChunk 288 0x800000000000000050c629668000000000000000003845348000000000000000003e7854 <|
  0x800000000000000221c5f6d180000000000002b399ecf40f80000000000000000477fb62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1451` pass. -/
theorem node1451_first : firstCheck 1451 node1451 = true := by
  cega

/-- The fields `13` to `24` of the node `1451` pass. -/
theorem node1451_second : fieldsCheck 13 12 1451 node1451 = true := by
  cega

/-- The stored value of the node `1452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1452 : ℕ :=
  consChunk 288 0x80000000000000008be9e03980000000000000030120315e7ffffffffffffffd52f78122 <|
  consChunk 288 0x800000000000000071f2373b7fffffffffffffff646f87ac7fffffffffffffff298f93ac <|
  consChunk 288 0x7fffffffffffffffbe24e9b080000000000000003d8aad0f7fffffffffffffffa68b1a40 <|
  consChunk 288 0x80000000000000001f62e8c07fffffffffffffffde8dbb5a80000000000000003f018d3d <|
  consChunk 288 0x7fffffffffffffffe662b3697fffffffffffffffe7a66b4880000000000000001f169125 <|
  consChunk 288 0x7ffffffffffffffff85fcd8180000000000000001cb5439d7fffffffffffffffffeaf392 <|
  consChunk 288 0x7ffffffffffffffffc5d965c800000000000000011364aee7ffffffffffffffff127e92f <|
  consChunk 288 0x7ffffffffffffffff33dcb897ffffffffffffffffc289d837fffffffffffffffedca0d24 <|
  consChunk 288 0x80000000000000004037491e80000000000000003c1bec287fffffffffffffffff814c6b <|
  consChunk 288 0x80000000000000001faef9f2800000000000000028e4da22800000000000000038f3ab50 <|
  consChunk 288 0x8000000000000000020620148000000000000000122ad1a18000000000000000192b1e5a <|
  consChunk 288 0x800000000000000005c2c70f800000000000000009432fb280000000000000000d02845e <|
  consChunk 288 0x8000000000000000003931a5800000000000000003e397c68000000000000000020218e0 <|
  consChunk 288 0x8000000000000000019707be80000000000000000020d4e6800000000000000003039547 <|
  consChunk 288 0x80000000000000000187c50e8000000000000000004ec2b080000000000000000102fa44 <|
  consChunk 288 0x80000000000000000022691c8000000000000000010c6adf8000000000000000000f375d <|
  consChunk 288 0x80000000000000004f93a64e8000000000000000000d015c8000000000000000009ef4ca <|
  0x800000000000000222b8dacc80000000000002ae7c2e0fae8000000000000000046f6ea7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1452` pass. -/
theorem node1452_first : firstCheck 1452 node1452 = true := by
  cega

/-- The fields `13` to `24` of the node `1452` pass. -/
theorem node1452_second : fieldsCheck 13 12 1452 node1452 = true := by
  cega

/-- The stored value of the node `1453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1453 : ℕ :=
  consChunk 288 0x8000000000000000892e8d138000000000000002f50cff517ffffffffffffffd5dbfa6df <|
  consChunk 288 0x80000000000000006fbc761c7fffffffffffffff674acb597fffffffffffffff2d554dba <|
  consChunk 288 0x7fffffffffffffffbf8e00c980000000000000003c772a4f7fffffffffffffffa854e051 <|
  consChunk 288 0x80000000000000001eba58e87fffffffffffffffdf5be5d880000000000000003db06293 <|
  consChunk 288 0x7fffffffffffffffe6fdb5ab7fffffffffffffffe8001ead80000000000000001e5cdc3d <|
  consChunk 288 0x7ffffffffffffffff8a869d380000000000000001c28a16280000000000000000005b51f <|
  consChunk 288 0x7ffffffffffffffffc540141800000000000000010cd6ff27ffffffffffffffff15df30d <|
  consChunk 288 0x7ffffffffffffffff3784d007ffffffffffffffffc1fac837fffffffffffffffee249c43 <|
  consChunk 288 0x8000000000000000770d6da280000000000000006e0e9bdd7fffffffffffffffff968b85 <|
  consChunk 288 0x80000000000000003dab7af580000000000000004e6281e880000000000000006afb30db <|
  consChunk 288 0x80000000000000000449b3de8000000000000000247078ee800000000000000032249780 <|
  consChunk 288 0x80000000000000000cb987be8000000000000000146db94480000000000000001c344f24 <|
  consChunk 288 0x80000000000000000059a8ed800000000000000008d00687800000000000000004ac63c0 <|
  consChunk 288 0x8000000000000000031c42c9800000000000000000a31598800000000000000006b444ef <|
  consChunk 288 0x80000000000000000347e8838000000000000000007b2eb0800000000000000002c19046 <|
  consChunk 288 0x800000000000000000862b17800000000000000001edcddd8000000000000000006ef85b <|
  consChunk 288 0x80000000000000004e65a1218000000000000000005140118000000000000000010820a7 <|
  0x80000000000000022287b9bd80000000000002a95e317a7380000000000000000466f222

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1453` pass. -/
theorem node1453_first : firstCheck 1453 node1453 = true := by
  cega

/-- The fields `13` to `24` of the node `1453` pass. -/
theorem node1453_second : fieldsCheck 13 12 1453 node1453 = true := by
  cega

/-- The stored value of the node `1454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1454 : ℕ :=
  consChunk 288 0x800000000000000086a2bc118000000000000002e94c92627ffffffffffffffd683bcbf8 <|
  consChunk 288 0x80000000000000006dac87257fffffffffffffff69fc29d17fffffffffffffff30eb8400 <|
  consChunk 288 0x7fffffffffffffffc0d9091d80000000000000003b70e37c7fffffffffffffffa9fdbbbc <|
  consChunk 288 0x80000000000000001e1f5e787fffffffffffffffe0155c4280000000000000003c79de44 <|
  consChunk 288 0x7fffffffffffffffe78992fa7fffffffffffffffe8592a9880000000000000001db4e0e1 <|
  consChunk 288 0x7ffffffffffffffff8e6340380000000000000001ba514e48000000000000000001a0c88 <|
  consChunk 288 0x7ffffffffffffffffc4fe24e8000000000000000106ee1207ffffffffffffffff193c488 <|
  consChunk 288 0x7ffffffffffffffff3afc9637ffffffffffffffffc1c2c227fffffffffffffffee791cc3 <|
  consChunk 288 0x80000000000000009a51996380000000000000008c857a7c7fffffffffffffffffa7217c <|
  consChunk 288 0x800000000000000055ecc06780000000000000006a58c02d80000000000000008d161db3 <|
  consChunk 288 0x80000000000000000677b244800000000000000035c81737800000000000000048102a09 <|
  consChunk 288 0x800000000000000014969daf80000000000000002077471980000000000000002b99b26b <|
  consChunk 288 0x80000000000000000058d09d80000000000000000e961915800000000000000007c628a7 <|
  consChunk 288 0x800000000000000004561a6d8000000000000000018a537180000000000000000ae49f00 <|
  consChunk 288 0x8000000000000000053e4a89800000000000000000787ee98000000000000000052ed39d <|
  consChunk 288 0x8000000000000000013c8ada80000000000000000278d923800000000000000001234c12 <|
  consChunk 288 0x80000000000000004d3c0886800000000000000000cc87fd8000000000000000012366fd <|
  0x80000000000000023660d29d80000000000002a43f6020748000000000000000045e85ac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1454` pass. -/
theorem node1454_first : firstCheck 1454 node1454 = true := by
  cega

/-- The fields `13` to `24` of the node `1454` pass. -/
theorem node1454_second : fieldsCheck 13 12 1454 node1454 = true := by
  cega

/-- The stored value of the node `1455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1455 : ℕ :=
  consChunk 288 0x800000000000000084618bb78000000000000002ddfa45aa7ffffffffffffffd72529d26 <|
  consChunk 288 0x80000000000000006bd7e8437fffffffffffffff6c6cf4477fffffffffffffff3439bfa3 <|
  consChunk 288 0x7fffffffffffffffc1f41ebc80000000000000003a7e98f67fffffffffffffffab729543 <|
  consChunk 288 0x80000000000000001d99e9b97fffffffffffffffe0ad580480000000000000003b6dd348 <|
  consChunk 288 0x7fffffffffffffffe7fcf8577fffffffffffffffe8b2019180000000000000001d29912c <|
  consChunk 288 0x7ffffffffffffffff912207780000000000000001b2fb83d80000000000000000023bbf6 <|
  consChunk 288 0x7ffffffffffffffffc54fa538000000000000000102103197ffffffffffffffff1c9bc5b <|
  consChunk 288 0x7ffffffffffffffff3e29ce77ffffffffffffffffc21e74c7fffffffffffffffeec41949 <|
  consChunk 288 0x80000000000000008cfa8e5280000000000000007e69bf167fffffffffffffffffafefe0 <|
  consChunk 288 0x80000000000000005479cf3c800000000000000065c16e1b8000000000000000832f812b <|
  consChunk 288 0x800000000000000006c4cba5800000000000000037e87fa4800000000000000048e0665f <|
  consChunk 288 0x800000000000000016df88fd80000000000000002375d3e180000000000000002e85228f <|
  consChunk 288 0x8000000000000000003746cf8000000000000000107412bc800000000000000008c193a2 <|
  consChunk 288 0x80000000000000000442244e80000000000000000217ff4080000000000000000c212f6d <|
  consChunk 288 0x800000000000000005ccf8dd80000000000000000048dda38000000000000000064aeeee <|
  consChunk 288 0x800000000000000001af15728000000000000000023b14c08000000000000000019794f4 <|
  consChunk 288 0x80000000000000004c16cb63800000000000000001195303800000000000000000da5695 <|
  0x8000000000000002851862b6800000000000029f234cfccc800000000000000004562922

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1455` pass. -/
theorem node1455_first : firstCheck 1455 node1455 = true := by
  cega

/-- The fields `13` to `24` of the node `1455` pass. -/
theorem node1455_second : fieldsCheck 13 12 1455 node1455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
