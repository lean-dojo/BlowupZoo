/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0679
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5528` to `5535` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5528` to `5535`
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

* `node5528` to `node5535`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5528_first`, `_second` to `node5535_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5528`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5528 : ℕ :=
  consChunk 288 0x8000000000000000480271ba8000000000000000f3725d9d7ffffffffffffffd216f034c <|
  consChunk 288 0x80000000000000002a8a22c77fffffffffffffffbba8f8ca7fffffffffffffffb2dfb26b <|
  consChunk 288 0x7fffffffffffffffe829d2208000000000000000214ba0d17fffffffffffffffdc6e6af9 <|
  consChunk 288 0x80000000000000000d06ddbf7ffffffffffffffff3bf4bff80000000000000001ace805b <|
  consChunk 288 0x7ffffffffffffffff6079cc17ffffffffffffffff6454e7380000000000000000ce8c9e4 <|
  consChunk 288 0x7ffffffffffffffffcd986e880000000000000000bc149268000000000000000002e05ad <|
  consChunk 288 0x7ffffffffffffffffe143f15800000000000000006f3f35a7ffffffffffffffffa770749 <|
  consChunk 288 0x7ffffffffffffffffb1edd2f7ffffffffffffffffeada2927ffffffffffffffff88a253c <|
  consChunk 288 0x800000000001c33460727d72800000000050104db85b26767fffffffffffffffff9e38e3 <|
  consChunk 288 0x80000000000002cb6ccfa0d3800000000000094e47eccf0080000000000016daaff36c4d <|
  consChunk 288 0x80000000000006e3163dbc78800000000000000d54c47f6280000000000001505d197d6a <|
  consChunk 288 0x800000000000002c10746bbb800000000000002a1bcce63b80000000000000cd6119f3e5 <|
  consChunk 288 0x80000000000000008b95c4f480000000000000029f031c718000000000000002979da8ad <|
  consChunk 288 0x80000000000000008b233ee8800000000000000129ec749a80000000000000049e1d008a <|
  consChunk 288 0x80000000000000001a5945ec8000000000000005c844c98b80000000000000001a43783f <|
  consChunk 288 0x80000000000000014c2345c380000000000000004050de7e800000000000000522cc565b <|
  consChunk 288 0x8000000000000000202a703c8000000000000000d1f28d378000000000000002222c1485 <|
  0x80000000000079a0bb797ae38000000000001e64d3faf052800000000000000017ccfe26

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5528` pass. -/
theorem node5528_first : firstCheck 5528 node5528 = true := by
  cega

/-- The fields `13` to `24` of the node `5528` pass. -/
theorem node5528_second : fieldsCheck 13 12 5528 node5528 = true := by
  cega

/-- The stored value of the node `5529`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5529 : ℕ :=
  consChunk 288 0x8000000000000000475d69d98000000000000000f01d891a7ffffffffffffffd2bb9d2b1 <|
  consChunk 288 0x80000000000000002a3b4c817fffffffffffffffbc5508d37fffffffffffffffb3aa9718 <|
  consChunk 288 0x7fffffffffffffffe83e767f800000000000000020e7a5857fffffffffffffffdcab59ed <|
  consChunk 288 0x80000000000000000cf497517ffffffffffffffff3bb4b3880000000000000001aa6b96e <|
  consChunk 288 0x7ffffffffffffffff60898d47ffffffffffffffff66ce6dd80000000000000000ce3055a <|
  consChunk 288 0x7ffffffffffffffffcc92fd980000000000000000ba852628000000000000000001c2009 <|
  consChunk 288 0x7ffffffffffffffffe2adc71800000000000000006f2d39b7ffffffffffffffffa8e1de6 <|
  consChunk 288 0x7ffffffffffffffffb2b46a77ffffffffffffffffec23b3e7ffffffffffffffff8991ecf <|
  consChunk 288 0x800000000001c02d9b8a770580000000004f9146df30aa927fffffffffffffffff93072d <|
  consChunk 288 0x80000000000002c8be9febb4800000000000093b09e7bd1a80000000000016be538632e2 <|
  consChunk 288 0x80000000000006d8e5f6e48d800000000000000d1d290361800000000000014d1c1e91a6 <|
  consChunk 288 0x800000000000002b9cecb23e800000000000002a1117fe7280000000000000cb80b9f633 <|
  consChunk 288 0x8000000000000000892f88e38000000000000002a52c790b80000000000000029a6b55f4 <|
  consChunk 288 0x80000000000000008cd2bbdc800000000000000127faf54180000000000000048dd36b67 <|
  consChunk 288 0x80000000000000001ab0b28e8000000000000005bbc3fa1b80000000000000001c07b5be <|
  consChunk 288 0x80000000000000014b243bf9800000000000000041422955800000000000000519ff2d87 <|
  consChunk 288 0x80000000000000001fad01678000000000000000d18057de80000000000000021cc9466a <|
  0x8000000000007968f0eafcde8000000000001e4765bcb47f800000000000000017b548c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5529` pass. -/
theorem node5529_first : firstCheck 5529 node5529 = true := by
  cega

/-- The fields `13` to `24` of the node `5529` pass. -/
theorem node5529_second : fieldsCheck 13 12 5529 node5529 = true := by
  cega

/-- The stored value of the node `5530`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5530 : ℕ :=
  consChunk 288 0x800000000000000046a344de8000000000000000ecbdd50d7ffffffffffffffd35f75b69 <|
  consChunk 288 0x800000000000000029db13d47fffffffffffffffbd12375f7fffffffffffffffb487799e <|
  consChunk 288 0x7fffffffffffffffe86252448000000000000000207f49e07fffffffffffffffdcf7dad3 <|
  consChunk 288 0x80000000000000000cdb9db67ffffffffffffffff3c26c5080000000000000001a71e2fa <|
  consChunk 288 0x7ffffffffffffffff611a2a97ffffffffffffffff69385c780000000000000000cd3eaa5 <|
  consChunk 288 0x7ffffffffffffffffcbf32a580000000000000000b8b4f478000000000000000000e3f69 <|
  consChunk 288 0x7ffffffffffffffffe3dd3ef800000000000000006ec38997ffffffffffffffffaa485f7 <|
  consChunk 288 0x7ffffffffffffffffb38e05c7ffffffffffffffffed335ab7ffffffffffffffff8aad91f <|
  consChunk 288 0x800000000001bd2c102e222880000000004f1305e037aabd7fffffffffffffffff8ab76c <|
  consChunk 288 0x80000000000002c60e660ab68000000000000927e46124bc80000000000016a2082a22d2 <|
  consChunk 288 0x80000000000006cec87d8fbd800000000000000ce483b8e78000000000000149dbefef2c <|
  consChunk 288 0x800000000000002b2a927b5d800000000000002a082dc1ae80000000000000c9a246f010 <|
  consChunk 288 0x800000000000000086c22bd38000000000000002ac4cba7a80000000000000029dd4ebb2 <|
  consChunk 288 0x80000000000000008e3b8aad800000000000000126654aae80000000000000047dfc2969 <|
  consChunk 288 0x80000000000000001b3942758000000000000005af55f99c80000000000000001e86cdb5 <|
  consChunk 288 0x80000000000000014a989cb8800000000000000041e2d1a080000000000000051176eba2 <|
  consChunk 288 0x80000000000000001f31647f8000000000000000d150ff148000000000000002172cdeed <|
  0x8000000000007931176e1b828000000000001e2a01515f178000000000000000179db176

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5530` pass. -/
theorem node5530_first : firstCheck 5530 node5530 = true := by
  cega

/-- The fields `13` to `24` of the node `5530` pass. -/
theorem node5530_second : fieldsCheck 13 12 5530 node5530 = true := by
  cega

/-- The stored value of the node `5531`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5531 : ℕ :=
  consChunk 288 0x800000000000000045c1f3a58000000000000000e94090107ffffffffffffffd40394594 <|
  consChunk 288 0x8000000000000000295b2a007fffffffffffffffbdefa6097fffffffffffffffb586b2d0 <|
  consChunk 288 0x7fffffffffffffffe8a149548000000000000000200e09fa7fffffffffffffffdd60a02c <|
  consChunk 288 0x80000000000000000cb6a84d7ffffffffffffffff3dd296d80000000000000001a2578e0 <|
  consChunk 288 0x7ffffffffffffffff628ea587ffffffffffffffff6b8e4e280000000000000000cb43684 <|
  consChunk 288 0x7ffffffffffffffffcc03a2880000000000000000b66da21800000000000000000073321 <|
  consChunk 288 0x7ffffffffffffffffe4aaa05800000000000000006dbe4b37ffffffffffffffffaba044a <|
  consChunk 288 0x7ffffffffffffffffb48c2917ffffffffffffffffede10327ffffffffffffffff8c1a0ec <|
  consChunk 288 0x800000000001ba31863c9efc80000000004e95798e6ac41c7fffffffffffffffff875a06 <|
  consChunk 288 0x80000000000002c3293dd27480000000000009150187bea9800000000000168547a24ace <|
  consChunk 288 0x80000000000006c4ada2f59f800000000000000ca096807e8000000000000146a0a46059 <|
  consChunk 288 0x800000000000002ab7f42f2a8000000000000029f23d77d880000000000000c7c78f9731 <|
  consChunk 288 0x8000000000000000844021f68000000000000002aef5b89c80000000000000029ebb0303 <|
  consChunk 288 0x80000000000000008e2df46b800000000000000124aada0a80000000000000046c654579 <|
  consChunk 288 0x80000000000000001a71338c8000000000000005a2e31f2180000000000000001fbd0d4f <|
  consChunk 288 0x800000000000000149b74466800000000000000041a2cb8c8000000000000005090e60e6 <|
  consChunk 288 0x80000000000000001eb792d58000000000000000d0dd3fae8000000000000002114faf71 <|
  0x80000000000078f93a2dedd08000000000001e0cabc22c5e800000000000000017863412

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5531` pass. -/
theorem node5531_first : firstCheck 5531 node5531 = true := by
  cega

/-- The fields `13` to `24` of the node `5531` pass. -/
theorem node5531_second : fieldsCheck 13 12 5531 node5531 = true := by
  cega

/-- The stored value of the node `5532`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5532 : ℕ :=
  consChunk 288 0x800000000000000044b0f81c8000000000000000e59cc51b7ffffffffffffffd4a881e24 <|
  consChunk 288 0x800000000000000028b4d58d7fffffffffffffffbef474497fffffffffffffffb6affe7d <|
  consChunk 288 0x7fffffffffffffffe900eaea80000000000000001f91c16e7fffffffffffffffddeba180 <|
  consChunk 288 0x80000000000000000c8342067ffffffffffffffff40f7887800000000000000019bc8a3b <|
  consChunk 288 0x7ffffffffffffffff65155157ffffffffffffffff6dce64580000000000000000c807ffc <|
  consChunk 288 0x7ffffffffffffffffcce73b380000000000000000b395a7b800000000000000000084603 <|
  consChunk 288 0x7ffffffffffffffffe503a76800000000000000006bfda1b7fffffffffffffffface7fff <|
  consChunk 288 0x7ffffffffffffffffb5b73db7ffffffffffffffffee1a1b27ffffffffffffffff8de8b8e <|
  consChunk 288 0x800000000001b73f7110859280000000004e1892b844e01f7fffffffffffffffff89e477 <|
  consChunk 288 0x80000000000002bff79cb683800000000000090297d034038000000000001667c65315f0 <|
  consChunk 288 0x80000000000006ba88eb5cd6800000000000000c5289d93080000000000001437adef462 <|
  consChunk 288 0x800000000000002a46fb3f658000000000000029c87f56ed80000000000000c5f9541752 <|
  consChunk 288 0x800000000000000081b844e58000000000000002aae6925480000000000000029bbc8c12 <|
  consChunk 288 0x80000000000000008c9072858000000000000001227fda4a800000000000000458eece7b <|
  consChunk 288 0x800000000000000017ecf0fc800000000000000596794afb80000000000000001ea5c1a2 <|
  consChunk 288 0x800000000000000147eded668000000000000000409bb21a800000000000000500b9386e <|
  consChunk 288 0x80000000000000001e3f85dc8000000000000000cfc502df80000000000000020b7a02aa <|
  0x80000000000078c1814ecd498000000000001def787537778000000000000000176ec13e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5532` pass. -/
theorem node5532_first : firstCheck 5532 node5532 = true := by
  cega

/-- The fields `13` to `24` of the node `5532` pass. -/
theorem node5532_second : fieldsCheck 13 12 5532 node5532 = true := by
  cega

/-- The stored value of the node `5533`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5533 : ℕ :=
  consChunk 288 0x8000000000000000437315268000000000000000e1d4fbc47ffffffffffffffd54e1b928 <|
  consChunk 288 0x800000000000000027ea489e7fffffffffffffffc01e55ac7fffffffffffffffb800f2a5 <|
  consChunk 288 0x7fffffffffffffffe97f565d80000000000000001f0b17d87fffffffffffffffde96eb80 <|
  consChunk 288 0x80000000000000000c4246677ffffffffffffffff458016e80000000000000001938b527 <|
  consChunk 288 0x7ffffffffffffffff689e98e7ffffffffffffffff6ff9ab380000000000000000c39e656 <|
  consChunk 288 0x7ffffffffffffffffce91fe180000000000000000b03564680000000000000000010fc7a <|
  consChunk 288 0x7ffffffffffffffffe4ef29c80000000000000000698c0767ffffffffffffffffae207a1 <|
  consChunk 288 0x7ffffffffffffffffb70ce587ffffffffffffffffede54e37ffffffffffffffff9013fd4 <|
  consChunk 288 0x800000000001b4569e25a1d780000000004d9c4715bb9c767fffffffffffffffff92005b <|
  consChunk 288 0x80000000000002bc837f57c280000000000008f0deeecc3f800000000000164981b04354 <|
  consChunk 288 0x80000000000006b0546f490a800000000000000c08d630358000000000000140865565f2 <|
  consChunk 288 0x8000000000000029de080ea680000000000000298fba386480000000000000c447cdcc7b <|
  consChunk 288 0x80000000000000007f457e498000000000000002a2b1dd48800000000000000296208235 <|
  consChunk 288 0x80000000000000008a75485c80000000000000012026f75f80000000000000044660fbae <|
  consChunk 288 0x800000000000000014cbeb9080000000000000058a36183c80000000000000001c11c3b7 <|
  consChunk 288 0x8000000000000001453af9d180000000000000003f7de1d48000000000000004f8c28675 <|
  consChunk 288 0x80000000000000001dc9371d8000000000000000ce0b6fd580000000000000020619aaf9 <|
  0x800000000000788a3565a6df8000000000001dd28a0ef56d800000000000000017573da8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5533` pass. -/
theorem node5533_first : firstCheck 5533 node5533 = true := by
  cega

/-- The fields `13` to `24` of the node `5533` pass. -/
theorem node5533_second : fieldsCheck 13 12 5533 node5533 = true := by
  cega

/-- The stored value of the node `5534`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5534 : ℕ :=
  consChunk 288 0x80000000000000004215888c8000000000000000ddf6757a7ffffffffffffffd5f39ec0f <|
  consChunk 288 0x8000000000000000270603ee7fffffffffffffffc162376c7fffffffffffffffb96daec2 <|
  consChunk 288 0x7fffffffffffffffea13c02380000000000000001e7d50bb7fffffffffffffffdf592b5e <|
  consChunk 288 0x80000000000000000bf7a50f7ffffffffffffffff4b07cc8800000000000000018a1b35e <|
  consChunk 288 0x7ffffffffffffffff6ce14dd7ffffffffffffffff7213db980000000000000000be5c15b <|
  consChunk 288 0x7ffffffffffffffffd0cc72380000000000000000ac74c5d8000000000000000001f35f0 <|
  consChunk 288 0x7ffffffffffffffffe48b3ef80000000000000000669b6537ffffffffffffffffaf4cda6 <|
  consChunk 288 0x7ffffffffffffffffb880a907ffffffffffffffffed60b5b7ffffffffffffffff9280f05 <|
  consChunk 288 0x800000000001b176f2aa075380000000004d20930ccd84877fffffffffffffffff9e2307 <|
  consChunk 288 0x80000000000002b8e9b729b180000000000008dff475fa04800000000000162aaa07855b <|
  consChunk 288 0x80000000000006a61128cca3800000000000000bd53c1207800000000000013dda28f54c <|
  consChunk 288 0x800000000000002984414ae18000000000000029534dc33780000000000000c2c1cf0743 <|
  consChunk 288 0x80000000000000007cf560fd80000000000000029b905f4d800000000000000290adca7a <|
  consChunk 288 0x8000000000000000893f734d80000000000000011e4aba69800000000000000438972165 <|
  consChunk 288 0x800000000000000012e1e06880000000000000057e254b46800000000000000019fe7a8c <|
  consChunk 288 0x8000000000000001421b4abb80000000000000003f0449948000000000000004f1adc0bf <|
  consChunk 288 0x80000000000000001d54a03b8000000000000000cc09b5bf800000000000000201723879 <|
  0x800000000000785306985e1e8000000000001db5bb3345248000000000000000173fc655

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5534` pass. -/
theorem node5534_first : firstCheck 5534 node5534 = true := by
  cega

/-- The fields `13` to `24` of the node `5534` pass. -/
theorem node5534_second : fieldsCheck 13 12 5534 node5534 = true := by
  cega

/-- The stored value of the node `5535`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5535 : ℕ :=
  consChunk 288 0x800000000000000040ad03098000000000000000da161b4b7ffffffffffffffd697d6ec1 <|
  consChunk 288 0x800000000000000026186fbe7fffffffffffffffc2aec9e07fffffffffffffffbae394f0 <|
  consChunk 288 0x7fffffffffffffffeab0743680000000000000001ded8b837fffffffffffffffe023d0af <|
  consChunk 288 0x80000000000000000ba97b817ffffffffffffffff50f231380000000000000001803960a <|
  consChunk 288 0x7ffffffffffffffff716b5ef7ffffffffffffffff742288a80000000000000000b8c68da <|
  consChunk 288 0x7ffffffffffffffffd34043480000000000000000a89225c8000000000000000002fa8d8 <|
  consChunk 288 0x7ffffffffffffffffe406669800000000000000006379ac77ffffffffffffffffb071d35 <|
  consChunk 288 0x7ffffffffffffffffb9fed3c7ffffffffffffffffecbafe87ffffffffffffffff9505770 <|
  consChunk 288 0x800000000001ae9f5969e9c880000000004ca57a032793ef7fffffffffffffffffabe781 <|
  consChunk 288 0x80000000000002b543ae3dd380000000000008cfc2ed44e8800000000000160b7ea17b48 <|
  consChunk 288 0x800000000000069bc5539afd800000000000000bbea992fa800000000000013b76827ca7 <|
  consChunk 288 0x80000000000000293bd09e7480000000000000291c08c36c80000000000000c168e340c5 <|
  consChunk 288 0x80000000000000007abb20598000000000000002992d7c8980000000000000028d6a0589 <|
  consChunk 288 0x800000000000000089897c4e80000000000000011d73493780000000000000043169eab8 <|
  consChunk 288 0x80000000000000001340b5b780000000000000057230dbca800000000000000019f7d2c4 <|
  consChunk 288 0x80000000000000013f1f0d1780000000000000003f60fe418000000000000004ebcd9d79 <|
  consChunk 288 0x80000000000000001ce1baef8000000000000000ca25902b8000000000000001fd66b1fe <|
  0x800000000000781bdc5b072f8000000000001d990090360a8000000000000000172863f9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5535` pass. -/
theorem node5535_first : firstCheck 5535 node5535 = true := by
  cega

/-- The fields `13` to `24` of the node `5535` pass. -/
theorem node5535_second : fieldsCheck 13 12 5535 node5535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
