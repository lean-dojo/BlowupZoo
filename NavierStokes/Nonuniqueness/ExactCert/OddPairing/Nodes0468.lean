/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0456
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3744` to `3751` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3744` to `3751`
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

* `node3744` to `node3751`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3744_first`, `_second` to `node3751_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3744`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3744 : ℕ :=
  consChunk 288 0x7ffffffffffffec85fd937727ffffffffffffe5f8691375f80000000000001c0d4a0e2f2 <|
  consChunk 288 0x7fffffffffffffa4134697d98000000000000081a1b7fba480000000000000c562825617 <|
  consChunk 288 0x80000000000000335e8583167fffffffffffffea825d4f58800000000000003f6a97c5b1 <|
  consChunk 288 0x7ffffffffffffff1d55585fc8000000000000020c7ae05ef7fffffffffffffd834d6a68d <|
  consChunk 288 0x800000000000001a2c4307b88000000000000026699983617fffffffffffffe411f8344f <|
  consChunk 288 0x800000000000000d965769d27fffffffffffffed0a0b73cc7ffffffffffffffeb5948cd0 <|
  consChunk 288 0x7ffffffffffffff92d69f5007ffffffffffffff17b6f94128000000000000000318ba969 <|
  consChunk 288 0x8000000000000008f62438f27ffffffffffffffbb1e0067c80000000000000097e9f67d7 <|
  consChunk 288 0x800000055f9056486c711d6680000005473eacf500e11f9f80000000000000007e9dafc0 <|
  consChunk 288 0x80000001b0150e9ad69ac88980000002a43aedac664a21808000000444eca551d1b724a7 <|
  consChunk 288 0x800000000ff8843dfb863303800000009504ee4f4a225d598000000114bdce2864e50fa2 <|
  consChunk 288 0x80000000175c1ab68aa1fb2a800000002e3bec37af57d9a780000000571874bd75607bc6 <|
  consChunk 288 0x8000000007f29e53137ed9fc800000000deebfb7831dcc66800000000745bc8f273c5b71 <|
  consChunk 288 0x800000000cff656af86e027a80000000008f044cede8357a800000000d825f09884c23ac <|
  consChunk 288 0x8000000006269979ffbfac40800000000655971d6d4bce5280000000020dacc0f9f33941 <|
  consChunk 288 0x8000000000167d00a73fc694800000000668d0eb18998a28800000000052438f5b957176 <|
  consChunk 288 0x800000000000000021734f5680000000000865c8b0ffca068000000002e934e224df83a9 <|
  0x800000000009d2aa7896493e800000000009d220eb3810f680000000000000000241cd4f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3744` pass. -/
theorem node3744_first : firstCheck 3744 node3744 = true := by
  cega

/-- The fields `13` to `24` of the node `3744` pass. -/
theorem node3744_second : fieldsCheck 13 12 3744 node3744 = true := by
  cega

/-- The stored value of the node `3745`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3745 : ℕ :=
  consChunk 288 0x7ffffffffffffebf3faf26c57ffffffffffffe55833d41e880000000000001ca9a74fe42 <|
  consChunk 288 0x7fffffffffffff9f7d05ccb580000000000000876eab3dea80000000000000cca7a509f5 <|
  consChunk 288 0x8000000000000035e1899ff67fffffffffffffe96e0de19c8000000000000042bd210f25 <|
  consChunk 288 0x7ffffffffffffff123fe2e8880000000000000220a9e74827fffffffffffffd66515ad29 <|
  consChunk 288 0x800000000000001b1e7b8483800000000000002752b08edc7fffffffffffffe323e543ae <|
  consChunk 288 0x800000000000000dd84a49c77fffffffffffffebfe30298a7ffffffffffffffe51229013 <|
  consChunk 288 0x7ffffffffffffff93a16ca4c7ffffffffffffff0da702ce58000000000000000ead89327 <|
  consChunk 288 0x800000000000000958c61f3c7ffffffffffffffb907054e3800000000000000a1a6d2012 <|
  consChunk 288 0x800000055c7ef2e6c4ad6ee580000005440b2699d5c7856f8000000000000000ac743fb1 <|
  consChunk 288 0x80000001b00d38bc4524012980000002a374172eff0da0548000000442e091448f0a28bc <|
  consChunk 288 0x800000001005184049019451800000009567722bd0c1d4348000000115179c308cee85fe <|
  consChunk 288 0x800000001759e0db8c6b719e800000002e570ca0d9718b3180000000575f74272155687f <|
  consChunk 288 0x8000000007ef35d017bce77b800000000ddd96b3d4e51edd800000000741939e2b08c244 <|
  consChunk 288 0x800000000cf1ad58a3e56cd680000000009048ddd678d3c8800000000d6c3402ecf5bd61 <|
  consChunk 288 0x8000000006243d6056a44b4e800000000656b1709fac8ae8800000000208338643f47546 <|
  consChunk 288 0x800000000016e5d18f0816db8000000006738943b89bb08580000000005301f5cd526363 <|
  consChunk 288 0x80000000000000002163ce148000000000083c14cdb039778000000002f364ad98c2db88 <|
  0x800000000009cc770d130ed3800000000009cbec081112dd8000000000000000023e7297

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3745` pass. -/
theorem node3745_first : firstCheck 3745 node3745 = true := by
  cega

/-- The fields `13` to `24` of the node `3745` pass. -/
theorem node3745_second : fieldsCheck 13 12 3745 node3745 = true := by
  cega

/-- The stored value of the node `3746`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3746 : ℕ :=
  consChunk 288 0x7ffffffffffffeb62e2dfdc07ffffffffffffe4b92fbd84780000000000001d44c0ecf98 <|
  consChunk 288 0x7fffffffffffff9ae9bb5a89800000000000008d362eb7fb80000000000000d3e3932326 <|
  consChunk 288 0x800000000000003863c7bc417fffffffffffffe85a1dad6780000000000000460e591edc <|
  consChunk 288 0x7ffffffffffffff0734d5e7d80000000000000234c794d877fffffffffffffd49612514f <|
  consChunk 288 0x800000000000001c0ea5f71e80000000000000283a17e7557fffffffffffffe23774329a <|
  consChunk 288 0x800000000000000e184bcd447fffffffffffffeaf3bb64817ffffffffffffffdec2790a3 <|
  consChunk 288 0x7ffffffffffffff94877b8cc7ffffffffffffff03b26f1248000000000000001a4fa8d49 <|
  consChunk 288 0x8000000000000009bb96b51d7ffffffffffffffb700f7679800000000000000ab6001f74 <|
  consChunk 288 0x80000005596b1bfade19fd168000000540d5e83543e5d2408000000000000000da6739d4 <|
  consChunk 288 0x80000001b001daa18d8a6cfa80000002a2a95f42f902b6418000000440d0f14c1b455ffc <|
  consChunk 288 0x800000001011a418bfbf5bd58000000095c94114ef4b3abf80000001156f06ad680081bd <|
  consChunk 288 0x8000000017586351aa61886e800000002e731f783badedc28000000057a6f792d352cb12 <|
  consChunk 288 0x8000000007ebc89fe78066f4800000000dccdf1f663bb93780000000073db0aaa7a4fa72 <|
  consChunk 288 0x800000000ce3ae9cad08caf78000000000919618728ef3d5800000000d56224419822f19 <|
  consChunk 288 0x800000000621517db242927f800000000657a5f440791d5280000000020297d2f2d03c51 <|
  consChunk 288 0x80000000001755fcf83d9eb780000000067dced031119b4f800000000053c4d3b66cc709 <|
  consChunk 288 0x8000000000000000215448198000000000081cf636bc09ee8000000002fd9c7a617547d2 <|
  0x800000000009c63c17e0b560800000000009c5afa15b49018000000000000000023b15d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3746` pass. -/
theorem node3746_first : firstCheck 3746 node3746 = true := by
  cega

/-- The fields `13` to `24` of the node `3746` pass. -/
theorem node3746_second : fieldsCheck 13 12 3746 node3746 = true := by
  cega

/-- The stored value of the node `3747`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3747 : ℕ :=
  consChunk 288 0x7ffffffffffffead2b4c65ad7ffffffffffffe41b5bfe25280000000000001dde97d9118 <|
  consChunk 288 0x7fffffffffffff96595db50a8000000000000092f84954ea80000000000000db16535666 <|
  consChunk 288 0x800000000000003ae5534cfd7fffffffffffffe7468700a280000000000000495e4d29b6 <|
  consChunk 288 0x7fffffffffffffefc331e36480000000000000248d5772dc7fffffffffffffd2c7b42754 <|
  consChunk 288 0x800000000000001cfcd597f780000000000000291fc95a177fffffffffffffe14c8bb8cf <|
  consChunk 288 0x800000000000000e5667ac7e7fffffffffffffe9eaa918d07ffffffffffffffd86b1b127 <|
  consChunk 288 0x7ffffffffffffff9589233577fffffffffffffef9d945b8280000000000000025fed2865 <|
  consChunk 288 0x800000000000000a1e8f969b7ffffffffffffffb50cdb633800000000000000b5150e573 <|
  consChunk 288 0x80000005565559edb3b3d492800000053d9f702950f42427800000000000000108634f6c <|
  consChunk 288 0x80000001aff32c58ae97397080000002a1db1a44e716cebf800000043ebe401489a5e695 <|
  consChunk 288 0x80000000101e298533d0f11780000000962a6ba239df43b68000000115c42f985a8bded6 <|
  consChunk 288 0x800000001757a8bd5df4b667800000002e902d0e22fd793b8000000057ef097a3c69c046 <|
  consChunk 288 0x8000000007e856656cfce020800000000dbca07be14afd1980000000073a16a3b10596b4 <|
  consChunk 288 0x800000000cd56fa7a7d9214c800000000092eb23cb0a267e800000000d40333ed9240431 <|
  consChunk 288 0x80000000061dd91484a509a380000000065874c422ea32138000000001fcdd665be20071 <|
  consChunk 288 0x800000000017cd2d55e6a6908000000006879dfd889360eb8000000000548c1e77221a9a <|
  consChunk 288 0x80000000000000002144bab0800000000008086accb71d36800000000307d8329e7b0f61 <|
  0x800000000009bffa215bc1ac800000000009bf6c3f6a00ab80000000000000000237b711

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3747` pass. -/
theorem node3747_first : firstCheck 3747 node3747 = true := by
  cega

/-- The fields `13` to `24` of the node `3747` pass. -/
theorem node3747_second : fieldsCheck 13 12 3747 node3747 = true := by
  cega

/-- The stored value of the node `3748`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3748 : ℕ :=
  consChunk 288 0x7ffffffffffffea4373ccce37ffffffffffffe37ebbb6b9780000000000001e77293b401 <|
  consChunk 288 0x7fffffffffffff91cc0b84298000000000000098b4d5290180000000000000e23fb960c3 <|
  consChunk 288 0x800000000000003d6621b1dc7fffffffffffffe6334fe185800000000000004cace8a0c4 <|
  consChunk 288 0x7fffffffffffffef13a66a8e8000000000000025cd3e30aa7fffffffffffffd0f9fc13b8 <|
  consChunk 288 0x800000000000001de90fe2b6800000000000002a03bb8abf7fffffffffffffe0632281a3 <|
  consChunk 288 0x800000000000000e92a1d0fa7fffffffffffffe8e2fefe5b7ffffffffffffffd20cc2cfa <|
  consChunk 288 0x7ffffffffffffff96a6d30117fffffffffffffef01c1e4cc80000000000000031ba7fb97 <|
  consChunk 288 0x800000000000000a81a422017ffffffffffffffb32bda51e800000000000000bec5023c2 <|
  consChunk 288 0x80000005533e08798461078e800000053a68122116983be580000000000000013652d76f <|
  consChunk 288 0x80000001afe1549decc0e4f580000002a109833843cb8cf1800000043ca8d1fbdbc603b7 <|
  consChunk 288 0x80000000102aa979abd31c9780000000968afb49cfea04c18000000116172cfcae16b137 <|
  consChunk 288 0x800000001757b5e3c29c156f800000002eae3a9f9dad8d18800000005837af7ce73cc5a3 <|
  consChunk 288 0x8000000007e4ded09de81eca800000000dace0ddb7f5853f800000000736c7c80ec67a4e <|
  consChunk 288 0x800000000cc6f650a317058f8000000000944744e331be45800000000d2a6f109553c56c <|
  consChunk 288 0x800000000619d722113346d28000000006591e083eb155258000000001f7079efbdcfa37 <|
  consChunk 288 0x8000000000184b03ba70a73a800000000690f32fc7ba014980000000005557c5645bd99d <|
  consChunk 288 0x80000000000000002135233a800000000007fe63c12a0ef58000000003121396ac9545eb <|
  0x800000000009b9b187eb7c2d800000000009b922409b7260800000000000000002345667

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3748` pass. -/
theorem node3748_first : firstCheck 3748 node3748 = true := by
  cega

/-- The fields `13` to `24` of the node `3748` pass. -/
theorem node3748_second : fieldsCheck 13 12 3748 node3748 = true := by
  cega

/-- The stored value of the node `3749`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3749 : ℕ :=
  consChunk 288 0x7ffffffffffffe9b526c2f6f7ffffffffffffe2e355e2cf180000000000001f0e6e85510 <|
  consChunk 288 0x7fffffffffffff8d420b4944800000000000009e6b80054380000000000000e95f66e3e1 <|
  consChunk 288 0x800000000000003fe60a346e7fffffffffffffe5208a095c800000000000004ff9f55730 <|
  consChunk 288 0x7fffffffffffffee64b1a5f580000000000000270c1f14797fffffffffffffcf2d046aec <|
  consChunk 288 0x800000000000001ed34c73f4800000000000002ae5e243107fffffffffffffdf7b3f5fbc <|
  consChunk 288 0x800000000000000eccf610bd7fffffffffffffe7dccc71b57ffffffffffffffcba7f02da <|
  consChunk 288 0x7ffffffffffffff97e1179027fffffffffffffee67c2112e8000000000000003d81eff1f <|
  consChunk 288 0x800000000000000ae4c1c7847ffffffffffffffb15f45a4b800000000000000c86e6f9d8 <|
  consChunk 288 0x800000055025442bebe62fed80000005372fe5b58313a2378000000000000001641d9ff7 <|
  consChunk 288 0x80000001afcc60762e5e352a80000002a034b0564a408e27800000043a90c4c874cdd664 <|
  consChunk 288 0x80000000103723ab577241b08000000096eaee6957c1ad7f80000001166802b81ba48987 <|
  consChunk 288 0x8000000017588cb690055105800000002ecd489f37d94129800000005880e79e6e496f90 <|
  consChunk 288 0x8000000007e161a3539d6351800000000d9da44bcf2817e5800000000733c55251e368cd <|
  consChunk 288 0x800000000cb847816ee36157800000000095a9f1c45890ca800000000d14dbf3d9ffef53 <|
  consChunk 288 0x8000000006154e15d5788349800000000659a1f832438a298000000001f1195079ba3612 <|
  consChunk 288 0x800000000018cf17fa0ab2bb800000000699ca9d9db76ce580000000005627b6ad8fc034 <|
  consChunk 288 0x800000000000000021257f2d800000000007fec4e7c2930880000000031c4a3285fa5c39 <|
  0x800000000009b36269c953bb800000000009b2d1c31ff76b80000000000000000230f3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3749` pass. -/
theorem node3749_first : firstCheck 3749 node3749 = true := by
  cega

/-- The fields `13` to `24` of the node `3749` pass. -/
theorem node3749_second : fieldsCheck 13 12 3749 node3749 = true := by
  cega

/-- The stored value of the node `3750`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3750 : ℕ :=
  consChunk 288 0x7ffffffffffffe927d742ead7ffffffffffffe249346b4b280000000000001fa45e591d4 <|
  consChunk 288 0x7fffffffffffff88bbc2698980000000000000a41bd59e3280000000000000f074d71c0c <|
  consChunk 288 0x800000000000004264cc79cd7fffffffffffffe40e505b9a80000000000000534522e4b8 <|
  consChunk 288 0x7fffffffffffffedb663dd03800000000000002849dbfd087fffffffffffffcd60fba279 <|
  consChunk 288 0x800000000000001fbb77f801800000000000002bc62f61e97fffffffffffffde94f600c6 <|
  consChunk 288 0x800000000000000f0559cd997fffffffffffffe6d8282c7d7ffffffffffffffc53cf6082 <|
  consChunk 288 0x7ffffffffffffff9938976e37fffffffffffffedcfae5cab80000000000000049543a64d <|
  consChunk 288 0x800000000000000b47d1958b7ffffffffffffffafa8911fd800000000000000d20f8e51f <|
  consChunk 288 0x800000054d0ae5bb7fb5b50b8000000533f6c237d7b22b44800000000000000191a94368 <|
  consChunk 288 0x80000001afb44072282e1463800000029f5c8fb0092267f7800000043875fb5483a1671e <|
  consChunk 288 0x800000001043966098ce959a80000000974a36ba01236ac08000000116b6a03adc735107 <|
  consChunk 288 0x80000000175a2bf7dab2b07c800000002eed5200afa393c78000000058caa725a59e4a99 <|
  consChunk 288 0x8000000007dddeb2471ec752800000000d8eec8b694b078d8000000007310f5b15cfd69e <|
  consChunk 288 0x800000000ca967199f59006780000000009712d8fa4d1acb800000000cff7e16cd1d97e1 <|
  consChunk 288 0x8000000006103fb7b2e223a780000000065a00dcc4ffb20c8000000001eb14bac99635a0 <|
  consChunk 288 0x80000000001958fae624da488000000006a22041c83972dc800000000056fbe5520613de <|
  consChunk 288 0x80000000000000002115cc1280000000000809647d2268ae8000000003267759ce680f8c <|
  0x800000000009ad0c9ed0e7b4800000000009ac7a9eca24d88000000000000000022d8f9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3750` pass. -/
theorem node3750_first : firstCheck 3750 node3750 = true := by
  cega

/-- The fields `13` to `24` of the node `3750` pass. -/
theorem node3750_second : fieldsCheck 13 12 3750 node3750 = true := by
  cega

/-- The stored value of the node `3751`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3751 : ℕ :=
  consChunk 288 0x7ffffffffffffe89b90384a77ffffffffffffe1b06296eea80000000000002038ee09a2c <|
  consChunk 288 0x7fffffffffffff8439a5944b80000000000000a9c5510bde80000000000000f77f72de81 <|
  consChunk 288 0x8000000000000044e21bfd887fffffffffffffe2fcc2674e80000000000000568e13a673 <|
  consChunk 288 0x7fffffffffffffed08d272358000000000000029864e7ece7fffffffffffffcb961abd40 <|
  consChunk 288 0x8000000000000020a1798550800000000000002ca494352a7fffffffffffffddb060daf0 <|
  consChunk 288 0x800000000000000f3bbf1d367fffffffffffffe5d52c559c7ffffffffffffffbecc0b757 <|
  consChunk 288 0x7ffffffffffffff9aae080b57fffffffffffffed39a37a9f800000000000000553067abf <|
  consChunk 288 0x800000000000000baabaacdf7ffffffffffffffae0943ec7800000000000000dba66faa4 <|
  consChunk 288 0x8000000549ee8c41abcd2aae8000000530bc489685d3fb8a8000000000000001bed9f19d <|
  consChunk 288 0x80000001af98cc3fb5fe3ee1800000029e80ecad3520ec89800000043658262e991d9f5a <|
  consChunk 288 0x80000000104ffe9176e190a18000000097a8ba8d731cd2b7800000011702e2cfd19bf38f <|
  consChunk 288 0x80000000175c8f89d625a74d800000002f0e4cb0bf45cd8e800000005914db6065602897 <|
  consChunk 288 0x8000000007da55e1f4dc996c800000000d80b962f32db76080000000072ea4f7c1e99563 <|
  consChunk 288 0x800000000c9a580e6be9414c80000000009881db77feae88800000000cea57ded97c769f <|
  consChunk 288 0x80000000060aad428119934280000000065a3b0f08183ee28000000001e4fba3938b6b95 <|
  consChunk 288 0x800000000019e83a8b85d6268000000006a9efe68b9eb3ae800000000057d44ec9e78d99 <|
  consChunk 288 0x8000000000000000210607858000000000081e0bcf88523d800000000330962c3a563642 <|
  0x800000000009a6afbdc12a7d800000000009a61c6a4fb7428000000000000000022a29a7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3751` pass. -/
theorem node3751_first : firstCheck 3751 node3751 = true := by
  cega

/-- The fields `13` to `24` of the node `3751` pass. -/
theorem node3751_second : fieldsCheck 13 12 3751 node3751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
