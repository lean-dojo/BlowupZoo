/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0137
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1192` to `1199` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1192` to `1199`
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

* `node1192` to `node1199`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1192_first`, `_second` to `node1199_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1192`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1192 : ℕ :=
  consChunk 288 0x8000000000000027ad2aaa4980000000000000ce5e8541e87fffffffffffff4291903c7c <|
  consChunk 288 0x800000000000001db0e2256a7fffffffffffffd47088a2d87fffffffffffffc72253d368 <|
  consChunk 288 0x7fffffffffffffeef4df2826800000000000000f21c3f97c7fffffffffffffe61ae11a80 <|
  consChunk 288 0x8000000000000008a48cd05a7ffffffffffffff8453e4f478000000000000012470af887 <|
  consChunk 288 0x7ffffffffffffffabacd83237ffffffffffffff93830c9698000000000000009e14f36cd <|
  consChunk 288 0x7ffffffffffffffcf448d67a8000000000000008a9f9832e7fffffffffffffffd8089645 <|
  consChunk 288 0x7fffffffffffffffbd1516f3800000000000000339c9ebf07ffffffffffffffbb05e5fd7 <|
  consChunk 288 0x7ffffffffffffffd6a825a367ffffffffffffffed82c7bc37ffffffffffffffa0a0f5603 <|
  consChunk 288 0x800000000000064cc0551d928000000000000a5da8507f25800000000000000077741246 <|
  consChunk 288 0x80000000000001aefd0d6a5180000000000001f133538df180000000000002a53bfee927 <|
  consChunk 288 0x800000000000024efb9fde42800000000000027e523038f68000000000000198a491c1b5 <|
  consChunk 288 0x80000000000001c997e84833800000000000015abc2ad4c980000000000000c52a8e097a <|
  consChunk 288 0x8000000000000005e53b078a800000000000023811be99ee8000000000000008adf7757d <|
  consChunk 288 0x80000000000000b607f598da8000000000000003b4cc09ec80000000000002e4f345b1aa <|
  consChunk 288 0x8000000000000241b097551b8000000000000014fd935cf5800000000000011f9ebd6f93 <|
  consChunk 288 0x8000000000000002b267b62e800000000000011cfffeb538800000000000007e4910aad8 <|
  consChunk 288 0x80000000000000159dc6a92b8000000000000079949b32ba80000000000000e260b191ad <|
  0x8000000000001af5ca5004988000000000001746d02e061d8000000000000001b9124768

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1192` pass. -/
theorem node1192_first : firstCheck 1192 node1192 = true := by
  cega

/-- The fields `13` to `24` of the node `1192` pass. -/
theorem node1192_second : fieldsCheck 13 12 1192 node1192 = true := by
  cega

/-- The stored value of the node `1193`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1193 : ℕ :=
  consChunk 288 0x8000000000000026cd3fc4a580000000000000ca811916907fffffffffffff467f22a44e <|
  consChunk 288 0x800000000000001d331a67827fffffffffffffd55e517f717fffffffffffffc825b7aa93 <|
  consChunk 288 0x7fffffffffffffef39f8ac3e800000000000000eee6e094c7fffffffffffffe6b47c7b11 <|
  consChunk 288 0x800000000000000876c46caf7ffffffffffffff854159bfb8000000000000011d9f85747 <|
  consChunk 288 0x7ffffffffffffffab9b5a6d17ffffffffffffff95d1962cb80000000000000099abb2fe1 <|
  consChunk 288 0x7ffffffffffffffd1158adae8000000000000008714f27a67fffffffffffffffdaf2b647 <|
  consChunk 288 0x7fffffffffffffffb3bde0bd80000000000000034054672a7ffffffffffffffbca204c53 <|
  consChunk 288 0x7ffffffffffffffd69e98fe47ffffffffffffffee07496237ffffffffffffffa36ffe321 <|
  consChunk 288 0x800000000000059bdbd61d488000000000000930925f641580000000000000006c66d315 <|
  consChunk 288 0x800000000000017f59a12a3e80000000000001bc45321ccb8000000000000259724c4d30 <|
  consChunk 288 0x80000000000002100be524888000000000000238c8fbc6f9800000000000016d77da7cd2 <|
  consChunk 288 0x8000000000000198ded6582580000000000001350c1fc1ca80000000000000b0a7455d90 <|
  consChunk 288 0x80000000000000053c2e54cb80000000000001fc7e1085e680000000000000072a6ce9ca <|
  consChunk 288 0x80000000000000a2a17f3b3a8000000000000003170fea258000000000000297d3138ab8 <|
  consChunk 288 0x800000000000020695e58d608000000000000012dbeaf4b98000000000000102003987fd <|
  consChunk 288 0x8000000000000002495e05fa80000000000000ffb1e8242f80000000000000710971f78b <|
  consChunk 288 0x8000000000000015313ab93d800000000000006d86f5e1d680000000000000cb5e4a80e5 <|
  0x8000000000001a50a6e5e0f980000000000017108f899f318000000000000001b85a885c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1193` pass. -/
theorem node1193_first : firstCheck 1193 node1193 = true := by
  cega

/-- The fields `13` to `24` of the node `1193` pass. -/
theorem node1193_second : fieldsCheck 13 12 1193 node1193 = true := by
  cega

/-- The stored value of the node `1194`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1194 : ℕ :=
  consChunk 288 0x8000000000000025f26972fe80000000000000c6b604aefe7fffffffffffff4a54adc7fd <|
  consChunk 288 0x800000000000001cb62017bf7fffffffffffffd646d77e467fffffffffffffc925a2174e <|
  consChunk 288 0x7fffffffffffffef7f1851dd800000000000000ebb1523597fffffffffffffe74a6d0f37 <|
  consChunk 288 0x800000000000000849fb5e137ffffffffffffff8644aadaa80000000000000116f7ff461 <|
  consChunk 288 0x7ffffffffffffffaba27928d7ffffffffffffff981069ec48000000000000009561366a0 <|
  consChunk 288 0x7ffffffffffffffd2d993a3180000000000000083a40d35e7fffffffffffffffddcfb4fa <|
  consChunk 288 0x7fffffffffffffffaad5c4e8800000000000000345a41d317ffffffffffffffbe32d99b2 <|
  consChunk 288 0x7ffffffffffffffd69e03fe67ffffffffffffffee8429ff97ffffffffffffffa628c2369 <|
  consChunk 288 0x80000000000004f89e84fe3e800000000000081f1f8d20e3800000000000000061f17daa <|
  consChunk 288 0x80000000000001540eb9205e800000000000018b0536b88d8000000000000214a27cc4d0 <|
  consChunk 288 0x80000000000001d599c63dbc80000000000001f92b68672b80000000000001454ac37ef4 <|
  consChunk 288 0x800000000000016bcfb1f6018000000000000112aad41b78800000000000009d89292c9d <|
  consChunk 288 0x8000000000000004a1bf628280000000000001c5861451f28000000000000005ecfbe1a0 <|
  consChunk 288 0x8000000000000090c57c5ad6800000000000000291d669d78000000000000250302fe3b8 <|
  consChunk 288 0x80000000000001cf872db8a58000000000000010de92756f80000000000000e694d12218 <|
  consChunk 288 0x8000000000000001ed01849680000000000000e4836de48e8000000000000064c21b8ca5 <|
  consChunk 288 0x8000000000000014c713691a800000000000006241a7bd6a80000000000000b5f2459a3b <|
  0x80000000000019b12a2bd52480000000000016db024de69a8000000000000001b7a2c084

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1194` pass. -/
theorem node1194_first : firstCheck 1194 node1194 = true := by
  cega

/-- The fields `13` to `24` of the node `1194` pass. -/
theorem node1194_second : fieldsCheck 13 12 1194 node1194 = true := by
  cega

/-- The stored value of the node `1195`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1195 : ℕ :=
  consChunk 288 0x80000000000000251c1fd47280000000000000c2fc7249a37fffffffffffff4e13362342 <|
  consChunk 288 0x800000000000001c39a0f4ee7fffffffffffffd72a92b7397fffffffffffffca22819d92 <|
  consChunk 288 0x7fffffffffffffefc47ca6c2800000000000000e879862dc7fffffffffffffe7dd109fa3 <|
  consChunk 288 0x80000000000000081e0941f47ffffffffffffff87600ffe180000000000000110754ed82 <|
  consChunk 288 0x7ffffffffffffffabc3e9c687ffffffffffffff9a3fd8c9b80000000000000091326c8ff <|
  consChunk 288 0x7ffffffffffffffd4924e94f800000000000000804b1fa017fffffffffffffffe0b08c8b <|
  consChunk 288 0x7fffffffffffffffa24fc137800000000000000349a4123a7ffffffffffffffbfb873a88 <|
  consChunk 288 0x7ffffffffffffffd6a6c07de7ffffffffffffffeef8bf18d7ffffffffffffffa8cc682aa <|
  consChunk 288 0x80000000000004624ff556728000000000000727ad12c0698000000000000000581f9e0c <|
  consChunk 288 0x800000000000012ce0950826800000000000015d3fc6981680000000000001d67138c189 <|
  consChunk 288 0x800000000000019f81a0e3d480000000000001bf2e5a7bd5800000000000011fede9023b <|
  consChunk 288 0x80000000000001423216205f80000000000000f36b76a2f1800000000000008bb206997d <|
  consChunk 288 0x800000000000000415034fa38000000000000192fa9a420c8000000000000004eb850332 <|
  consChunk 288 0x800000000000008062edcdd3800000000000000221cde1ec800000000000020dd07d083c <|
  consChunk 288 0x800000000000019c60d5c2c9800000000000000f04c05b5180000000000000cd4847b220 <|
  consChunk 288 0x80000000000000019b7b8e1e80000000000000cb6226dbfd80000000000000596c0d7f10 <|
  consChunk 288 0x80000000000000145f41894a8000000000000057bd8c587580000000000000a2103970d3 <|
  0x800000000000190c8fe6a7e680000000000016a6470d7c9f8000000000000001b6e86631

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1195` pass. -/
theorem node1195_first : firstCheck 1195 node1195 = true := by
  cega

/-- The fields `13` to `24` of the node `1195` pass. -/
theorem node1195_second : fieldsCheck 13 12 1195 node1195 = true := by
  cega

/-- The stored value of the node `1196`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1196 : ℕ :=
  consChunk 288 0x80000000000000244a38692f80000000000000bf53ed5ebb7fffffffffffff51bb63bb62 <|
  consChunk 288 0x800000000000001bbd948fcc7fffffffffffffd809ad1c177fffffffffffffcb1c70fb30 <|
  consChunk 288 0x7ffffffffffffff00a266266800000000000000e53eec31e7fffffffffffffe86c8434ae <|
  consChunk 288 0x8000000000000007f2e0f27d7ffffffffffffff8892f66168000000000000010a15fa6e0 <|
  consChunk 288 0x7ffffffffffffffabff593477ffffffffffffff9c604d04c8000000000000008d1e8cea6 <|
  consChunk 288 0x7ffffffffffffffd63fe67be8000000000000007d0977e367fffffffffffffffe397a9ab <|
  consChunk 288 0x7fffffffffffffff9a2b6f9480000000000000034c553f097ffffffffffffffc132faa9e <|
  consChunk 288 0x7ffffffffffffffd6b8d32217ffffffffffffffef65328527ffffffffffffffab5b5788d <|
  consChunk 288 0x80000000000003d89804be38800000000000064871603b7780000000000000004ef230df <|
  consChunk 288 0x800000000000010986a5a0ae8000000000000132f4285c7f800000000000019e6eb84f00 <|
  consChunk 288 0x800000000000016da8994154800000000000018a778a616480000000000000fd5a013f84 <|
  consChunk 288 0x800000000000011be550205480000000000000d717625132800000000000007b1de5617d <|
  consChunk 288 0x80000000000000039527b32c8000000000000164a32097df80000000000000041cecd31d <|
  consChunk 288 0x80000000000000716626f61e8000000000000001c3f8687380000000000001d08be1bf56 <|
  consChunk 288 0x800000000000016d09eeb266800000000000000d4dbfcd3480000000000000b602cf685a <|
  consChunk 288 0x800000000000000153bc977280000000000000b439999dd1800000000000004efec991da <|
  consChunk 288 0x8000000000000013f9b6560d800000000000004df6490c84800000000000008fad7d648e <|
  0x8000000000001869368174a88000000000001673d4ba24f38000000000000001b60e9d38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1196` pass. -/
theorem node1196_first : firstCheck 1196 node1196 = true := by
  cega

/-- The fields `13` to `24` of the node `1196` pass. -/
theorem node1196_second : fieldsCheck 13 12 1196 node1196 = true := by
  cega

/-- The stored value of the node `1197`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1197 : ℕ :=
  consChunk 288 0x80000000000000237ce4763780000000000000bbbc6263a27fffffffffffff554d842221 <|
  consChunk 288 0x800000000000001b423b38cd7fffffffffffffd8e4038adc7fffffffffffffcc1337d6d3 <|
  consChunk 288 0x7ffffffffffffff04fd9a5ba800000000000000e20273aae7fffffffffffffe8f8a4dc85 <|
  consChunk 288 0x8000000000000007c89009b57ffffffffffffff89da0f64a80000000000000103dbd5878 <|
  consChunk 288 0x7ffffffffffffffac5272e827ffffffffffffff9e7249136800000000000000892710bc1 <|
  consChunk 288 0x7ffffffffffffffd7e112da480000000000000079df7694c7fffffffffffffffe679445a <|
  consChunk 288 0x7fffffffffffffff9274a3f280000000000000034dce821e7ffffffffffffffc2a2af03b <|
  consChunk 288 0x7ffffffffffffffd6d3e8da17ffffffffffffffefca7cd187ffffffffffffffadd53d738 <|
  consChunk 288 0x800000000000035b481e6fe3800000000000057f7f8fdc508000000000000000465fa6a6 <|
  consChunk 288 0x80000000000000e9acb539a5800000000000010c3a0c8d09800000000000016c12fef719 <|
  consChunk 288 0x800000000000013ff75b46f4800000000000015aa369afa380000000000000dd9f66a136 <|
  consChunk 288 0x80000000000000f8d937e27480000000000000bd72b4b158800000000000006bdae82ba9 <|
  consChunk 288 0x8000000000000003215963c6800000000000013a41c725c48000000000000003794b02d4 <|
  consChunk 288 0x8000000000000063b9a970c3800000000000000175f6138d800000000000019845a173b8 <|
  consChunk 288 0x80000000000001416fcdb14d800000000000000bb8bfcc6180000000000000a0aa76a104 <|
  consChunk 288 0x8000000000000001157dcbf2800000000000009ef39efd03800000000000004570d02398 <|
  consChunk 288 0x80000000000000139663740d8000000000000044e9712d2e800000000000007ebfdfd715 <|
  0x80000000000017bcb96155ea8000000000001643039559748000000000000001b5216833

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1197` pass. -/
theorem node1197_first : firstCheck 1197 node1197 = true := by
  cega

/-- The fields `13` to `24` of the node `1197` pass. -/
theorem node1197_second : fieldsCheck 13 12 1197 node1197 = true := by
  cega

/-- The stored value of the node `1198`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1198 : ℕ :=
  consChunk 288 0x8000000000000022b49bd33480000000000000b8360ab9557fffffffffffff58c99f3236 <|
  consChunk 288 0x800000000000001ac80d90037fffffffffffffd9b9374c597fffffffffffffcd065cec1c <|
  consChunk 288 0x7ffffffffffffff0952c1269800000000000000dec63f3977fffffffffffffe9811e3121 <|
  consChunk 288 0x80000000000000079f38b7d37ffffffffffffff8b2ff2ca9800000000000000fdcb4432a <|
  consChunk 288 0x7ffffffffffffffacb952cb27ffffffffffffffa07661374800000000000000854f2eaf9 <|
  consChunk 288 0x7ffffffffffffffd9737180b80000000000000076ce4e9bf7fffffffffffffffe93ec844 <|
  consChunk 288 0x7fffffffffffffff8b40506780000000000000034e3809477ffffffffffffffc407e4fba <|
  consChunk 288 0x7ffffffffffffffd6f765aa27fffffffffffffff02a341ca7ffffffffffffffb0393ab62 <|
  consChunk 288 0x80000000000002ea24df5b8380000000000004cad5db204f80000000000000003e561e05 <|
  consChunk 288 0x80000000000000ccf2c597a280000000000000e922e7279a800000000000013ebecda6aa <|
  consChunk 288 0x800000000000011653e67486800000000000012f47effd0f80000000000000c0ce78c1f9 <|
  consChunk 288 0x80000000000000d90207423a80000000000000a63dac59f4800000000000005dfa1fd918 <|
  consChunk 288 0x8000000000000002b8c15ba6800000000000011395be32708000000000000002f8e05510 <|
  consChunk 288 0x8000000000000057470f52a7800000000000000135b6d1c38000000000000164e28c44b2 <|
  consChunk 288 0x80000000000001197ff6bd3c800000000000000a44c34408800000000000008d23c91f82 <|
  consChunk 288 0x8000000000000000e0bde932800000000000008b78fa1f5c800000000000003cb7caf037 <|
  consChunk 288 0x8000000000000013353aed18800000000000003c9511da00800000000000006f3c74b3e0 <|
  0x8000000000001715ce0ee49f80000000000016128829b3728000000000000001b439c882

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1198` pass. -/
theorem node1198_first : firstCheck 1198 node1198 = true := by
  cega

/-- The fields `13` to `24` of the node `1198` pass. -/
theorem node1198_second : fieldsCheck 13 12 1198 node1198 = true := by
  cega

/-- The stored value of the node `1199`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1199 : ℕ :=
  consChunk 288 0x8000000000000021f1f8f62280000000000000b4c1493b317fffffffffffff5c2f99c3fe <|
  consChunk 288 0x800000000000001a4fa066897fffffffffffffda88cc03827fffffffffffffcdf545a1da <|
  consChunk 288 0x7ffffffffffffff0d99c90f8800000000000000db8d1b3947fffffffffffffea05834e2c <|
  consChunk 288 0x8000000000000007770756e77ffffffffffffff8c8e306d7800000000000000f7e9f3f4e <|
  consChunk 288 0x7ffffffffffffffad2f48bb47ffffffffffffffa26d311ce800000000000000819af711c <|
  consChunk 288 0x7ffffffffffffffdaf41cbf080000000000000073d7984ba7fffffffffffffffebcc8457 <|
  consChunk 288 0x7fffffffffffffff84a7658e80000000000000034dc33a7c7ffffffffffffffc562fc2c4 <|
  consChunk 288 0x7ffffffffffffffd722817a37fffffffffffffff0863a5ea7ffffffffffffffb286305a3 <|
  consChunk 288 0x8000000000000284c680c75380000000000004287c53b449800000000000000036bf52ad <|
  consChunk 288 0x80000000000000b2f2f1da2b80000000000000c9a6724d4c8000000000000115caddbf9d <|
  consChunk 288 0x80000000000000f09c87f8d88000000000000107f8fec6b980000000000000a6e50eb1dd <|
  consChunk 288 0x80000000000000bc4c96bdda8000000000000091364623ea800000000000005181babd40 <|
  consChunk 288 0x80000000000000025a971f9a80000000000000f05d66afef80000000000000029311ecd9 <|
  consChunk 288 0x800000000000004bf82bfaa5800000000000000100f4a3c580000000000001363fb83fc9 <|
  consChunk 288 0x80000000000000f5226d2adf8000000000000008f0b2a0cc800000000000007b523acf41 <|
  consChunk 288 0x8000000000000000b5165e2b8000000000000079b227c3498000000000000034c89513e7 <|
  consChunk 288 0x8000000000000012d62f2d008000000000000034f628ad02800000000000006116c7272f <|
  0x800000000000166adc295f6880000000000015e2ebdc872b8000000000000001b34cfa4e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1199` pass. -/
theorem node1199_first : firstCheck 1199 node1199 = true := by
  cega

/-- The fields `13` to `24` of the node `1199` pass. -/
theorem node1199_second : fieldsCheck 13 12 1199 node1199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
