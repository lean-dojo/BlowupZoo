/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0167
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1432` to `1439` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1432` to `1439`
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

* `node1432` to `node1439`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1432_first`, `_second` to `node1439_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1432`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1432 : ℕ :=
  consChunk 288 0x8000000000000000bc9e085280000000000000040c8e4ff47ffffffffffffffc64be4b7a <|
  consChunk 288 0x800000000000000099994e087fffffffffffffff2e4fb2677ffffffffffffffedef7eac9 <|
  consChunk 288 0x7fffffffffffffffa73352ce800000000000000052f3849e7fffffffffffffff876aa090 <|
  consChunk 288 0x80000000000000002a5240d17fffffffffffffffd2e65a0f800000000000000054f0b9ce <|
  consChunk 288 0x7fffffffffffffffdd76571c7fffffffffffffffdf2fe18f800000000000000029e9d34e <|
  consChunk 288 0x7ffffffffffffffff5b4de77800000000000000026b308c77fffffffffffffffffdfad71 <|
  consChunk 288 0x7ffffffffffffffffb1d96bf8000000000000000173452907fffffffffffffffebff8b3f <|
  consChunk 288 0x7fffffffffffffffeece47e47ffffffffffffffffad50da87fffffffffffffffe77371cf <|
  consChunk 288 0x800000000000000047c327cb80000000000000004309f6387fffffffffffffffff52ca13 <|
  consChunk 288 0x8000000000000000241e16f880000000000000002e0a36f380000000000000003fcbcf9b <|
  consChunk 288 0x8000000000000000023cfebc80000000000000001520942d80000000000000001cd5329f <|
  consChunk 288 0x800000000000000006bcb16f80000000000000000aa88bb080000000000000000eac767e <|
  consChunk 288 0x8000000000000000003d930f8000000000000000048ecd3280000000000000000250d74f <|
  consChunk 288 0x800000000000000001cd70108000000000000000002929f180000000000000000384ef34 <|
  consChunk 288 0x800000000000000001cd81ac80000000000000000055a08180000000000000000131bd98 <|
  consChunk 288 0x8000000000000000002c000f8000000000000000012c183880000000000000000013cc70 <|
  consChunk 288 0x80000000000000006b3e11388000000000000000000fb250800000000000000000b171ef <|
  0x800000000000016fdae5d081800000000000031d9c44c4088000000000000001a76b67b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1432` pass. -/
theorem node1432_first : firstCheck 1432 node1432 = true := by
  cega

/-- The fields `13` to `24` of the node `1432` pass. -/
theorem node1432_second : fieldsCheck 13 12 1432 node1432 = true := by
  cega

/-- The stored value of the node `1433`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1433 : ℕ :=
  consChunk 288 0x8000000000000000ba9421b98000000000000003fdfc04df7ffffffffffffffc71b0f391 <|
  consChunk 288 0x800000000000000097ec39807fffffffffffffff30c8a52d7ffffffffffffffee2910adc <|
  consChunk 288 0x7fffffffffffffffa8047d39800000000000000051e934437fffffffffffffff88abaf36 <|
  consChunk 288 0x800000000000000029ea8f3e7fffffffffffffffd336451a8000000000000000541f4c81 <|
  consChunk 288 0x7fffffffffffffffddb6dce07fffffffffffffffdfaf59cb80000000000000002998bd3e <|
  consChunk 288 0x7ffffffffffffffff5a9ca6b80000000000000002644b8737fffffffffffffffffc1d599 <|
  consChunk 288 0x7ffffffffffffffffb4ae6c280000000000000001709d04d7fffffffffffffffec4dfdab <|
  consChunk 288 0x7fffffffffffffffef03e2eb7ffffffffffffffffb03a8887fffffffffffffffe7b7e414 <|
  consChunk 288 0x80000000000000007e0dff8d8000000000000000747050207fffffffffffffffff3f28bd <|
  consChunk 288 0x8000000000000000423f09028000000000000000536f688c800000000000000071786655 <|
  consChunk 288 0x800000000000000004816f41800000000000000027bf8d018000000000000000360bfddb <|
  consChunk 288 0x80000000000000000de4ac3f80000000000000001609676880000000000000001e05ab5f <|
  consChunk 288 0x8000000000000000005c750f800000000000000009a05a418000000000000000050b0cd7 <|
  consChunk 288 0x80000000000000000353a948800000000000000000b301208000000000000000074f2283 <|
  consChunk 288 0x8000000000000000039b57058000000000000000007fbf368000000000000000030151e0 <|
  consChunk 288 0x8000000000000000009741348000000000000000020b0878800000000000000000799547 <|
  consChunk 288 0x800000000000000069a7bced8000000000000000005775508000000000000000011793ae <|
  0x80000000000001705520606b8000000000000317a2d16de28000000000000001a76cb962

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1433` pass. -/
theorem node1433_first : firstCheck 1433 node1433 = true := by
  cega

/-- The fields `13` to `24` of the node `1433` pass. -/
theorem node1433_second : fieldsCheck 13 12 1433 node1433 = true := by
  cega

/-- The stored value of the node `1434`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1434 : ℕ :=
  consChunk 288 0x8000000000000000b86686ae8000000000000003ef7549097ffffffffffffffc7e9c03a8 <|
  consChunk 288 0x8000000000000000962313277fffffffffffffff335c91f87ffffffffffffffee64367b3 <|
  consChunk 288 0x7fffffffffffffffa8ef706a800000000000000050d81e857fffffffffffffff8a0689ce <|
  consChunk 288 0x8000000000000000297771217fffffffffffffffd399a20680000000000000005337acd1 <|
  consChunk 288 0x7fffffffffffffffde05717d7fffffffffffffffe02c287c800000000000000029375eae <|
  consChunk 288 0x7ffffffffffffffff5aa406e800000000000000025cfd9d17fffffffffffffffffab763d <|
  consChunk 288 0x7ffffffffffffffffb71551f800000000000000016d5b9027fffffffffffffffec9a9a80 <|
  consChunk 288 0x7fffffffffffffffef3b35ae7ffffffffffffffffb2b613a7fffffffffffffffe800d706 <|
  consChunk 288 0x80000000000000009df5a96280000000000000008fc4e3617fffffffffffffffff30e519 <|
  consChunk 288 0x80000000000000005900cc1b80000000000000006d5e36f4800000000000000090a5bc6e <|
  consChunk 288 0x80000000000000000698d67a8000000000000000385cf2ad80000000000000004ad85c29 <|
  consChunk 288 0x800000000000000015934b84800000000000000021bc25a180000000000000002ce3b07e <|
  consChunk 288 0x8000000000000000005860d280000000000000000f4930e58000000000000000081483a0 <|
  consChunk 288 0x8000000000000000047a08168000000000000000019d29db80000000000000000b672f90 <|
  consChunk 288 0x80000000000000000585a35d80000000000000000078514c8000000000000000056b71c4 <|
  consChunk 288 0x800000000000000001509da680000000000000000287d69180000000000000000130e02f <|
  consChunk 288 0x800000000000000068176c44800000000000000000d4518580000000000000000129795c <|
  0x8000000000000177de3f9d158000000000000311a5cbd3e28000000000000001a7763e7f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1434` pass. -/
theorem node1434_first : firstCheck 1434 node1434 = true := by
  cega

/-- The fields `13` to `24` of the node `1434` pass. -/
theorem node1434_second : fieldsCheck 13 12 1434 node1434 = true := by
  cega

/-- The stored value of the node `1435`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1435 : ℕ :=
  consChunk 288 0x8000000000000000b5f60f788000000000000003e0d9548a7ffffffffffffffc8b9dbf88 <|
  consChunk 288 0x8000000000000000942528ac7fffffffffffffff36259d9e7ffffffffffffffeea2b4e5b <|
  consChunk 288 0x7fffffffffffffffaa08aa8580000000000000004fb872227fffffffffffffff8b911a9a <|
  consChunk 288 0x800000000000000028efcee57fffffffffffffffd41f0c7d80000000000000005227b6c9 <|
  consChunk 288 0x7fffffffffffffffde6cbef47fffffffffffffffe0a5d890800000000000000028b93207 <|
  consChunk 288 0x7ffffffffffffffff5be483f8000000000000000254e8ed77fffffffffffffffffa161a1 <|
  consChunk 288 0x7ffffffffffffffffb8c9f9380000000000000001690bcd67fffffffffffffffece4fdce <|
  consChunk 288 0x7fffffffffffffffef7624ae7ffffffffffffffffb47e9b27fffffffffffffffe8524492 <|
  consChunk 288 0x80000000000000008d2b620280000000000000007e7ffe3b7fffffffffffffffff2b8bc7 <|
  consChunk 288 0x800000000000000055a0d59080000000000000006675c7cf8000000000000000839ff0ce <|
  consChunk 288 0x800000000000000006c9efa880000000000000003947807780000000000000004a15d6f9 <|
  consChunk 288 0x800000000000000017748b838000000000000000241d791e80000000000000002f069ce6 <|
  consChunk 288 0x80000000000000000034c22c800000000000000010dfe735800000000000000008ecd82f <|
  consChunk 288 0x8000000000000000044de4a280000000000000000226ea9580000000000000000c6dbf5d <|
  consChunk 288 0x800000000000000005f87aad800000000000000000457ac8800000000000000006731bbe <|
  consChunk 288 0x800000000000000001bfa20a8000000000000000023b9710800000000000000001a2d6eb <|
  consChunk 288 0x8000000000000000668d078d8000000000000000011f747c800000000000000000d84cc4 <|
  0x80000000000001ad4a7894c6800000000000030bab68b4648000000000000001a784ba0b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1435` pass. -/
theorem node1435_first : firstCheck 1435 node1435 = true := by
  cega

/-- The fields `13` to `24` of the node `1435` pass. -/
theorem node1435_second : fieldsCheck 13 12 1435 node1435 = true := by
  cega

/-- The stored value of the node `1436`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1436 : ℕ :=
  consChunk 288 0x8000000000000000b334b3c08000000000000003d218c7507ffffffffffffffc98c416a6 <|
  consChunk 288 0x800000000000000091e759d57fffffffffffffff392f96bd7ffffffffffffffeee55a45a <|
  consChunk 288 0x7fffffffffffffffab59532980000000000000004e869db27fffffffffffffff8d553ff3 <|
  consChunk 288 0x8000000000000000284fa09d7fffffffffffffffd4cd07ec800000000000000050e74083 <|
  consChunk 288 0x7fffffffffffffffdef189237fffffffffffffffe11c3ed28000000000000000281896be <|
  consChunk 288 0x7ffffffffffffffff5e973c4800000000000000024be33667fffffffffffffffffa5b10f <|
  consChunk 288 0x7ffffffffffffffffb9aebdf8000000000000000163792ce7fffffffffffffffed2d02f5 <|
  consChunk 288 0x7fffffffffffffffefb5918f7ffffffffffffffffb575de27fffffffffffffffe8adf8b5 <|
  consChunk 288 0x800000000000000059150aa880000000000000004e76708d7fffffffffffffffff30add7 <|
  consChunk 288 0x80000000000000003aa1da248000000000000000441a112e800000000000000054bc6fed <|
  consChunk 288 0x800000000000000004e989798000000000000000298e16a68000000000000000342b7def <|
  consChunk 288 0x800000000000000011eccbaf80000000000000001b228c2f80000000000000002294b56f <|
  consChunk 288 0x8000000000000000000ec3a880000000000000000d0b1bb6800000000000000006dd5f56 <|
  consChunk 288 0x800000000000000002f06009800000000000000001de755d80000000000000000982b9a9 <|
  consChunk 288 0x80000000000000000490dfa480000000000000000010c4668000000000000000053c87bb <|
  consChunk 288 0x80000000000000000188671e800000000000000001634544800000000000000001717c06 <|
  consChunk 288 0x800000000000000065087781800000000000000000fae9e780000000000000000065cc0e <|
  0x80000000000001902e1123998000000000000305c99fd7de8000000000000001a78c3426

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1436` pass. -/
theorem node1436_first : firstCheck 1436 node1436 = true := by
  cega

/-- The fields `13` to `24` of the node `1436` pass. -/
theorem node1436_second : fieldsCheck 13 12 1436 node1436 = true := by
  cega

/-- The stored value of the node `1437`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1437 : ℕ :=
  consChunk 288 0x8000000000000000b0284ed78000000000000003c3388eee7ffffffffffffffca60a0516 <|
  consChunk 288 0x80000000000000008f6e49e67fffffffffffffff3c75a3f47ffffffffffffffef2bd60f8 <|
  consChunk 288 0x7fffffffffffffffacdd6c6580000000000000004d4402737fffffffffffffff8f4ed9a2 <|
  consChunk 288 0x80000000000000002798b9907fffffffffffffffd5a0b55780000000000000004f79b759 <|
  consChunk 288 0x7fffffffffffffffdf91bc347fffffffffffffffe18f83c580000000000000002757eedc <|
  consChunk 288 0x7ffffffffffffffff62a296d8000000000000000241fe2697fffffffffffffffffb75a2b <|
  consChunk 288 0x7ffffffffffffffffb9d262e800000000000000015cb9f7f7fffffffffffffffed72cc96 <|
  consChunk 288 0x7fffffffffffffffeff92e997ffffffffffffffffb5aa4387fffffffffffffffe91336c8 <|
  consChunk 288 0x80000000000000002bf24e54800000000000000026a0381d7fffffffffffffffff3f9106 <|
  consChunk 288 0x80000000000000001dd1d9d08000000000000000222036e0800000000000000029ffb6e8 <|
  consChunk 288 0x8000000000000000027f108a800000000000000015d3f52f80000000000000001ac92dbe <|
  consChunk 288 0x8000000000000000096f67cf80000000000000000e0d16bc800000000000000011a7946d <|
  consChunk 288 0x800000000000000000056f98800000000000000006e03b55800000000000000003909fca <|
  consChunk 288 0x8000000000000000017c3c35800000000000000000fe7ca1800000000000000004ffab59 <|
  consChunk 288 0x8000000000000000026f550980000000000000000005222b800000000000000002c27879 <|
  consChunk 288 0x800000000000000000d72cf8800000000000000000ae4d28800000000000000000c4e8cb <|
  consChunk 288 0x80000000000000006389a53d8000000000000000008484fe8000000000000000002eaad2 <|
  0x800000000000016e3e68a5018000000000000300115d07f48000000000000001a7831fcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1437` pass. -/
theorem node1437_first : firstCheck 1437 node1437 = true := by
  cega

/-- The fields `13` to `24` of the node `1437` pass. -/
theorem node1437_second : fieldsCheck 13 12 1437 node1437 = true := by
  cega

/-- The stored value of the node `1438`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1438 : ℕ :=
  consChunk 288 0x8000000000000000ace90e098000000000000003b4505f927ffffffffffffffcb359156d <|
  consChunk 288 0x80000000000000008ccd21597fffffffffffffff3fe393a67ffffffffffffffef74cef46 <|
  consChunk 288 0x7fffffffffffffffae84e13f80000000000000004bf692f57fffffffffffffff916ce336 <|
  consChunk 288 0x800000000000000026d24d0a7fffffffffffffffd68e94e580000000000000004ded3639 <|
  consChunk 288 0x7fffffffffffffffe044f8e67fffffffffffffffe2001b3e80000000000000002680fd7e <|
  consChunk 288 0x7ffffffffffffffff67a0f1c8000000000000000237829e37fffffffffffffffffd27365 <|
  consChunk 288 0x7ffffffffffffffffb96c4a08000000000000000155296c07fffffffffffffffedb6bd00 <|
  consChunk 288 0x7ffffffffffffffff03f945a7ffffffffffffffffb5532667fffffffffffffffe97eec3a <|
  consChunk 288 0x80000000000000002a5712cc80000000000000002741685f7fffffffffffffffff555ffd <|
  consChunk 288 0x8000000000000000167ba44f80000000000000001c108fdf8000000000000000260cba51 <|
  consChunk 288 0x80000000000000000183f6c180000000000000000e00ca7c80000000000000001275bf5d <|
  consChunk 288 0x800000000000000004dbea678000000000000000077c6f1280000000000000000a0834a9 <|
  consChunk 288 0x8000000000000000002051cf8000000000000000035e7148800000000000000001b560b9 <|
  consChunk 288 0x8000000000000000011ed9e58000000000000000003df47f8000000000000000028c3e72 <|
  consChunk 288 0x8000000000000000014c5f788000000000000000002bdfa180000000000000000108e8e3 <|
  consChunk 288 0x8000000000000000003c1364800000000000000000af3a0c8000000000000000002a47d6 <|
  consChunk 288 0x800000000000000062107a3f8000000000000000001d4d0b8000000000000000005ef179 <|
  0x8000000000000171f75b1d1180000000000002fa64acbd658000000000000001a779b2a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1438` pass. -/
theorem node1438_first : firstCheck 1438 node1438 = true := by
  cega

/-- The fields `13` to `24` of the node `1438` pass. -/
theorem node1438_second : fieldsCheck 13 12 1438 node1438 = true := by
  cega

/-- The stored value of the node `1439`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1439 : ℕ :=
  consChunk 288 0x8000000000000000a99beec68000000000000003a585240b7ffffffffffffffcc08ea1e1 <|
  consChunk 288 0x80000000000000008a2130777fffffffffffffff435a78177ffffffffffffffefbe31ed7 <|
  consChunk 288 0x7fffffffffffffffb0372d7f80000000000000004aa7765b7fffffffffffffff939553d4 <|
  consChunk 288 0x800000000000000026074b737fffffffffffffffd785222180000000000000004c575049 <|
  consChunk 288 0x7fffffffffffffffe0fe7b327fffffffffffffffe26eabd1800000000000000025a2af26 <|
  consChunk 288 0x7ffffffffffffffff6cf7a86800000000000000022ce01327ffffffffffffffffff11660 <|
  consChunk 288 0x7ffffffffffffffffb8cff3a800000000000000014d530187fffffffffffffffedf960fe <|
  consChunk 288 0x7ffffffffffffffff08693eb7ffffffffffffffffb4c454c7fffffffffffffffe9ec63d3 <|
  consChunk 288 0x8000000000000000553bdf4680000000000000004f83a31c7fffffffffffffffff6dce71 <|
  consChunk 288 0x80000000000000002a57d9ca8000000000000000369c89aa80000000000000004bcb1996 <|
  consChunk 288 0x800000000000000002c4cad28000000000000000183e7f1b800000000000000021c247de <|
  consChunk 288 0x800000000000000007dce9ff80000000000000000cb8c8f2800000000000000011e07fa6 <|
  consChunk 288 0x8000000000000000004954ac80000000000000000556b133800000000000000002cb8278 <|
  consChunk 288 0x8000000000000000022181fe80000000000000000039c6328000000000000000041fbfb7 <|
  consChunk 288 0x8000000000000000020ff7ae80000000000000000065195b80000000000000000175b911 <|
  consChunk 288 0x80000000000000000034d59a80000000000000000163d1088000000000000000001fcfa3 <|
  consChunk 288 0x8000000000000000609ce06180000000000000000019b569800000000000000000ce2907 <|
  0x8000000000000174eda3d42880000000000002f4bc0e6f548000000000000001a7740f8b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1439` pass. -/
theorem node1439_first : firstCheck 1439 node1439 = true := by
  cega

/-- The fields `13` to `24` of the node `1439` pass. -/
theorem node1439_second : fieldsCheck 13 12 1439 node1439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
