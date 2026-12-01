/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0729
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5928` to `5935` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5928` to `5935`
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

* `node5928` to `node5935`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5928_first`, `_second` to `node5935_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5928`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5928 : ℕ :=
  consChunk 288 0x80000000000000000000f44d8000000000000000000183a77ffffffffffffffffff6ba0c <|
  consChunk 288 0x800000000000000000008eb97fffffffffffffffffff2c9d7fffffffffffffffffff3c99 <|
  consChunk 288 0x7fffffffffffffffffffa6a7800000000000000000005f907fffffffffffffffffff7a06 <|
  consChunk 288 0x8000000000000000000031fc7fffffffffffffffffffbf72800000000000000000006658 <|
  consChunk 288 0x7fffffffffffffffffffce607ffffffffffffffffffff041800000000000000000003e2d <|
  consChunk 288 0x7fffffffffffffffffffe32b8000000000000000000025cc7ffffffffffffffffffff2f0 <|
  consChunk 288 0x8000000000000000000007a78000000000000000000024597ffffffffffffffffffff814 <|
  consChunk 288 0x7ffffffffffffffffffff259800000000000000000000c507fffffffffffffffffffe853 <|
  consChunk 288 0x80000000000009e495d2e32b800000000001d6afbcef2bed7ffffffffffffffffffff5fc <|
  consChunk 288 0x800000000000001376caabb5800000000000002ed0db21518000000000000095f85b6cf6 <|
  consChunk 288 0x8000000000000029c8bd1c1080000000000000001c4cd9c58000000000000005dae7e5f4 <|
  consChunk 288 0x8000000000000000c5774cf980000000000000013d5df0c68000000000000003d56e09d2 <|
  consChunk 288 0x800000000000000000690f2f800000000000000019b6383780000000000000001582e286 <|
  consChunk 288 0x800000000000000006be905f80000000000000000812da9f80000000000000000ef90857 <|
  consChunk 288 0x800000000000000000aa18a2800000000000000019ab83798000000000000000016dfdc1 <|
  consChunk 288 0x8000000000000000070327898000000000000000033e7721800000000000000020a2ec7b <|
  consChunk 288 0x800000000000000000003b26800000000000000004ab58ae800000000000000008a4e588 <|
  0x8000000000002c77a37df31f80000000000003de934db44c80000000000000000106762c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5928` pass. -/
theorem node5928_first : firstCheck 5928 node5928 = true := by
  cega

/-- The fields `13` to `24` of the node `5928` pass. -/
theorem node5928_second : fieldsCheck 13 12 5928 node5928 = true := by
  cega

/-- The stored value of the node `5929`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5929 : ℕ :=
  consChunk 288 0x8000000000000000000171a280000000000000000001f3767ffffffffffffffffff69f39 <|
  consChunk 288 0x80000000000000000000f3e17ffffffffffffffffffec4bf7ffffffffffffffffffecc2d <|
  consChunk 288 0x7fffffffffffffffffff50dd800000000000000000007cde7fffffffffffffffffff205f <|
  consChunk 288 0x8000000000000000000057e07fffffffffffffffffff822680000000000000000000b121 <|
  consChunk 288 0x7fffffffffffffffffffa1bf7ffffffffffffffffffff361800000000000000000007261 <|
  consChunk 288 0x7fffffffffffffffffffc0e2800000000000000000003d9f7fffffffffffffffffffddf1 <|
  consChunk 288 0x800000000000000000001a658000000000000000000042d87ffffffffffffffffffffa5a <|
  consChunk 288 0x7fffffffffffffffffffeabc800000000000000000001f067fffffffffffffffffffd826 <|
  consChunk 288 0x80000000000009b078b1076f800000000001ccc599e7cd707fffffffffffffffffffe6bb <|
  consChunk 288 0x80000000000000131da9fe80800000000000002e18f911878000000000000092ce5b3cba <|
  consChunk 288 0x8000000000000028e25b43298000000000000000309d88b58000000000000005df250248 <|
  consChunk 288 0x8000000000000000cab6f38380000000000000013fddc7b88000000000000003d6f28112 <|
  consChunk 288 0x80000000000000000087c97280000000000000001e00d77e8000000000000000178f0456 <|
  consChunk 288 0x8000000000000000081ba65b80000000000000000899ac768000000000000000130e73b3 <|
  consChunk 288 0x8000000000000000028c600f8000000000000000194bf23d8000000000000000033d9b6d <|
  consChunk 288 0x80000000000000000730b0548000000000000000040dd12280000000000000002099c643 <|
  consChunk 288 0x80000000000000000000377e800000000000000004cbb1fa800000000000000008f66615 <|
  0x8000000000002c3af3d1676380000000000003d3fd8f3ed08000000000000000010134a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5929` pass. -/
theorem node5929_first : firstCheck 5929 node5929 = true := by
  cega

/-- The fields `13` to `24` of the node `5929` pass. -/
theorem node5929_second : fieldsCheck 13 12 5929 node5929 = true := by
  cega

/-- The stored value of the node `5930`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5930 : ℕ :=
  consChunk 288 0x80000000000000000001bab0800000000000000000022ef97ffffffffffffffffff6b1b3 <|
  consChunk 288 0x800000000000000000012f977ffffffffffffffffffe887e7ffffffffffffffffffe8abe <|
  consChunk 288 0x7fffffffffffffffffff1dac800000000000000000008d517ffffffffffffffffffeeb76 <|
  consChunk 288 0x800000000000000000006e4f7fffffffffffffffffff5d7c80000000000000000000dd73 <|
  consChunk 288 0x7fffffffffffffffffff87177ffffffffffffffffffff5a6800000000000000000009184 <|
  consChunk 288 0x7fffffffffffffffffffac38800000000000000000004b9d7fffffffffffffffffffd139 <|
  consChunk 288 0x8000000000000000000025d380000000000000000000550a7ffffffffffffffffffffbf1 <|
  consChunk 288 0x7fffffffffffffffffffe64d800000000000000000002a627fffffffffffffffffffce9b <|
  consChunk 288 0x800000000000097ccbe8ae26800000000001c2ffcf492a877fffffffffffffffffffdd7a <|
  consChunk 288 0x8000000000000012d0d08b1b800000000000002d603ea388800000000000008fc9b8917d <|
  consChunk 288 0x80000000000000280259ca508000000000000000485435338000000000000005e556148d <|
  consChunk 288 0x8000000000000000d132b0158000000000000001464766248000000000000003da2cfcf0 <|
  consChunk 288 0x800000000000000000a3d99b800000000000000023da360780000000000000001a7cf4da <|
  consChunk 288 0x800000000000000009c55dd68000000000000000095145d3800000000000000017fc88f9 <|
  consChunk 288 0x800000000000000004e3fe49800000000000000018ead4a3800000000000000005ad454f <|
  consChunk 288 0x800000000000000007977d38800000000000000004fab365800000000000000020ae8d2c <|
  consChunk 288 0x80000000000000000000340680000000000000000511ed2780000000000000000942f2f9 <|
  0x8000000000002bfd6267d86780000000000003c94f16c4f6800000000000000000fc08c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5930` pass. -/
theorem node5930_first : firstCheck 5930 node5930 = true := by
  cega

/-- The fields `13` to `24` of the node `5930` pass. -/
theorem node5930_second : fieldsCheck 13 12 5930 node5930 = true := by
  cega

/-- The stored value of the node `5931`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5931 : ℕ :=
  consChunk 288 0x80000000000000000001c1478000000000000000000227a77ffffffffffffffffff6ff56 <|
  consChunk 288 0x80000000000000000001369e7ffffffffffffffffffe83bc7ffffffffffffffffffe851c <|
  consChunk 288 0x7fffffffffffffffffff166b800000000000000000008d5f7ffffffffffffffffffee543 <|
  consChunk 288 0x8000000000000000000071207fffffffffffffffffff581a80000000000000000000e30c <|
  consChunk 288 0x7fffffffffffffffffff83437ffffffffffffffffffff6da8000000000000000000095e3 <|
  consChunk 288 0x7fffffffffffffffffffa8d9800000000000000000004d1c7fffffffffffffffffffcf01 <|
  consChunk 288 0x8000000000000000000027fe80000000000000000000579a7ffffffffffffffffffffcab <|
  consChunk 288 0x7fffffffffffffffffffe5e9800000000000000000002c6c7fffffffffffffffffffcd81 <|
  consChunk 288 0x80000000000009492b69f4f5800000000001b95ba7b4b9227fffffffffffffffffffdbd9 <|
  consChunk 288 0x800000000000001273b0d43b800000000000002c7d54712b800000000000008cbf90779c <|
  consChunk 288 0x8000000000000027270e031880000000000000004feb17d58000000000000005d2644b0f <|
  consChunk 288 0x8000000000000000d0f33df6800000000000000144bc5e028000000000000003ce0c30dd <|
  consChunk 288 0x800000000000000000a41eba800000000000000025ca471380000000000000001b5e0049 <|
  consChunk 288 0x80000000000000000a344f2b8000000000000000098d12998000000000000000199bc967 <|
  consChunk 288 0x800000000000000005bf537c800000000000000018666f6e800000000000000006ae280e <|
  consChunk 288 0x800000000000000007b8190e8000000000000000052ed5088000000000000000205a7cb3 <|
  consChunk 288 0x8000000000000000000030bc80000000000000000528544a8000000000000000092d93c9 <|
  0x8000000000002bbefa0ed47180000000000003be8a87dd81800000000000000000f6f0df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5931` pass. -/
theorem node5931_first : firstCheck 5931 node5931 = true := by
  cega

/-- The fields `13` to `24` of the node `5931` pass. -/
theorem node5931_second : fieldsCheck 13 12 5931 node5931 = true := by
  cega

/-- The stored value of the node `5932`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5932 : ℕ :=
  consChunk 288 0x80000000000000000001867580000000000000000001de857ffffffffffffffffff78777 <|
  consChunk 288 0x8000000000000000000109cd7ffffffffffffffffffeb5997ffffffffffffffffffeba5a <|
  consChunk 288 0x7fffffffffffffffffff3a63800000000000000000007d457fffffffffffffffffff0d0c <|
  consChunk 288 0x8000000000000000000060a67fffffffffffffffffff718280000000000000000000c285 <|
  consChunk 288 0x7fffffffffffffffffff95e77ffffffffffffffffffff6ff800000000000000000007fe6 <|
  consChunk 288 0x7fffffffffffffffffffb67e80000000000000000000424e7fffffffffffffffffffd71a <|
  consChunk 288 0x80000000000000000000210b800000000000000000004ac67ffffffffffffffffffffc89 <|
  consChunk 288 0x7fffffffffffffffffffe9808000000000000000000025487fffffffffffffffffffd4b5 <|
  consChunk 288 0x80000000000009156e30c431800000000001afd5602479b97fffffffffffffffffffe1b9 <|
  consChunk 288 0x8000000000000011fcf0f996800000000000002b6400e16a8000000000000089a1d81dca <|
  consChunk 288 0x80000000000000264f7828b5800000000000000040c6c1e080000000000000059d9e816a <|
  consChunk 288 0x8000000000000000c70b291f800000000000000136d2f2c78000000000000003aca55939 <|
  consChunk 288 0x800000000000000000867d07800000000000000021b8422c8000000000000000191191d7 <|
  consChunk 288 0x800000000000000008ed7466800000000000000008fcd35f80000000000000001660905e <|
  consChunk 288 0x80000000000000000465b3d3800000000000000017bc46cd8000000000000000056403e4 <|
  consChunk 288 0x80000000000000000754e5bd80000000000000000470136380000000000000001f5de688 <|
  consChunk 288 0x800000000000000000002d9f800000000000000004e59333800000000000000008a597c3 <|
  0x8000000000002b7feef73bdd80000000000003b3b965780f800000000000000000f1eb22

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5932` pass. -/
theorem node5932_first : firstCheck 5932 node5932 = true := by
  cega

/-- The fields `13` to `24` of the node `5932` pass. -/
theorem node5932_second : fieldsCheck 13 12 5932 node5932 = true := by
  cega

/-- The stored value of the node `5933`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5933 : ℕ :=
  consChunk 288 0x8000000000000000000119568000000000000000000162e67ffffffffffffffffff83c02 <|
  consChunk 288 0x80000000000000000000b5147fffffffffffffffffff117a7fffffffffffffffffff1ce4 <|
  consChunk 288 0x7fffffffffffffffffff7fa18000000000000000000060be7fffffffffffffffffff583b <|
  consChunk 288 0x8000000000000000000041557fffffffffffffffffffa29f8000000000000000000084a2 <|
  consChunk 288 0x7fffffffffffffffffffb9d87ffffffffffffffffffff65080000000000000000000559c <|
  consChunk 288 0x7fffffffffffffffffffd140800000000000000000002e0b7fffffffffffffffffffe725 <|
  consChunk 288 0x8000000000000000000013138000000000000000000032177ffffffffffffffffffffbbd <|
  consChunk 288 0x7ffffffffffffffffffff0278000000000000000000017147fffffffffffffffffffe24d <|
  consChunk 288 0x80000000000008e1b7a98d74800000000001a66901d175c47fffffffffffffffffffed63 <|
  consChunk 288 0x80000000000000117e451134800000000000002a2e91b71a80000000000000868affcca6 <|
  consChunk 288 0x80000000000000257bfe5e7b800000000000000026a66f20800000000000000557bd02e2 <|
  consChunk 288 0x8000000000000000b7f9acce800000000000000123428bd180000000000000037ffa787f <|
  consChunk 288 0x80000000000000000061a7de80000000000000001aa7898180000000000000001534421f <|
  consChunk 288 0x800000000000000006e7e212800000000000000007ee2ee68000000000000000109ffba2 <|
  consChunk 288 0x800000000000000001effd6d8000000000000000170b2f65800000000000000002db1c11 <|
  consChunk 288 0x800000000000000006a58e3a80000000000000000350916f80000000000000001df3440e <|
  consChunk 288 0x800000000000000000002aae8000000000000000046f2d1d800000000000000007f3e01b <|
  0x8000000000002b4099a13aa380000000000003a8ecaafd09800000000000000000ecf2dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5933` pass. -/
theorem node5933_first : firstCheck 5933 node5933 = true := by
  cega

/-- The fields `13` to `24` of the node `5933` pass. -/
theorem node5933_second : fieldsCheck 13 12 5933 node5933 = true := by
  cega

/-- The stored value of the node `5934`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5934 : ℕ :=
  consChunk 288 0x8000000000000000000092e280000000000000000000ce317ffffffffffffffffff9056f <|
  consChunk 288 0x800000000000000000004c397fffffffffffffffffff82837fffffffffffffffffff9640 <|
  consChunk 288 0x7fffffffffffffffffffd5ae800000000000000000003df97fffffffffffffffffffb54b <|
  consChunk 288 0x800000000000000000001a8b7fffffffffffffffffffdfba8000000000000000000037e9 <|
  consChunk 288 0x7fffffffffffffffffffe68b7ffffffffffffffffffff52f80000000000000000000210b <|
  consChunk 288 0x7ffffffffffffffffffff2a68000000000000000000015027ffffffffffffffffffffb34 <|
  consChunk 288 0x80000000000000000000018c8000000000000000000013697ffffffffffffffffffffa98 <|
  consChunk 288 0x7ffffffffffffffffffff85980000000000000000000054a7ffffffffffffffffffff320 <|
  consChunk 288 0x80000000000008ae59e0331e8000000000019d132c033d457ffffffffffffffffffffbfc <|
  consChunk 288 0x800000000000001114ee48eb80000000000000290966eb6c8000000000000083a4984822 <|
  consChunk 288 0x8000000000000024ad7d17e28000000000000000160b12aa80000000000000051d8ef529 <|
  consChunk 288 0x8000000000000000ac0f590b8000000000000001163497a280000000000000035a0557a3 <|
  consChunk 288 0x8000000000000000005278a7800000000000000016364b8f800000000000000012c6cab0 <|
  consChunk 288 0x800000000000000005bfb92e8000000000000000070e6d9c80000000000000000ca9d13f <|
  consChunk 288 0x80000000000000000061aa7280000000000000001679c1f18000000000000000012a9a62 <|
  consChunk 288 0x800000000000000006280172800000000000000002b5c31180000000000000001ca19145 <|
  consChunk 288 0x8000000000000000000027e580000000000000000419d97e8000000000000000077f93d0 <|
  0x8000000000002b0234c1a3e9800000000000039e5b9f5f80800000000000000000e7fa77

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5934` pass. -/
theorem node5934_first : firstCheck 5934 node5934 = true := by
  cega

/-- The fields `13` to `24` of the node `5934` pass. -/
theorem node5934_second : fieldsCheck 13 12 5934 node5934 = true := by
  cega

/-- The stored value of the node `5935`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5935 : ℕ :=
  consChunk 288 0x800000000000000000000ff0800000000000000000003dc37ffffffffffffffffff9c86e <|
  consChunk 288 0x7fffffffffffffffffffe6107ffffffffffffffffffff099800000000000000000000c73 <|
  consChunk 288 0x800000000000000000002986800000000000000000001c1f800000000000000000000ffe <|
  consChunk 288 0x7ffffffffffffffffffff4c6800000000000000000001b4b7fffffffffffffffffffed21 <|
  consChunk 288 0x80000000000000000000121c7ffffffffffffffffffff40d7fffffffffffffffffffedca <|
  consChunk 288 0x8000000000000000000013377ffffffffffffffffffffca0800000000000000000000ebf <|
  consChunk 288 0x7ffffffffffffffffffff0767ffffffffffffffffffff57f7ffffffffffffffffffff975 <|
  consChunk 288 0x8000000000000000000000547ffffffffffffffffffff3f2800000000000000000000386 <|
  consChunk 288 0x800000000000087ba0e0a7d080000000000193d1b152d326800000000000000000000a39 <|
  consChunk 288 0x8000000000000010cfdd0fd38000000000000028112de2b28000000000000080feb4c50e <|
  consChunk 288 0x8000000000000023e39676f380000000000000001b793d8d80000000000000050130302c <|
  consChunk 288 0x8000000000000000a8c7b6c0800000000000000116f2a1fd8000000000000003468487d9 <|
  consChunk 288 0x800000000000000000642c40800000000000000017f01709800000000000000013aa9521 <|
  consChunk 288 0x8000000000000000065fa562800000000000000006df5a3480000000000000000d46c079 <|
  consChunk 288 0x80000000000000000100a65480000000000000001616416d800000000000000001ba548d <|
  consChunk 288 0x800000000000000006360eaa8000000000000000031a2af080000000000000001bd3001a <|
  consChunk 288 0x8000000000000000000025458000000000000000042212f18000000000000000077ae0ce <|
  0x8000000000002ac436b0f2798000000000000393eace94d1800000000000000000e3089c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5935` pass. -/
theorem node5935_first : firstCheck 5935 node5935 = true := by
  cega

/-- The fields `13` to `24` of the node `5935` pass. -/
theorem node5935_second : fieldsCheck 13 12 5935 node5935 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
