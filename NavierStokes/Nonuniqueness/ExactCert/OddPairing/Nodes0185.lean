/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0173
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1480` to `1487` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1480` to `1487`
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

* `node1480` to `node1487`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1480_first`, `_second` to `node1487_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1480`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1480 : ℕ :=
  consChunk 288 0x80000000000000005b427a5e8000000000000001f8c8e32b7ffffffffffffffe3e6f54cc <|
  consChunk 288 0x80000000000000004a589ab47fffffffffffffff9a5534607fffffffffffffff73b062c3 <|
  consChunk 288 0x7fffffffffffffffd52d690b8000000000000000284599f67fffffffffffffffc5aeb02c <|
  consChunk 288 0x8000000000000000146ceb297fffffffffffffffea56b737800000000000000029022ea5 <|
  consChunk 288 0x7fffffffffffffffef6655087fffffffffffffffeffc6aeb800000000000000014285dd8 <|
  consChunk 288 0x7ffffffffffffffffb2a9643800000000000000012bce72f8000000000000000000dd5ad <|
  consChunk 288 0x7ffffffffffffffffd8409dd80000000000000000b2746a07ffffffffffffffff63c233e <|
  consChunk 288 0x7ffffffffffffffff7a7efaa7ffffffffffffffffd6186b17ffffffffffffffff41ebb47 <|
  consChunk 288 0x800000000000000082e1102c8000000000000000786f1c447fffffffffffffffffc13092 <|
  consChunk 288 0x80000000000000004559faed8000000000000000576d649480000000000000007642e45f <|
  consChunk 288 0x800000000000000004f4f1c2800000000000000029b98ef1800000000000000038f643b1 <|
  consChunk 288 0x80000000000000000f0d49b480000000000000001809ea52800000000000000020e278c2 <|
  consChunk 288 0x8000000000000000005b3dca80000000000000000a83772d80000000000000000597a1dc <|
  consChunk 288 0x8000000000000000037fd3e1800000000000000000e3bd90800000000000000007f19e4b <|
  consChunk 288 0x800000000000000003dc4ce78000000000000000007cf963800000000000000003747a58 <|
  consChunk 288 0x800000000000000000b8969a8000000000000000021cdd0d800000000000000000a10a73 <|
  consChunk 288 0x8000000000000000344d02bd8000000000000000007399be80000000000000000114b4e4 <|
  0x80000000000001f1d68d199c800000000000022c4bcb8ee98000000000000001a74eb9b7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1480` pass. -/
theorem node1480_first : firstCheck 1480 node1480 = true := by
  cega

/-- The fields `13` to `24` of the node `1480` pass. -/
theorem node1480_second : fieldsCheck 13 12 1480 node1480 = true := by
  cega

/-- The stored value of the node `1481`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1481 : ℕ :=
  consChunk 288 0x80000000000000005987864c8000000000000001f0dc52f97ffffffffffffffe45813f42 <|
  consChunk 288 0x800000000000000048f1e5f37fffffffffffffff9c28b4c67fffffffffffffff761e3077 <|
  consChunk 288 0x7fffffffffffffffd60f007280000000000000002794098e7fffffffffffffffc6cfa87b <|
  consChunk 288 0x8000000000000000140361d87fffffffffffffffead58c878000000000000000282eae33 <|
  consChunk 288 0x7fffffffffffffffefc5f0ac7ffffffffffffffff03844b4800000000000000013b58dfb <|
  consChunk 288 0x7ffffffffffffffffb554baa8000000000000000126392598000000000000000001c2da7 <|
  consChunk 288 0x7ffffffffffffffffd80af1280000000000000000ae69b997ffffffffffffffff6604e69 <|
  consChunk 288 0x7ffffffffffffffff7cd8f257ffffffffffffffffd5e913d7ffffffffffffffff45824f4 <|
  consChunk 288 0x80000000000000009bb9439580000000000000008d37e1617fffffffffffffffffccd724 <|
  consChunk 288 0x80000000000000005861c95980000000000000006ca19c5680000000000000008f0afcd1 <|
  consChunk 288 0x800000000000000006c6717180000000000000003820af6a80000000000000004ab1af4a <|
  consChunk 288 0x800000000000000015e9a08a8000000000000000226acda480000000000000002ded6003 <|
  consChunk 288 0x80000000000000000052257780000000000000000f999cf68000000000000000085198b8 <|
  consChunk 288 0x80000000000000000475c18d800000000000000001c03bd380000000000000000b9a898a <|
  consChunk 288 0x80000000000000000591e1628000000000000000006ede5d800000000000000005acac4b <|
  consChunk 288 0x800000000000000001673a248000000000000000027c7e2f8000000000000000014e70b9 <|
  consChunk 288 0x80000000000000003384cf33800000000000000000e963be8000000000000000011829e6 <|
  0x8000000000000226e2fa47e0800000000000022812ed0f798000000000000001a75654d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1481` pass. -/
theorem node1481_first : firstCheck 1481 node1481 = true := by
  cega

/-- The fields `13` to `24` of the node `1481` pass. -/
theorem node1481_second : fieldsCheck 13 12 1481 node1481 = true := by
  cega

/-- The stored value of the node `1482`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1482 : ℕ :=
  consChunk 288 0x8000000000000000580df4788000000000000001e9492e9d7ffffffffffffffe4c40b787 <|
  consChunk 288 0x800000000000000047bf1f757fffffffffffffff9dc412137fffffffffffffff784de50e <|
  consChunk 288 0x7fffffffffffffffd6c65095800000000000000026f3b0b67fffffffffffffffc7c2f650 <|
  consChunk 288 0x800000000000000013accac57fffffffffffffffeb36b696800000000000000027809b75 <|
  consChunk 288 0x7ffffffffffffffff00fdf107ffffffffffffffff0743a408000000000000000135c26ff <|
  consChunk 288 0x7ffffffffffffffffb70096680000000000000001216a39480000000000000000020f69f <|
  consChunk 288 0x7ffffffffffffffffd85a3ff80000000000000000ab4bdf27ffffffffffffffff684c7d3 <|
  consChunk 288 0x7ffffffffffffffff7ef213b7ffffffffffffffffd63f2bf7ffffffffffffffff4893a1d <|
  consChunk 288 0x8000000000000000814ed017800000000000000073820c2a7fffffffffffffffffd182fd <|
  consChunk 288 0x80000000000000004ed581e680000000000000005e5bc71b800000000000000078d812b7 <|
  consChunk 288 0x80000000000000000665805f800000000000000034d43dc38000000000000000446dad23 <|
  consChunk 288 0x800000000000000015e2f129800000000000000021d0533480000000000000002c2331bd <|
  consChunk 288 0x8000000000000000002d04fa80000000000000000fcaa99980000000000000000865ef9f <|
  consChunk 288 0x800000000000000003f8d9798000000000000000021263b280000000000000000b9c6ce1 <|
  consChunk 288 0x8000000000000000058c8e958000000000000000003aa6dd8000000000000000061de5de <|
  consChunk 288 0x800000000000000001ab27858000000000000000020a307e80000000000000000194f93f <|
  consChunk 288 0x800000000000000032bf83f780000000000000000116976d800000000000000000bdd133 <|
  0x8000000000000239de77069b8000000000000223dd41f72f8000000000000001a7618094

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1482` pass. -/
theorem node1482_first : firstCheck 1482 node1482 = true := by
  cega

/-- The fields `13` to `24` of the node `1482` pass. -/
theorem node1482_second : fieldsCheck 13 12 1482 node1482 = true := by
  cega

/-- The stored value of the node `1483`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1483 : ℕ :=
  consChunk 288 0x800000000000000056db78408000000000000001e21526ed7ffffffffffffffe52a8a4ce <|
  consChunk 288 0x800000000000000046c4cba77fffffffffffffff9f2289e67fffffffffffffff7a3a51f5 <|
  consChunk 288 0x7fffffffffffffffd74f9f6f80000000000000002665fdc37fffffffffffffffc8849526 <|
  consChunk 288 0x8000000000000000136ac6bf7fffffffffffffffeb778b96800000000000000026fb4c09 <|
  consChunk 288 0x7ffffffffffffffff0422ced7ffffffffffffffff0b0621d8000000000000000131e7866 <|
  consChunk 288 0x7ffffffffffffffffb795765800000000000000011d72c7e8000000000000000001b55ce <|
  consChunk 288 0x7ffffffffffffffffd93aac780000000000000000a9307587ffffffffffffffff6a9a07e <|
  consChunk 288 0x7ffffffffffffffff80c48fe7ffffffffffffffffd7272f07ffffffffffffffff4b13f9b <|
  consChunk 288 0x80000000000000004965b5c88000000000000000407a4cce7fffffffffffffffffce8f1c <|
  consChunk 288 0x800000000000000030a89add800000000000000038690adb800000000000000045f96d22 <|
  consChunk 288 0x80000000000000000421a9ff800000000000000022a5c61e80000000000000002b698d25 <|
  consChunk 288 0x80000000000000000f084e4a800000000000000016c3be9f80000000000000001d02d72c <|
  consChunk 288 0x8000000000000000000a2c8180000000000000000af5021e800000000000000005c64681 <|
  consChunk 288 0x80000000000000000270cf09800000000000000001972c06800000000000000007fa8e66 <|
  consChunk 288 0x800000000000000003d3ae3f8000000000000000000b0ea88000000000000000046d0587 <|
  consChunk 288 0x8000000000000000014d2f7b8000000000000000012423e38000000000000000013af6e4 <|
  consChunk 288 0x800000000000000031fd160f800000000000000000d6313b800000000000000000500cb0 <|
  0x8000000000000210488d08f3800000000000021fc3960bac8000000000000001a75cf8f3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1483` pass. -/
theorem node1483_first : firstCheck 1483 node1483 = true := by
  cega

/-- The fields `13` to `24` of the node `1483` pass. -/
theorem node1483_second : fieldsCheck 13 12 1483 node1483 = true := by
  cega

/-- The stored value of the node `1484`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1484 : ℕ :=
  consChunk 288 0x800000000000000055e766fc8000000000000001db37422c7ffffffffffffffe58c19aba <|
  consChunk 288 0x800000000000000045fc0be07fffffffffffffffa04b61327fffffffffffffff7beb3db4 <|
  consChunk 288 0x7fffffffffffffffd7b0b097800000000000000025e8cbde7fffffffffffffffc91a9c07 <|
  consChunk 288 0x8000000000000000133abc087fffffffffffffffeb9c270580000000000000002699b5c7 <|
  consChunk 288 0x7ffffffffffffffff05fd7517ffffffffffffffff0ec9722800000000000000012f9083d <|
  consChunk 288 0x7ffffffffffffffffb737938800000000000000011a38a4d8000000000000000000cb3e3 <|
  consChunk 288 0x7ffffffffffffffffda9856680000000000000000a7f70687ffffffffffffffff6ceb708 <|
  consChunk 288 0x7ffffffffffffffff82585f27ffffffffffffffffd88d6117ffffffffffffffff4d14e61 <|
  consChunk 288 0x8000000000000000222563b980000000000000001e3f4ee07fffffffffffffffffc4fdf6 <|
  consChunk 288 0x800000000000000016e26f3280000000000000001a2ae0eb80000000000000002073a200 <|
  consChunk 288 0x800000000000000001d86b8c800000000000000010bd34238000000000000000146a6e1e <|
  consChunk 288 0x8000000000000000070f67a380000000000000000a70b2b080000000000000000d0d67b4 <|
  consChunk 288 0x8000000000000000000610c78000000000000000051fa7858000000000000000029ffade <|
  consChunk 288 0x8000000000000000012250f9800000000000000000b504b4800000000000000003bb26f2 <|
  consChunk 288 0x800000000000000001d774c7800000000000000000070c3a800000000000000002020830 <|
  consChunk 288 0x8000000000000000009c00458000000000000000008844258000000000000000008b29b3 <|
  consChunk 288 0x8000000000000000313d7aab8000000000000000005d7ce8800000000000000000297d62 <|
  0x800000000000020b42eca917800000000000021bc728dde78000000000000001a7475947

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1484` pass. -/
theorem node1484_first : firstCheck 1484 node1484 = true := by
  cega

/-- The fields `13` to `24` of the node `1484` pass. -/
theorem node1484_second : fieldsCheck 13 12 1484 node1484 = true := by
  cega

/-- The stored value of the node `1485`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1485 : ℕ :=
  consChunk 288 0x8000000000000000551cc7c38000000000000001d499ebaa7ffffffffffffffe5e9fe10f <|
  consChunk 288 0x8000000000000000455440a87fffffffffffffffa1502abc7fffffffffffffff7d738cbc <|
  consChunk 288 0x7fffffffffffffffd7f765a780000000000000002576e4df7fffffffffffffffc993ca5c <|
  consChunk 288 0x8000000000000000131674ae7fffffffffffffffebae6eb88000000000000000264fa247 <|
  consChunk 288 0x7ffffffffffffffff07014fc7ffffffffffffffff1288211800000000000000012e367a2 <|
  consChunk 288 0x7ffffffffffffffffb63e36880000000000000001177c9587ffffffffffffffffff866d3 <|
  consChunk 288 0x7ffffffffffffffffdc441d980000000000000000a750cc07ffffffffffffffff6f3c00f <|
  consChunk 288 0x7ffffffffffffffff83c15c07ffffffffffffffffda428a47ffffffffffffffff4ec10a2 <|
  consChunk 288 0x80000000000000002c2b8cee8000000000000000294646437fffffffffffffffffb73b99 <|
  consChunk 288 0x80000000000000001703a87b80000000000000001cc87349800000000000000027770bf7 <|
  consChunk 288 0x8000000000000000016caa7f80000000000000000e192d958000000000000000129ffe2c <|
  consChunk 288 0x8000000000000000049e966c80000000000000000716872b8000000000000000097b7d67 <|
  consChunk 288 0x80000000000000000024067a800000000000000003277af080000000000000000190b8fa <|
  consChunk 288 0x80000000000000000123dd22800000000000000000272c6a80000000000000000268b12c <|
  consChunk 288 0x80000000000000000140f76e80000000000000000031f067800000000000000000dee530 <|
  consChunk 288 0x8000000000000000002afbde800000000000000000b82ae080000000000000000016f4a2 <|
  consChunk 288 0x80000000000000003080a7278000000000000000001014078000000000000000006aa0aa <|
  0x80000000000002132d0625278000000000000217ca7621238000000000000001a73786e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1485` pass. -/
theorem node1485_first : firstCheck 1485 node1485 = true := by
  cega

/-- The fields `13` to `24` of the node `1485` pass. -/
theorem node1485_second : fieldsCheck 13 12 1485 node1485 = true := by
  cega

/-- The stored value of the node `1486`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1486 : ℕ :=
  consChunk 288 0x8000000000000000545f055c8000000000000001ce1fb6807ffffffffffffffe645ef9fb <|
  consChunk 288 0x800000000000000044b6c24c7fffffffffffffffa248d90f7fffffffffffffff7eed0913 <|
  consChunk 288 0x7fffffffffffffffd836a20a800000000000000025092b487fffffffffffffffca043a71 <|
  consChunk 288 0x800000000000000012f5829f7fffffffffffffffebbbdab18000000000000000260c6b56 <|
  consChunk 288 0x7ffffffffffffffff07cb85a7ffffffffffffffff163addb800000000000000012d216d8 <|
  consChunk 288 0x7ffffffffffffffffb5202128000000000000000114e87817fffffffffffffffffe2f22a <|
  consChunk 288 0x7ffffffffffffffffddfe37580000000000000000a6d25a27ffffffffffffffff7185785 <|
  consChunk 288 0x7ffffffffffffffff851ad2a7ffffffffffffffffdc069257ffffffffffffffff5052910 <|
  consChunk 288 0x80000000000000005fa6b560800000000000000058e2fd417fffffffffffffffffa89269 <|
  consChunk 288 0x80000000000000003144da5380000000000000003e6e5675800000000000000055a6a000 <|
  consChunk 288 0x80000000000000000339078180000000000000001d29c57c800000000000000027cc420b <|
  consChunk 288 0x800000000000000009ceb98f80000000000000000f934b1980000000000000001556ce51 <|
  consChunk 288 0x8000000000000000004b8d88800000000000000006bb175d8000000000000000037df032 <|
  consChunk 288 0x80000000000000000277ea4b80000000000000000063451f800000000000000005254531 <|
  consChunk 288 0x80000000000000000292cd1f80000000000000000068b3ca800000000000000001f77203 <|
  consChunk 288 0x8000000000000000005885258000000000000000018e3e3e8000000000000000003e7f7f <|
  consChunk 288 0x80000000000000002fc6910e8000000000000000002dccd6800000000000000000def7a6 <|
  0x8000000000000214d9b2caed8000000000000213c60b83508000000000000001a7338429

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1486` pass. -/
theorem node1486_first : firstCheck 1486 node1486 = true := by
  cega

/-- The fields `13` to `24` of the node `1486` pass. -/
theorem node1486_second : fieldsCheck 13 12 1486 node1486 = true := by
  cega

/-- The stored value of the node `1487`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1487 : ℕ :=
  consChunk 288 0x8000000000000000539034d08000000000000001c7a9c1f67ffffffffffffffe6a1ba7e3 <|
  consChunk 288 0x8000000000000000440bda277fffffffffffffffa34e7d8d7fffffffffffffff8072bb16 <|
  consChunk 288 0x7fffffffffffffffd88224b38000000000000000249829787fffffffffffffffca80f73e <|
  consChunk 288 0x800000000000000012cf199a7fffffffffffffffebd27f41800000000000000025bea350 <|
  consChunk 288 0x7ffffffffffffffff09006cf7ffffffffffffffff19da20e800000000000000012b90c54 <|
  consChunk 288 0x7ffffffffffffffffb4596ed8000000000000000112222b37fffffffffffffffffd108d7 <|
  consChunk 288 0x7ffffffffffffffffdf8438f80000000000000000a60b3c97ffffffffffffffff73c171d <|
  consChunk 288 0x7ffffffffffffffff868183e7ffffffffffffffffdd969d07ffffffffffffffff5206685 <|
  consChunk 288 0x80000000000000009298ed6c800000000000000086419d207fffffffffffffffff9c71cc <|
  consChunk 288 0x8000000000000000504c41b2800000000000000063b06659800000000000000085594346 <|
  consChunk 288 0x800000000000000005c4486d800000000000000031bb3e23800000000000000042ba1f47 <|
  consChunk 288 0x8000000000000000126b0bfa80000000000000001cff2908800000000000000026f0f2cd <|
  consChunk 288 0x8000000000000000005c5e4a80000000000000000cf41a32800000000000000006d62831 <|
  consChunk 288 0x8000000000000000040996cb800000000000000001385799800000000000000009b89ab9 <|
  consChunk 288 0x800000000000000004bbc0138000000000000000007e9fe3800000000000000004679b41 <|
  consChunk 288 0x8000000000000000010009d98000000000000000025be80f800000000000000000e17f05 <|
  consChunk 288 0x80000000000000002f0f2e1a8000000000000000009e2da780000000000000000127c723 <|
  0x8000000000000213297da1a2800000000000020fb8b16b398000000000000001a73c82c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1487` pass. -/
theorem node1487_first : firstCheck 1487 node1487 = true := by
  cega

/-- The fields `13` to `24` of the node `1487` pass. -/
theorem node1487_second : fieldsCheck 13 12 1487 node1487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
