/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0724
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5888` to `5895` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5888` to `5895`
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

* `node5888` to `node5895`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5888_first`, `_second` to `node5895_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5888`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5888 : ℕ :=
  consChunk 288 0x8000000000000000000565b68000000000000000000e1d4c7fffffffffffffffffcab30f <|
  consChunk 288 0x8000000000000000000335be7ffffffffffffffffffb0d8a7ffffffffffffffffffad45a <|
  consChunk 288 0x7ffffffffffffffffffe2007800000000000000000024f9c7ffffffffffffffffffd2998 <|
  consChunk 288 0x8000000000000000000109aa7ffffffffffffffffffed5bd8000000000000000000221a8 <|
  consChunk 288 0x7fffffffffffffffffff159e7fffffffffffffffffff7018800000000000000000012976 <|
  consChunk 288 0x7fffffffffffffffffff94f180000000000000000000dd567fffffffffffffffffffe0c1 <|
  consChunk 288 0x7fffffffffffffffffffff0380000000000000000000a89e7fffffffffffffffffffb063 <|
  consChunk 288 0x7fffffffffffffffffffa8ef8000000000000000000012377fffffffffffffffffff74da <|
  consChunk 288 0x8000000000001436dfc7557e800000000003c1db90ffc38c7fffffffffffffffffffe340 <|
  consChunk 288 0x8000000000000027cecc7d91800000000000005f8be87c7a800000000000013293d3a71e <|
  consChunk 288 0x800000000000005567784791800000000000000033c5b321800000000000000be882643e <|
  consChunk 288 0x80000000000000018fe1afa4800000000000000288f59be28000000000000007cd3c1787 <|
  consChunk 288 0x800000000000000000ce32d0800000000000000033eeb9be80000000000000002bc7d6ed <|
  consChunk 288 0x80000000000000000d8ec31a80000000000000001045e29c80000000000000001d511579 <|
  consChunk 288 0x800000000000000000e8b97e800000000000000034696f04800000000000000002a05015 <|
  consChunk 288 0x80000000000000000e574abc8000000000000000067a46168000000000000000426af6eb <|
  consChunk 288 0x80000000000000000001ed1b8000000000000000098d9d158000000000000000117cbcfe <|
  0x800000000000354c59ab6c64800000000000059232b6e46780000000000000000203d28d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5888` pass. -/
theorem node5888_first : firstCheck 5888 node5888 = true := by
  cega

/-- The fields `13` to `24` of the node `5888` pass. -/
theorem node5888_second : fieldsCheck 13 12 5888 node5888 = true := by
  cega

/-- The stored value of the node `5889`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5889 : ℕ :=
  consChunk 288 0x80000000000000000006c23c8000000000000000000f175c7fffffffffffffffffcb57e7 <|
  consChunk 288 0x8000000000000000000454897ffffffffffffffffff9ef557ffffffffffffffffff99ff7 <|
  consChunk 288 0x7ffffffffffffffffffd28e5800000000000000000029b8a7ffffffffffffffffffc2a79 <|
  consChunk 288 0x8000000000000000000176107ffffffffffffffffffe234c80000000000000000002f73e <|
  consChunk 288 0x7ffffffffffffffffffe94117fffffffffffffffffff7cb780000000000000000001c097 <|
  consChunk 288 0x7fffffffffffffffffff2fee8000000000000000000120487fffffffffffffffffffa22a <|
  consChunk 288 0x8000000000000000000037778000000000000000000101267fffffffffffffffffffb910 <|
  consChunk 288 0x7fffffffffffffffffff93ef800000000000000000004a6f7fffffffffffffffffff473f <|
  consChunk 288 0x80000000000013e9e3fcc9dc800000000003b3452d50d9a37fffffffffffffffffffb5fc <|
  consChunk 288 0x80000000000000273f9654d1800000000000005e65951ff4800000000000012ddd5d7b8e <|
  consChunk 288 0x800000000000005414923f148000000000000000483f7134800000000000000be0ae3126 <|
  consChunk 288 0x800000000000000193bb167b80000000000000028770c4218000000000000007c6ce4200 <|
  consChunk 288 0x800000000000000000ec5303800000000000000037cf04f380000000000000002d7e4dcc <|
  consChunk 288 0x80000000000000000ed47401800000000000000010c2284180000000000000002160313a <|
  consChunk 288 0x800000000000000002c95f5a800000000000000033c82c76800000000000000004655cbd <|
  consChunk 288 0x80000000000000000e68b0ed8000000000000000073fc7ac800000000000000042217f56 <|
  consChunk 288 0x80000000000000000001d76a8000000000000000099bfa33800000000000000011bfa4f1 <|
  0x800000000000351783fb80488000000000000587163a117b800000000000000001fc730a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5889` pass. -/
theorem node5889_first : firstCheck 5889 node5889 = true := by
  cega

/-- The fields `13` to `24` of the node `5889` pass. -/
theorem node5889_second : fieldsCheck 13 12 5889 node5889 = true := by
  cega

/-- The stored value of the node `5890`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5890 : ℕ :=
  consChunk 288 0x8000000000000000000792f38000000000000000000f87367fffffffffffffffffcc6fca <|
  consChunk 288 0x8000000000000000000504577ffffffffffffffffff945b67ffffffffffffffffff8e91c <|
  consChunk 288 0x7ffffffffffffffffffc8e8680000000000000000002c53e7ffffffffffffffffffb8dc4 <|
  consChunk 288 0x80000000000000000001b9097ffffffffffffffffffdb2f4800000000000000000037b38 <|
  consChunk 288 0x7ffffffffffffffffffe42b97fffffffffffffffffff86f2800000000000000000021f3c <|
  consChunk 288 0x7ffffffffffffffffffeef7f8000000000000000000148ea7fffffffffffffffffff79d9 <|
  consChunk 288 0x800000000000000000005c3e8000000000000000000138ae7fffffffffffffffffffbfd4 <|
  consChunk 288 0x7fffffffffffffffffff876c800000000000000000006ee07fffffffffffffffffff2b67 <|
  consChunk 288 0x800000000000139d49b6c9d7800000000003a4d729be47237fffffffffffffffffff98da <|
  consChunk 288 0x8000000000000026bec5c5b4800000000000005d3a40646b8000000000000129545a2096 <|
  consChunk 288 0x8000000000000052c9774e1a80000000000000005fdb0c68800000000000000bd959ee53 <|
  consChunk 288 0x80000000000000019891463580000000000000028a4048998000000000000007c1372bc6 <|
  consChunk 288 0x80000000000000000106572780000000000000003d55d4bc80000000000000003026f9f3 <|
  consChunk 288 0x80000000000000001066a3628000000000000000116e09748000000000000000263b87d0 <|
  consChunk 288 0x80000000000000000520606b80000000000000003323ef0e800000000000000006d23915 <|
  consChunk 288 0x80000000000000000eba52a5800000000000000008202eac800000000000000041f137e5 <|
  consChunk 288 0x80000000000000000001c286800000000000000009d46890800000000000000011f7f249 <|
  0x80000000000034e21414e213800000000000057be54d404c800000000000000001f52971

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5890` pass. -/
theorem node5890_first : firstCheck 5890 node5890 = true := by
  cega

/-- The fields `13` to `24` of the node `5890` pass. -/
theorem node5890_second : fieldsCheck 13 12 5890 node5890 = true := by
  cega

/-- The stored value of the node `5891`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5891 : ℕ :=
  consChunk 288 0x80000000000000000007a6aa8000000000000000000f3a6c7fffffffffffffffffce2a49 <|
  consChunk 288 0x800000000000000000051e357ffffffffffffffffff939d47ffffffffffffffffff8dc31 <|
  consChunk 288 0x7ffffffffffffffffffc714b80000000000000000002c0757ffffffffffffffffffb7608 <|
  consChunk 288 0x80000000000000000001c4247ffffffffffffffffffd9bc58000000000000000000390f1 <|
  consChunk 288 0x7ffffffffffffffffffe326e7fffffffffffffffffff8e0b80000000000000000002319e <|
  consChunk 288 0x7ffffffffffffffffffee05e800000000000000000014dfd7fffffffffffffffffff6f7d <|
  consChunk 288 0x8000000000000000000066908000000000000000000143ac7fffffffffffffffffffc413 <|
  consChunk 288 0x7fffffffffffffffffff86678000000000000000000078b37fffffffffffffffffff2791 <|
  consChunk 288 0x8000000000001350a610494c800000000003968f0756d3337fffffffffffffffffff9177 <|
  consChunk 288 0x8000000000000026307a2382800000000000005bdfdff0f28000000000000124d023ff7a <|
  consChunk 288 0x800000000000005184c85fd4800000000000000067102a06800000000000000bb7378a46 <|
  consChunk 288 0x8000000000000001965a74ab8000000000000002859c2bd68000000000000007ab36caf0 <|
  consChunk 288 0x80000000000000000103d3a580000000000000003f0c1744800000000000000030d4ba00 <|
  consChunk 288 0x800000000000000010c08b4180000000000000001199b357800000000000000027b64017 <|
  consChunk 288 0x800000000000000005fb60358000000000000000325c12d3800000000000000007d5754b <|
  consChunk 288 0x80000000000000000ecc36a8800000000000000008477a718000000000000000414f61ce <|
  consChunk 288 0x80000000000000000001ae69800000000000000009e0c932800000000000000011c98e37 <|
  0x80000000000034ac1456d9118000000000000570a2969cae800000000000000001edf4d6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5891` pass. -/
theorem node5891_first : firstCheck 5891 node5891 = true := by
  cega

/-- The fields `13` to `24` of the node `5891` pass. -/
theorem node5891_second : fieldsCheck 13 12 5891 node5891 = true := by
  cega

/-- The stored value of the node `5892`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5892 : ℕ :=
  consChunk 288 0x80000000000000000006f7708000000000000000000e2aa67fffffffffffffffffd08dbe <|
  consChunk 288 0x800000000000000000049d6d7ffffffffffffffffff9d0b37ffffffffffffffffff97eae <|
  consChunk 288 0x7ffffffffffffffffffcd515800000000000000000028ba67ffffffffffffffffffbe77a <|
  consChunk 288 0x8000000000000000000195ae7ffffffffffffffffffde0848000000000000000000334ed <|
  consChunk 288 0x7ffffffffffffffffffe65387fffffffffffffffffff91e980000000000000000001f554 <|
  consChunk 288 0x7fffffffffffffffffff0414800000000000000000012e657fffffffffffffffffff83fa <|
  consChunk 288 0x8000000000000000000055a08000000000000000000120b77fffffffffffffffffffc5bb <|
  consChunk 288 0x7fffffffffffffffffff913e8000000000000000000067187fffffffffffffffffff3c81 <|
  consChunk 288 0x8000000000001303d1a6581e8000000000038868f1fa7b537fffffffffffffffffffa081 <|
  consChunk 288 0x80000000000000258ba06167800000000000005a4ae0021080000000000001204347a201 <|
  consChunk 288 0x80000000000000504583926e80000000000000005763334c800000000000000b71dbc207 <|
  consChunk 288 0x80000000000000018a2bc83b8000000000000002751cef7d80000000000000077efb3d65 <|
  consChunk 288 0x800000000000000000e40f7880000000000000003ad6645780000000000000002e65b7ef <|
  consChunk 288 0x80000000000000000f6b8579800000000000000010f1d36b80000000000000002444e964 <|
  consChunk 288 0x800000000000000004a1cf2b800000000000000031700a738000000000000000068e7e8c <|
  consChunk 288 0x80000000000000000e5e2f808000000000000000077fb74480000000000000003ff987d7 <|
  consChunk 288 0x800000000000000000019b0e80000000000000000996198080000000000000001127001c <|
  0x8000000000003475b40f7e9f800000000000056557d6be37800000000000000001e6d177

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5892` pass. -/
theorem node5892_first : firstCheck 5892 node5892 = true := by
  cega

/-- The fields `13` to `24` of the node `5892` pass. -/
theorem node5892_second : fieldsCheck 13 12 5892 node5892 = true := by
  cega

/-- The stored value of the node `5893`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5893 : ℕ :=
  consChunk 288 0x80000000000000000005a9e88000000000000000000c7cf47fffffffffffffffffd377e1 <|
  consChunk 288 0x800000000000000000039ef67ffffffffffffffffffaebc17ffffffffffffffffffaafaa <|
  consChunk 288 0x7ffffffffffffffffffda1ba800000000000000000022fdd7ffffffffffffffffffcc870 <|
  consChunk 288 0x80000000000000000001387b7ffffffffffffffffffe7005800000000000000000027c6f <|
  consChunk 288 0x7ffffffffffffffffffece8e7fffffffffffffffffff931c80000000000000000001790b <|
  consChunk 288 0x7fffffffffffffffffff512380000000000000000000f1027fffffffffffffffffffb187 <|
  consChunk 288 0x800000000000000000002e8680000000000000000000d8657fffffffffffffffffffc541 <|
  consChunk 288 0x7fffffffffffffffffffa5b7800000000000000000003f2f7fffffffffffffffffff6594 <|
  consChunk 288 0x80000000000012b6f918b31d8000000000037a609b37c0f57fffffffffffffffffffc1c9 <|
  consChunk 288 0x8000000000000024e18a390e8000000000000058971e19ec800000000000011bc68913d9 <|
  consChunk 288 0x800000000000004f0bbd608a80000000000000003cbe6068800000000000000b1a92f26c <|
  consChunk 288 0x8000000000000001789cebd480000000000000025f65f9d8800000000000000746dacd35 <|
  consChunk 288 0x800000000000000000beae3c800000000000000033b471fd80000000000000002a73bedf <|
  consChunk 288 0x80000000000000000d613d1780000000000000000fc3daae80000000000000001e4317d3 <|
  consChunk 288 0x8000000000000000022da1a48000000000000000307fdafe80000000000000000407739f <|
  consChunk 288 0x80000000000000000da57f708000000000000000065dc28380000000000000003e2ae528 <|
  consChunk 288 0x8000000000000000000188708000000000000000091864f78000000000000000105c04c7 <|
  0x800000000000343f4d64185b800000000000055a17d5757e800000000000000001dfb8af

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5893` pass. -/
theorem node5893_first : firstCheck 5893 node5893 = true := by
  cega

/-- The fields `13` to `24` of the node `5893` pass. -/
theorem node5893_second : fieldsCheck 13 12 5893 node5893 = true := by
  cega

/-- The stored value of the node `5894`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5894 : ℕ :=
  consChunk 288 0x8000000000000000000403758000000000000000000a77d87fffffffffffffffffd6a72a <|
  consChunk 288 0x8000000000000000000259b97ffffffffffffffffffc51087ffffffffffffffffffc30b7 <|
  consChunk 288 0x7ffffffffffffffffffea97d80000000000000000001be467ffffffffffffffffffde83d <|
  consChunk 288 0x80000000000000000000c0fd7fffffffffffffffffff29ba800000000000000000018fcd <|
  consChunk 288 0x7fffffffffffffffffff56b07fffffffffffffffffff92b380000000000000000000d89f <|
  consChunk 288 0x7fffffffffffffffffffb59480000000000000000000a2de7fffffffffffffffffffed3a <|
  consChunk 288 0x7ffffffffffffffffffffae3800000000000000000007af67fffffffffffffffffffc387 <|
  consChunk 288 0x7fffffffffffffffffffbf9b800000000000000000000aa57fffffffffffffffffff99fe <|
  consChunk 288 0x800000000000126a7ccbc6b58000000000036c72141fdd907fffffffffffffffffffed68 <|
  consChunk 288 0x80000000000000244e4f93308000000000000056f2d9f84c80000000000001177f78e7fd <|
  consChunk 288 0x800000000000004dd7bfa0ad80000000000000002bb9d847800000000000000acecbaceb <|
  consChunk 288 0x80000000000000016a239fff8000000000000002507287338000000000000007153eed22 <|
  consChunk 288 0x800000000000000000b0414180000000000000002f3e762e800000000000000027fa9780 <|
  consChunk 288 0x80000000000000000c3b889380000000000000000ec09ec480000000000000001a09e633 <|
  consChunk 288 0x800000000000000000a3167980000000000000002fb1809180000000000000000258987d <|
  consChunk 288 0x80000000000000000d1f0eb7800000000000000005c5b99280000000000000003c6f5c5a <|
  consChunk 288 0x800000000000000000017689800000000000000008bbf2ad80000000000000000fd03487 <|
  0x8000000000003409c4f21525800000000000054f111274db800000000000000001d89a5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5894` pass. -/
theorem node5894_first : firstCheck 5894 node5894 = true := by
  cega

/-- The fields `13` to `24` of the node `5894` pass. -/
theorem node5894_second : fieldsCheck 13 12 5894 node5894 = true := by
  cega

/-- The stored value of the node `5895`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5895 : ℕ :=
  consChunk 288 0x8000000000000000000259c88000000000000000000872867fffffffffffffffffd9ca6c <|
  consChunk 288 0x8000000000000000000111887ffffffffffffffffffdb8ee7ffffffffffffffffffdb4ad <|
  consChunk 288 0x7fffffffffffffffffffb3e3800000000000000000014c227fffffffffffffffffff0abe <|
  consChunk 288 0x8000000000000000000048727fffffffffffffffffffe57080000000000000000000a0dc <|
  consChunk 288 0x7fffffffffffffffffffe0457fffffffffffffffffff91fe800000000000000000003679 <|
  consChunk 288 0x800000000000000000001b3580000000000000000000541280000000000000000000299f <|
  consChunk 288 0x7fffffffffffffffffffc693800000000000000000001c857fffffffffffffffffffc19f <|
  consChunk 288 0x7fffffffffffffffffffd9b27fffffffffffffffffffd56f7fffffffffffffffffffcee1 <|
  consChunk 288 0x800000000000121eb93c18158000000000035e9a86b84798800000000000000000001994 <|
  consChunk 288 0x8000000000000023df27fcdb80000000000000557c86712d800000000000011378acac17 <|
  consChunk 288 0x800000000000004ca876c223800000000000000030cfc061800000000000000aa121a565 <|
  consChunk 288 0x8000000000000001645fcc4a80000000000000024f458ab78000000000000006f65032bf <|
  consChunk 288 0x800000000000000000c2bba8800000000000000030f4ab49800000000000000028d34288 <|
  consChunk 288 0x80000000000000000cde016c80000000000000000e6f747080000000000000001a692d82 <|
  consChunk 288 0x80000000000000000147012a80000000000000002f112e98800000000000000002eba553 <|
  consChunk 288 0x80000000000000000d2474378000000000000000062d141980000000000000003b384f0f <|
  consChunk 288 0x800000000000000000016554800000000000000008bd649280000000000000000fb3fc57 <|
  0x80000000000033d45bf831ae80000000000005441c5e8e6a800000000000000001d184a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5895` pass. -/
theorem node5895_first : firstCheck 5895 node5895 = true := by
  cega

/-- The fields `13` to `24` of the node `5895` pass. -/
theorem node5895_second : fieldsCheck 13 12 5895 node5895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
