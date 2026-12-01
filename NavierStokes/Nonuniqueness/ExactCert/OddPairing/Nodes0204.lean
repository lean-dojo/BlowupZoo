/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0192
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1632` to `1639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1632` to `1639`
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

* `node1632` to `node1639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1632_first`, `_second` to `node1639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1632 : ℕ :=
  consChunk 288 0x800000000000000007e6b23c80000000000000002b61e54e7fffffffffffffffd95b7c39 <|
  consChunk 288 0x80000000000000000671d07b7ffffffffffffffff73575b67ffffffffffffffff3e53c18 <|
  consChunk 288 0x7ffffffffffffffffc4763ac800000000000000003786b9d7ffffffffffffffffaee82a7 <|
  consChunk 288 0x800000000000000001c6b7887ffffffffffffffffe1993a78000000000000000039097a2 <|
  consChunk 288 0x7ffffffffffffffffe8bbf987ffffffffffffffffea0cd9d800000000000000001c3b515 <|
  consChunk 288 0x7fffffffffffffffff905ae98000000000000000019f4d8c7ffffffffffffffffffdc8a6 <|
  consChunk 288 0x7fffffffffffffffffcc6b3d800000000000000000fa962c7fffffffffffffffff29e90a <|
  consChunk 288 0x7fffffffffffffffff4792037fffffffffffffffffc9f3fd7ffffffffffffffffef8cd38 <|
  consChunk 288 0x800000000000000020944daa80000000000000001ed1e7f77ffffffffffffffffff8730f <|
  consChunk 288 0x800000000000000010fa0d1980000000000000001527468e80000000000000001d1d7e42 <|
  consChunk 288 0x800000000000000001043c9280000000000000000a75840080000000000000000db215a8 <|
  consChunk 288 0x8000000000000000035d4c0d8000000000000000051aeee8800000000000000006c8dba0 <|
  consChunk 288 0x8000000000000000001b68048000000000000000024918e28000000000000000011de877 <|
  consChunk 288 0x800000000000000000d66fbf800000000000000000186527800000000000000001bf787e <|
  consChunk 288 0x800000000000000000ec5c5680000000000000000025f66a8000000000000000009b1bfd <|
  consChunk 288 0x8000000000000000001dda2a8000000000000000008855ae8000000000000000000d1935 <|
  consChunk 288 0x8000000000000000047ce38680000000000000000008d65d80000000000000000050823b <|
  0x80000000000001ff271078bb80000000000000a3e21ee17d8000000000000001a56b011a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1632` pass. -/
theorem node1632_first : firstCheck 1632 node1632 = true := by
  cega

/-- The fields `13` to `24` of the node `1632` pass. -/
theorem node1632_second : fieldsCheck 13 12 1632 node1632 = true := by
  cega

/-- The stored value of the node `1633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1633 : ℕ :=
  consChunk 288 0x800000000000000007ec51a980000000000000002ac6cda07fffffffffffffffd9e3db60 <|
  consChunk 288 0x8000000000000000067574817ffffffffffffffff73aa8cd7ffffffffffffffff3f6d532 <|
  consChunk 288 0x7ffffffffffffffffc3ce36380000000000000000372f4837ffffffffffffffffae84d08 <|
  consChunk 288 0x800000000000000001cae18f7ffffffffffffffffe0ea584800000000000000003989c03 <|
  consChunk 288 0x7ffffffffffffffffe84146e7ffffffffffffffffea7b599800000000000000001cc6f72 <|
  consChunk 288 0x7fffffffffffffffff87898c8000000000000000019fbe1f7ffffffffffffffffff74758 <|
  consChunk 288 0x7fffffffffffffffffd31db6800000000000000000ffeb9f7fffffffffffffffff2e43f3 <|
  consChunk 288 0x7fffffffffffffffff48555a7fffffffffffffffffd0bda07ffffffffffffffffef83312 <|
  consChunk 288 0x80000000000000005b2031fc80000000000000005464c6747ffffffffffffffffff3d04c <|
  consChunk 288 0x80000000000000003064851980000000000000003ca78a4c8000000000000000523e8168 <|
  consChunk 288 0x8000000000000000034c0dfd80000000000000001d58068e800000000000000027a136ea <|
  consChunk 288 0x80000000000000000a55d87b8000000000000000105040f3800000000000000016144864 <|
  consChunk 288 0x800000000000000000416e638000000000000000072f2e0d800000000000000003c07dff <|
  consChunk 288 0x8000000000000000026d1c948000000000000000008bf3708000000000000000056fe86d <|
  consChunk 288 0x800000000000000002b06c648000000000000000005a403d800000000000000002453576 <|
  consChunk 288 0x8000000000000000007769c48000000000000000017994f9800000000000000000601a0b <|
  consChunk 288 0x80000000000000000468736780000000000000000043fdc6800000000000000000c7ce98 <|
  0x80000000000001fe26b5057780000000000000a26feaedb08000000000000001a5610064

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1633` pass. -/
theorem node1633_first : firstCheck 1633 node1633 = true := by
  cega

/-- The fields `13` to `24` of the node `1633` pass. -/
theorem node1633_second : fieldsCheck 13 12 1633 node1633 = true := by
  cega

/-- The stored value of the node `1634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1634 : ℕ :=
  consChunk 288 0x800000000000000007e864be80000000000000002a249b677fffffffffffffffda731448 <|
  consChunk 288 0x800000000000000006718cb37ffffffffffffffff747aebf7ffffffffffffffff410a482 <|
  consChunk 288 0x7ffffffffffffffffc38cf068000000000000000036b3c987ffffffffffffffffae8d4fc <|
  consChunk 288 0x800000000000000001cc2cdd7ffffffffffffffffe0858678000000000000000039afeb9 <|
  consChunk 288 0x7ffffffffffffffffe7fc8227ffffffffffffffffeae5a46800000000000000001d13901 <|
  consChunk 288 0x7fffffffffffffffff81520e8000000000000000019e65677ffffffffffffffffff261e8 <|
  consChunk 288 0x7fffffffffffffffffd860f380000000000000000102f3257fffffffffffffffff326c0e <|
  consChunk 288 0x7fffffffffffffffff49a6427fffffffffffffffffd616c47ffffffffffffffffef8ce2c <|
  consChunk 288 0x8000000000000000928ab7a2800000000000000085c2a1167ffffffffffffffffff05710 <|
  consChunk 288 0x800000000000000051a07ead800000000000000064ca899b800000000000000085e8fa7a <|
  consChunk 288 0x800000000000000005fd5b308000000000000000332407c4800000000000000044529df0 <|
  consChunk 288 0x80000000000000001358f7d280000000000000001e6b0372800000000000000028a54fce <|
  consChunk 288 0x80000000000000000055e37080000000000000000dafcbf48000000000000000073f707e <|
  consChunk 288 0x8000000000000000041b516d800000000000000001645d3280000000000000000a39f5b7 <|
  consChunk 288 0x800000000000000004f3fb2780000000000000000075428b800000000000000004c9de1b <|
  consChunk 288 0x80000000000000000121627f80000000000000000259960c800000000000000001050311 <|
  consChunk 288 0x800000000000000004545698800000000000000000b5c4bd8000000000000000011b25f0 <|
  0x80000000000002090a8638d080000000000000a0f02f09428000000000000001a581ff7e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1634` pass. -/
theorem node1634_first : firstCheck 1634 node1634 = true := by
  cega

/-- The fields `13` to `24` of the node `1634` pass. -/
theorem node1634_second : fieldsCheck 13 12 1634 node1634 = true := by
  cega

/-- The stored value of the node `1635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1635 : ℕ :=
  consChunk 288 0x800000000000000007d4483e8000000000000000297478c07fffffffffffffffdb0f8013 <|
  consChunk 288 0x80000000000000000660d6937ffffffffffffffff762163e7ffffffffffffffff438aa35 <|
  consChunk 288 0x7ffffffffffffffffc3f863e8000000000000000035f9c177ffffffffffffffffaf4c52c <|
  consChunk 288 0x800000000000000001c8a6be7ffffffffffffffffe09ca0380000000000000000393e1dd <|
  consChunk 288 0x7ffffffffffffffffe8121127ffffffffffffffffeb4a18f800000000000000001cf660b <|
  consChunk 288 0x7fffffffffffffffff7f6c6d8000000000000000019a03d87ffffffffffffffffff021d6 <|
  consChunk 288 0x7fffffffffffffffffdb4a74800000000000000001021d977fffffffffffffffff364bb8 <|
  consChunk 288 0x7fffffffffffffffff4bec0e7fffffffffffffffffd912e57ffffffffffffffffefb768d <|
  consChunk 288 0x800000000000000099480d0e80000000000000008a5bf0a67fffffffffffffffffeec99f <|
  consChunk 288 0x8000000000000000595da5f980000000000000006c917bb780000000000000008da5c772 <|
  consChunk 288 0x800000000000000006e0569e800000000000000039f0fb7480000000000000004c309179 <|
  consChunk 288 0x800000000000000016fd6d2e800000000000000023d05f0d80000000000000002f334c02 <|
  consChunk 288 0x8000000000000000004812be80000000000000001071d0cf800000000000000008ba3140 <|
  consChunk 288 0x8000000000000000047f6378800000000000000001ef438380000000000000000c2d45aa <|
  consChunk 288 0x800000000000000005daa8d380000000000000000060eaa480000000000000000616480f <|
  consChunk 288 0x8000000000000000018fe0fe8000000000000000027045e880000000000000000173dcf2 <|
  consChunk 288 0x800000000000000004408be68000000000000000010045d1800000000000000001063ac5 <|
  0x8000000000000226513aef2a800000000000009f661ca0788000000000000001a5c60185

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1635` pass. -/
theorem node1635_first : firstCheck 1635 node1635 = true := by
  cega

/-- The fields `13` to `24` of the node `1635` pass. -/
theorem node1635_second : fieldsCheck 13 12 1635 node1635 = true := by
  cega

/-- The stored value of the node `1636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1636 : ℕ :=
  consChunk 288 0x800000000000000007ad17b8800000000000000028b35f997fffffffffffffffdbbbe62f <|
  consChunk 288 0x8000000000000000064106f87ffffffffffffffff78c4c117ffffffffffffffff471874b <|
  consChunk 288 0x7ffffffffffffffffc52ef9c8000000000000000034f59377ffffffffffffffffb0e26a0 <|
  consChunk 288 0x800000000000000001bf77787ffffffffffffffffe1455028000000000000000038195ca <|
  consChunk 288 0x7ffffffffffffffffe891c917ffffffffffffffffeba809d800000000000000001c5cc7e <|
  consChunk 288 0x7fffffffffffffffff8297a7800000000000000001920e3c7ffffffffffffffffff0f935 <|
  consChunk 288 0x7fffffffffffffffffdb7561800000000000000000fcbcf37fffffffffffffffff39da0f <|
  consChunk 288 0x7fffffffffffffffff4f545a7fffffffffffffffffd94bdc7fffffffffffffffff008a94 <|
  consChunk 288 0x8000000000000000699ed76480000000000000005e40168d7fffffffffffffffffef7c2a <|
  consChunk 288 0x8000000000000000411b251d80000000000000004d7275a8800000000000000062ebb759 <|
  consChunk 288 0x80000000000000000538a1ee80000000000000002c0b4ab4800000000000000038a370b9 <|
  consChunk 288 0x8000000000000000123a0ea780000000000000001c0261da8000000000000000244b5d37 <|
  consChunk 288 0x8000000000000000002360a280000000000000000d294b78800000000000000006f5fcfb <|
  consChunk 288 0x8000000000000000034561c5800000000000000001b9b7b9800000000000000009a9dcbd <|
  consChunk 288 0x800000000000000004a3d8b58000000000000000002def6f80000000000000000516a5df <|
  consChunk 288 0x80000000000000000167597d800000000000000001aa3d3180000000000000000150ffa8 <|
  consChunk 288 0x8000000000000000042d1226800000000000000000e5e92b80000000000000000099e962 <|
  0x80000000000002195b34ca79800000000000009dde7758158000000000000001a60bc21f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1636` pass. -/
theorem node1636_first : firstCheck 1636 node1636 = true := by
  cega

/-- The fields `13` to `24` of the node `1636` pass. -/
theorem node1636_second : fieldsCheck 13 12 1636 node1636 = true := by
  cega

/-- The stored value of the node `1637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1637 : ℕ :=
  consChunk 288 0x800000000000000007743c7a800000000000000027e2ad8f7fffffffffffffffdc76f4a9 <|
  consChunk 288 0x800000000000000006133b6f7ffffffffffffffff7c523657ffffffffffffffff4b9fbd1 <|
  consChunk 288 0x7ffffffffffffffffc721aab8000000000000000033acbfa7ffffffffffffffffb33fc1d <|
  consChunk 288 0x800000000000000001b10be67ffffffffffffffffe274e0d80000000000000000364ec81 <|
  consChunk 288 0x7ffffffffffffffffe973dee7ffffffffffffffffebffdfe800000000000000001b4fd85 <|
  consChunk 288 0x7fffffffffffffffff8a74cb80000000000000000186c88d7ffffffffffffffffff4acab <|
  consChunk 288 0x7fffffffffffffffffd91605800000000000000000f325fa7fffffffffffffffff3d1cb3 <|
  consChunk 288 0x7fffffffffffffffff53ca337fffffffffffffffffd6f59d7fffffffffffffffff07dcbc <|
  consChunk 288 0x80000000000000002a6ed06680000000000000002569f81f7ffffffffffffffffff2448b <|
  consChunk 288 0x80000000000000001c8d625e800000000000000020c6b86f800000000000000028903e9e <|
  consChunk 288 0x800000000000000002610470800000000000000014ae1a2580000000000000001988c411 <|
  consChunk 288 0x800000000000000008e8a50580000000000000000d57127b800000000000000010d1cf87 <|
  consChunk 288 0x80000000000000000005eacb8000000000000000067db2338000000000000000036206dc <|
  consChunk 288 0x8000000000000000016cb823800000000000000000ef120e800000000000000004b82f54 <|
  consChunk 288 0x8000000000000000024a199a80000000000000000006140680000000000000000299f85f <|
  consChunk 288 0x800000000000000000c82816800000000000000000a8fbd7800000000000000000b8afa0 <|
  consChunk 288 0x80000000000000000419e82f8000000000000000007c34508000000000000000002e747c <|
  0x80000000000001ef4750313e800000000000009c78aa44878000000000000001a5fe7154

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1637` pass. -/
theorem node1637_first : firstCheck 1637 node1637 = true := by
  cega

/-- The fields `13` to `24` of the node `1637` pass. -/
theorem node1637_second : fieldsCheck 13 12 1637 node1637 = true := by
  cega

/-- The stored value of the node `1638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1638 : ℕ :=
  consChunk 288 0x8000000000000000072f0b4180000000000000002707c1c57fffffffffffffffdd3b9e35 <|
  consChunk 288 0x800000000000000005dbac787ffffffffffffffff80827cd7ffffffffffffffff50d3e84 <|
  consChunk 288 0x7ffffffffffffffffc99812380000000000000000323460e7ffffffffffffffffb628714 <|
  consChunk 288 0x8000000000000000019ef8037ffffffffffffffffe40324080000000000000000341008b <|
  consChunk 288 0x7ffffffffffffffffea9b04d7ffffffffffffffffec52ffe8000000000000000019f1e1e <|
  consChunk 288 0x7fffffffffffffffff95a0a98000000000000000017933747ffffffffffffffffffa635e <|
  consChunk 288 0x7fffffffffffffffffd4ebc3800000000000000000e699327fffffffffffffffff40264e <|
  consChunk 288 0x7fffffffffffffffff58fbe17fffffffffffffffffd2d03e7fffffffffffffffff10c004 <|
  consChunk 288 0x80000000000000000f4ddd0580000000000000000e3cc1ca7ffffffffffffffffff685a9 <|
  consChunk 288 0x80000000000000000977743e80000000000000000b00b14f80000000000000000e353043 <|
  consChunk 288 0x800000000000000000ae7f64800000000000000006d116f78000000000000000083293fd <|
  consChunk 288 0x8000000000000000029e3d58800000000000000003c634e4800000000000000004b5840b <|
  consChunk 288 0x80000000000000000007d046800000000000000001dd1e56800000000000000000ea3984 <|
  consChunk 288 0x80000000000000000076c08c800000000000000000354af88000000000000000015ea31d <|
  consChunk 288 0x800000000000000000b605dc80000000000000000009e551800000000000000000a83519 <|
  consChunk 288 0x80000000000000000034099a8000000000000000003e735e80000000000000000027d495 <|
  consChunk 288 0x800000000000000004070cdd8000000000000000001a0a458000000000000000001b306f <|
  0x80000000000001f07455fded800000000000009b239c53ee8000000000000001a5ca484d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1638` pass. -/
theorem node1638_first : firstCheck 1638 node1638 = true := by
  cega

/-- The fields `13` to `24` of the node `1638` pass. -/
theorem node1638_second : fieldsCheck 13 12 1638 node1638 = true := by
  cega

/-- The stored value of the node `1639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1639 : ℕ :=
  consChunk 288 0x800000000000000006e58a4e8000000000000000262abe4d7fffffffffffffffde02457d <|
  consChunk 288 0x800000000000000005a0b4f77ffffffffffffffff84ea3c57ffffffffffffffff564170c <|
  consChunk 288 0x7ffffffffffffffffcc3d6618000000000000000030ac5017ffffffffffffffffb94241b <|
  consChunk 288 0x8000000000000000018b9a127ffffffffffffffffe5b3aed8000000000000000031a7e45 <|
  consChunk 288 0x7ffffffffffffffffebdb2687ffffffffffffffffeca379b8000000000000000018768e5 <|
  consChunk 288 0x7fffffffffffffffffa205698000000000000000016ad14080000000000000000000d8be <|
  consChunk 288 0x7fffffffffffffffffd0152a800000000000000000d8f9357fffffffffffffffff431261 <|
  consChunk 288 0x7fffffffffffffffff5e6db27fffffffffffffffffcdfbde7fffffffffffffffff1a2fbd <|
  consChunk 288 0x80000000000000002e2bad1880000000000000002b6db3747ffffffffffffffffffb5387 <|
  consChunk 288 0x8000000000000000173c573880000000000000001dbd35888000000000000000292af9b2 <|
  consChunk 288 0x80000000000000000185043f80000000000000000d98119f8000000000000000129d75f9 <|
  consChunk 288 0x80000000000000000470cd7e800000000000000007134276800000000000000009d59010 <|
  consChunk 288 0x800000000000000000276a2a80000000000000000306424380000000000000000190471f <|
  consChunk 288 0x8000000000000000012a4da780000000000000000024449f8000000000000000025315aa <|
  consChunk 288 0x8000000000000000012d2aae800000000000000000360f15800000000000000000d69033 <|
  consChunk 288 0x800000000000000000235f7f800000000000000000c0a79980000000000000000015098d <|
  consChunk 288 0x800000000000000003f47f108000000000000000001006ea8000000000000000006ef83b <|
  0x80000000000001f1b28b8d8f8000000000000099cc151f818000000000000001a5a2f4e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1639` pass. -/
theorem node1639_first : firstCheck 1639 node1639 = true := by
  cega

/-- The fields `13` to `24` of the node `1639` pass. -/
theorem node1639_second : fieldsCheck 13 12 1639 node1639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
