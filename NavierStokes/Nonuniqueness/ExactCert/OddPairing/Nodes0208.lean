/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0196
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1664` to `1671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1664` to `1671`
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

* `node1664` to `node1671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1664_first`, `_second` to `node1671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1664 : ℕ :=
  consChunk 288 0x8000000000000000048413c38000000000000000182278157fffffffffffffffea7f57c5 <|
  consChunk 288 0x800000000000000003aebb6d7ffffffffffffffffb038ad87ffffffffffffffff92c71e0 <|
  consChunk 288 0x7ffffffffffffffffdd8778b800000000000000001f472657ffffffffffffffffd170be8 <|
  consChunk 288 0x80000000000000000106982c7ffffffffffffffffee0c8528000000000000000020ef1b3 <|
  consChunk 288 0x7fffffffffffffffff24dd007fffffffffffffffff3e7fbd800000000000000001096e0c <|
  consChunk 288 0x7fffffffffffffffffb848a8800000000000000000ecc9ce7ffffffffffffffffff8cabf <|
  consChunk 288 0x7fffffffffffffffffe8c5fd80000000000000000093ce737fffffffffffffffff8a2734 <|
  consChunk 288 0x7fffffffffffffffff97b0557fffffffffffffffffe79c937fffffffffffffffff69ae94 <|
  consChunk 288 0x80000000000000001ab446318000000000000000179cc7717ffffffffffffffffff77cd7 <|
  consChunk 288 0x8000000000000000127beb80800000000000000014eb6422800000000000000019ac5549 <|
  consChunk 288 0x80000000000000000189322280000000000000000dc085eb800000000000000010a6a90e <|
  consChunk 288 0x800000000000000005ee794d800000000000000008c22ee480000000000000000ae8fd9e <|
  consChunk 288 0x80000000000000000002a4a18000000000000000045329688000000000000000023a49a1 <|
  consChunk 288 0x800000000000000000eada84800000000000000000a084e78000000000000000032303c7 <|
  consChunk 288 0x8000000000000000018a0eba8000000000000000000209e2800000000000000001bb89a3 <|
  consChunk 288 0x800000000000000000897ba18000000000000000006a13d08000000000000000007c25f8 <|
  consChunk 288 0x8000000000000000027b1f5b80000000000000000052e2588000000000000000001b4ac0 <|
  0x80000000000001ea4e97790a8000000000000079ec4cd14f8000000000000001a585b02d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1664` pass. -/
theorem node1664_first : firstCheck 1664 node1664 = true := by
  cega

/-- The fields `13` to `24` of the node `1664` pass. -/
theorem node1664_second : fieldsCheck 13 12 1664 node1664 = true := by
  cega

/-- The stored value of the node `1665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1665 : ℕ :=
  consChunk 288 0x80000000000000000450903d8000000000000000178efa597fffffffffffffffeb041731 <|
  consChunk 288 0x8000000000000000038571d57ffffffffffffffffb347be57ffffffffffffffff96840b2 <|
  consChunk 288 0x7ffffffffffffffffdf6725c800000000000000001e398a87ffffffffffffffffd39eb81 <|
  consChunk 288 0x800000000000000000f8e5bd7ffffffffffffffffef41c00800000000000000001f3be5a <|
  consChunk 288 0x7fffffffffffffffff3325fe7fffffffffffffffff41b66f800000000000000000f88580 <|
  consChunk 288 0x7fffffffffffffffffc14eb7800000000000000000e2bc797ffffffffffffffffffd9517 <|
  consChunk 288 0x7fffffffffffffffffe51b778000000000000000008a13227fffffffffffffffff8c017b <|
  consChunk 288 0x7fffffffffffffffff9b741e7fffffffffffffffffe3f2e67fffffffffffffffff7049a9 <|
  consChunk 288 0x800000000000000010e5215b8000000000000000102697697ffffffffffffffffffb0930 <|
  consChunk 288 0x8000000000000000091d001180000000000000000b2b7bda80000000000000000f349ae9 <|
  consChunk 288 0x8000000000000000009501ab800000000000000005f12fe38000000000000000077ceee5 <|
  consChunk 288 0x800000000000000001ff63c3800000000000000002f0b410800000000000000003d69876 <|
  consChunk 288 0x8000000000000000000dd57e8000000000000000015ff485800000000000000000a9ce5d <|
  consChunk 288 0x80000000000000000072bb498000000000000000001641c88000000000000000010975c8 <|
  consChunk 288 0x8000000000000000008e024280000000000000000012844280000000000000000065b98a <|
  consChunk 288 0x8000000000000000001a4ac68000000000000000004661948000000000000000000e9e7d <|
  consChunk 288 0x8000000000000000026f0def8000000000000000000986a180000000000000000027991e <|
  0x80000000000001eba695bb0b8000000000000078d75732158000000000000001a53f2baa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1665` pass. -/
theorem node1665_first : firstCheck 1665 node1665 = true := by
  cega

/-- The fields `13` to `24` of the node `1665` pass. -/
theorem node1665_second : fieldsCheck 13 12 1665 node1665 = true := by
  cega

/-- The stored value of the node `1666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1666 : ℕ :=
  consChunk 288 0x8000000000000000041c2a82800000000000000016fc1fb77fffffffffffffffeb8842dd <|
  consChunk 288 0x8000000000000000035b75f17ffffffffffffffffb66128b7ffffffffffffffff9a4a897 <|
  consChunk 288 0x7ffffffffffffffffe151181800000000000000001d295f17ffffffffffffffffd5d716c <|
  consChunk 288 0x800000000000000000eaed927fffffffffffffffff07edf3800000000000000001d7f9d3 <|
  consChunk 288 0x7fffffffffffffffff41cad57fffffffffffffffff44d8c3800000000000000000e73063 <|
  consChunk 288 0x7fffffffffffffffffcaa149800000000000000000d8863a800000000000000000028e3d <|
  consChunk 288 0x7fffffffffffffffffe144e28000000000000000008017d67fffffffffffffffff8dceb2 <|
  consChunk 288 0x7fffffffffffffffff9f43e77fffffffffffffffffe01bca7fffffffffffffffff7701bb <|
  consChunk 288 0x80000000000000003eda03fa80000000000000003aa7b5307ffffffffffffffffffeb90f <|
  consChunk 288 0x800000000000000020500eb68000000000000000292152be800000000000000038613da7 <|
  consChunk 288 0x800000000000000002354642800000000000000013154b0a80000000000000001a2abc17 <|
  consChunk 288 0x800000000000000006881db580000000000000000a73b48580000000000000000e721e64 <|
  consChunk 288 0x8000000000000000003154268000000000000000048147758000000000000000025e83c1 <|
  consChunk 288 0x800000000000000001a043e38000000000000000004b554c8000000000000000036f2822 <|
  consChunk 288 0x800000000000000001b358ac80000000000000000043a61c8000000000000000015d051b <|
  consChunk 288 0x80000000000000000040dfa4800000000000000001051e4b80000000000000000031b8dc <|
  consChunk 288 0x80000000000000000263307180000000000000000024829d8000000000000000008f0670 <|
  0x80000000000001ed0900aa0d8000000000000077bec53f7b8000000000000001a50babef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1666` pass. -/
theorem node1666_first : firstCheck 1666 node1666 = true := by
  cega

/-- The fields `13` to `24` of the node `1666` pass. -/
theorem node1666_second : fieldsCheck 13 12 1666 node1666 = true := by
  cega

/-- The stored value of the node `1667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1667 : ℕ :=
  consChunk 288 0x800000000000000003edbad580000000000000001670de707fffffffffffffffec055b91 <|
  consChunk 288 0x8000000000000000033633a07ffffffffffffffffb92956d7ffffffffffffffff9db7ea1 <|
  consChunk 288 0x7ffffffffffffffffe2fd0f1800000000000000001c31d987ffffffffffffffffd7cce47 <|
  consChunk 288 0x800000000000000000deb3987fffffffffffffffff19067e800000000000000001bfa0ba <|
  consChunk 288 0x7fffffffffffffffff4e72617fffffffffffffffff480274800000000000000000d82fd9 <|
  consChunk 288 0x7fffffffffffffffffd27997800000000000000000cf708180000000000000000006a29a <|
  consChunk 288 0x7fffffffffffffffffde359c80000000000000000077783f7fffffffffffffffff8fa5cd <|
  consChunk 288 0x7fffffffffffffffffa2b5a47fffffffffffffffffdd0c497fffffffffffffffff7cf84c <|
  consChunk 288 0x80000000000000007e7426e0800000000000000073dd957280000000000000000001c399 <|
  consChunk 288 0x800000000000000044baf57c800000000000000055e5aaa980000000000000007303d9ec <|
  consChunk 288 0x800000000000000005118b9780000000000000002a23454c800000000000000039153c1d <|
  consChunk 288 0x80000000000000000fb8c69080000000000000001903548d800000000000000021e96865 <|
  consChunk 288 0x8000000000000000004fe1be80000000000000000b15279c800000000000000005eb0fc4 <|
  consChunk 288 0x80000000000000000378596d80000000000000000112ce19800000000000000008507b87 <|
  consChunk 288 0x80000000000000000402a5fe8000000000000000006cefbf800000000000000003d16be1 <|
  consChunk 288 0x800000000000000000dbe384800000000000000002081024800000000000000000c7b447 <|
  consChunk 288 0x80000000000000000257861a8000000000000000008d3f95800000000000000000fbd335 <|
  0x80000000000001fd629ec1a780000000000000769f69c37a8000000000000001a4f6f030

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1667` pass. -/
theorem node1667_first : firstCheck 1667 node1667 = true := by
  cega

/-- The fields `13` to `24` of the node `1667` pass. -/
theorem node1667_second : fieldsCheck 13 12 1667 node1667 = true := by
  cega

/-- The stored value of the node `1668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1668 : ℕ :=
  consChunk 288 0x800000000000000003cac125800000000000000015f2d08b7fffffffffffffffec762a9c <|
  consChunk 288 0x8000000000000000031a06427ffffffffffffffffbb56ae67ffffffffffffffffa07ccdf <|
  consChunk 288 0x7ffffffffffffffffe431038800000000000000001b68dd57ffffffffffffffffd942455 <|
  consChunk 288 0x800000000000000000d5d5ac7fffffffffffffffff24d000800000000000000001ade76c <|
  consChunk 288 0x7fffffffffffffffff5739aa7fffffffffffffffff4b49b4800000000000000000cdbabb <|
  consChunk 288 0x7fffffffffffffffffd76a5e800000000000000000c883fb80000000000000000008f55e <|
  consChunk 288 0x7fffffffffffffffffdcb0b5800000000000000000717f4d7fffffffffffffffff919916 <|
  consChunk 288 0x7fffffffffffffffffa573de7fffffffffffffffffdb88ff7fffffffffffffffff817a7b <|
  consChunk 288 0x80000000000000009b29192880000000000000008c841fd6800000000000000000038782 <|
  consChunk 288 0x8000000000000000583a8b8180000000000000006c76becb80000000000000008ea890e8 <|
  consChunk 288 0x800000000000000006cd5698800000000000000037fe0fad80000000000000004aa45181 <|
  consChunk 288 0x800000000000000015f3475e80000000000000002291e0de80000000000000002e2506ae <|
  consChunk 288 0x80000000000000000050524480000000000000000fa7de7e8000000000000000085f556b <|
  consChunk 288 0x800000000000000004748433800000000000000001c76b2080000000000000000ba2131f <|
  consChunk 288 0x8000000000000000059163788000000000000000006c61d9800000000000000005ba5c9b <|
  consChunk 288 0x8000000000000000016a8ff0800000000000000002794ca48000000000000000015455c9 <|
  consChunk 288 0x8000000000000000024c0e22800000000000000000ed20da800000000000000001142551 <|
  0x8000000000000219b55f8e01800000000000007578b2b4168000000000000001a503d4eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1668` pass. -/
theorem node1668_first : firstCheck 1668 node1668 = true := by
  cega

/-- The fields `13` to `24` of the node `1668` pass. -/
theorem node1668_second : fieldsCheck 13 12 1668 node1668 = true := by
  cega

/-- The stored value of the node `1669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1669 : ℕ :=
  consChunk 288 0x800000000000000003b63a568000000000000000158502367fffffffffffffffecd7de1f <|
  consChunk 288 0x800000000000000003094c157ffffffffffffffffbcc12f37ffffffffffffffffa26e004 <|
  consChunk 288 0x7ffffffffffffffffe4cd762800000000000000001ada5607ffffffffffffffffda1596b <|
  consChunk 288 0x800000000000000000d133d57fffffffffffffffff29e32f800000000000000001a48c0a <|
  consChunk 288 0x7fffffffffffffffff5b1a4d7fffffffffffffffff4eba90800000000000000000c90566 <|
  consChunk 288 0x7fffffffffffffffffd8ad47800000000000000000c4506f800000000000000000090f48 <|
  consChunk 288 0x7fffffffffffffffffdd1fa08000000000000000006ee1067fffffffffffffffff93b25b <|
  consChunk 288 0x7fffffffffffffffffa74fe47fffffffffffffffffdbfc787fffffffffffffffff8426f4 <|
  consChunk 288 0x80000000000000007d49d6a3800000000000000070442f4880000000000000000003ad3c <|
  consChunk 288 0x80000000000000004abb168880000000000000005a37360780000000000000007480ef66 <|
  consChunk 288 0x800000000000000005fa59108000000000000000313a22fd8000000000000000405d9945 <|
  consChunk 288 0x80000000000000001414c77780000000000000001f3d67758000000000000000290cff6e <|
  consChunk 288 0x80000000000000000032397680000000000000000e73fc23800000000000000007b50979 <|
  consChunk 288 0x800000000000000003c4cc20800000000000000001d421ce80000000000000000aa74f9f <|
  consChunk 288 0x80000000000000000516da9c800000000000000000426806800000000000000005847ebe <|
  consChunk 288 0x800000000000000001772658800000000000000001fb69a4800000000000000001638d22 <|
  consChunk 288 0x80000000000000000240c7c6800000000000000000f50a26800000000000000000c3f416 <|
  0x800000000000021fa99a868380000000000000744e49c2818000000000000001a5260d62

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1669` pass. -/
theorem node1669_first : firstCheck 1669 node1669 = true := by
  cega

/-- The fields `13` to `24` of the node `1669` pass. -/
theorem node1669_second : fieldsCheck 13 12 1669 node1669 = true := by
  cega

/-- The stored value of the node `1670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1670 : ℕ :=
  consChunk 288 0x800000000000000003b006908000000000000000152753af7fffffffffffffffed2a9b1e <|
  consChunk 288 0x80000000000000000303ec637ffffffffffffffffbd6a7e57ffffffffffffffffa38d289 <|
  consChunk 288 0x7ffffffffffffffffe4d3c2b800000000000000001a85d0e7ffffffffffffffffda4831b <|
  consChunk 288 0x800000000000000000d0c34f7fffffffffffffffff284f35800000000000000001a37cda <|
  consChunk 288 0x7fffffffffffffffff5a1f237fffffffffffffffff52548c800000000000000000ca03cb <|
  consChunk 288 0x7fffffffffffffffffd64ab4800000000000000000c2cfd280000000000000000006f686 <|
  consChunk 288 0x7fffffffffffffffffdf7d158000000000000000006f96607fffffffffffffffff95f102 <|
  consChunk 288 0x7fffffffffffffffffa84b2b7fffffffffffffffffde61d27fffffffffffffffff850182 <|
  consChunk 288 0x80000000000000003d8912e8800000000000000036783c00800000000000000000023886 <|
  consChunk 288 0x8000000000000000277973d280000000000000002e470f5680000000000000003a316585 <|
  consChunk 288 0x80000000000000000346939380000000000000001b87d5bc800000000000000022d4539b <|
  consChunk 288 0x80000000000000000bb1fa7d800000000000000011cfef07800000000000000016dbf949 <|
  consChunk 288 0x8000000000000000000e440f8000000000000000087e89b48000000000000000047b2dbe <|
  consChunk 288 0x800000000000000001fb30ae8000000000000000012f14ee8000000000000000063419b5 <|
  consChunk 288 0x800000000000000002fb32cc800000000000000000117d528000000000000000035e67a2 <|
  consChunk 288 0x800000000000000000f81512800000000000000000f67e57800000000000000000e937eb <|
  consChunk 288 0x80000000000000000235b2438000000000000000009ea4208000000000000000004d842c <|
  0x80000000000001f1ecee4ebf800000000000007335729b4d8000000000000001a5106f84

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1670` pass. -/
theorem node1670_first : firstCheck 1670 node1670 = true := by
  cega

/-- The fields `13` to `24` of the node `1670` pass. -/
theorem node1670_second : fieldsCheck 13 12 1670 node1670 = true := by
  cega

/-- The stored value of the node `1671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1671 : ℕ :=
  consChunk 288 0x800000000000000003b4ff11800000000000000014d68e1a7fffffffffffffffed716863 <|
  consChunk 288 0x8000000000000000030768a97ffffffffffffffffbd7cc3f7ffffffffffffffffa4079a9 <|
  consChunk 288 0x7ffffffffffffffffe46535c800000000000000001a5ed097ffffffffffffffffd9fd77d <|
  consChunk 288 0x800000000000000000d3954d7fffffffffffffffff218f4d800000000000000001a8e4d9 <|
  consChunk 288 0x7fffffffffffffffff555cc37fffffffffffffffff560b0e800000000000000000cf7221 <|
  consChunk 288 0x7fffffffffffffffffd113fd800000000000000000c36a6c800000000000000000032afc <|
  consChunk 288 0x7fffffffffffffffffe3585780000000000000000072e2537fffffffffffffffff984a65 <|
  consChunk 288 0x7fffffffffffffffffa8961c7fffffffffffffffffe247f47fffffffffffffffff84705a <|
  consChunk 288 0x800000000000000010a7717a80000000000000000ef3e03b7fffffffffffffffffff85d8 <|
  consChunk 288 0x80000000000000000bbeac3380000000000000000d0e885f800000000000000010002f80 <|
  consChunk 288 0x800000000000000000ed2d31800000000000000008ff0b3e80000000000000000a95db0f <|
  consChunk 288 0x800000000000000003c7d7d8800000000000000005718034800000000000000006a2dcf6 <|
  consChunk 288 0x80000000000000000001f5c3800000000000000002be9efc8000000000000000015fcd7a <|
  consChunk 288 0x8000000000000000009353a98000000000000000006185cb800000000000000001fd5c87 <|
  consChunk 288 0x800000000000000001010ba080000000000000000001d99780000000000000000111bd2f <|
  consChunk 288 0x80000000000000000057a11280000000000000000042774d8000000000000000004afe18 <|
  consChunk 288 0x8000000000000000022accd980000000000000000031844f80000000000000000012e148 <|
  0x80000000000001f66b1ab4b3800000000000007237afacd88000000000000001a49e561a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1671` pass. -/
theorem node1671_first : firstCheck 1671 node1671 = true := by
  cega

/-- The fields `13` to `24` of the node `1671` pass. -/
theorem node1671_second : fieldsCheck 13 12 1671 node1671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
