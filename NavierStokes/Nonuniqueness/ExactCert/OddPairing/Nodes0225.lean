/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0213
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1800` to `1807` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1800` to `1807`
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

* `node1800` to `node1807`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1800_first`, `_second` to `node1807_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1800`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1800 : ℕ :=
  consChunk 288 0x800000000000000000247dcb800000000000000000f269157fffffffffffffffff28836a <|
  consChunk 288 0x8000000000000000001e66427fffffffffffffffffd46b937fffffffffffffffffc20a2a <|
  consChunk 288 0x7ffffffffffffffffff09a3480000000000000000011b9ab7fffffffffffffffffe884e5 <|
  consChunk 288 0x80000000000000000007a3b77ffffffffffffffffff909ac8000000000000000000f74c2 <|
  consChunk 288 0x7ffffffffffffffffffa8bad7ffffffffffffffffff7ed4580000000000000000006c0f6 <|
  consChunk 288 0x7fffffffffffffffffffc8a480000000000000000007b4b8800000000000000000015cd6 <|
  consChunk 288 0x7ffffffffffffffffffd950880000000000000000003b5767ffffffffffffffffffb0ace <|
  consChunk 288 0x7ffffffffffffffffffc5d977ffffffffffffffffffd9b467ffffffffffffffffffb39bc <|
  consChunk 288 0x80000000000000006263afe780000000000000005a98c5be80000000000000000000e557 <|
  consChunk 288 0x80000000000000003583a3b9800000000000000042e266948000000000000000598b7484 <|
  consChunk 288 0x800000000000000003f61dab800000000000000020d011b980000000000000002c756d9e <|
  consChunk 288 0x80000000000000000c426dce8000000000000000138485b880000000000000001a781bfc <|
  consChunk 288 0x8000000000000000003de83f800000000000000008a5a17a8000000000000000049f1f3c <|
  consChunk 288 0x800000000000000002b3d596800000000000000000d78e888000000000000000067c0ce0 <|
  consChunk 288 0x800000000000000003203b9d800000000000000000546639800000000000000002fc38c0 <|
  consChunk 288 0x800000000000000000ac34e680000000000000000194a57e8000000000000000009cc6d8 <|
  consChunk 288 0x8000000000000000001a13138000000000000000006f0e29800000000000000000c37699 <|
  0x80000000000001e09242171580000000000000198a37fdde800000000000000198d43f29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1800` pass. -/
theorem node1800_first : firstCheck 1800 node1800 = true := by
  cega

/-- The fields `13` to `24` of the node `1800` pass. -/
theorem node1800_second : fieldsCheck 13 12 1800 node1800 = true := by
  cega

/-- The stored value of the node `1801`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1801 : ℕ :=
  consChunk 288 0x8000000000000000001fc154800000000000000000e7894b7fffffffffffffffff3254ce <|
  consChunk 288 0x8000000000000000001a9c4e7fffffffffffffffffd8c2907fffffffffffffffffc72ab5 <|
  consChunk 288 0x7ffffffffffffffffff37806800000000000000000104a577fffffffffffffffffebc612 <|
  consChunk 288 0x80000000000000000006573c7ffffffffffffffffffaf4c48000000000000000000cdf0f <|
  consChunk 288 0x7ffffffffffffffffffbf51f7ffffffffffffffffff81bb58000000000000000000515f0 <|
  consChunk 288 0x80000000000000000000bcbe80000000000000000006caae80000000000000000001e4f2 <|
  consChunk 288 0x7ffffffffffffffffffd25ef80000000000000000002be387ffffffffffffffffffb245d <|
  consChunk 288 0x7ffffffffffffffffffcb2077ffffffffffffffffffd2b4c7ffffffffffffffffffbd4d8 <|
  consChunk 288 0x80000000000000009585bd42800000000000000087db87b28000000000000000000149bc <|
  consChunk 288 0x800000000000000053fdf4d0800000000000000067cad1188000000000000000891dfb8b <|
  consChunk 288 0x8000000000000000066d8eea800000000000000034b78b84800000000000000046bb6e68 <|
  consChunk 288 0x80000000000000001476d63f8000000000000000206377e780000000000000002b728357 <|
  consChunk 288 0x80000000000000000051546280000000000000000e90c939800000000000000007ce6b1f <|
  consChunk 288 0x8000000000000000043e86fa8000000000000000019b255180000000000000000ad89907 <|
  consChunk 288 0x8000000000000000052fd8bb8000000000000000006e2cc0800000000000000005458e21 <|
  consChunk 288 0x800000000000000001457737800000000000000002633e0c80000000000000000131b9cf <|
  consChunk 288 0x800000000000000000194ef7800000000000000000d5f4fa80000000000000000111530e <|
  0x80000000000002002453d215800000000000001931a1429b8000000000000001985b2c33

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1801` pass. -/
theorem node1801_first : firstCheck 1801 node1801 = true := by
  cega

/-- The fields `13` to `24` of the node `1801` pass. -/
theorem node1801_second : fieldsCheck 13 12 1801 node1801 = true := by
  cega

/-- The stored value of the node `1802`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1802 : ℕ :=
  consChunk 288 0x8000000000000000001deffb800000000000000000dfc9467fffffffffffffffff393c1f <|
  consChunk 288 0x8000000000000000001921d47fffffffffffffffffdaa6be7fffffffffffffffffc9a505 <|
  consChunk 288 0x7ffffffffffffffffff46b138000000000000000000f960a7fffffffffffffffffecfb73 <|
  consChunk 288 0x80000000000000000005e6307ffffffffffffffffffb83588000000000000000000bfab4 <|
  consChunk 288 0x7ffffffffffffffffffc601f7ffffffffffffffffff853f7800000000000000000049567 <|
  consChunk 288 0x80000000000000000000f11d800000000000000000066d2b80000000000000000001f90b <|
  consChunk 288 0x7ffffffffffffffffffd1cf18000000000000000000275327ffffffffffffffffffb465a <|
  consChunk 288 0x7ffffffffffffffffffcd8d17ffffffffffffffffffd22177ffffffffffffffffffc112d <|
  consChunk 288 0x80000000000000008f83ae548000000000000000814496278000000000000000000159cc <|
  consChunk 288 0x80000000000000005303e37680000000000000006572eab48000000000000000847ec3d5 <|
  consChunk 288 0x80000000000000000681c99d800000000000000035545b99800000000000000046b71ccc <|
  consChunk 288 0x80000000000000001545817980000000000000002168555780000000000000002c5c597d <|
  consChunk 288 0x80000000000000000043be6380000000000000000f3c45d480000000000000000827a1b3 <|
  consChunk 288 0x80000000000000000431492c800000000000000001d1045d80000000000000000b489197 <|
  consChunk 288 0x800000000000000005627bdb8000000000000000005ae497800000000000000005af0db9 <|
  consChunk 288 0x8000000000000000017166aa80000000000000000247c0508000000000000000015e1cde <|
  consChunk 288 0x800000000000000000188fc5800000000000000000f2e5c7800000000000000000f32924 <|
  0x8000000000000214ff04d6f28000000000000018d04b056c8000000000000001987f0b5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1802` pass. -/
theorem node1802_first : firstCheck 1802 node1802 = true := by
  cega

/-- The fields `13` to `24` of the node `1802` pass. -/
theorem node1802_second : fieldsCheck 13 12 1802 node1802 = true := by
  cega

/-- The stored value of the node `1803`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1803 : ℕ :=
  consChunk 288 0x8000000000000000001f0f80800000000000000000db2f137fffffffffffffffff3d34f3 <|
  consChunk 288 0x80000000000000000019fb867fffffffffffffffffda132f7fffffffffffffffffc9738c <|
  consChunk 288 0x7ffffffffffffffffff36f9b8000000000000000000f9e557fffffffffffffffffec20c9 <|
  consChunk 288 0x8000000000000000000652187ffffffffffffffffffab2a68000000000000000000ccb3e <|
  consChunk 288 0x7ffffffffffffffffffbcaa57ffffffffffffffffff8962f8000000000000000000541d9 <|
  consChunk 288 0x800000000000000000006439800000000000000000069d4580000000000000000001985a <|
  consChunk 288 0x7ffffffffffffffffffd7ac880000000000000000002dbd77ffffffffffffffffffb70d7 <|
  consChunk 288 0x7ffffffffffffffffffcd1917ffffffffffffffffffd806d7ffffffffffffffffffbedf5 <|
  consChunk 288 0x8000000000000000555cc40980000000000000004c4fb7e68000000000000000000114d6 <|
  consChunk 288 0x800000000000000033761dc780000000000000003dd6455b80000000000000004f8a1da2 <|
  consChunk 288 0x80000000000000000421f1ad80000000000000002238a1e680000000000000002c7d7264 <|
  consChunk 288 0x80000000000000000e0af2db800000000000000015c3384e80000000000000001c78d939 <|
  consChunk 288 0x800000000000000000204d3280000000000000000a1f94b480000000000000000562da70 <|
  consChunk 288 0x80000000000000000297c07a8000000000000000014d2e81800000000000000007731ff9 <|
  consChunk 288 0x8000000000000000039090b88000000000000000002a69e3800000000000000003e32b93 <|
  consChunk 288 0x8000000000000000010c6ae68000000000000000015909b8800000000000000000fda2b7 <|
  consChunk 288 0x80000000000000000017d562800000000000000000ae1dab80000000000000000081f870 <|
  0x80000000000001f3a0a2ad7880000000000000186bc6ee29800000000000000198e986d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1803` pass. -/
theorem node1803_first : firstCheck 1803 node1803 = true := by
  cega

/-- The fields `13` to `24` of the node `1803` pass. -/
theorem node1803_second : fieldsCheck 13 12 1803 node1803 = true := by
  cega

/-- The stored value of the node `1804`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1804 : ℕ :=
  consChunk 288 0x8000000000000000002284a8800000000000000000d91c897fffffffffffffffff3ed431 <|
  consChunk 288 0x8000000000000000001caea67fffffffffffffffffd789897fffffffffffffffffc721cc <|
  consChunk 288 0x7ffffffffffffffffff0ebee800000000000000000103ccf7fffffffffffffffffe9a2d5 <|
  consChunk 288 0x800000000000000000076d1c7ffffffffffffffffff8cb718000000000000000000ef694 <|
  consChunk 288 0x7ffffffffffffffffffa69c67ffffffffffffffffff8e00780000000000000000006dd16 <|
  consChunk 288 0x7fffffffffffffffffff3e39800000000000000000073dd380000000000000000000db58 <|
  consChunk 288 0x7ffffffffffffffffffe29e680000000000000000003cdd77ffffffffffffffffffba1e2 <|
  consChunk 288 0x7ffffffffffffffffffca5ad7ffffffffffffffffffe30a57ffffffffffffffffffb7ed5 <|
  consChunk 288 0x80000000000000001731bed5800000000000000014d3ce11800000000000000000008c8a <|
  consChunk 288 0x80000000000000000f8b9a1f800000000000000011c945a880000000000000001619ee8b <|
  consChunk 288 0x80000000000000000144216e80000000000000000b550c8080000000000000000ddca698 <|
  consChunk 288 0x800000000000000004ce67f68000000000000000072275ab800000000000000008f24819 <|
  consChunk 288 0x8000000000000000000427828000000000000000037e1a67800000000000000001cd4d2a <|
  consChunk 288 0x800000000000000000c5c1728000000000000000007d84048000000000000000028a60bb <|
  consChunk 288 0x8000000000000000013f6fc280000000000000000004a70980000000000000000160fb5e <|
  consChunk 288 0x8000000000000000006b42158000000000000000005cb11f80000000000000000060aa61 <|
  consChunk 288 0x800000000000000000171fb280000000000000000040b1378000000000000000001b72de <|
  0x80000000000001daa7edb09e80000000000000181e0bfb95800000000000000197e52b38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1804` pass. -/
theorem node1804_first : firstCheck 1804 node1804 = true := by
  cega

/-- The fields `13` to `24` of the node `1804` pass. -/
theorem node1804_second : fieldsCheck 13 12 1804 node1804 = true := by
  cega

/-- The stored value of the node `1805`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1805 : ℕ :=
  consChunk 288 0x800000000000000000273989800000000000000000d8761a7fffffffffffffffff3f2388 <|
  consChunk 288 0x800000000000000000205f4f7fffffffffffffffffd3f20e7fffffffffffffffffc3a9f7 <|
  consChunk 288 0x7fffffffffffffffffed9731800000000000000000112c8c7fffffffffffffffffe6448a <|
  consChunk 288 0x80000000000000000008e5577ffffffffffffffffff6500c80000000000000000011db31 <|
  consChunk 288 0x7ffffffffffffffffff89c9e7ffffffffffffffffff92d4680000000000000000008f79c <|
  consChunk 288 0x7ffffffffffffffffffdc70d800000000000000000081a9d7fffffffffffffffffffedb5 <|
  consChunk 288 0x7fffffffffffffffffff03c8800000000000000000050a147ffffffffffffffffffbd5fc <|
  consChunk 288 0x7ffffffffffffffffffc66067fffffffffffffffffff0c027ffffffffffffffffffae70a <|
  consChunk 288 0x80000000000000000892d0a7800000000000000008d98ae67fffffffffffffffffffe09a <|
  consChunk 288 0x8000000000000000052ae835800000000000000005e13509800000000000000007d884e1 <|
  consChunk 288 0x8000000000000000004736d0800000000000000003c9e8d5800000000000000004581c8c <|
  consChunk 288 0x800000000000000001452403800000000000000001b23b6a800000000000000001fb34d6 <|
  consChunk 288 0x800000000000000000067ac0800000000000000000e026ed800000000000000000623d2d <|
  consChunk 288 0x8000000000000000003ebc6c8000000000000000000ebfc9800000000000000000a6a4d6 <|
  consChunk 288 0x8000000000000000005f18c680000000000000000008bfc38000000000000000003f3215 <|
  consChunk 288 0x80000000000000000014accf800000000000000000240ee580000000000000000009aab9 <|
  consChunk 288 0x800000000000000000166e9b80000000000000000005515c80000000000000000014c361 <|
  0x80000000000001decba54ba28000000000000017e0389415800000000000000195db9d5f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1805` pass. -/
theorem node1805_first : firstCheck 1805 node1805 = true := by
  cega

/-- The fields `13` to `24` of the node `1805` pass. -/
theorem node1805_second : fieldsCheck 13 12 1805 node1805 = true := by
  cega

/-- The stored value of the node `1806`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1806 : ℕ :=
  consChunk 288 0x8000000000000000002bdd33800000000000000000d7e3a67fffffffffffffffff3f64b7 <|
  consChunk 288 0x8000000000000000002402da7fffffffffffffffffd066677fffffffffffffffffc03b9f <|
  consChunk 288 0x7fffffffffffffffffea4f668000000000000000001219e47fffffffffffffffffe2f25c <|
  consChunk 288 0x8000000000000000000a57977ffffffffffffffffff3de7b80000000000000000014b528 <|
  consChunk 288 0x7ffffffffffffffffff6d6837ffffffffffffffffff978cb8000000000000000000b0a22 <|
  consChunk 288 0x7ffffffffffffffffffc55ec80000000000000000008f4547fffffffffffffffffff0450 <|
  consChunk 288 0x7fffffffffffffffffffd9c88000000000000000000641937ffffffffffffffffffc08e8 <|
  consChunk 288 0x7ffffffffffffffffffc27157fffffffffffffffffffe38d7ffffffffffffffffffa514e <|
  consChunk 288 0x800000000000000035edeb7780000000000000003299f52d7fffffffffffffffffff3778 <|
  consChunk 288 0x80000000000000001d326b398000000000000000243c4282800000000000000030e46dc1 <|
  consChunk 288 0x800000000000000001fde1fd8000000000000000121284cd8000000000000000180f95e1 <|
  consChunk 288 0x80000000000000000671441180000000000000000a0b9cb680000000000000000d6ca170 <|
  consChunk 288 0x800000000000000000256b038000000000000000047eba8580000000000000000253c332 <|
  consChunk 288 0x8000000000000000017592148000000000000000005d82c780000000000000000362e657 <|
  consChunk 288 0x800000000000000001af777080000000000000000033731780000000000000000171b264 <|
  consChunk 288 0x80000000000000000051be75800000000000000000df6858800000000000000000413b1e <|
  consChunk 288 0x80000000000000000015c2048000000000000000002d4dcc800000000000000000744784 <|
  0x80000000000001df4c070993800000000000001794378583800000000000000194cac813

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1806` pass. -/
theorem node1806_first : firstCheck 1806 node1806 = true := by
  cega

/-- The fields `13` to `24` of the node `1806` pass. -/
theorem node1806_second : fieldsCheck 13 12 1806 node1806 = true := by
  cega

/-- The stored value of the node `1807`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1807 : ℕ :=
  consChunk 288 0x8000000000000000002f2e45800000000000000000d61c7a7fffffffffffffffff40ca82 <|
  consChunk 288 0x800000000000000000269ada7fffffffffffffffffcdf34e7fffffffffffffffffbdf88a <|
  consChunk 288 0x7fffffffffffffffffe7e84a80000000000000000012b4fa7fffffffffffffffffe08dec <|
  consChunk 288 0x8000000000000000000b65517ffffffffffffffffff20d7a80000000000000000016c982 <|
  consChunk 288 0x7ffffffffffffffffff5857c7ffffffffffffffffff9bdb08000000000000000000c938c <|
  consChunk 288 0x7ffffffffffffffffffb3e0a800000000000000000098e937ffffffffffffffffffe5189 <|
  consChunk 288 0x800000000000000000007f768000000000000000000728f37ffffffffffffffffffc369e <|
  consChunk 288 0x7ffffffffffffffffffbfc6a800000000000000000008a857ffffffffffffffffff9e669 <|
  consChunk 288 0x80000000000000007a3684c880000000000000006ffa738d7ffffffffffffffffffeb5d0 <|
  consChunk 288 0x800000000000000044144d49800000000000000054160dec80000000000000006fba4b1d <|
  consChunk 288 0x800000000000000005003b2d80000000000000002a9c7881800000000000000038fa8faf <|
  consChunk 288 0x80000000000000001020bcc78000000000000000196264cc800000000000000021ec3c2a <|
  consChunk 288 0x80000000000000000047980880000000000000000b6a1c128000000000000000060c9e6d <|
  consChunk 288 0x8000000000000000036cf36580000000000000000129934180000000000000000886d1c9 <|
  consChunk 288 0x80000000000000000420685880000000000000000061c335800000000000000003ff1ef5 <|
  consChunk 288 0x800000000000000000f129db800000000000000001f5bc0e800000000000000000d9f618 <|
  consChunk 288 0x8000000000000000001519d580000000000000000097cbd9800000000000000000ec1cdf <|
  0x80000000000001f33bfbe75b80000000000000173661bd05800000000000000194f9db0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1807` pass. -/
theorem node1807_first : firstCheck 1807 node1807 = true := by
  cega

/-- The fields `13` to `24` of the node `1807` pass. -/
theorem node1807_second : fieldsCheck 13 12 1807 node1807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
