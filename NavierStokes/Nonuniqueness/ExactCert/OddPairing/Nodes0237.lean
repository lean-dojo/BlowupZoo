/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0225
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1896` to `1903` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1896` to `1903`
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

* `node1896` to `node1903`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1896_first`, `_second` to `node1903_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1896`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1896 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff3e8480000000000000000003dcf77ffffffffffffffffffca1ee <|
  consChunk 288 0x7fffffffffffffffffff7cf98000000000000000000049d48000000000000000000002da <|
  consChunk 288 0x80000000000000000000b1ff7ffffffffffffffffffffe8f800000000000000000007f30 <|
  consChunk 288 0x7fffffffffffffffffffb87e800000000000000000008a4c7fffffffffffffffffff7510 <|
  consChunk 288 0x8000000000000000000063727fffffffffffffffffffcc687fffffffffffffffffff8da7 <|
  consChunk 288 0x8000000000000000000063947fffffffffffffffffffe2368000000000000000000044f0 <|
  consChunk 288 0x7fffffffffffffffffffbc0d7fffffffffffffffffffbe047fffffffffffffffffffdee9 <|
  consChunk 288 0x8000000000000000000003017fffffffffffffffffffbeaa8000000000000000000017f1 <|
  consChunk 288 0x80000000000000006d128ab7800000000000000061f9d67c800000000000000000003324 <|
  consChunk 288 0x80000000000000003fc32b8380000000000000004d966529800000000000000064e23950 <|
  consChunk 288 0x800000000000000005078df5800000000000000029534a458000000000000000368b0107 <|
  consChunk 288 0x800000000000000010a0e0a580000000000000001a085a878000000000000000226cda73 <|
  consChunk 288 0x80000000000000000030b10e80000000000000000bef3769800000000000000006618a95 <|
  consChunk 288 0x800000000000000003380706800000000000000001750289800000000000000008d29196 <|
  consChunk 288 0x80000000000000000435bdfb8000000000000000004107428000000000000000047e5d13 <|
  consChunk 288 0x800000000000000001290d24800000000000000001ba9e4580000000000000000119e084 <|
  consChunk 288 0x80000000000000000000972d800000000000000000c2cd84800000000000000000b38d97 <|
  0x80000000000001fa055ca5408000000000000004be1a221a8000000000000001518598fc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1896` pass. -/
theorem node1896_first : firstCheck 1896 node1896 = true := by
  cega

/-- The fields `13` to `24` of the node `1896` pass. -/
theorem node1896_second : fieldsCheck 13 12 1896 node1896 = true := by
  cega

/-- The stored value of the node `1897`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1897 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffe46780000000000000000004468b7ffffffffffffffffffc3b4b <|
  consChunk 288 0x7fffffffffffffffffffff627fffffffffffffffffffc39b7fffffffffffffffffff76aa <|
  consChunk 288 0x800000000000000000004206800000000000000000002511800000000000000000000ac0 <|
  consChunk 288 0x7fffffffffffffffffffea428000000000000000000039b27fffffffffffffffffffd707 <|
  consChunk 288 0x8000000000000000000028b87fffffffffffffffffffd18a7fffffffffffffffffffd264 <|
  consChunk 288 0x8000000000000000000035e98000000000000000000001118000000000000000000028be <|
  consChunk 288 0x7fffffffffffffffffffd5477fffffffffffffffffffe62d7fffffffffffffffffffe2a2 <|
  consChunk 288 0x7ffffffffffffffffffff95e7fffffffffffffffffffd7f88000000000000000000002f7 <|
  consChunk 288 0x8000000000000000287c645a800000000000000024e04422800000000000000000001eb0 <|
  consChunk 288 0x800000000000000019042f8580000000000000001dac42e6800000000000000025dba809 <|
  consChunk 288 0x800000000000000002001b7c8000000000000000110f5d5c800000000000000015cb8b44 <|
  consChunk 288 0x8000000000000000070c797480000000000000000ac6924f80000000000000000dea8c24 <|
  consChunk 288 0x8000000000000000000dc634800000000000000005170965800000000000000002ae41fa <|
  consChunk 288 0x80000000000000000141556d800000000000000000ab2bb7800000000000000003bc0957 <|
  consChunk 288 0x800000000000000001cda63480000000000000000011bcb2800000000000000001f6ff6f <|
  consChunk 288 0x8000000000000000008cf2b1800000000000000000a3164980000000000000000082b5b9 <|
  consChunk 288 0x800000000000000000008f2680000000000000000058b0918000000000000000003ae7ce <|
  0x80000000000001c1269b68c480000000000000049f8887e080000000000000015112e06c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1897` pass. -/
theorem node1897_first : firstCheck 1897 node1897 = true := by
  cega

/-- The fields `13` to `24` of the node `1897` pass. -/
theorem node1897_second : fieldsCheck 13 12 1897 node1897 = true := by
  cega

/-- The stored value of the node `1898`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1898 : ℕ :=
  consChunk 288 0x80000000000000000000be4b80000000000000000004e8347ffffffffffffffffffba0b7 <|
  consChunk 288 0x80000000000000000000ab027fffffffffffffffffff11b27ffffffffffffffffffebb1d <|
  consChunk 288 0x7fffffffffffffffffffafee8000000000000000000058a57fffffffffffffffffff71cb <|
  consChunk 288 0x800000000000000000002b3e7fffffffffffffffffffd0d7800000000000000000005733 <|
  consChunk 288 0x7fffffffffffffffffffdc477fffffffffffffffffffd75a800000000000000000002bf1 <|
  consChunk 288 0x7ffffffffffffffffffffae78000000000000000000029b4800000000000000000000486 <|
  consChunk 288 0x7ffffffffffffffffffff594800000000000000000001a7b7fffffffffffffffffffe6ed <|
  consChunk 288 0x7fffffffffffffffffffec887ffffffffffffffffffff8687fffffffffffffffffffe761 <|
  consChunk 288 0x800000000000000003d1594f8000000000000000054c71ab80000000000000000000045f <|
  consChunk 288 0x80000000000000000318ba2280000000000000000319138b800000000000000003bded2e <|
  consChunk 288 0x8000000000000000002fe0ef800000000000000002b86809800000000000000002d43fb2 <|
  consChunk 288 0x8000000000000000011050698000000000000000015baebf800000000000000001751039 <|
  consChunk 288 0x80000000000000000000ce51800000000000000000c2f31080000000000000000056c2a3 <|
  consChunk 288 0x80000000000000000024b3318000000000000000001801548000000000000000008c85f1 <|
  consChunk 288 0x8000000000000000004e77fc80000000000000000000b9a28000000000000000004506fc <|
  consChunk 288 0x8000000000000000001a9a558000000000000000000f9297800000000000000000121d6b <|
  consChunk 288 0x80000000000000000000877b8000000000000000000abed48000000000000000000591a6 <|
  0x80000000000001c66727a19480000000000000049f692d0f8000000000000001481bbdf9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1898` pass. -/
theorem node1898_first : firstCheck 1898 node1898 = true := by
  cega

/-- The fields `13` to `24` of the node `1898` pass. -/
theorem node1898_second : fieldsCheck 13 12 1898 node1898 = true := by
  cega

/-- The stored value of the node `1899`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1899 : ℕ :=
  consChunk 288 0x8000000000000000000197c6800000000000000000058c6d7ffffffffffffffffffb043f <|
  consChunk 288 0x8000000000000000000156607ffffffffffffffffffe5fe47ffffffffffffffffffdff69 <|
  consChunk 288 0x7fffffffffffffffffff1e3c800000000000000000008c497ffffffffffffffffffed913 <|
  consChunk 288 0x800000000000000000006c057fffffffffffffffffff684b80000000000000000000d71f <|
  consChunk 288 0x7fffffffffffffffffff900d7fffffffffffffffffffdd0e800000000000000000008546 <|
  consChunk 288 0x7fffffffffffffffffffc01e8000000000000000000052487fffffffffffffffffffe07f <|
  consChunk 288 0x8000000000000000000015b3800000000000000000004ea77fffffffffffffffffffeb25 <|
  consChunk 288 0x7fffffffffffffffffffdfb28000000000000000000018ae7fffffffffffffffffffcbd4 <|
  consChunk 288 0x80000000000000001d9a5d4e80000000000000001d8dbcc87fffffffffffffffffffea29 <|
  consChunk 288 0x8000000000000000105902b98000000000000000140680e780000000000000001af6c872 <|
  consChunk 288 0x8000000000000000011727b680000000000000000a5dbed980000000000000000d869888 <|
  consChunk 288 0x800000000000000003b134b6800000000000000005a53e1e80000000000000000768734c <|
  consChunk 288 0x80000000000000000014821e80000000000000000293b4b68000000000000000014f4f9a <|
  consChunk 288 0x800000000000000000cfd97980000000000000000036135c800000000000000001ef69cf <|
  consChunk 288 0x800000000000000000fa83a58000000000000000001c1830800000000000000000d2c6f9 <|
  consChunk 288 0x80000000000000000031ee2b8000000000000000007afa8c80000000000000000025bf15 <|
  consChunk 288 0x800000000000000000008028800000000000000000198e2b800000000000000000403760 <|
  0x80000000000001c8962fdd2980000000000000049db278fd80000000000000013fbc63b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1899` pass. -/
theorem node1899_first : firstCheck 1899 node1899 = true := by
  cega

/-- The fields `13` to `24` of the node `1899` pass. -/
theorem node1899_second : fieldsCheck 13 12 1899 node1899 = true := by
  cega

/-- The stored value of the node `1900`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1900 : ℕ :=
  consChunk 288 0x800000000000000000023f728000000000000000000600b97ffffffffffffffffffa9509 <|
  consChunk 288 0x80000000000000000001da657ffffffffffffffffffdd77e7ffffffffffffffffffd7016 <|
  consChunk 288 0x7ffffffffffffffffffead7680000000000000000000b3b87ffffffffffffffffffe6343 <|
  consChunk 288 0x800000000000000000009e107fffffffffffffffffff1734800000000000000000013a11 <|
  consChunk 288 0x7fffffffffffffffffff54f07fffffffffffffffffffe1e680000000000000000000ca8e <|
  consChunk 288 0x7fffffffffffffffffff92538000000000000000000071847fffffffffffffffffffc467 <|
  consChunk 288 0x800000000000000000002ed480000000000000000000771c7fffffffffffffffffffeeac <|
  consChunk 288 0x7fffffffffffffffffffd5df8000000000000000000031e97fffffffffffffffffffb695 <|
  consChunk 288 0x800000000000000060e9ee5f800000000000000059ed60787fffffffffffffffffffd5ae <|
  consChunk 288 0x800000000000000036187165800000000000000042c06b72800000000000000058b175bc <|
  consChunk 288 0x800000000000000003f91f19800000000000000021e50bba80000000000000002d48dd50 <|
  consChunk 288 0x80000000000000000cd6102b80000000000000001430939f80000000000000001af21242 <|
  consChunk 288 0x80000000000000000038ba3a800000000000000009166ea8800000000000000004d00a61 <|
  consChunk 288 0x800000000000000002b89240800000000000000000ed6608800000000000000006c9297e <|
  consChunk 288 0x8000000000000000034919c68000000000000000004d710c8000000000000000032ee0af <|
  consChunk 288 0x800000000000000000c0ca7c8000000000000000018e235a800000000000000000adea6a <|
  consChunk 288 0x80000000000000000000792980000000000000000079179d800000000000000000bb4849 <|
  0x80000000000001d68da7ba3b8000000000000004869892c780000000000000013d408905

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1900` pass. -/
theorem node1900_first : firstCheck 1900 node1900 = true := by
  cega

/-- The fields `13` to `24` of the node `1900` pass. -/
theorem node1900_second : fieldsCheck 13 12 1900 node1900 = true := by
  cega

/-- The stored value of the node `1901`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1901 : ℕ :=
  consChunk 288 0x80000000000000000002916c8000000000000000000620557ffffffffffffffffffa7552 <|
  consChunk 288 0x800000000000000000021aa67ffffffffffffffffffd96837ffffffffffffffffffd2d84 <|
  consChunk 288 0x7ffffffffffffffffffe753f80000000000000000000c6057ffffffffffffffffffe298f <|
  consChunk 288 0x80000000000000000000b6d37ffffffffffffffffffeee67800000000000000000016b27 <|
  consChunk 288 0x7fffffffffffffffffff37397fffffffffffffffffffe55780000000000000000000ed5e <|
  consChunk 288 0x7fffffffffffffffffff7ad18000000000000000000080ab7fffffffffffffffffffb5d9 <|
  consChunk 288 0x800000000000000000003bff800000000000000000008b707ffffffffffffffffffff111 <|
  consChunk 288 0x7fffffffffffffffffffd13d800000000000000000003f1d7fffffffffffffffffffac30 <|
  consChunk 288 0x800000000000000096877b35800000000000000088e0f4c07fffffffffffffffffffcb06 <|
  consChunk 288 0x800000000000000055636a00800000000000000068f17d3c80000000000000008a491166 <|
  consChunk 288 0x800000000000000006771db680000000000000003606b9168000000000000000481075ac <|
  consChunk 288 0x800000000000000014fee4198000000000000000210db58280000000000000002c05dc7a <|
  consChunk 288 0x8000000000000000004fb63d80000000000000000ef3c6ed800000000000000007f8aec0 <|
  consChunk 288 0x8000000000000000044dfc12800000000000000001a7193380000000000000000b1f1f14 <|
  consChunk 288 0x800000000000000005561b748000000000000000006c437c800000000000000005690eae <|
  consChunk 288 0x80000000000000000151bef68000000000000000026752678000000000000000013a771a <|
  consChunk 288 0x80000000000000000000727d800000000000000000da9ff380000000000000000111f53d <|
  0x80000000000001f9aaa32847800000000000000459bc1440800000000000000140fd0cd5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1901` pass. -/
theorem node1901_first : firstCheck 1901 node1901 = true := by
  cega

/-- The fields `13` to `24` of the node `1901` pass. -/
theorem node1901_second : fieldsCheck 13 12 1901 node1901 = true := by
  cega

/-- The stored value of the node `1902`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1902 : ℕ :=
  consChunk 288 0x800000000000000000027e5480000000000000000005db607ffffffffffffffffffab3cb <|
  consChunk 288 0x800000000000000000020af27ffffffffffffffffffda9d57ffffffffffffffffffd45a0 <|
  consChunk 288 0x7ffffffffffffffffffe7fb880000000000000000000bf587ffffffffffffffffffe36ca <|
  consChunk 288 0x80000000000000000000b1cc7ffffffffffffffffffef51a800000000000000000016169 <|
  consChunk 288 0x7fffffffffffffffffff3c2d7fffffffffffffffffffe72480000000000000000000e784 <|
  consChunk 288 0x7fffffffffffffffffff7d94800000000000000000007cd87fffffffffffffffffffb73d <|
  consChunk 288 0x800000000000000000003b198000000000000000000088057ffffffffffffffffffff223 <|
  consChunk 288 0x7fffffffffffffffffffd2bf800000000000000000003e267fffffffffffffffffffae9d <|
  consChunk 288 0x8000000000000000925e9de6800000000000000083d0f4957fffffffffffffffffffcbf3 <|
  consChunk 288 0x800000000000000054771fc68000000000000000672e76cc800000000000000086f4ad80 <|
  consChunk 288 0x8000000000000000068447b48000000000000000362af366800000000000000047cfde66 <|
  consChunk 288 0x800000000000000015715395800000000000000021a36aee80000000000000002c950a1e <|
  consChunk 288 0x80000000000000000046933e80000000000000000f55a2f78000000000000000082ee117 <|
  consChunk 288 0x800000000000000004426ea9800000000000000001c9cf9380000000000000000b5e224b <|
  consChunk 288 0x800000000000000005706e218000000000000000005f40d0800000000000000005aaf990 <|
  consChunk 288 0x8000000000000000016cdb9580000000000000000253f55c8000000000000000015746d9 <|
  consChunk 288 0x800000000000000000006c1f800000000000000000eda9b6800000000000000000fd0e44 <|
  0x800000000000020dccc5072b80000000000000041bdd64eb80000000000000014a7997ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1902` pass. -/
theorem node1902_first : firstCheck 1902 node1902 = true := by
  cega

/-- The fields `13` to `24` of the node `1902` pass. -/
theorem node1902_second : fieldsCheck 13 12 1902 node1902 = true := by
  cega

/-- The stored value of the node `1903`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1903 : ℕ :=
  consChunk 288 0x800000000000000000020d748000000000000000000539197ffffffffffffffffffb4986 <|
  consChunk 288 0x80000000000000000001b10a7ffffffffffffffffffe0b637ffffffffffffffffffdb1e9 <|
  consChunk 288 0x7ffffffffffffffffffec81280000000000000000000a17b7ffffffffffffffffffe85dc <|
  consChunk 288 0x8000000000000000000091267fffffffffffffffffff27e580000000000000000001210f <|
  consChunk 288 0x7fffffffffffffffffff61507fffffffffffffffffffe76a80000000000000000000bbe7 <|
  consChunk 288 0x7fffffffffffffffffff98ba80000000000000000000676a7fffffffffffffffffffc768 <|
  consChunk 288 0x800000000000000000002d24800000000000000000006e8e7ffffffffffffffffffff1f8 <|
  consChunk 288 0x7fffffffffffffffffffd9f28000000000000000000030097fffffffffffffffffffbcee <|
  consChunk 288 0x800000000000000057c8493a80000000000000004edc9dba7fffffffffffffffffffd7a2 <|
  consChunk 288 0x800000000000000033f93b2580000000000000003ed5406f8000000000000000515b7780 <|
  consChunk 288 0x80000000000000000415db6d80000000000000002215c69380000000000000002ca122b7 <|
  consChunk 288 0x80000000000000000dc4369a8000000000000000156af93f80000000000000001c22c07e <|
  consChunk 288 0x80000000000000000024d2ee800000000000000009e3ad50800000000000000005435545 <|
  consChunk 288 0x8000000000000000029e454a8000000000000000013831fb8000000000000000074ccc6f <|
  consChunk 288 0x8000000000000000037efb96800000000000000000311984800000000000000003bc0016 <|
  consChunk 288 0x800000000000000000faacab80000000000000000163a20a800000000000000000ec12ce <|
  consChunk 288 0x80000000000000000000660e800000000000000000a258d48000000000000000008d9065 <|
  0x80000000000001e8935ebe718000000000000003d67c0e73800000000000000157f244a0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1903` pass. -/
theorem node1903_first : firstCheck 1903 node1903 = true := by
  cega

/-- The fields `13` to `24` of the node `1903` pass. -/
theorem node1903_second : fieldsCheck 13 12 1903 node1903 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
