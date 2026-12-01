/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0730
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5936` to `5943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5936` to `5943`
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

* `node5936` to `node5943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5936_first`, `_second` to `node5943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5936 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffaac97fffffffffffffffffffcc617ffffffffffffffffffa6c0a <|
  consChunk 288 0x7fffffffffffffffffff97698000000000000000000045c38000000000000000000067cf <|
  consChunk 288 0x8000000000000000000069d48000000000000000000001b68000000000000000000055dd <|
  consChunk 288 0x7fffffffffffffffffffd7c38000000000000000000048fb7fffffffffffffffffffb397 <|
  consChunk 288 0x80000000000000000000338c7ffffffffffffffffffff3537fffffffffffffffffffc66a <|
  consChunk 288 0x800000000000000000002c237fffffffffffffffffffe9d4800000000000000000001da5 <|
  consChunk 288 0x7fffffffffffffffffffe3757fffffffffffffffffffde847ffffffffffffffffffff8ac <|
  consChunk 288 0x8000000000000000000006807fffffffffffffffffffe6b7800000000000000000001028 <|
  consChunk 288 0x8000000000000849af22c2d68000000000018aa3feaef2d0800000000000000000001519 <|
  consChunk 288 0x8000000000000010a129d05280000000000000273efb4fd0800000000000007e7aea97c1 <|
  consChunk 288 0x80000000000000231bdd26b780000000000000003157d3298000000000000004fc56706a <|
  consChunk 288 0x8000000000000000ac86d677800000000000000121835d788000000000000003421992e9 <|
  consChunk 288 0x80000000000000000087142c80000000000000001e51bb03800000000000000017084902 <|
  consChunk 288 0x8000000000000000083babf1800000000000000007511f068000000000000000117bfae3 <|
  consChunk 288 0x800000000000000003493a6e800000000000000015ca6f9980000000000000000418a55f <|
  consChunk 288 0x800000000000000006b7ec6180000000000000000426beaa80000000000000001b857820 <|
  consChunk 288 0x8000000000000000000022ca800000000000000004781a35800000000000000007bbeca4 <|
  0x8000000000002a85ddeccbc280000000000003897a404d4e800000000000000000de259a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5936` pass. -/
theorem node5936_first : firstCheck 5936 node5936 = true := by
  cega

/-- The fields `13` to `24` of the node `5936` pass. -/
theorem node5936_second : fieldsCheck 13 12 5936 node5936 = true := by
  cega

/-- The stored value of the node `5937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5937 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff75b77fffffffffffffffffff8ca87ffffffffffffffffffadedb <|
  consChunk 288 0x7fffffffffffffffffff6ebe8000000000000000000072b78000000000000000000097d7 <|
  consChunk 288 0x800000000000000000008a8d7ffffffffffffffffffff34a800000000000000000007a10 <|
  consChunk 288 0x7fffffffffffffffffffc8e48000000000000000000060357fffffffffffffffffff95f1 <|
  consChunk 288 0x8000000000000000000044977ffffffffffffffffffff3487fffffffffffffffffffb246 <|
  consChunk 288 0x8000000000000000000038ac7fffffffffffffffffffe00f800000000000000000002509 <|
  consChunk 288 0x7fffffffffffffffffffdd117fffffffffffffffffffd2c57ffffffffffffffffffff877 <|
  consChunk 288 0x8000000000000000000009bf7fffffffffffffffffffe0248000000000000000000016b4 <|
  consChunk 288 0x8000000000000818824948f2800000000001818b42b92a8d800000000000000000001a86 <|
  consChunk 288 0x80000000000000106756a82c800000000000002671d366f8800000000000007bddeb62b0 <|
  consChunk 288 0x800000000000002252c9c187800000000000000044b82e588000000000000004f6b826fa <|
  consChunk 288 0x8000000000000000b02e14d08000000000000001298e322980000000000000033ddbb424 <|
  consChunk 288 0x8000000000000000009d66a3800000000000000023f72b86800000000000000019f44347 <|
  consChunk 288 0x800000000000000009c07816800000000000000007d42bd9800000000000000015682a22 <|
  consChunk 288 0x8000000000000000055aadf18000000000000000156d6a528000000000000000065635e0 <|
  consChunk 288 0x800000000000000007343922800000000000000004f8c5bc80000000000000001b5496dd <|
  consChunk 288 0x800000000000000000002073800000000000000004cab6a6800000000000000007e198e9 <|
  0x8000000000002a4701ef6ff5800000000000037f0338e543800000000000000000d952be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5937` pass. -/
theorem node5937_first : firstCheck 5937 node5937 = true := by
  cega

/-- The fields `13` to `24` of the node `5937` pass. -/
theorem node5937_second : fieldsCheck 13 12 5937 node5937 = true := by
  cega

/-- The stored value of the node `5938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5938 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff779d7fffffffffffffffffff859d7ffffffffffffffffffb1a47 <|
  consChunk 288 0x7fffffffffffffffffff71848000000000000000000071b1800000000000000000009652 <|
  consChunk 288 0x8000000000000000000087297ffffffffffffffffffff2928000000000000000000077bf <|
  consChunk 288 0x7fffffffffffffffffffca2a800000000000000000005dbf7fffffffffffffffffff9831 <|
  consChunk 288 0x8000000000000000000042e07ffffffffffffffffffff4097fffffffffffffffffffb424 <|
  consChunk 288 0x80000000000000000000370b7fffffffffffffffffffe09b8000000000000000000023d8 <|
  consChunk 288 0x7fffffffffffffffffffde3d7fffffffffffffffffffd3de7ffffffffffffffffffff8eb <|
  consChunk 288 0x8000000000000000000009a57fffffffffffffffffffe12f80000000000000000000164a <|
  consChunk 288 0x80000000000007e81513ca73800000000001788a4397e2568000000000000000000019b7 <|
  consChunk 288 0x80000000000000100731a08780000000000000258cf0f6108000000000000078fad27928 <|
  consChunk 288 0x800000000000002185e99f018000000000000000450c9dd38000000000000004db02137f <|
  consChunk 288 0x8000000000000000ad2be00680000000000000012438534380000000000000032c405f91 <|
  consChunk 288 0x80000000000000000093a7a9800000000000000023fde6b5800000000000000019cbff91 <|
  consChunk 288 0x8000000000000000099c3f78800000000000000007d340f0800000000000000015804976 <|
  consChunk 288 0x80000000000000000582ec28800000000000000014e4f7038000000000000000069c4411 <|
  consChunk 288 0x80000000000000000730fa4c800000000000000004db04c380000000000000001ad3160d <|
  consChunk 288 0x800000000000000000001e3e800000000000000004c846ea800000000000000007a555dd <|
  0x8000000000002a07895abf238000000000000374825950ee800000000000000000d49105

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5938` pass. -/
theorem node5938_first : firstCheck 5938 node5938 = true := by
  cega

/-- The fields `13` to `24` of the node `5938` pass. -/
theorem node5938_second : fieldsCheck 13 12 5938 node5938 = true := by
  cega

/-- The stored value of the node `5939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5939 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffab3a7fffffffffffffffffffb1e07ffffffffffffffffffb2346 <|
  consChunk 288 0x7fffffffffffffffffff9b918000000000000000000047178000000000000000000067fa <|
  consChunk 288 0x8000000000000000000063227ffffffffffffffffffffe4380000000000000000000529a <|
  consChunk 288 0x7fffffffffffffffffffda078000000000000000000044117fffffffffffffffffffb74a <|
  consChunk 288 0x8000000000000000000030357ffffffffffffffffffff5817fffffffffffffffffffc9e9 <|
  consChunk 288 0x80000000000000000000289b7fffffffffffffffffffea7c800000000000000000001aea <|
  consChunk 288 0x7fffffffffffffffffffe63b7fffffffffffffffffffe0957ffffffffffffffffffff9f8 <|
  consChunk 288 0x8000000000000000000006837fffffffffffffffffffe91b800000000000000000000f93 <|
  consChunk 288 0x80000000000007b87bb661348000000000016fa4d4978851800000000000000000001345 <|
  consChunk 288 0x800000000000000f81613e8e800000000000002491341c378000000000000075d5a4c4d2 <|
  consChunk 288 0x8000000000000020b5a11e58800000000000000031d5704a8000000000000004a8e4d9a2 <|
  consChunk 288 0x8000000000000000a2fd7468800000000000000110eb945980000000000000030c95aa6a <|
  consChunk 288 0x800000000000000000709bae80000000000000001e0224b98000000000000000165bd9a6 <|
  consChunk 288 0x800000000000000007d31008800000000000000007303a078000000000000000117f4c0e <|
  consChunk 288 0x800000000000000003a34df38000000000000000143aeac8800000000000000004aefbe7 <|
  consChunk 288 0x800000000000000006964588800000000000000003da0f68800000000000000019e87abe <|
  consChunk 288 0x800000000000000000001c2980000000000000000460e2e28000000000000000071645fe <|
  0x80000000000029c761e282eb8000000000000369f5227788800000000000000000cfe0e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5939` pass. -/
theorem node5939_first : firstCheck 5939 node5939 = true := by
  cega

/-- The fields `13` to `24` of the node `5939` pass. -/
theorem node5939_second : fieldsCheck 13 12 5939 node5939 = true := by
  cega

/-- The stored value of the node `5940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5940 : ℕ :=
  consChunk 288 0x80000000000000000000010a80000000000000000000019d7ffffffffffffffffffb089e <|
  consChunk 288 0x7fffffffffffffffffffe0a07fffffffffffffffffffffdc800000000000000000001ac5 <|
  consChunk 288 0x8000000000000000000028b0800000000000000000001284800000000000000000001580 <|
  consChunk 288 0x7ffffffffffffffffffff3e6800000000000000000001a707fffffffffffffffffffea39 <|
  consChunk 288 0x8000000000000000000011e47ffffffffffffffffffff7737fffffffffffffffffffed5c <|
  consChunk 288 0x8000000000000000000011627ffffffffffffffffffffac7800000000000000000000cae <|
  consChunk 288 0x7ffffffffffffffffffff2e67ffffffffffffffffffff5497ffffffffffffffffffffb6b <|
  consChunk 288 0x80000000000000000000014b7ffffffffffffffffffff5be800000000000000000000488 <|
  consChunk 288 0x8000000000000789de39d65e80000000000166def7691bae8000000000000000000008f4 <|
  consChunk 288 0x800000000000000ef208437e80000000000000239c7033588000000000000072a1150503 <|
  consChunk 288 0x800000000000001fe51a53ad80000000000000001b002fdd800000000000000475452eee <|
  consChunk 288 0x80000000000000009795044b8000000000000000f9d555628000000000000002eb8afc7f <|
  consChunk 288 0x8000000000000000004faa2c8000000000000000166fc34180000000000000001209a6f5 <|
  consChunk 288 0x800000000000000005bb71f08000000000000000065c76d080000000000000000c9ccea9 <|
  consChunk 288 0x80000000000000000148ec1b800000000000000013951c838000000000000000021e0a11 <|
  consChunk 288 0x800000000000000005c1b0e8800000000000000002b9dacd800000000000000018e52a7a <|
  consChunk 288 0x800000000000000000001a33800000000000000003d351188000000000000000068cd2f2 <|
  0x8000000000002986dadf905c800000000000035f690bfacc800000000000000000cb3ec5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5940` pass. -/
theorem node5940_first : firstCheck 5940 node5940 = true := by
  cega

/-- The fields `13` to `24` of the node `5940` pass. -/
theorem node5940_second : fieldsCheck 13 12 5940 node5940 = true := by
  cega

/-- The stored value of the node `5941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5941 : ℕ :=
  consChunk 288 0x80000000000000000000634d800000000000000000005ea07ffffffffffffffffffadf19 <|
  consChunk 288 0x800000000000000000002f7b7fffffffffffffffffffae317fffffffffffffffffffc249 <|
  consChunk 288 0x7fffffffffffffffffffe62a8000000000000000000029ef7fffffffffffffffffffcfb4 <|
  consChunk 288 0x8000000000000000000011617fffffffffffffffffffeb0e800000000000000000002459 <|
  consChunk 288 0x7fffffffffffffffffffef5f7ffffffffffffffffffff98d8000000000000000000015c2 <|
  consChunk 288 0x7ffffffffffffffffffff6ff800000000000000000000d667ffffffffffffffffffffc8e <|
  consChunk 288 0x80000000000000000000013b800000000000000000000ce07ffffffffffffffffffffcff <|
  consChunk 288 0x7ffffffffffffffffffffb4f8000000000000000000004107ffffffffffffffffffff7e8 <|
  consChunk 288 0x800000000000075c535a25cd8000000000015e3bdc462b8d7ffffffffffffffffffffd40 <|
  consChunk 288 0x800000000000000e7abfa34f8000000000000022cf356bef800000000000006f99173bd1 <|
  consChunk 288 0x800000000000001f185d6ec5800000000000000013aece678000000000000004586f9a2e <|
  consChunk 288 0x80000000000000009252b8da8000000000000000ebb481308000000000000002d85cf766 <|
  consChunk 288 0x8000000000000000004a51c7800000000000000012e4f25680000000000000000fe13cf4 <|
  consChunk 288 0x800000000000000004e638e5800000000000000005f9012d80000000000000000adecb8f <|
  consChunk 288 0x80000000000000000064d61f800000000000000013167e8e800000000000000000fbc73f <|
  consChunk 288 0x8000000000000000053a9f4980000000000000000255332d8000000000000000183c867d <|
  consChunk 288 0x80000000000000000000185a8000000000000000037a326380000000000000000660f264 <|
  0x8000000000002947072266ee80000000000003550a2fc2e1800000000000000000c6a098

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5941` pass. -/
theorem node5941_first : firstCheck 5941 node5941 = true := by
  cega

/-- The fields `13` to `24` of the node `5941` pass. -/
theorem node5941_second : fieldsCheck 13 12 5941 node5941 = true := by
  cega

/-- The stored value of the node `5942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5942 : ℕ :=
  consChunk 288 0x80000000000000000000bb1b80000000000000000000b1897ffffffffffffffffffabcab <|
  consChunk 288 0x8000000000000000000076037fffffffffffffffffff65357fffffffffffffffffff7329 <|
  consChunk 288 0x7fffffffffffffffffffaaa0800000000000000000003ed67fffffffffffffffffff9144 <|
  consChunk 288 0x800000000000000000002bbb7fffffffffffffffffffc0a680000000000000000000585d <|
  consChunk 288 0x7fffffffffffffffffffd0797ffffffffffffffffffffb768000000000000000000039ec <|
  consChunk 288 0x7fffffffffffffffffffdf5e800000000000000000001e0d7fffffffffffffffffffee20 <|
  consChunk 288 0x800000000000000000000e108000000000000000000021fd7ffffffffffffffffffffe6d <|
  consChunk 288 0x7ffffffffffffffffffff5f68000000000000000000010e37fffffffffffffffffffec9d <|
  consChunk 288 0x800000000000072fbb8c4d3080000000000155bd0ed6ccf77ffffffffffffffffffff2c3 <|
  consChunk 288 0x800000000000000e28c5c53f80000000000000222f1003c0800000000000006cd81373be <|
  consChunk 288 0x800000000000001e51fae56a8000000000000000225130ca8000000000000004591c1ed6 <|
  consChunk 288 0x800000000000000095bcb3798000000000000000ebabea808000000000000002d7a72876 <|
  consChunk 288 0x800000000000000000633a308000000000000000159f6cce8000000000000000111d028c <|
  consChunk 288 0x800000000000000005d7d7178000000000000000064e0c4a80000000000000000dbda014 <|
  consChunk 288 0x800000000000000001b267a8800000000000000012c2bd5a80000000000000000229e61e <|
  consChunk 288 0x800000000000000005457edc800000000000000002eb15908000000000000000181f8d5e <|
  consChunk 288 0x80000000000000000000169d80000000000000000383173d800000000000000006a003e8 <|
  0x800000000000290689370fdf800000000000034aa042a8a7800000000000000000c213eb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5942` pass. -/
theorem node5942_first : firstCheck 5942 node5942 = true := by
  cega

/-- The fields `13` to `24` of the node `5942` pass. -/
theorem node5942_second : fieldsCheck 13 12 5942 node5942 = true := by
  cega

/-- The stored value of the node `5943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5943 : ℕ :=
  consChunk 288 0x80000000000000000000f57580000000000000000000e6f27ffffffffffffffffffab3a5 <|
  consChunk 288 0x80000000000000000000a5317fffffffffffffffffff34cc7fffffffffffffffffff3e83 <|
  consChunk 288 0x7fffffffffffffffffff8295800000000000000000004c817fffffffffffffffffff6787 <|
  consChunk 288 0x800000000000000000003d607fffffffffffffffffffa41d800000000000000000007b39 <|
  consChunk 288 0x7fffffffffffffffffffbbb27ffffffffffffffffffffce480000000000000000000523a <|
  consChunk 288 0x7fffffffffffffffffffcf6980000000000000000000292a7fffffffffffffffffffe45d <|
  consChunk 288 0x8000000000000000000016c880000000000000000000302c7fffffffffffffffffffff78 <|
  consChunk 288 0x7ffffffffffffffffffff2688000000000000000000019917fffffffffffffffffffe50f <|
  consChunk 288 0x8000000000000703beaca8858000000000014d62158adaea7fffffffffffffffffffeba7 <|
  consChunk 288 0x800000000000000dec39597580000000000000219e634332800000000000006a487adcbb <|
  consChunk 288 0x800000000000001d91fb06fb80000000000000003b306ed7800000000000000465c0611a <|
  consChunk 288 0x80000000000000009d2dd85c8000000000000000f36815378000000000000002ded9d088 <|
  consChunk 288 0x80000000000000000084187080000000000000001bb52841800000000000000014300712 <|
  consChunk 288 0x8000000000000000079f5b658000000000000000070b15cf800000000000000012e11388 <|
  consChunk 288 0x8000000000000000041d19bd8000000000000000127ba56c800000000000000004a1c605 <|
  consChunk 288 0x800000000000000005aeed20800000000000000003eca31e8000000000000000184cebf4 <|
  consChunk 288 0x8000000000000000000014fa800000000000000003cb2919800000000000000006ffabb2 <|
  0x80000000000028c50317c1fa80000000000003401ccb80f0800000000000000000bd9be7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5943` pass. -/
theorem node5943_first : firstCheck 5943 node5943 = true := by
  cega

/-- The fields `13` to `24` of the node `5943` pass. -/
theorem node5943_second : fieldsCheck 13 12 5943 node5943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
