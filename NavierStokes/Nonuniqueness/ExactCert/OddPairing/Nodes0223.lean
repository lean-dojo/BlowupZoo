/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0211
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1784` to `1791` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1784` to `1791`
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

* `node1784` to `node1791`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1784_first`, `_second` to `node1791_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1784`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1784 : ℕ :=
  consChunk 288 0x800000000000000000517a7d80000000000000000198171f7ffffffffffffffffe94249e <|
  consChunk 288 0x80000000000000000042be617fffffffffffffffffa751457fffffffffffffffff8891a3 <|
  consChunk 288 0x7fffffffffffffffffd7ffb080000000000000000021fdf17fffffffffffffffffca6bbb <|
  consChunk 288 0x8000000000000000001309167fffffffffffffffffe9fc82800000000000000000262d51 <|
  consChunk 288 0x7fffffffffffffffffef55c57ffffffffffffffffff3900b800000000000000000141baf <|
  consChunk 288 0x7ffffffffffffffffff9913d80000000000000000010a2f87ffffffffffffffffffe774b <|
  consChunk 288 0x7fffffffffffffffffff6dce8000000000000000000b585f7ffffffffffffffffff870b6 <|
  consChunk 288 0x7ffffffffffffffffff8cfcb7fffffffffffffffffff752a7ffffffffffffffffff56e77 <|
  consChunk 288 0x800000000000000017fc904b80000000000000001573b6e37ffffffffffffffffffeb790 <|
  consChunk 288 0x8000000000000000101915658000000000000000126ba9e9800000000000000016e14055 <|
  consChunk 288 0x80000000000000000150ea5f80000000000000000bbdbe9f80000000000000000e5d6360 <|
  consChunk 288 0x800000000000000004fcb8108000000000000000076846c98000000000000000094bef7a <|
  consChunk 288 0x8000000000000000000423898000000000000000039febb0800000000000000001df5f0f <|
  consChunk 288 0x800000000000000000cce0ab800000000000000000827558800000000000000002a2f5f9 <|
  consChunk 288 0x8000000000000000014b1a7b800000000000000000047b0e8000000000000000016ecb88 <|
  consChunk 288 0x8000000000000000006f58308000000000000000005fc8618000000000000000006472f8 <|
  consChunk 288 0x800000000000000000294b80800000000000000000433b748000000000000000001bfb66 <|
  0x80000000000001cd04c31695800000000000001fbd42138780000000000000019de7152c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1784` pass. -/
theorem node1784_first : firstCheck 1784 node1784 = true := by
  cega

/-- The fields `13` to `24` of the node `1784` pass. -/
theorem node1784_second : fieldsCheck 13 12 1784 node1784 = true := by
  cega

/-- The stored value of the node `1785`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1785 : ℕ :=
  consChunk 288 0x80000000000000000047973f80000000000000000185185a7ffffffffffffffffea56bed <|
  consChunk 288 0x8000000000000000003add3a7fffffffffffffffffb023a47fffffffffffffffff92bc0f <|
  consChunk 288 0x7fffffffffffffffffde23ec8000000000000000001f288f7fffffffffffffffffd13fb4 <|
  consChunk 288 0x8000000000000000001042db7fffffffffffffffffee2c8d80000000000000000020aefd <|
  consChunk 288 0x7ffffffffffffffffff2687c7ffffffffffffffffff3c985800000000000000000107d1f <|
  consChunk 288 0x7ffffffffffffffffffbb9398000000000000000000ebe457fffffffffffffffffffb589 <|
  consChunk 288 0x7ffffffffffffffffffe6295800000000000000000093e7d7ffffffffffffffffff88d10 <|
  consChunk 288 0x7ffffffffffffffffff9791e7ffffffffffffffffffe686d7ffffffffffffffffff6b12a <|
  consChunk 288 0x800000000000000008a81f28800000000000000008cdec887fffffffffffffffffffa03b <|
  consChunk 288 0x800000000000000004cf2470800000000000000005c0916f800000000000000007d40c85 <|
  consChunk 288 0x8000000000000000004c495f800000000000000003519494800000000000000003fa49d9 <|
  consChunk 288 0x8000000000000000011962378000000000000000018a1b47800000000000000001f24a7a <|
  consChunk 288 0x80000000000000000007493d800000000000000000c102f080000000000000000058dbb0 <|
  consChunk 288 0x8000000000000000003bbaae8000000000000000000bca7c80000000000000000090ca56 <|
  consChunk 288 0x80000000000000000050ef9a800000000000000000099bed80000000000000000035eded <|
  consChunk 288 0x80000000000000000010361e8000000000000000002444ee800000000000000000079fe0 <|
  consChunk 288 0x80000000000000000028295f80000000000000000004b90d80000000000000000014cace <|
  0x80000000000001cebee5bd8e800000000000001f63a17ef180000000000000019cbe3a4c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1785` pass. -/
theorem node1785_first : firstCheck 1785 node1785 = true := by
  cega

/-- The fields `13` to `24` of the node `1785` pass. -/
theorem node1785_second : fieldsCheck 13 12 1785 node1785 = true := by
  cega

/-- The stored value of the node `1786`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1786 : ℕ :=
  consChunk 288 0x8000000000000000003dcd0c8000000000000000017265db7ffffffffffffffffeb66b43 <|
  consChunk 288 0x800000000000000000330fca7fffffffffffffffffb8de3c7fffffffffffffffff9cc9c0 <|
  consChunk 288 0x7fffffffffffffffffe439ba8000000000000000001c5b2f7fffffffffffffffffd80363 <|
  consChunk 288 0x8000000000000000000d83af7ffffffffffffffffff2539f8000000000000000001b3d25 <|
  consChunk 288 0x7ffffffffffffffffff574a37ffffffffffffffffff401158000000000000000000ce60f <|
  consChunk 288 0x7ffffffffffffffffffddd2e8000000000000000000cde7580000000000000000000f144 <|
  consChunk 288 0x7ffffffffffffffffffd59288000000000000000000728f07ffffffffffffffffff8a85a <|
  consChunk 288 0x7ffffffffffffffffffa20b07ffffffffffffffffffd5d587ffffffffffffffffff7f0c7 <|
  consChunk 288 0x80000000000000003512289e800000000000000031b73968800000000000000000008766 <|
  consChunk 288 0x80000000000000001beca73c8000000000000000234088ad80000000000000002fe6af45 <|
  consChunk 288 0x800000000000000001f8f251800000000000000010cc39e6800000000000000016d92e22 <|
  consChunk 288 0x800000000000000005f404ee8000000000000000097b058180000000000000000cfc87b4 <|
  consChunk 288 0x800000000000000000269dec80000000000000000424fed0800000000000000002308e07 <|
  consChunk 288 0x80000000000000000168011280000000000000000053b61480000000000000000322d6b4 <|
  consChunk 288 0x8000000000000000018a623380000000000000000034cb1680000000000000000153bcc9 <|
  consChunk 288 0x800000000000000000461f88800000000000000000dbcacf8000000000000000003a2bd9 <|
  consChunk 288 0x800000000000000000270e1080000000000000000029eb188000000000000000007327b2 <|
  0x80000000000001d1675864af800000000000001f07ef3c7080000000000000019bb8a6bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1786` pass. -/
theorem node1786_first : firstCheck 1786 node1786 = true := by
  cega

/-- The fields `13` to `24` of the node `1786` pass. -/
theorem node1786_second : fieldsCheck 13 12 1786 node1786 = true := by
  cega

/-- The stored value of the node `1787`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1787 : ℕ :=
  consChunk 288 0x80000000000000000035cce280000000000000000161b86b7ffffffffffffffffec58727 <|
  consChunk 288 0x8000000000000000002cacdb7fffffffffffffffffc017187fffffffffffffffffa53495 <|
  consChunk 288 0x7fffffffffffffffffe923b38000000000000000001a01577fffffffffffffffffdd86ba <|
  consChunk 288 0x8000000000000000000b4afd7ffffffffffffffffff5a67f80000000000000000016d3c8 <|
  consChunk 288 0x7ffffffffffffffffff7e5e07ffffffffffffffffff43d718000000000000000000a048d <|
  consChunk 288 0x7fffffffffffffffffff8ce48000000000000000000b54e780000000000000000001e688 <|
  consChunk 288 0x7ffffffffffffffffffc8d82800000000000000000057d547ffffffffffffffffff8c818 <|
  consChunk 288 0x7ffffffffffffffffffaac327ffffffffffffffffffc90537ffffffffffffffffff8f65c <|
  consChunk 288 0x80000000000000007853010680000000000000006e30585d800000000000000000013b96 <|
  consChunk 288 0x800000000000000042231bd18000000000000000525c9c7880000000000000006dc686d8 <|
  consChunk 288 0x800000000000000004f3a5ac800000000000000028da41a780000000000000003732228d <|
  consChunk 288 0x80000000000000000f7879e580000000000000001896cdc08000000000000000213a21f1 <|
  consChunk 288 0x8000000000000000004848d280000000000000000af270d7800000000000000005dbe2d3 <|
  consChunk 288 0x800000000000000003574df98000000000000000011dbff0800000000000000008308241 <|
  consChunk 288 0x800000000000000003ef4be9800000000000000000626218800000000000000003d85608 <|
  consChunk 288 0x800000000000000000e32a0e800000000000000001edd762800000000000000000d19f1d <|
  consChunk 288 0x80000000000000000025f97080000000000000000093ccd2800000000000000000e8aaf2 <|
  0x80000000000001ef10fd7220800000000000001ea63f402180000000000000019b0be41c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1787` pass. -/
theorem node1787_first : firstCheck 1787 node1787 = true := by
  cega

/-- The fields `13` to `24` of the node `1787` pass. -/
theorem node1787_second : fieldsCheck 13 12 1787 node1787 = true := by
  cega

/-- The stored value of the node `1788`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1788 : ℕ :=
  consChunk 288 0x80000000000000000030db56800000000000000001545ad17ffffffffffffffffed18b91 <|
  consChunk 288 0x80000000000000000028b5787fffffffffffffffffc4becc7fffffffffffffffffaad7d9 <|
  consChunk 288 0x7fffffffffffffffffec0bf1800000000000000000186bbb7fffffffffffffffffe0e5ae <|
  consChunk 288 0x80000000000000000009f82c7ffffffffffffffffff78cd1800000000000000000142fe6 <|
  consChunk 288 0x7ffffffffffffffffff94cfa7ffffffffffffffffff483a5800000000000000000085b2c <|
  consChunk 288 0x80000000000000000000743c8000000000000000000a5e9980000000000000000002627a <|
  consChunk 288 0x7ffffffffffffffffffc2c8a8000000000000000000487e57ffffffffffffffffff8f06a <|
  consChunk 288 0x7ffffffffffffffffffb07e07ffffffffffffffffffc2e9f7ffffffffffffffffff998b1 <|
  consChunk 288 0x80000000000000009acc2f4880000000000000008c35efc78000000000000000000197b0 <|
  consChunk 288 0x800000000000000057cba63380000000000000006c18fcb780000000000000008e4458b1 <|
  consChunk 288 0x800000000000000006c60c8080000000000000003786eb8880000000000000004a37d5a4 <|
  consChunk 288 0x800000000000000015c1fd1a80000000000000002259337280000000000000002deb8e5c <|
  consChunk 288 0x800000000000000000508a2680000000000000000f8511eb80000000000000000850aaf5 <|
  consChunk 288 0x8000000000000000046f905b800000000000000001c279a080000000000000000b8905fd <|
  consChunk 288 0x80000000000000000582f6f48000000000000000006ccd89800000000000000005ad7118 <|
  consChunk 288 0x80000000000000000164e9ba80000000000000000277c5398000000000000000015080f1 <|
  consChunk 288 0x80000000000000000024eb5b800000000000000000eac1cb80000000000000000114298d <|
  0x800000000000020ed6ad2fb2800000000000001e3c1818f580000000000000019adc5b22

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1788` pass. -/
theorem node1788_first : firstCheck 1788 node1788 = true := by
  cega

/-- The fields `13` to `24` of the node `1788` pass. -/
theorem node1788_second : fieldsCheck 13 12 1788 node1788 = true := by
  cega

/-- The stored value of the node `1789`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1789 : ℕ :=
  consChunk 288 0x8000000000000000002f8d588000000000000000014ae5147ffffffffffffffffed9ebe7 <|
  consChunk 288 0x800000000000000000279fac7fffffffffffffffffc658b77fffffffffffffffffad2cec <|
  consChunk 288 0x7fffffffffffffffffec905680000000000000000017bf807fffffffffffffffffe1b771 <|
  consChunk 288 0x80000000000000000009b6df7ffffffffffffffffff7c0a380000000000000000013a864 <|
  consChunk 288 0x7ffffffffffffffffff976da7ffffffffffffffffff4d6088000000000000000000825f9 <|
  consChunk 288 0x800000000000000000006c968000000000000000000a1788800000000000000000024de2 <|
  consChunk 288 0x7ffffffffffffffffffc4acc800000000000000000046baf7ffffffffffffffffff92334 <|
  consChunk 288 0x7ffffffffffffffffffb2aa17ffffffffffffffffffc4cfb7ffffffffffffffffff9c4d3 <|
  consChunk 288 0x80000000000000008005fa13800000000000000072fe88c0800000000000000000018aa9 <|
  consChunk 288 0x80000000000000004b0605f180000000000000005b35d3c88000000000000000768b7458 <|
  consChunk 288 0x800000000000000005eec89b800000000000000030b6ffd8800000000000000040372970 <|
  consChunk 288 0x800000000000000013a064d580000000000000001eb3c27480000000000000002895138d <|
  consChunk 288 0x800000000000000000388dd380000000000000000e16dc8680000000000000000787c5be <|
  consChunk 288 0x800000000000000003c96a99800000000000000001b9e92080000000000000000a698c03 <|
  consChunk 288 0x800000000000000004f8656f8000000000000000004b73e68000000000000000054fd556 <|
  consChunk 288 0x80000000000000000160536480000000000000000207b06a8000000000000000014e13ff <|
  consChunk 288 0x80000000000000000023e3b0800000000000000000e6fd89800000000000000000d1c17a <|
  0x800000000000021216a5d3d3800000000000001dca39626880000000000000019b24c0c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1789` pass. -/
theorem node1789_first : firstCheck 1789 node1789 = true := by
  cega

/-- The fields `13` to `24` of the node `1789` pass. -/
theorem node1789_second : fieldsCheck 13 12 1789 node1789 = true := by
  cega

/-- The stored value of the node `1790`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1790 : ℕ :=
  consChunk 288 0x80000000000000000031acd080000000000000000145204b7ffffffffffffffffededd00 <|
  consChunk 288 0x8000000000000000002940d47fffffffffffffffffc511eb7fffffffffffffffffac6412 <|
  consChunk 288 0x7fffffffffffffffffead49180000000000000000017ef647fffffffffffffffffe021b7 <|
  consChunk 288 0x8000000000000000000a76f37ffffffffffffffffff65b43800000000000000000151e09 <|
  consChunk 288 0x7ffffffffffffffffff875f07ffffffffffffffffff533d3800000000000000000094f72 <|
  consChunk 288 0x7fffffffffffffffffff83e68000000000000000000a758c80000000000000000001b166 <|
  consChunk 288 0x7ffffffffffffffffffce0b0800000000000000000051c207ffffffffffffffffff95fc9 <|
  consChunk 288 0x7ffffffffffffffffffb17b07ffffffffffffffffffce3d27ffffffffffffffffff98190 <|
  consChunk 288 0x80000000000000003e2a3df18000000000000000376b94fd800000000000000000011aa3 <|
  consChunk 288 0x8000000000000000267793ce80000000000000002db6b23480000000000000003a435d12 <|
  consChunk 288 0x8000000000000000031f85fc80000000000000001a2582ca8000000000000000218ae6ff <|
  consChunk 288 0x80000000000000000ae01c10800000000000000010b3da4a800000000000000015a5aaff <|
  consChunk 288 0x800000000000000000140907800000000000000007dd3d3580000000000000000429960b <|
  consChunk 288 0x800000000000000001ef10838000000000000000010bce19800000000000000005c4786d <|
  consChunk 288 0x800000000000000002c510d180000000000000000019c6198000000000000000030efc48 <|
  consChunk 288 0x800000000000000000da1ac4800000000000000000fa642d800000000000000000ccd262 <|
  consChunk 288 0x80000000000000000022e24c8000000000000000008bcd2c800000000000000000586712 <|
  0x80000000000001dccfb66360800000000000001d5c5a853180000000000000019b46496a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1790` pass. -/
theorem node1790_first : firstCheck 1790 node1790 = true := by
  cega

/-- The fields `13` to `24` of the node `1790` pass. -/
theorem node1790_second : fieldsCheck 13 12 1790 node1790 = true := by
  cega

/-- The stored value of the node `1791`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1791 : ℕ :=
  consChunk 288 0x8000000000000000003649ec8000000000000000014217f87ffffffffffffffffee1448b <|
  consChunk 288 0x8000000000000000002cdb3c7fffffffffffffffffc1b2c57fffffffffffffffffa954fd <|
  consChunk 288 0x7fffffffffffffffffe776b880000000000000000018c0007fffffffffffffffffdccca4 <|
  consChunk 288 0x8000000000000000000bf1a27ffffffffffffffffff3cd2880000000000000000018058c <|
  consChunk 288 0x7ffffffffffffffffff69c4c7ffffffffffffffffff599668000000000000000000b776f <|
  consChunk 288 0x7ffffffffffffffffffdf83f8000000000000000000b4b9680000000000000000000b2cc <|
  consChunk 288 0x7ffffffffffffffffffdccee8000000000000000000661147ffffffffffffffffff9a322 <|
  consChunk 288 0x7ffffffffffffffffffadd957ffffffffffffffffffdd1af7ffffffffffffffffff8ed49 <|
  consChunk 288 0x80000000000000000bbf762680000000000000000ad25c5b8000000000000000000062f8 <|
  consChunk 288 0x80000000000000000880173f80000000000000000952fb1d80000000000000000b5b1967 <|
  consChunk 288 0x800000000000000000aa90ef800000000000000006a4ae22800000000000000007b3ef91 <|
  consChunk 288 0x800000000000000002cc53e8800000000000000003fc331f800000000000000004ce0c57 <|
  consChunk 288 0x8000000000000000000105c5800000000000000002085dab800000000000000001029c18 <|
  consChunk 288 0x8000000000000000006a2f8b800000000000000000490ad48000000000000000017872fb <|
  consChunk 288 0x800000000000000000bf61ab80000000000000000000ad25800000000000000000cafd91 <|
  consChunk 288 0x8000000000000000004292e38000000000000000002edcea800000000000000000383caa <|
  consChunk 288 0x80000000000000000021e70e80000000000000000024cc908000000000000000000c9d48 <|
  0x80000000000001df56e084a6800000000000001d0d7db84c800000000000000199c0c213

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1791` pass. -/
theorem node1791_first : firstCheck 1791 node1791 = true := by
  cega

/-- The fields `13` to `24` of the node `1791` pass. -/
theorem node1791_second : fieldsCheck 13 12 1791 node1791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
