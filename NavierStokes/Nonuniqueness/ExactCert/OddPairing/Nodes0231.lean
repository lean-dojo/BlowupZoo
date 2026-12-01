/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0219
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1848` to `1855` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1848` to `1855`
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

* `node1848` to `node1855`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1848_first`, `_second` to `node1855_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1848`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1848 : ℕ :=
  consChunk 288 0x8000000000000000000f5873800000000000000000387fdb7fffffffffffffffffcd61de <|
  consChunk 288 0x8000000000000000000c8def7ffffffffffffffffff0789d7fffffffffffffffffec5c07 <|
  consChunk 288 0x7ffffffffffffffffff79d8d8000000000000000000581707ffffffffffffffffff57c5c <|
  consChunk 288 0x80000000000000000003ed337ffffffffffffffffffabc2080000000000000000007d4d4 <|
  consChunk 288 0x7ffffffffffffffffffc16877ffffffffffffffffffe86a380000000000000000004a978 <|
  consChunk 288 0x7ffffffffffffffffffdd57d8000000000000000000310c87ffffffffffffffffffefbfa <|
  consChunk 288 0x80000000000000000000a72b80000000000000000002b14a7fffffffffffffffffff1e8b <|
  consChunk 288 0x7ffffffffffffffffffec7a880000000000000000000b04b7ffffffffffffffffffe06cf <|
  consChunk 288 0x80000000000000009d19637880000000000000008e55fc2a7fffffffffffffffffff4162 <|
  consChunk 288 0x800000000000000059b49d4880000000000000006df3f8d780000000000000009083fa6a <|
  consChunk 288 0x800000000000000006d2f5b880000000000000003917d35780000000000000004be82986 <|
  consChunk 288 0x80000000000000001650a4048000000000000000230c9ee680000000000000002e918f22 <|
  consChunk 288 0x80000000000000000050c11180000000000000000fe9793e8000000000000000087a2a7f <|
  consChunk 288 0x800000000000000004856588800000000000000001ca4d4680000000000000000bd24efb <|
  consChunk 288 0x800000000000000005ac35af8000000000000000006d6f9b800000000000000005cba94f <|
  consChunk 288 0x8000000000000000016e90ba80000000000000000281692e80000000000000000155a2e8 <|
  consChunk 288 0x8000000000000000000531f3800000000000000000ece41280000000000000000119588f <|
  0x8000000000000002189d29ce800000000000000bf09784008000000000000000001250dd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1848` pass. -/
theorem node1848_first : firstCheck 1848 node1848 = true := by
  cega

/-- The fields `13` to `24` of the node `1848` pass. -/
theorem node1848_second : fieldsCheck 13 12 1848 node1848 = true := by
  cega

/-- The stored value of the node `1849`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1849 : ℕ :=
  consChunk 288 0x8000000000000000000ea32f800000000000000000363f377fffffffffffffffffcf6a27 <|
  consChunk 288 0x8000000000000000000bfbbd7ffffffffffffffffff128f67fffffffffffffffffed3631 <|
  consChunk 288 0x7ffffffffffffffffff804768000000000000000000544367ffffffffffffffffff5f73c <|
  consChunk 288 0x80000000000000000003bd6e7ffffffffffffffffffafdac8000000000000000000776d3 <|
  consChunk 288 0x7ffffffffffffffffffc47087ffffffffffffffffffe947a800000000000000000047016 <|
  consChunk 288 0x7ffffffffffffffffffdf2b080000000000000000002ed1a7fffffffffffffffffff0b1c <|
  consChunk 288 0x800000000000000000009c3c8000000000000000000290307fffffffffffffffffff26a6 <|
  consChunk 288 0x7ffffffffffffffffffed55580000000000000000000a5417ffffffffffffffffffe1dfa <|
  consChunk 288 0x800000000000000082a020ed8000000000000000756f59177fffffffffffffffffff4c4b <|
  consChunk 288 0x80000000000000004c679c7980000000000000005cce9358800000000000000078d16182 <|
  consChunk 288 0x800000000000000005efe13880000000000000003192e57580000000000000004144f87c <|
  consChunk 288 0x800000000000000013ce7b9180000000000000001eeb753f800000000000000028c4a542 <|
  consChunk 288 0x8000000000000000003b426a80000000000000000e31bafb8000000000000000078ea1cb <|
  consChunk 288 0x800000000000000003d975e2800000000000000001b334ae80000000000000000a7ff8dd <|
  consChunk 288 0x80000000000000000507b4a08000000000000000004f8a5b8000000000000000054c4813 <|
  consChunk 288 0x8000000000000000015ce32480000000000000000212f15480000000000000000147a923 <|
  consChunk 288 0x80000000000000000004ffe6800000000000000000e1dec7800000000000000000db093d <|
  0x80000000000000021955c223800000000000000b95a1d45280000000000000000011f885

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1849` pass. -/
theorem node1849_first : firstCheck 1849 node1849 = true := by
  cega

/-- The fields `13` to `24` of the node `1849` pass. -/
theorem node1849_second : fieldsCheck 13 12 1849 node1849 = true := by
  cega

/-- The stored value of the node `1850`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1850 : ℕ :=
  consChunk 288 0x8000000000000000000cb65380000000000000000032cd1e7fffffffffffffffffd29028 <|
  consChunk 288 0x8000000000000000000a72f87ffffffffffffffffff2dd047fffffffffffffffffef2771 <|
  consChunk 288 0x7ffffffffffffffffff9392e80000000000000000004ba1d7ffffffffffffffffff74d04 <|
  consChunk 288 0x8000000000000000000331d17ffffffffffffffffffbd1fe80000000000000000006632f <|
  consChunk 288 0x7ffffffffffffffffffce2a77ffffffffffffffffffe9d0580000000000000000003b905 <|
  consChunk 288 0x7ffffffffffffffffffe6122800000000000000000028eee7fffffffffffffffffff4b83 <|
  consChunk 288 0x8000000000000000000065c08000000000000000000225b27fffffffffffffffffff2a83 <|
  consChunk 288 0x7ffffffffffffffffffef5e5800000000000000000006e5a7ffffffffffffffffffe5cad <|
  consChunk 288 0x80000000000000003f3c36d28000000000000000389c99707fffffffffffffffffff7b12 <|
  consChunk 288 0x8000000000000000268f749a80000000000000002e076bab80000000000000003b04d658 <|
  consChunk 288 0x800000000000000003110f8c800000000000000019ef97b28000000000000000216e25f8 <|
  consChunk 288 0x80000000000000000aa36ce88000000000000000105eee8f800000000000000015443907 <|
  consChunk 288 0x80000000000000000016cd32800000000000000007ab66708000000000000000040e3f37 <|
  consChunk 288 0x800000000000000001eff6e2800000000000000000fc6714800000000000000005a375f9 <|
  consChunk 288 0x800000000000000002b671c28000000000000000001dd690800000000000000002f09e89 <|
  consChunk 288 0x800000000000000000cda227800000000000000000ff5d55800000000000000000bffed4 <|
  consChunk 288 0x80000000000000000004cf7180000000000000000083065e8000000000000000005f44bd <|
  0x8000000000000001ad897cc3800000000000000b3c1b5df780000000000000000011a153

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1850` pass. -/
theorem node1850_first : firstCheck 1850 node1850 = true := by
  cega

/-- The fields `13` to `24` of the node `1850` pass. -/
theorem node1850_second : fieldsCheck 13 12 1850 node1850 = true := by
  cega

/-- The stored value of the node `1851`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1851 : ℕ :=
  consChunk 288 0x80000000000000000009f5658000000000000000002e8e617fffffffffffffffffd67534 <|
  consChunk 288 0x8000000000000000000842577ffffffffffffffffff541ad7ffffffffffffffffff1d654 <|
  consChunk 288 0x7ffffffffffffffffffafa1b80000000000000000003fbc67ffffffffffffffffff937ee <|
  consChunk 288 0x8000000000000000000267b77ffffffffffffffffffd0a6a80000000000000000004d3ba <|
  consChunk 288 0x7ffffffffffffffffffdc7557ffffffffffffffffffea1ca80000000000000000002ac32 <|
  consChunk 288 0x7fffffffffffffffffff070d8000000000000000000208f57fffffffffffffffffffad84 <|
  consChunk 288 0x8000000000000000000011868000000000000000000189207fffffffffffffffffff2b66 <|
  consChunk 288 0x7fffffffffffffffffff234e8000000000000000000019797ffffffffffffffffffeb64c <|
  consChunk 288 0x80000000000000000a2a741b800000000000000009b730f97fffffffffffffffffffc25d <|
  consChunk 288 0x8000000000000000071b8b43800000000000000007eea54d800000000000000009c202b7 <|
  consChunk 288 0x80000000000000000093028f800000000000000005713af180000000000000000667ea24 <|
  consChunk 288 0x8000000000000000024ad8b58000000000000000034e80b5800000000000000004106ed3 <|
  consChunk 288 0x800000000000000000015215800000000000000001a9ecfb800000000000000000d6d237 <|
  consChunk 288 0x800000000000000000597eb88000000000000000003bb16880000000000000000134d391 <|
  consChunk 288 0x8000000000000000009b9e58800000000000000000011af4800000000000000000a69438 <|
  consChunk 288 0x8000000000000000003585288000000000000000002880098000000000000000002de981 <|
  consChunk 288 0x80000000000000000004a08a8000000000000000001e62ab8000000000000000000b3d24 <|
  0x800000000000000175a436fa800000000000000b088c86c8800000000000000000114b44

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1851` pass. -/
theorem node1851_first : firstCheck 1851 node1851 = true := by
  cega

/-- The fields `13` to `24` of the node `1851` pass. -/
theorem node1851_second : fieldsCheck 13 12 1851 node1851 = true := by
  cega

/-- The stored value of the node `1852`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1852 : ℕ :=
  consChunk 288 0x80000000000000000006ee688000000000000000002a134b7fffffffffffffffffda9233 <|
  consChunk 288 0x80000000000000000005da357ffffffffffffffffff7e04f7ffffffffffffffffff4c30f <|
  consChunk 288 0x7ffffffffffffffffffce9a7800000000000000000032c667ffffffffffffffffffb545b <|
  consChunk 288 0x8000000000000000000188f47ffffffffffffffffffe6454800000000000000000031b03 <|
  consChunk 288 0x7ffffffffffffffffffec4767ffffffffffffffffffea4f78000000000000000000182a0 <|
  consChunk 288 0x7fffffffffffffffffffbfac8000000000000000000175dc800000000000000000001acf <|
  consChunk 288 0x7fffffffffffffffffffb33c80000000000000000000dbc47fffffffffffffffffff2b18 <|
  consChunk 288 0x7fffffffffffffffffff54ed7fffffffffffffffffffba6d7fffffffffffffffffff18d7 <|
  consChunk 288 0x80000000000000000ecad6b480000000000000000f0ef56e8000000000000000000011f7 <|
  consChunk 288 0x800000000000000007ab5ea8800000000000000009a101df80000000000000000d487bd8 <|
  consChunk 288 0x8000000000000000008206d3800000000000000004bae56580000000000000000634b1b0 <|
  consChunk 288 0x8000000000000000018f866b8000000000000000026438cc8000000000000000033fe04a <|
  consChunk 288 0x8000000000000000000c693780000000000000000111137f800000000000000000890e94 <|
  consChunk 288 0x80000000000000000061af838000000000000000000ee2cb800000000000000000cff373 <|
  consChunk 288 0x8000000000000000006cae5a80000000000000000010d3f58000000000000000004ce250 <|
  consChunk 288 0x8000000000000000001064508000000000000000003de3b4800000000000000000092c6e <|
  consChunk 288 0x80000000000000000004732880000000000000000006b60f80000000000000000023460d <|
  0x80000000000000017a2eedcf800000000000000aeba46e1080000000000000000010f655

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1852` pass. -/
theorem node1852_first : firstCheck 1852 node1852 = true := by
  cega

/-- The fields `13` to `24` of the node `1852` pass. -/
theorem node1852_second : fieldsCheck 13 12 1852 node1852 = true := by
  cega

/-- The stored value of the node `1853`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1853 : ℕ :=
  consChunk 288 0x80000000000000000004399b80000000000000000025f6c77fffffffffffffffffde565c <|
  consChunk 288 0x80000000000000000003b3117ffffffffffffffffffa39ac7ffffffffffffffffff76484 <|
  consChunk 288 0x7ffffffffffffffffffea3818000000000000000000271c57ffffffffffffffffffd376f <|
  consChunk 288 0x80000000000000000000c2597fffffffffffffffffff9852800000000000000000019198 <|
  consChunk 288 0x7fffffffffffffffffffa5e97ffffffffffffffffffea8e2800000000000000000007978 <|
  consChunk 288 0x80000000000000000000638f80000000000000000000f23d800000000000000000007b7d <|
  consChunk 288 0x7fffffffffffffffffff5ff78000000000000000000041547fffffffffffffffffff2b84 <|
  consChunk 288 0x7fffffffffffffffffff81807fffffffffffffffffff66707fffffffffffffffffff70fe <|
  consChunk 288 0x800000000000000048f41e13800000000000000043e970cb800000000000000000005880 <|
  consChunk 288 0x8000000000000000277ed6ec800000000000000031717a5780000000000000004259b81c <|
  consChunk 288 0x800000000000000002ea248780000000000000001825248e800000000000000020bda917 <|
  consChunk 288 0x800000000000000008f62e3280000000000000000e46a6be80000000000000001366082d <|
  consChunk 288 0x8000000000000000002ede578000000000000000064faedd8000000000000000035eecb7 <|
  consChunk 288 0x800000000000000001fe840a80000000000000000099c419800000000000000004bce71d <|
  consChunk 288 0x80000000000000000249f2378000000000000000003fec43800000000000000002290197 <|
  consChunk 288 0x8000000000000000007b53c68000000000000000012c70588000000000000000006f500d <|
  consChunk 288 0x8000000000000000000447408000000000000000004f37d380000000000000000092c2ad <|
  0x80000000000000018f54dc3f800000000000000acd82ab9280000000000000000010a285

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1853` pass. -/
theorem node1853_first : firstCheck 1853 node1853 = true := by
  cega

/-- The fields `13` to `24` of the node `1853` pass. -/
theorem node1853_second : fieldsCheck 13 12 1853 node1853 = true := by
  cega

/-- The stored value of the node `1854`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1854 : ℕ :=
  consChunk 288 0x80000000000000000002584480000000000000000022bc807fffffffffffffffffe146db <|
  consChunk 288 0x8000000000000000000233407ffffffffffffffffffbe1b77ffffffffffffffffff94633 <|
  consChunk 288 0x7fffffffffffffffffffd27b80000000000000000001ebfe7ffffffffffffffffffe8665 <|
  consChunk 288 0x8000000000000000000039ea8000000000000000000069be8000000000000000000082b1 <|
  consChunk 288 0x800000000000000000003f677ffffffffffffffffffeaf8a7fffffffffffffffffffc4ae <|
  consChunk 288 0x80000000000000000000d13a80000000000000000000966280000000000000000000bb4d <|
  consChunk 288 0x7fffffffffffffffffff29997fffffffffffffffffffd8247fffffffffffffffffff2e4c <|
  consChunk 288 0x7fffffffffffffffffffa1277fffffffffffffffffff2f887fffffffffffffffffffae59 <|
  consChunk 288 0x800000000000000088718f9580000000000000007c77dbf3800000000000000000008736 <|
  consChunk 288 0x80000000000000004c22b5f680000000000000005e57e8cb80000000000000007cf53c65 <|
  consChunk 288 0x800000000000000005cd7fa280000000000000002f81480280000000000000003ff2266f <|
  consChunk 288 0x8000000000000000125465e980000000000000001d14b7188000000000000000271e252d <|
  consChunk 288 0x8000000000000000004c47d980000000000000000d074e8c800000000000000006fd122d <|
  consChunk 288 0x800000000000000003d92fde80000000000000000168d431800000000000000009b6bc3d <|
  consChunk 288 0x800000000000000004a53c758000000000000000006788c3800000000000000004aec9ba <|
  consChunk 288 0x8000000000000000011cfc6d8000000000000000022e6b278000000000000000010b70ba <|
  consChunk 288 0x800000000000000000041cc8800000000000000000bbcb73800000000000000000fd47cf <|
  0x8000000000000001dfef4678800000000000000aa9808443800000000000000000104fd2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1854` pass. -/
theorem node1854_first : firstCheck 1854 node1854 = true := by
  cega

/-- The fields `13` to `24` of the node `1854` pass. -/
theorem node1854_second : fieldsCheck 13 12 1854 node1854 = true := by
  cega

/-- The stored value of the node `1855`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1855 : ℕ :=
  consChunk 288 0x8000000000000000000199ab80000000000000000020b54c7fffffffffffffffffe3188b <|
  consChunk 288 0x80000000000000000001998c7ffffffffffffffffffc96227ffffffffffffffffffa2095 <|
  consChunk 288 0x80000000000000000000425c80000000000000000001aec97fffffffffffffffffff0986 <|
  consChunk 288 0x8000000000000000000006ef80000000000000000000b363800000000000000000001c7b <|
  consChunk 288 0x8000000000000000000075c77ffffffffffffffffffeba297fffffffffffffffffff8429 <|
  consChunk 288 0x80000000000000000000f42280000000000000000000713080000000000000000000cdd8 <|
  consChunk 288 0x7fffffffffffffffffff1b167fffffffffffffffffffb2d47fffffffffffffffffff3470 <|
  consChunk 288 0x7fffffffffffffffffffaf0c7fffffffffffffffffff20bf7fffffffffffffffffffc6d5 <|
  consChunk 288 0x800000000000000098c9271e800000000000000089fd9301800000000000000000009509 <|
  consChunk 288 0x80000000000000005749189780000000000000006b35368c80000000000000008ca88f01 <|
  consChunk 288 0x800000000000000006c91a848000000000000000377a45dc80000000000000004a023a82 <|
  consChunk 288 0x800000000000000015e9d1d38000000000000000228fa4f780000000000000002e1aa619 <|
  consChunk 288 0x8000000000000000004c68e980000000000000000fa9218a800000000000000008657b22 <|
  consChunk 288 0x800000000000000004692eb8800000000000000001d0dcc580000000000000000b9f823f <|
  consChunk 288 0x8000000000000000058b3f418000000000000000006703ac800000000000000005c81390 <|
  consChunk 288 0x8000000000000000016fa0ff8000000000000000026e9a9e8000000000000000015c7e3a <|
  consChunk 288 0x80000000000000000003f3b5800000000000000000f2b54a8000000000000000010ad017 <|
  0x80000000000000021fb49627800000000000000a7c83d3118000000000000000000ffe39

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1855` pass. -/
theorem node1855_first : firstCheck 1855 node1855 = true := by
  cega

/-- The fields `13` to `24` of the node `1855` pass. -/
theorem node1855_second : fieldsCheck 13 12 1855 node1855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
