/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0652
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5312` to `5319` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5312` to `5319`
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

* `node5312` to `node5319`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5312_first`, `_second` to `node5319_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5312`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5312 : ℕ :=
  consChunk 288 0x8000000000000006a423644c800000000000001c27f9c8df7fffffffffffffc6934b0bd7 <|
  consChunk 288 0x80000000000000047cebb2a97ffffffffffffff9311d968b7ffffffffffffff7acdf6ba1 <|
  consChunk 288 0x7ffffffffffffffd7520aa2580000000000000031971ece97ffffffffffffffc52dc3557 <|
  consChunk 288 0x800000000000000155b7b2947ffffffffffffffeb641558c8000000000000002b46af58b <|
  consChunk 288 0x7ffffffffffffffef8bf45777ffffffffffffffefe01073d80000000000000014ef6a332 <|
  consChunk 288 0x7fffffffffffffffaf5fdd19800000000000000134b6ad33800000000000000001ff3768 <|
  consChunk 288 0x7fffffffffffffffd1d00ba28000000000000000b59d11557fffffffffffffff69d2c01b <|
  consChunk 288 0x7fffffffffffffff7d1e08247fffffffffffffffd9a033db7fffffffffffffff3ca2e340 <|
  consChunk 288 0x800000000008623bb4d25f0280000000013406686421346f7ffffffffffffffff7fd5b4e <|
  consChunk 288 0x80000000000005a2af6ecab9800000000000461dcb96c625800000000000351c80790865 <|
  consChunk 288 0x80000000000016b9dd6e7d1f8000000000000272ae95eb128000000000000f0f75b886b5 <|
  consChunk 288 0x8000000000000200ef2ff11180000000000000623b4e1f7a8000000000000769ff8a1f6e <|
  consChunk 288 0x80000000000000285d45b201800000000000001d8aabe75a800000000000000a8e6b0b98 <|
  consChunk 288 0x8000000000000016c42f51908000000000000002809d1b958000000000000078bb946ffa <|
  consChunk 288 0x800000000000001598f3bdfe8000000000000040c60107798000000000000003f0c997a2 <|
  consChunk 288 0x8000000000000006efb8328f800000000000000c3326b368800000000000000e55cd4c7d <|
  consChunk 288 0x800000000000000362ef149a8000000000000003846ddc1c80000000000000202f546c3f <|
  0x800000000000b359460bfcb580000000000046d9aec7896a8000000000000000366af7bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5312` pass. -/
theorem node5312_first : firstCheck 5312 node5312 = true := by
  cega

/-- The fields `13` to `24` of the node `5312` pass. -/
theorem node5312_second : fieldsCheck 13 12 5312 node5312 = true := by
  cega

/-- The stored value of the node `5313`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5313 : ℕ :=
  consChunk 288 0x80000000000000068b4b1eed800000000000001bb078a05f7fffffffffffffc75f524b11 <|
  consChunk 288 0x80000000000000046b38ed767ffffffffffffff94bb7ab7e7ffffffffffffff7cea7d780 <|
  consChunk 288 0x7ffffffffffffffd7ef25b4880000000000000030d8fcb367ffffffffffffffc612c09bf <|
  consChunk 288 0x8000000000000001509828a07ffffffffffffffebb0af2868000000000000002aa12e8dc <|
  consChunk 288 0x7ffffffffffffffefc9324097fffffffffffffff022bd24880000000000000014a1582d9 <|
  consChunk 288 0x7fffffffffffffffb05a871880000000000000012ffd2b3e800000000000000001cbaf85 <|
  consChunk 288 0x7fffffffffffffffd2b033318000000000000000b2fb00527fffffffffffffff6c473bee <|
  consChunk 288 0x7fffffffffffffff7f2a81407fffffffffffffffda6d27e87fffffffffffffff3f9cf37f <|
  consChunk 288 0x80000000000850514187abbe80000000013209625fb2eb097ffffffffffffffff7f82adf <|
  consChunk 288 0x800000000000059d20eef2dc8000000000004544d5021b7580000000000034fc01de1a2d <|
  consChunk 288 0x800000000000169cd4f2e6da8000000000000265dd8f9ffb8000000000000ed6121a6da7 <|
  consChunk 288 0x80000000000001f90ccd00018000000000000060f8e73dfe800000000000074fdfbda3b4 <|
  consChunk 288 0x80000000000000278c86c9d0800000000000001cbc1916e9800000000000000a506229cd <|
  consChunk 288 0x80000000000000162cc322c580000000000000027d1232d98000000000000076685a0100 <|
  consChunk 288 0x800000000000001511f8747e800000000000003fdaf278b68000000000000003d1c5a9bc <|
  consChunk 288 0x8000000000000006e184acb5800000000000000be284eca5800000000000000e4430357a <|
  consChunk 288 0x800000000000000354ed6e0080000000000000037f352742800000000000001faa4ff97e <|
  0x800000000000b3053896ec62800000000000468d723ae5378000000000000000362fb2e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5313` pass. -/
theorem node5313_first : firstCheck 5313 node5313 = true := by
  cega

/-- The fields `13` to `24` of the node `5313` pass. -/
theorem node5313_second : fieldsCheck 13 12 5313 node5313 = true := by
  cega

/-- The stored value of the node `5314`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5314 : ℕ :=
  consChunk 288 0x8000000000000006736634d9800000000000001b3baf2dbb7fffffffffffffc827d08bd4 <|
  consChunk 288 0x80000000000000045a43454d7ffffffffffffff965691ba97ffffffffffffff7ef59a355 <|
  consChunk 288 0x7ffffffffffffffd883cdd7580000000000000030202d2ac7ffffffffffffffc6eda86a7 <|
  consChunk 288 0x80000000000000014bb734ce7ffffffffffffffebf7dfb108000000000000002a0393aa1 <|
  consChunk 288 0x7fffffffffffffff00267c107fffffffffffffff0646402280000000000000014581d9b8 <|
  consChunk 288 0x7fffffffffffffffb12d362980000000000000012b72b9e680000000000000000183c89e <|
  consChunk 288 0x7fffffffffffffffd39f661d8000000000000000b0853ada7fffffffffffffff6eb29326 <|
  consChunk 288 0x7fffffffffffffff812575597fffffffffffffffdb4987ac7fffffffffffffff427805d1 <|
  consChunk 288 0x8000000000083e7d958ce44080000000013010785c9950457ffffffffffffffff7e34f38 <|
  consChunk 288 0x800000000000059782d61b39800000000000446a50e7347880000000000034dc813713cd <|
  consChunk 288 0x80000000000016805aea70f1800000000000025878c44b3e8000000000000e9b8a6ec656 <|
  consChunk 288 0x80000000000001f0d6809b47800000000000005f998cc6cd8000000000000734fc452d3a <|
  consChunk 288 0x8000000000000026c1b66705800000000000001bd7bfcecd800000000000000a0afc0219 <|
  consChunk 288 0x80000000000000158d90ec6e800000000000000279aa5a198000000000000073f334be7a <|
  consChunk 288 0x80000000000000147fea10a8800000000000003ef5767a108000000000000003ad54dca6 <|
  consChunk 288 0x8000000000000006d70347ef800000000000000b8e472fe4800000000000000e30616a80 <|
  consChunk 288 0x8000000000000003472a470680000000000000037befb184800000000000001f23fbd09e <|
  0x800000000000b2b14d20686f800000000000464194ea99a6800000000000000035f4d5b6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5314` pass. -/
theorem node5314_first : firstCheck 5314 node5314 = true := by
  cega

/-- The fields `13` to `24` of the node `5314` pass. -/
theorem node5314_second : fieldsCheck 13 12 5314 node5314 = true := by
  cega

/-- The stored value of the node `5315`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5315 : ℕ :=
  consChunk 288 0x80000000000000065c102a9b800000000000001ac92e90257fffffffffffffc8ed306eac <|
  consChunk 288 0x800000000000000449bb29ed7ffffffffffffff97e86a2347ffffffffffffff80f504743 <|
  consChunk 288 0x7ffffffffffffffd914264988000000000000002f6b1baa47ffffffffffffffc7c2e24da <|
  consChunk 288 0x800000000000000146f7674b7ffffffffffffffec3c9ab05800000000000000296a3e098 <|
  consChunk 288 0x7fffffffffffffff039badb37fffffffffffffff0a4ef70480000000000000014113bf5c <|
  consChunk 288 0x7fffffffffffffffb1f18fb68000000000000001270459d08000000000000000013728e4 <|
  consChunk 288 0x7fffffffffffffffd48fdea68000000000000000ae2462227fffffffffffffff71137b57 <|
  consChunk 288 0x7fffffffffffffff8314c2587fffffffffffffffdc2789c67fffffffffffffff4540faec <|
  consChunk 288 0x8000000000082ccd0656feb780000000012e1b6447f2b5357ffffffffffffffff7ca3aca <|
  consChunk 288 0x8000000000000591c9d0de9b80000000000043907887d64c80000000000034bd154ea004 <|
  consChunk 288 0x800000000000166435603bb0800000000000024ae0a4004a8000000000000e60d6b2e615 <|
  consChunk 288 0x80000000000001e885d38368800000000000005e2c9743048000000000000719e52fde30 <|
  consChunk 288 0x8000000000000025fc1b1acd800000000000001aea801d758000000000000009c2947a90 <|
  consChunk 288 0x8000000000000014eb4610668000000000000002772c58d8800000000000007171f0ca54 <|
  consChunk 288 0x8000000000000013e96c5194800000000000003e14f3ce6b8000000000000003875d7a0d <|
  consChunk 288 0x8000000000000006cf3917d4800000000000000b389c0c78800000000000000e1c2426d0 <|
  consChunk 288 0x800000000000000339a46cee80000000000000037a14d95f800000000000001e9dcbbc67 <|
  0x800000000000b25d753a564980000000000045f60bcd77ab800000000000000035ba671d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5315` pass. -/
theorem node5315_first : firstCheck 5315 node5315 = true := by
  cega

/-- The fields `13` to `24` of the node `5315` pass. -/
theorem node5315_second : fieldsCheck 13 12 5315 node5315 = true := by
  cega

/-- The stored value of the node `5316`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5316 : ℕ :=
  consChunk 288 0x800000000000000644de6d4a800000000000001a58811b187fffffffffffffc9afe23396 <|
  consChunk 288 0x8000000000000004394c2db77ffffffffffffff9976a25997ffffffffffffff82eed0edf <|
  consChunk 288 0x7ffffffffffffffd9a4903048000000000000002eb8195ef7ffffffffffffffc8971c0a0 <|
  consChunk 288 0x80000000000000014239b1387ffffffffffffffec820007880000000000000028d152387 <|
  consChunk 288 0x7fffffffffffffff0717241b7fffffffffffffff0e448d3380000000000000013ca0bbc2 <|
  consChunk 288 0x7fffffffffffffffb2c2c5088000000000000001229de43e800000000000000000f642f5 <|
  consChunk 288 0x7fffffffffffffffd5731de48000000000000000abbf9fa47fffffffffffffff73689ea3 <|
  consChunk 288 0x7fffffffffffffff84feb5567fffffffffffffffdcf89dc17fffffffffffffff48058013 <|
  consChunk 288 0x8000000000081b4def6581f280000000012c29d3f1c355e97ffffffffffffffff7b907b4 <|
  consChunk 288 0x800000000000058beae726cf80000000000042b9ebd21ff1800000000000349cc3b57e92 <|
  consChunk 288 0x80000000000016481e537ab0800000000000023d82713fd18000000000000e27195b71ee <|
  consChunk 288 0x80000000000001e05b1dded1800000000000005cbf4f521c80000000000006ff3f811031 <|
  consChunk 288 0x80000000000000253ad07554800000000000001a00b2634e80000000000000097abf2aae <|
  consChunk 288 0x80000000000000144b3a6d0b800000000000000275abf536800000000000006efc6803b0 <|
  consChunk 288 0x800000000000001355727cbc800000000000003d389d669f800000000000000362cc8b68 <|
  consChunk 288 0x8000000000000006c83dabc4800000000000000ae4186920800000000000000e08e932e1 <|
  consChunk 288 0x80000000000000032c5ab3868000000000000003788c1adf800000000000001e199d60d5 <|
  0x800000000000b209acbfb90480000000000045aad31fdced800000000000000035806865

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5316` pass. -/
theorem node5316_first : firstCheck 5316 node5316 = true := by
  cega

/-- The fields `13` to `24` of the node `5316` pass. -/
theorem node5316_second : fieldsCheck 13 12 5316 node5316 = true := by
  cega

/-- The stored value of the node `5317`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5317 : ℕ :=
  consChunk 288 0x80000000000000062d76ec018000000000000019e94175e97fffffffffffffca704631e3 <|
  consChunk 288 0x800000000000000428aeed577ffffffffffffff9b05fc5757ffffffffffffff84e82b5dc <|
  consChunk 288 0x7ffffffffffffffda38bb7ef8000000000000002e05b71ce7ffffffffffffffc96e4b121 <|
  consChunk 288 0x80000000000000013d6400f67ffffffffffffffeccab07e680000000000000028358c4d8 <|
  consChunk 288 0x7fffffffffffffff0ab78ab67fffffffffffffff1225ea2e80000000000000013804dd9e <|
  consChunk 288 0x7fffffffffffffffb3b7b89a80000000000000011e2e4f4b800000000000000000cec8cc <|
  consChunk 288 0x7fffffffffffffffd63d10428000000000000000a941f6157fffffffffffffff75b0f0dd <|
  consChunk 288 0x7fffffffffffffff86e8b78d7fffffffffffffffddb094937fffffffffffffff4ad128a0 <|
  consChunk 288 0x8000000000080a0d88ecd09280000000012a3b79482f91a97ffffffffffffffff7b9daeb <|
  consChunk 288 0x8000000000000585e727d09680000000000041e929409e1b800000000000347ac7772f8a <|
  consChunk 288 0x800000000000162bd38daaba8000000000000230c5c131d78000000000000def67139ba6 <|
  consChunk 288 0x80000000000001d8914d9ee2800000000000005b5d09e44a80000000000006e5a5550d8e <|
  consChunk 288 0x80000000000000247d04655c800000000000001924b8bc1480000000000000093630011a <|
  consChunk 288 0x8000000000000013b2c250b58000000000000002749ac3f4800000000000006ca843618c <|
  consChunk 288 0x8000000000000012ca31a3c3800000000000003c5fb227ca800000000000000341557289 <|
  consChunk 288 0x8000000000000006bfb40911800000000000000a93784453800000000000000df78cae5d <|
  consChunk 288 0x80000000000000031f4bf4ff800000000000000375f49c4a800000000000001d997b2cc9 <|
  0x800000000000b1b5ffc294d5800000000000455ff27d451c80000000000000003546d226

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5317` pass. -/
theorem node5317_first : firstCheck 5317 node5317 = true := by
  cega

/-- The fields `13` to `24` of the node `5317` pass. -/
theorem node5317_second : fieldsCheck 13 12 5317 node5317 = true := by
  cega

/-- The stored value of the node `5318`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5318 : ℕ :=
  consChunk 288 0x800000000000000615a2db7a80000000000000197b2df8277fffffffffffffcb2e9af6c0 <|
  consChunk 288 0x800000000000000417b7efd47ffffffffffffff9c9961b7a7ffffffffffffff86e4466c1 <|
  consChunk 288 0x7ffffffffffffffdad2e10678000000000000002d531083c7ffffffffffffffca4ad8d95 <|
  consChunk 288 0x80000000000000013866b6627ffffffffffffffed184010d8000000000000002794ef02a <|
  consChunk 288 0x7fffffffffffffff0e8f58857fffffffffffffff15f294a88000000000000001332a4ba8 <|
  consChunk 288 0x7fffffffffffffffb4de23e4800000000000000119ab3900800000000000000000c8c214 <|
  consChunk 288 0x7fffffffffffffffd6e6a23b8000000000000000a69ead087fffffffffffffff77ebf36a <|
  consChunk 288 0x7fffffffffffffff88d630647fffffffffffffffde483b7c7fffffffffffffff4dab04b6 <|
  consChunk 288 0x800000000007f91506a6895f800000000128501978f6b6737ffffffffffffffff7d2bbde <|
  consChunk 288 0x800000000000057fd5d78c9280000000000041200f2e8ed18000000000003456c947465d <|
  consChunk 288 0x800000000000160f25cae77c8000000000000224fdfaa56a8000000000000dba94ad96d7 <|
  consChunk 288 0x80000000000001d154ef2c01800000000000005a123bb78180000000000006cd8bc01cd1 <|
  consChunk 288 0x8000000000000023c21c78d780000000000000185f7407338000000000000008f794ab3c <|
  consChunk 288 0x80000000000000132690863d8000000000000002735758a3800000000000006a864a8f05 <|
  consChunk 288 0x80000000000000124cb4f114800000000000003b899e14588000000000000003243cee89 <|
  consChunk 288 0x8000000000000006b3a56135800000000000000a49403709800000000000000de87faa85 <|
  consChunk 288 0x8000000000000003127711cf8000000000000003712e57f1800000000000001d1f308391 <|
  0x800000000000b1628409b3ee800000000000451578b4fa528000000000000000350d9776

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5318` pass. -/
theorem node5318_first : firstCheck 5318 node5318 = true := by
  cega

/-- The fields `13` to `24` of the node `5318` pass. -/
theorem node5318_second : fieldsCheck 13 12 5318 node5318 = true := by
  cega

/-- The stored value of the node `5319`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5319 : ℕ :=
  consChunk 288 0x8000000000000005fd59a5aa80000000000000190e3422c47fffffffffffffcbeaf2d87f <|
  consChunk 288 0x8000000000000004066054987ffffffffffffff9e315095a7ffffffffffffff88e3bba88 <|
  consChunk 288 0x7ffffffffffffffdb734fc618000000000000002c9ff85847ffffffffffffffcb2d27123 <|
  consChunk 288 0x8000000000000001333fc6267ffffffffffffffed6ae3e8180000000000000026ef2a448 <|
  consChunk 288 0x7fffffffffffffff12a111227fffffffffffffff19aadcd780000000000000012e0db467 <|
  consChunk 288 0x7fffffffffffffffb637c5f280000000000000011512f832800000000000000000e4e452 <|
  consChunk 288 0x7fffffffffffffffd76f38e98000000000000000a3d3e6717fffffffffffffff7a19d96f <|
  consChunk 288 0x7fffffffffffffff8ac7d9807fffffffffffffffdebedb7f7fffffffffffffff5094386b <|
  consChunk 288 0x800000000007e8678f9824498000000001266797b38411877ffffffffffffffff804560b <|
  consChunk 288 0x8000000000000579e247215b800000000000405f77b90a7c8000000000003430f17822be <|
  consChunk 288 0x80000000000015f203291ce6800000000000021a5c7f0d728000000000000d890de7c1a4 <|
  consChunk 288 0x80000000000001cabd55ff0f8000000000000058ed517a8e80000000000006b72e28ec37 <|
  consChunk 288 0x800000000000002309bd9f368000000000000017b84dd3ac8000000000000008c202f02a <|
  consChunk 288 0x8000000000000012a9da1efd800000000000000271bf40588000000000000068a036ab12 <|
  consChunk 288 0x8000000000000011e06ac94c800000000000003ab5f9e76580000000000000030d10b5ef <|
  consChunk 288 0x8000000000000006a3454bba800000000000000a072596be800000000000000ddc0b81d3 <|
  consChunk 288 0x800000000000000305daf081800000000000000369d4cfef800000000000001cabc1832d <|
  0x800000000000b10f68c4dd1080000000000044cb867830df800000000000000034d49db5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5319` pass. -/
theorem node5319_first : firstCheck 5319 node5319 = true := by
  cega

/-- The fields `13` to `24` of the node `5319` pass. -/
theorem node5319_second : fieldsCheck 13 12 5319 node5319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
