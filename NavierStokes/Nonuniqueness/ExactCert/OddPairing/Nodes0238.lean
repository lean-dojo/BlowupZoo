/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0226
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1904` to `1911` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1904` to `1911`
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

* `node1904` to `node1911`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1904_first`, `_second` to `node1911_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1904`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1904 : ℕ :=
  consChunk 288 0x8000000000000000000159ed8000000000000000000454f77ffffffffffffffffffc1cb7 <|
  consChunk 288 0x80000000000000000001225e7ffffffffffffffffffea48b7ffffffffffffffffffe5a00 <|
  consChunk 288 0x7fffffffffffffffffff3c6f8000000000000000000073237fffffffffffffffffff03c7 <|
  consChunk 288 0x800000000000000000005cdf7fffffffffffffffffff7a1080000000000000000000b9d7 <|
  consChunk 288 0x7fffffffffffffffffff9d5b7fffffffffffffffffffe692800000000000000000007568 <|
  consChunk 288 0x7fffffffffffffffffffc53c8000000000000000000045777fffffffffffffffffffe217 <|
  consChunk 288 0x8000000000000000000015e38000000000000000000045657ffffffffffffffffffff0e8 <|
  consChunk 288 0x7fffffffffffffffffffe53280000000000000000000188e7fffffffffffffffffffd3b6 <|
  consChunk 288 0x800000000000000016cc4b8980000000000000001573778e7fffffffffffffffffffeafb <|
  consChunk 288 0x80000000000000000e74d54b800000000000000010f081e8800000000000000015693c49 <|
  consChunk 288 0x8000000000000000012bf4c580000000000000000a1e508480000000000000000cb57cea <|
  consChunk 288 0x800000000000000004383e49800000000000000006611d758000000000000000082bd38d <|
  consChunk 288 0x800000000000000000062e4b8000000000000000030d85fe800000000000000001993622 <|
  consChunk 288 0x800000000000000000b932338000000000000000006938a88000000000000000023bc3bd <|
  consChunk 288 0x80000000000000000116027380000000000000000007b1a380000000000000000130429a <|
  consChunk 288 0x80000000000000000057c0d68000000000000000005b509e80000000000000000050803c <|
  consChunk 288 0x8000000000000000000060468000000000000000003687478000000000000000001eb48b <|
  0x800000000000019814bbc0ab8000000000000003a054c814800000000000000161c4a53d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1904` pass. -/
theorem node1904_first : firstCheck 1904 node1904 = true := by
  cega

/-- The fields `13` to `24` of the node `1904` pass. -/
theorem node1904_second : fieldsCheck 13 12 1904 node1904 = true := by
  cega

/-- The stored value of the node `1905`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1905 : ℕ :=
  consChunk 288 0x800000000000000000008bb78000000000000000000357997ffffffffffffffffffd0753 <|
  consChunk 288 0x800000000000000000007e917fffffffffffffffffff53e67fffffffffffffffffff19ed <|
  consChunk 288 0x7fffffffffffffffffffc275800000000000000000003e397fffffffffffffffffff947d <|
  consChunk 288 0x8000000000000000000020bf7fffffffffffffffffffd8dd800000000000000000004300 <|
  consChunk 288 0x7fffffffffffffffffffe29e7fffffffffffffffffffe538800000000000000000002412 <|
  consChunk 288 0x7ffffffffffffffffffff8c2800000000000000000001e83800000000000000000000102 <|
  consChunk 288 0x7ffffffffffffffffffffae08000000000000000000015e97fffffffffffffffffffef73 <|
  consChunk 288 0x7ffffffffffffffffffff20f7ffffffffffffffffffffd497fffffffffffffffffffede2 <|
  consChunk 288 0x8000000000000000049dd6f7800000000000000006958e7a800000000000000000000170 <|
  consChunk 288 0x800000000000000002882fe180000000000000000309e3808000000000000000042cc818 <|
  consChunk 288 0x8000000000000000002ba5e3800000000000000001c2d54f8000000000000000021723bf <|
  consChunk 288 0x800000000000000000947b44800000000000000000cf2add8000000000000000010c7ca3 <|
  consChunk 288 0x80000000000000000003c9788000000000000000006565488000000000000000002f5c47 <|
  consChunk 288 0x8000000000000000001f9775800000000000000000063c9a8000000000000000004c3330 <|
  consChunk 288 0x8000000000000000002b157b80000000000000000004f97f8000000000000000001c330e <|
  consChunk 288 0x80000000000000000008a01e80000000000000000013547e80000000000000000003f510 <|
  consChunk 288 0x800000000000000000005ac680000000000000000002c87a8000000000000000000af799 <|
  0x8000000000000199159566b380000000000000039e71c8ab8000000000000001586d2d4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1905` pass. -/
theorem node1905_first : firstCheck 1905 node1905 = true := by
  cega

/-- The fields `13` to `24` of the node `1905` pass. -/
theorem node1905_second : fieldsCheck 13 12 1905 node1905 = true := by
  cega

/-- The stored value of the node `1906`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1906 : ℕ :=
  consChunk 288 0x7fffffffffffffffffffce59800000000000000000026d477ffffffffffffffffffddff4 <|
  consChunk 288 0x7fffffffffffffffffffe8147ffffffffffffffffffff5157fffffffffffffffffffca7c <|
  consChunk 288 0x800000000000000000003d76800000000000000000000d8a800000000000000000001973 <|
  consChunk 288 0x7fffffffffffffffffffe995800000000000000000002fe17fffffffffffffffffffd5da <|
  consChunk 288 0x8000000000000000000022327fffffffffffffffffffe4087fffffffffffffffffffd963 <|
  consChunk 288 0x8000000000000000000028057ffffffffffffffffffffabb800000000000000000001d52 <|
  consChunk 288 0x7fffffffffffffffffffe2237fffffffffffffffffffea4e7fffffffffffffffffffee27 <|
  consChunk 288 0x7ffffffffffffffffffffde47fffffffffffffffffffe44c8000000000000000000005ee <|
  consChunk 288 0x80000000000000002fdc7d5c80000000000000002e2e1fe4800000000000000000001607 <|
  consChunk 288 0x800000000000000019bb61818000000000000000204ce3c580000000000000002b811abf <|
  consChunk 288 0x800000000000000001e61b5180000000000000000fa6fcb4800000000000000015435e90 <|
  consChunk 288 0x800000000000000005c26a2280000000000000000930d9a780000000000000000c8a15f6 <|
  consChunk 288 0x8000000000000000001f894c8000000000000000040c206880000000000000000229a4b0 <|
  consChunk 288 0x8000000000000000014cad5a8000000000000000005f98658000000000000000030b0f7d <|
  consChunk 288 0x800000000000000001793a6b8000000000000000002b0a4b8000000000000000015eae1b <|
  consChunk 288 0x8000000000000000004ce3a8800000000000000000c57dbf80000000000000000044b717 <|
  consChunk 288 0x80000000000000000000558a800000000000000000316e8280000000000000000061ca1d <|
  0x800000000000019eaba74edc8000000000000003a58fc74580000000000000014c021120

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1906` pass. -/
theorem node1906_first : firstCheck 1906 node1906 = true := by
  cega

/-- The fields `13` to `24` of the node `1906` pass. -/
theorem node1906_second : fieldsCheck 13 12 1906 node1906 = true := by
  cega

/-- The stored value of the node `1907`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1907 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff475d80000000000000000001bc3b7ffffffffffffffffffe82ee <|
  consChunk 288 0x7fffffffffffffffffff7ca08000000000000000000068b98000000000000000000049db <|
  consChunk 288 0x8000000000000000000094b67fffffffffffffffffffea6780000000000000000000784e <|
  consChunk 288 0x7fffffffffffffffffffc26f800000000000000000006d7e7fffffffffffffffffff883d <|
  consChunk 288 0x800000000000000000004f3c7fffffffffffffffffffe3967fffffffffffffffffffa470 <|
  consChunk 288 0x80000000000000000000494c7fffffffffffffffffffe12b800000000000000000003125 <|
  consChunk 288 0x7fffffffffffffffffffd0df7fffffffffffffffffffcb657fffffffffffffffffffed7d <|
  consChunk 288 0x8000000000000000000006677fffffffffffffffffffd2d4800000000000000000001717 <|
  consChunk 288 0x8000000000000000749d186980000000000000006b5981bb800000000000000000002478 <|
  consChunk 288 0x800000000000000040b6e943800000000000000050637f2c80000000000000006ab7698f <|
  consChunk 288 0x800000000000000004ecbd37800000000000000028298b118000000000000000363aecd6 <|
  consChunk 288 0x80000000000000000f6cb3bf80000000000000001888c87580000000000000002117a0da <|
  consChunk 288 0x80000000000000000042894e80000000000000000af3bd28800000000000000005e1e3f8 <|
  consChunk 288 0x80000000000000000345bf668000000000000000012ab91e8000000000000000082c932a <|
  consChunk 288 0x800000000000000003e847178000000000000000005a74da800000000000000003ea6465 <|
  consChunk 288 0x800000000000000000eb29af800000000000000001ddcfd5800000000000000000dccb36 <|
  consChunk 288 0x8000000000000000000050908000000000000000009bbde5800000000000000000db0858 <|
  0x80000000000001ded11515948000000000000003ab4d124f8000000000000001407077c2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1907` pass. -/
theorem node1907_first : firstCheck 1907 node1907 = true := by
  cega

/-- The fields `13` to `24` of the node `1907` pass. -/
theorem node1907_second : fieldsCheck 13 12 1907 node1907 = true := by
  cega

/-- The stored value of the node `1908`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1908 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff0e9a800000000000000000015cc37ffffffffffffffffffed9a2 <|
  consChunk 288 0x7fffffffffffffffffff4f15800000000000000000009ae0800000000000000000008289 <|
  consChunk 288 0x80000000000000000000b87f7fffffffffffffffffffdac080000000000000000000a04d <|
  consChunk 288 0x7fffffffffffffffffffb24c8000000000000000000086867fffffffffffffffffff680c <|
  consChunk 288 0x8000000000000000000061927fffffffffffffffffffe43f7fffffffffffffffffff8ed0 <|
  consChunk 288 0x8000000000000000000056687fffffffffffffffffffd6508000000000000000000038c0 <|
  consChunk 288 0x7fffffffffffffffffffca5d7fffffffffffffffffffbec67fffffffffffffffffffedc1 <|
  consChunk 288 0x800000000000000000000a257fffffffffffffffffffcc31800000000000000000001e56 <|
  consChunk 288 0x80000000000000009a0fe80a80000000000000008b906798800000000000000000002a0a <|
  consChunk 288 0x8000000000000000573feb1480000000000000006b8f4a8980000000000000008d92ebf7 <|
  consChunk 288 0x800000000000000006bfbea28000000000000000370417a1800000000000000049bb9fc1 <|
  consChunk 288 0x8000000000000000159549ec80000000000000002228115580000000000000002db9846a <|
  consChunk 288 0x8000000000000000004ff48080000000000000000f66a7e0800000000000000008450584 <|
  consChunk 288 0x800000000000000004694e1a800000000000000001bfdeb780000000000000000b72a47e <|
  consChunk 288 0x80000000000000000574df3f8000000000000000006c2414800000000000000005a4bc19 <|
  consChunk 288 0x80000000000000000160b07c80000000000000000274a9018000000000000000014ea759 <|
  consChunk 288 0x800000000000000000004bd5800000000000000000e9f5ab800000000000000001127fd4 <|
  0x80000000000002031dd654f08000000000000003aa06ee9080000000000000013782e228

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1908` pass. -/
theorem node1908_first : firstCheck 1908 node1908 = true := by
  cega

/-- The fields `13` to `24` of the node `1908` pass. -/
theorem node1908_second : fieldsCheck 13 12 1908 node1908 = true := by
  cega

/-- The stored value of the node `1909`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1909 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff29df8000000000000000000154cd7ffffffffffffffffffedea4 <|
  consChunk 288 0x7fffffffffffffffffff640e8000000000000000000086af800000000000000000006f42 <|
  consChunk 288 0x80000000000000000000a5017fffffffffffffffffffe006800000000000000000008d59 <|
  consChunk 288 0x7fffffffffffffffffffbade80000000000000000000783e7fffffffffffffffffff78ab <|
  consChunk 288 0x8000000000000000000057357fffffffffffffffffffe61d7fffffffffffffffffff9add <|
  consChunk 288 0x800000000000000000004dd97fffffffffffffffffffdb3f80000000000000000000333e <|
  consChunk 288 0x7fffffffffffffffffffcf6b7fffffffffffffffffffc5cf7fffffffffffffffffffef05 <|
  consChunk 288 0x8000000000000000000008c27fffffffffffffffffffd133800000000000000000001aec <|
  consChunk 288 0x800000000000000081540e028000000000000000744f1b64800000000000000000002612 <|
  consChunk 288 0x80000000000000004acb2fd180000000000000005b6d15ea800000000000000077582f83 <|
  consChunk 288 0x800000000000000005dd9b7980000000000000003003c66880000000000000003fba80fa <|
  consChunk 288 0x8000000000000000132d063280000000000000001e2407da8000000000000000280679db <|
  consChunk 288 0x8000000000000000003cbed080000000000000000dbd434f8000000000000000075c326e <|
  consChunk 288 0x800000000000000003c7469b800000000000000001a480df80000000000000000a2ca841 <|
  consChunk 288 0x800000000000000004d98e0b800000000000000000518665800000000000000005221b20 <|
  consChunk 288 0x8000000000000000014d391f8000000000000000020dad008000000000000000013cc3a0 <|
  consChunk 288 0x800000000000000000004756800000000000000000dbb3b4800000000000000000da7c20 <|
  0x8000000000000204931509a380000000000000039dbdbaf9800000000000000132588cd7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1909` pass. -/
theorem node1909_first : firstCheck 1909 node1909 = true := by
  cega

/-- The fields `13` to `24` of the node `1909` pass. -/
theorem node1909_second : fieldsCheck 13 12 1909 node1909 = true := by
  cega

/-- The stored value of the node `1910`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1910 : ℕ :=
  consChunk 288 0x7fffffffffffffffffff8cb68000000000000000000197a77ffffffffffffffffffe9dee <|
  consChunk 288 0x7fffffffffffffffffffb1b180000000000000000000368d800000000000000000001b38 <|
  consChunk 288 0x8000000000000000000062737ffffffffffffffffffff72680000000000000000000482b <|
  consChunk 288 0x7fffffffffffffffffffd87480000000000000000000487e7fffffffffffffffffffb2de <|
  consChunk 288 0x8000000000000000000034687fffffffffffffffffffe8fe7fffffffffffffffffffc398 <|
  consChunk 288 0x8000000000000000000032d87fffffffffffffffffffeda3800000000000000000002295 <|
  consChunk 288 0x7fffffffffffffffffffde4d7fffffffffffffffffffdd967ffffffffffffffffffff121 <|
  consChunk 288 0x8000000000000000000002ff7fffffffffffffffffffe01b800000000000000000000e6d <|
  consChunk 288 0x80000000000000003ee5d224800000000000000038e70bf18000000000000000000019fd <|
  consChunk 288 0x800000000000000025c14d7580000000000000002d6495b780000000000000003a76b324 <|
  consChunk 288 0x80000000000000000300cc3a80000000000000001912fd7180000000000000002098b8ee <|
  consChunk 288 0x80000000000000000a3d9f9880000000000000000fdaf14d800000000000000014bb066d <|
  consChunk 288 0x80000000000000000018baf18000000000000000075ffb9f800000000000000003eadec9 <|
  consChunk 288 0x800000000000000001e6afd9800000000000000000f031098000000000000000056e4ae9 <|
  consChunk 288 0x8000000000000000029a8dfe800000000000000000208943800000000000000002d14227 <|
  consChunk 288 0x800000000000000000c2331d800000000000000000fe2f64800000000000000000b69bdb <|
  consChunk 288 0x8000000000000000000043108000000000000000007cfe828000000000000000006164f1 <|
  0x80000000000001cd24252aa1800000000000000385d48eaf8000000000000001311dbcc1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1910` pass. -/
theorem node1910_first : firstCheck 1910 node1910 = true := by
  cega

/-- The fields `13` to `24` of the node `1910` pass. -/
theorem node1910_second : fieldsCheck 13 12 1910 node1910 = true := by
  cega

/-- The stored value of the node `1911`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1911 : ℕ :=
  consChunk 288 0x800000000000000000001c188000000000000000000209c37ffffffffffffffffffe3156 <|
  consChunk 288 0x80000000000000000000229e7fffffffffffffffffffc10c7fffffffffffffffffff9ebe <|
  consChunk 288 0x8000000000000000000002a280000000000000000000196d7fffffffffffffffffffe3b4 <|
  consChunk 288 0x8000000000000000000003188000000000000000000003ee8000000000000000000006f4 <|
  consChunk 288 0x8000000000000000000002697fffffffffffffffffffec7b7ffffffffffffffffffffe2c <|
  consChunk 288 0x800000000000000000000c62800000000000000000000867800000000000000000000b05 <|
  consChunk 288 0x7ffffffffffffffffffff3447fffffffffffffffffffffc97ffffffffffffffffffff3bf <|
  consChunk 288 0x7ffffffffffffffffffffa807ffffffffffffffffffff5267ffffffffffffffffffffc45 <|
  consChunk 288 0x800000000000000009b75ef780000000000000000a86d6d28000000000000000000008dd <|
  consChunk 288 0x800000000000000006e1f29380000000000000000795ba9580000000000000000950e20b <|
  consChunk 288 0x80000000000000000085fab8800000000000000005503a0a800000000000000006334078 <|
  consChunk 288 0x800000000000000002382236800000000000000003296114800000000000000003cf376f <|
  consChunk 288 0x80000000000000000001940c8000000000000000019babc3800000000000000000ccb6c1 <|
  consChunk 288 0x8000000000000000005606a580000000000000000038de048000000000000000012a7c63 <|
  consChunk 288 0x80000000000000000097bebc800000000000000000018c8b8000000000000000009f250d <|
  consChunk 288 0x80000000000000000033fc1b80000000000000000026ca798000000000000000002bb0d6 <|
  consChunk 288 0x800000000000000000003f018000000000000000001c40e78000000000000000000b790d <|
  0x80000000000001c0b9ab731380000000000000037ce933a280000000000000012ae93e67

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1911` pass. -/
theorem node1911_first : firstCheck 1911 node1911 = true := by
  cega

/-- The fields `13` to `24` of the node `1911` pass. -/
theorem node1911_second : fieldsCheck 13 12 1911 node1911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
