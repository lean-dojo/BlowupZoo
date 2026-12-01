/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0684
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5568` to `5575` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5568` to `5575`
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

* `node5568` to `node5575`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5568_first`, `_second` to `node5575_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5568`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5568 : ℕ :=
  consChunk 288 0x80000000000000002703b3808000000000000000813625e47ffffffffffffffe6d31f5ef <|
  consChunk 288 0x800000000000000016c922937fffffffffffffffdb358e037fffffffffffffffd6c8aded <|
  consChunk 288 0x7ffffffffffffffff33fe40580000000000000001205c6e87fffffffffffffffece8b7ed <|
  consChunk 288 0x800000000000000006feb3d57ffffffffffffffff96ec97e80000000000000000e6a2a4c <|
  consChunk 288 0x7ffffffffffffffffaa5c5a37ffffffffffffffffac7e5c7800000000000000006f0de69 <|
  consChunk 288 0x7ffffffffffffffffe4dde2c8000000000000000064fba8280000000000000000019faf7 <|
  consChunk 288 0x7ffffffffffffffffef5fd5c800000000000000003bcaf637ffffffffffffffffd096e45 <|
  consChunk 288 0x7ffffffffffffffffd6291537fffffffffffffffff4c601e7ffffffffffffffffbfe702d <|
  consChunk 288 0x80000000000159c6dda1682b80000000003e4249257b018e7fffffffffffffffffcab281 <|
  consChunk 288 0x800000000000024b8531840380000000000006e2e3df98fc8000000000001268a6d7e988 <|
  consChunk 288 0x8000000000000568f07f109e800000000000000764a85cfc80000000000000ef510bc518 <|
  consChunk 288 0x800000000000001f5022733d80000000000000237891ac8c80000000000000954bd564df <|
  consChunk 288 0x80000000000000004264f7e88000000000000002600a843c80000000000000023ecaa086 <|
  consChunk 288 0x800000000000000083d70cd88000000000000000f1d54d958000000000000002ef6a81bd <|
  consChunk 288 0x800000000000000008faeacc80000000000000041edb36dc8000000000000000189f8f87 <|
  consChunk 288 0x8000000000000000fc255ec380000000000000003d0599d7800000000000000414aad3e0 <|
  consChunk 288 0x8000000000000000113a71168000000000000000a1f1c2608000000000000001788edab5 <|
  0x800000000000712a2a2bf3be8000000000001a1c685d210b800000000000000014453835

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5568` pass. -/
theorem node5568_first : firstCheck 5568 node5568 = true := by
  cega

/-- The fields `13` to `24` of the node `5568` pass. -/
theorem node5568_second : fieldsCheck 13 12 5568 node5568 = true := by
  cega

/-- The stored value of the node `5569`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5569 : ℕ :=
  consChunk 288 0x800000000000000026b973b280000000000000007f7802797ffffffffffffffe730eb62b <|
  consChunk 288 0x800000000000000016ad49577fffffffffffffffdb856bc17fffffffffffffffd726b19d <|
  consChunk 288 0x7ffffffffffffffff33dff68800000000000000011d2170c7fffffffffffffffecfca30f <|
  consChunk 288 0x800000000000000006fa5f577ffffffffffffffff9631f8180000000000000000e5f73b2 <|
  consChunk 288 0x7ffffffffffffffffa9f7bc77ffffffffffffffffade4233800000000000000006f59d01 <|
  consChunk 288 0x7ffffffffffffffffe3f9e27800000000000000006458d228000000000000000000cd77d <|
  consChunk 288 0x7fffffffffffffffff056895800000000000000003c0b8417ffffffffffffffffd16826a <|
  consChunk 288 0x7ffffffffffffffffd6840797fffffffffffffffff5a99407ffffffffffffffffc0444a7 <|
  consChunk 288 0x8000000000015774b7c79f2b80000000003ddd60d2503ede7fffffffffffffffffc2328f <|
  consChunk 288 0x8000000000000248eee6502780000000000006d5490f002b800000000000124fa4434b8e <|
  consChunk 288 0x80000000000005609ab40246800000000000000751e8a54380000000000000ed3554b424 <|
  consChunk 288 0x800000000000001f0737a19180000000000000236731dfba80000000000000940a3f74ab <|
  consChunk 288 0x8000000000000000416219e48000000000000002652b4089800000000000000240a5c154 <|
  consChunk 288 0x8000000000000000859b4f6a8000000000000000f062924b8000000000000002e7cc11ef <|
  consChunk 288 0x80000000000000000a46d67e8000000000000004167d694a80000000000000001a698d96 <|
  consChunk 288 0x8000000000000000fb4cf00780000000000000003e0c76db80000000000000040dbf5695 <|
  consChunk 288 0x800000000000000010f4c3af8000000000000000a1869c118000000000000001755aadfb <|
  0x80000000000070f598cc13f88000000000001a0300eddf128000000000000000142fb3b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5569` pass. -/
theorem node5569_first : firstCheck 5569 node5569 = true := by
  cega

/-- The fields `13` to `24` of the node `5569` pass. -/
theorem node5569_second : fieldsCheck 13 12 5569 node5569 = true := by
  cega

/-- The stored value of the node `5570`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5570 : ℕ :=
  consChunk 288 0x8000000000000000265edaf580000000000000007daf04c27ffffffffffffffe78e71abb <|
  consChunk 288 0x8000000000000000168413157fffffffffffffffdbe2ad457fffffffffffffffd792e8d5 <|
  consChunk 288 0x7ffffffffffffffff347a7df8000000000000000119ad8347fffffffffffffffed1c7cfe <|
  consChunk 288 0x800000000000000006f0efad7ffffffffffffffff95fd96380000000000000000e4ac390 <|
  consChunk 288 0x7ffffffffffffffffa9f46dc7ffffffffffffffffaf3ffb3800000000000000006f349f3 <|
  consChunk 288 0x7ffffffffffffffffe361d91800000000000000006383f6280000000000000000002aea5 <|
  consChunk 288 0x7fffffffffffffffff122438800000000000000003c09c257ffffffffffffffffd23251f <|
  consChunk 288 0x7ffffffffffffffffd6ee09c7fffffffffffffffff6626e37ffffffffffffffffc0c37f7 <|
  consChunk 288 0x8000000000015525fceb81f280000000003d79162ce26d287fffffffffffffffffbbd67c <|
  consChunk 288 0x80000000000002466150627e80000000000006c7b0b516c68000000000001236d16921bc <|
  consChunk 288 0x800000000000055857db6df380000000000000073ed0009880000000000000eb1635b4e7 <|
  consChunk 288 0x800000000000001ebecf4de48000000000000023599899ab8000000000000092c80052f4 <|
  consChunk 288 0x80000000000000004051f7d580000000000000026bc929498000000000000002436c7684 <|
  consChunk 288 0x8000000000000000874845048000000000000000ef4112888000000000000002e0a51a81 <|
  consChunk 288 0x80000000000000000be24b8180000000000000040e242b5280000000000000001d06b56f <|
  consChunk 288 0x8000000000000000faebff8380000000000000003ede049b80000000000000040704f6f0 <|
  consChunk 288 0x800000000000000010b01ca78000000000000000a1636b4f800000000000000171ec4d2e <|
  0x80000000000070c0ef548eb280000000000019e99d4a834a8000000000000000141a4ae1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5570` pass. -/
theorem node5570_first : firstCheck 5570 node5570 = true := by
  cega

/-- The fields `13` to `24` of the node `5570` pass. -/
theorem node5570_second : fieldsCheck 13 12 5570 node5570 = true := by
  cega

/-- The stored value of the node `5571`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5571 : ℕ :=
  consChunk 288 0x800000000000000025e6a02080000000000000007bcd77c57ffffffffffffffe7ec81220 <|
  consChunk 288 0x80000000000000001642f9597fffffffffffffffdc58732e7fffffffffffffffd81957cf <|
  consChunk 288 0x7ffffffffffffffff3659d548000000000000000115cb8df7fffffffffffffffed519cca <|
  consChunk 288 0x800000000000000006de809b7ffffffffffffffff96b33ca80000000000000000e245d2d <|
  consChunk 288 0x7ffffffffffffffffaa9b4637ffffffffffffffffb08ea3d800000000000000006e48d34 <|
  consChunk 288 0x7ffffffffffffffffe34cc2280000000000000000625519a7ffffffffffffffffffd928d <|
  consChunk 288 0x7fffffffffffffffff1a5bed800000000000000003b93c517ffffffffffffffffd2f2ad1 <|
  consChunk 288 0x7ffffffffffffffffd7740057fffffffffffffffff6d30627ffffffffffffffffc17faeb <|
  consChunk 288 0x80000000000152dbc76b63e880000000003d155c75746bb07fffffffffffffffffb92328 <|
  consChunk 288 0x8000000000000243af980ecf80000000000006ba29ebc202800000000000121dc25653ad <|
  consChunk 288 0x80000000000005501c4d1ffe80000000000000071dd3d9ce80000000000000e8ed4fc395 <|
  consChunk 288 0x800000000000001e733db410800000000000002341a36835800000000000009180a289d2 <|
  consChunk 288 0x80000000000000003f269f0a80000000000000026e58714580000000000000024404f864 <|
  consChunk 288 0x8000000000000000878d76168000000000000000ede26f688000000000000002d70e209f <|
  consChunk 288 0x80000000000000000c1fc8bf800000000000000405b87c2b80000000000000001e6875ab <|
  consChunk 288 0x8000000000000000fa508bb180000000000000003ed40f4d80000000000000040037414e <|
  consChunk 288 0x8000000000000000106c784d8000000000000000a10fb66f80000000000000016e237024 <|
  0x800000000000708c39d9c05f80000000000019d042cbadbe80000000000000001404f97c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5571` pass. -/
theorem node5571_first : firstCheck 5571 node5571 = true := by
  cega

/-- The fields `13` to `24` of the node `5571` pass. -/
theorem node5571_second : fieldsCheck 13 12 5571 node5571 = true := by
  cega

/-- The stored value of the node `5572`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5572 : ℕ :=
  consChunk 288 0x8000000000000000254a92fb800000000000000079ccdfcf7ffffffffffffffe84b7c943 <|
  consChunk 288 0x800000000000000015e515967fffffffffffffffdcebed917fffffffffffffffd8bf9ed5 <|
  consChunk 288 0x7ffffffffffffffff39bee2e800000000000000011162a527fffffffffffffffeda05bc2 <|
  consChunk 288 0x800000000000000006c146877ffffffffffffffff988129480000000000000000de8a66b <|
  consChunk 288 0x7ffffffffffffffffac0e11e7ffffffffffffffffb1ceb62800000000000000006c6ea33 <|
  consChunk 288 0x7ffffffffffffffffe3d40ec8000000000000000060b9a2e7ffffffffffffffffffe7585 <|
  consChunk 288 0x7fffffffffffffffff1d399c800000000000000003a9250e7ffffffffffffffffd3a80f0 <|
  consChunk 288 0x7ffffffffffffffffd81c07a7fffffffffffffffff6edc5f7ffffffffffffffffc285772 <|
  consChunk 288 0x80000000000150971c614e3d80000000003cb2276913b46d7fffffffffffffffffbacbf8 <|
  consChunk 288 0x8000000000000240c4b1a75e80000000000006acd821eebd8000000000001204393e962b <|
  consChunk 288 0x8000000000000547de7833228000000000000006ed4b105280000000000000e6c373cce8 <|
  consChunk 288 0x800000000000001e24bdad3e8000000000000023189f68da80000000000000903847148a <|
  consChunk 288 0x80000000000000003dee7ac680000000000000026a5faa38800000000000000240fee2b4 <|
  consChunk 288 0x8000000000000000862d45d58000000000000000ebf115b08000000000000002ca520051 <|
  consChunk 288 0x80000000000000000a694b3e8000000000000003fd492b1980000000000000001d7997e2 <|
  consChunk 288 0x8000000000000000f8f7ddfa80000000000000003df1241e8000000000000003f934a2f5 <|
  consChunk 288 0x80000000000000001029d2fd8000000000000000a034c80780000000000000016a342f36 <|
  0x80000000000070579f429ce780000000000019b70280dd2a800000000000000013efb21d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5572` pass. -/
theorem node5572_first : firstCheck 5572 node5572 = true := by
  cega

/-- The fields `13` to `24` of the node `5572` pass. -/
theorem node5572_second : fieldsCheck 13 12 5572 node5572 = true := by
  cega

/-- The stored value of the node `5573`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5573 : ℕ :=
  consChunk 288 0x8000000000000000248cd59e800000000000000077af3f0e7ffffffffffffffe8ab47f64 <|
  consChunk 288 0x8000000000000000156c19897fffffffffffffffdd9b55787fffffffffffffffd983dd7c <|
  consChunk 288 0x7ffffffffffffffff3e92997800000000000000010c7af3c7fffffffffffffffee0738ed <|
  consChunk 288 0x80000000000000000699e96b7ffffffffffffffff9b56e3580000000000000000d98de83 <|
  consChunk 288 0x7ffffffffffffffffae40dd77ffffffffffffffffb300eeb8000000000000000069b3e16 <|
  consChunk 288 0x7ffffffffffffffffe4ee992800000000000000005eb806c80000000000000000004fa0c <|
  consChunk 288 0x7fffffffffffffffff1b0fe080000000000000000390d76c7ffffffffffffffffd4531b2 <|
  consChunk 288 0x7ffffffffffffffffd8e43d37fffffffffffffffff6b7be97ffffffffffffffffc3d08a5 <|
  consChunk 288 0x8000000000014e58b40316c780000000003c4f6da784f7947fffffffffffffffffc08f43 <|
  consChunk 288 0x800000000000023daa1b6c54800000000000069fed7b0f9180000000000011ea341a774f <|
  consChunk 288 0x800000000000053f993b40818000000000000006ba7c9ed380000000000000e4b19e00c9 <|
  consChunk 288 0x800000000000001dd90f70ca8000000000000022e3135988800000000000008efd8e607b <|
  consChunk 288 0x80000000000000003cc6591b8000000000000002624532b080000000000000023b8f4a02 <|
  consChunk 288 0x80000000000000008428162f8000000000000000e9abad5a8000000000000002bcf8d7ce <|
  consChunk 288 0x800000000000000007c8af738000000000000003f4f7f8bd80000000000000001afe16a7 <|
  consChunk 288 0x8000000000000000f6e4bc4f80000000000000003cdc3ef28000000000000003f240c988 <|
  consChunk 288 0x80000000000000000fe8292580000000000000009ed78433800000000000000166875a1c <|
  0x80000000000070237319cdf9800000000000199e00f78f65800000000000000013da584b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5573` pass. -/
theorem node5573_first : firstCheck 5573 node5573 = true := by
  cega

/-- The fields `13` to `24` of the node `5573` pass. -/
theorem node5573_second : fieldsCheck 13 12 5573 node5573 = true := by
  cega

/-- The stored value of the node `5574`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5574 : ℕ :=
  consChunk 288 0x800000000000000023b743ac8000000000000000757e7e5d7ffffffffffffffe90b51604 <|
  consChunk 288 0x800000000000000014dfd62f7fffffffffffffffde5e6c947fffffffffffffffda5d3a48 <|
  consChunk 288 0x7ffffffffffffffff446c5b180000000000000001073b6757fffffffffffffffee7f4471 <|
  consChunk 288 0x8000000000000000066b56737ffffffffffffffff9ee9c9280000000000000000d3ac50e <|
  consChunk 288 0x7ffffffffffffffffb0fd4597ffffffffffffffffb427fff800000000000000006658248 <|
  consChunk 288 0x7ffffffffffffffffe67329f800000000000000005c6dfb58000000000000000000f8c3a <|
  consChunk 288 0x7fffffffffffffffff15439a80000000000000000372a5667ffffffffffffffffd4f618a <|
  consChunk 288 0x7ffffffffffffffffd9c34997fffffffffffffffff64745b7ffffffffffffffffc54ce13 <|
  consChunk 288 0x8000000000014c20bb8361bc80000000003bed2a5f5194407fffffffffffffffffc94856 <|
  consChunk 288 0x800000000000023a7986ab14800000000000069390b5d6a480000000000011cfd6da30b6 <|
  consChunk 288 0x80000000000005374c13f202800000000000000697f53d9d80000000000000e2d1ff4aa5 <|
  consChunk 288 0x800000000000001d97f373478000000000000022abed4d17800000000000008de120f228 <|
  consChunk 288 0x80000000000000003bbfe2ec80000000000000025b34683a800000000000000236719446 <|
  consChunk 288 0x800000000000000082e7a7818000000000000000e7c061a38000000000000002b3065a07 <|
  consChunk 288 0x80000000000000000618887c8000000000000003ecd77e07800000000000000018f03187 <|
  consChunk 288 0x8000000000000000f48d463680000000000000003c581ffc8000000000000003ebe7cf91 <|
  consChunk 288 0x80000000000000000fa7773b80000000000000009d4b82308000000000000001636c524f <|
  0x8000000000006fef6ab2531480000000000019851d3be5b9800000000000000013c5057d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5574` pass. -/
theorem node5574_first : firstCheck 5574 node5574 = true := by
  cega

/-- The fields `13` to `24` of the node `5574` pass. -/
theorem node5574_second : fieldsCheck 13 12 5574 node5574 = true := by
  cega

/-- The stored value of the node `5575`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5575 : ℕ :=
  consChunk 288 0x800000000000000022d92f978000000000000000734a226d7ffffffffffffffe96ab36da <|
  consChunk 288 0x8000000000000000144c712c7fffffffffffffffdf2861737fffffffffffffffdb3deac5 <|
  consChunk 288 0x7ffffffffffffffff4aa9ed88000000000000000101e0bc17fffffffffffffffeefdb683 <|
  consChunk 288 0x8000000000000000063a147a7ffffffffffffffffa2c625780000000000000000cd748e1 <|
  consChunk 288 0x7ffffffffffffffffb3eeea67ffffffffffffffffb547f8a8000000000000000062be381 <|
  consChunk 288 0x7ffffffffffffffffe821e54800000000000000005a09a818000000000000000001bbe09 <|
  consChunk 288 0x7fffffffffffffffff0dfa748000000000000000035229e17ffffffffffffffffd5946fa <|
  consChunk 288 0x7ffffffffffffffffdaaa8587fffffffffffffffff5bedba7ffffffffffffffffc6db531 <|
  consChunk 288 0x80000000000149eeb0f65cac80000000003b8b5df9c7214a7fffffffffffffffffd3325f <|
  consChunk 288 0x800000000000023746803e478000000000000687c0fd81b980000000000011b548bec599 <|
  consChunk 288 0x800000000000052ef9cddbef80000000000000068ed4423780000000000000e12c3fbcf2 <|
  consChunk 288 0x800000000000001d6528093680000000000000227b42f896800000000000008ce915454f <|
  consChunk 288 0x80000000000000003ad1d356800000000000000258dc4f6d8000000000000002339fc84b <|
  consChunk 288 0x80000000000000008319a9808000000000000000e6c34ace8000000000000002aecc7287 <|
  consChunk 288 0x8000000000000000068561608000000000000003e4d71b25800000000000000018e129c6 <|
  consChunk 288 0x8000000000000000f272b0af80000000000000003ca652e28000000000000003e69496e8 <|
  consChunk 288 0x80000000000000000f67b9c280000000000000009bebd95e800000000000000160daea49 <|
  0x8000000000006fbb63809a8f800000000000196c481bc30b800000000000000013afc540

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5575` pass. -/
theorem node5575_first : firstCheck 5575 node5575 = true := by
  cega

/-- The fields `13` to `24` of the node `5575` pass. -/
theorem node5575_second : fieldsCheck 13 12 5575 node5575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
