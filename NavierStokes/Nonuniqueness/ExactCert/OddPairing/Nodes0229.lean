/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0217
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1832` to `1839` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1832` to `1839`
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

* `node1832` to `node1839`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1832_first`, `_second` to `node1839_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1832`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1832 : ℕ :=
  consChunk 288 0x80000000000000000011ba798000000000000000005b554f7fffffffffffffffffae8b90 <|
  consChunk 288 0x8000000000000000000eacee7fffffffffffffffffec6b037fffffffffffffffffe5a0e0 <|
  consChunk 288 0x7ffffffffffffffffff768ff80000000000000000007767f7ffffffffffffffffff42843 <|
  consChunk 288 0x8000000000000000000424537ffffffffffffffffffb392a800000000000000000084cf9 <|
  consChunk 288 0x7ffffffffffffffffffc62e37ffffffffffffffffffd32ab800000000000000000045d9a <|
  consChunk 288 0x7ffffffffffffffffffead3180000000000000000003a5ae7fffffffffffffffffffba21 <|
  consChunk 288 0x7fffffffffffffffffffce00800000000000000000027b877ffffffffffffffffffe4b2a <|
  consChunk 288 0x7ffffffffffffffffffe69a07fffffffffffffffffffd6ee7ffffffffffffffffffdb3d2 <|
  consChunk 288 0x800000000000000010bd8a4f800000000000000010bb0a6c7fffffffffffffffffffc891 <|
  consChunk 288 0x80000000000000000935359080000000000000000b20cdf180000000000000000f246331 <|
  consChunk 288 0x8000000000000000008b4b8a8000000000000000060482e08000000000000000078d1a85 <|
  consChunk 288 0x8000000000000000020016e7800000000000000002eace09800000000000000003b74579 <|
  consChunk 288 0x8000000000000000000d50348000000000000000015f6a7a800000000000000000a73a56 <|
  consChunk 288 0x80000000000000000073161b8000000000000000001453d3800000000000000001093645 <|
  consChunk 288 0x8000000000000000008e93768000000000000000001244e780000000000000000062d6f1 <|
  consChunk 288 0x800000000000000000188b4e80000000000000000046342c8000000000000000000cbb3c <|
  consChunk 288 0x8000000000000000000950cf80000000000000000007e54480000000000000000028594d <|
  0x8000000000000001b5ac69ba800000000000000fc478fd948000000000000000001878c6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1832` pass. -/
theorem node1832_first : firstCheck 1832 node1832 = true := by
  cega

/-- The fields `13` to `24` of the node `1832` pass. -/
theorem node1832_second : fieldsCheck 13 12 1832 node1832 = true := by
  cega

/-- The stored value of the node `1833`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1833 : ℕ :=
  consChunk 288 0x80000000000000000014ae5c8000000000000000005bd4187fffffffffffffffffadf3c9 <|
  consChunk 288 0x80000000000000000010fec27fffffffffffffffffea1bf27fffffffffffffffffe352bf <|
  consChunk 288 0x7ffffffffffffffffff55bd780000000000000000008170b7ffffffffffffffffff20e7e <|
  consChunk 288 0x800000000000000000050c647ffffffffffffffffff9b6888000000000000000000a1709 <|
  consChunk 288 0x7ffffffffffffffffffb49d37ffffffffffffffffffd596680000000000000000005a656 <|
  consChunk 288 0x7ffffffffffffffffffdcc6280000000000000000004310f7fffffffffffffffffff2d63 <|
  consChunk 288 0x800000000000000000004e07800000000000000000033c377ffffffffffffffffffe65b1 <|
  consChunk 288 0x7ffffffffffffffffffe40098000000000000000000057ce7ffffffffffffffffffd5458 <|
  consChunk 288 0x80000000000000004bcecccc8000000000000000467829807fffffffffffffffffff6262 <|
  consChunk 288 0x800000000000000029a525e880000000000000003392eed98000000000000000450af27e <|
  consChunk 288 0x800000000000000002f59964800000000000000019e60bc7800000000000000022987167 <|
  consChunk 288 0x80000000000000000989feae80000000000000000ef6e3768000000000000000140204bb <|
  consChunk 288 0x80000000000000000030584a800000000000000006b5683280000000000000000385893c <|
  consChunk 288 0x80000000000000000216e2028000000000000000009f21c780000000000000000507da5d <|
  consChunk 288 0x80000000000000000276b1548000000000000000004242d4800000000000000002435d96 <|
  consChunk 288 0x80000000000000000084a0dc80000000000000000138a08a800000000000000000726048 <|
  consChunk 288 0x80000000000000000008fedb8000000000000000004fa5118000000000000000009a94dd <|
  0x8000000000000001b405df31800000000000000f8a305224800000000000000000180cfc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1833` pass. -/
theorem node1833_first : firstCheck 1833 node1833 = true := by
  cega

/-- The fields `13` to `24` of the node `1833` pass. -/
theorem node1833_second : fieldsCheck 13 12 1833 node1833 = true := by
  cega

/-- The stored value of the node `1834`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1834 : ℕ :=
  consChunk 288 0x80000000000000000016808d8000000000000000005b3f447fffffffffffffffffae5fd6 <|
  consChunk 288 0x800000000000000000126b957fffffffffffffffffe8bda87fffffffffffffffffe20674 <|
  consChunk 288 0x7ffffffffffffffffff40e638000000000000000000870a87ffffffffffffffffff0c00e <|
  consChunk 288 0x800000000000000000059ebd7ffffffffffffffffff8bcac8000000000000000000b3848 <|
  consChunk 288 0x7ffffffffffffffffffa94897ffffffffffffffffffd7aef800000000000000000067a26 <|
  consChunk 288 0x7ffffffffffffffffffd37688000000000000000000486197ffffffffffffffffffecee3 <|
  consChunk 288 0x80000000000000000000a53180000000000000000003b8987ffffffffffffffffffe7c14 <|
  consChunk 288 0x7ffffffffffffffffffe27e780000000000000000000af927ffffffffffffffffffd198d <|
  consChunk 288 0x80000000000000008b65e76380000000000000007f2f44e57fffffffffffffffffff1db1 <|
  consChunk 288 0x80000000000000004e7170eb8000000000000000609a79eb80000000000000007fc74e73 <|
  consChunk 288 0x800000000000000005dae096800000000000000031699abc800000000000000041f4b074 <|
  consChunk 288 0x800000000000000012f8e66980000000000000001dda50e0800000000000000027cf588f <|
  consChunk 288 0x8000000000000000004d6f7580000000000000000d791687800000000000000007294a3f <|
  consChunk 288 0x800000000000000003f35b478000000000000000016fc26380000000000000000a0a59d3 <|
  consChunk 288 0x800000000000000004d685ba800000000000000000696fee800000000000000004cdb4a8 <|
  consChunk 288 0x80000000000000000127bff48000000000000000023af8ba8000000000000000010fa0b7 <|
  consChunk 288 0x80000000000000000008af47800000000000000000bce28a80000000000000000104eecf <|
  0x8000000000000001f090901d800000000000000f3d08366880000000000000000017a27a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1834` pass. -/
theorem node1834_first : firstCheck 1834 node1834 = true := by
  cega

/-- The fields `13` to `24` of the node `1834` pass. -/
theorem node1834_second : fieldsCheck 13 12 1834 node1834 = true := by
  cega

/-- The stored value of the node `1835`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1835 : ℕ :=
  consChunk 288 0x80000000000000000016b86a800000000000000000591aeb7fffffffffffffffffb042e3 <|
  consChunk 288 0x8000000000000000001293d77fffffffffffffffffe8b5187fffffffffffffffffe228fa <|
  consChunk 288 0x7ffffffffffffffffff3d0168000000000000000000865497ffffffffffffffffff091b8 <|
  consChunk 288 0x80000000000000000005b7f47ffffffffffffffffff8842c8000000000000000000b6a75 <|
  consChunk 288 0x7ffffffffffffffffffa6c557ffffffffffffffffffd956f80000000000000000006a886 <|
  consChunk 288 0x7ffffffffffffffffffd0d7f800000000000000000048e207ffffffffffffffffffeb178 <|
  consChunk 288 0x80000000000000000000c2da80000000000000000003d45b7ffffffffffffffffffe8cd2 <|
  consChunk 288 0x7ffffffffffffffffffe289680000000000000000000cd747ffffffffffffffffffd12c6 <|
  consChunk 288 0x80000000000000009b3b5e3880000000000000008c40ba547fffffffffffffffffff0842 <|
  consChunk 288 0x8000000000000000595853c780000000000000006d2fff5280000000000000008f0e9b46 <|
  consChunk 288 0x800000000000000006d897d080000000000000003939919080000000000000004bd780f8 <|
  consChunk 288 0x80000000000000001689629880000000000000002353aeb880000000000000002ed190ca <|
  consChunk 288 0x8000000000000000004cb5568000000000000000101909758000000000000000089342eb <|
  consChunk 288 0x80000000000000000480a8f6800000000000000001da0bcf80000000000000000bf125a3 <|
  consChunk 288 0x800000000000000005b9f7a480000000000000000067a7fd800000000000000005e9f751 <|
  consChunk 288 0x8000000000000000017b5ab180000000000000000278ddd380000000000000000162a6d7 <|
  consChunk 288 0x800000000000000000086208800000000000000000f56735800000000000000001102557 <|
  0x800000000000000228b78b62800000000000000edff188c680000000000000000017393c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1835` pass. -/
theorem node1835_first : firstCheck 1835 node1835 = true := by
  cega

/-- The fields `13` to `24` of the node `1835` pass. -/
theorem node1835_second : fieldsCheck 13 12 1835 node1835 = true := by
  cega

/-- The stored value of the node `1836`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1836 : ℕ :=
  consChunk 288 0x800000000000000000153ae1800000000000000000554a797fffffffffffffffffb3b6e6 <|
  consChunk 288 0x8000000000000000001162077fffffffffffffffffea19027fffffffffffffffffe3d306 <|
  consChunk 288 0x7ffffffffffffffffff4b2ba80000000000000000007ee177ffffffffffffffffff1969a <|
  consChunk 288 0x80000000000000000005502b7ffffffffffffffffff919b88000000000000000000a9dbb <|
  consChunk 288 0x7ffffffffffffffffffada807ffffffffffffffffffda87d800000000000000000062685 <|
  consChunk 288 0x7ffffffffffffffffffd55a580000000000000000004440b7ffffffffffffffffffed94a <|
  consChunk 288 0x80000000000000000000a35280000000000000000003891e7ffffffffffffffffffe9797 <|
  consChunk 288 0x7ffffffffffffffffffe43c280000000000000000000adb87ffffffffffffffffffd4376 <|
  consChunk 288 0x80000000000000006e32fa48800000000000000062d990717fffffffffffffffffff252c <|
  consChunk 288 0x8000000000000000414a65b680000000000000004ee4c5bf80000000000000006638a71a <|
  consChunk 288 0x8000000000000000051d469480000000000000002ad2a33080000000000000003808fc76 <|
  consChunk 288 0x80000000000000001144294380000000000000001ad7b9978000000000000000233b7658 <|
  consChunk 288 0x8000000000000000002ec7fc80000000000000000c6640cf800000000000000006972305 <|
  consChunk 288 0x8000000000000000034986f080000000000000000185cd0d800000000000000009275641 <|
  consChunk 288 0x8000000000000000046364518000000000000000003e65e3800000000000000004ac21fa <|
  consChunk 288 0x80000000000000000139cd52800000000000000001bf09dc8000000000000000012693fc <|
  consChunk 288 0x80000000000000000008170f800000000000000000ca67be800000000000000000b2dcf0 <|
  0x8000000000000002044b1ecb800000000000000e7a52183780000000000000000016d142

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1836` pass. -/
theorem node1836_first : firstCheck 1836 node1836 = true := by
  cega

/-- The fields `13` to `24` of the node `1836` pass. -/
theorem node1836_second : fieldsCheck 13 12 1836 node1836 = true := by
  cega

/-- The stored value of the node `1837`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1837 : ℕ :=
  consChunk 288 0x800000000000000000124d0880000000000000000050136b7fffffffffffffffffb87a3c <|
  consChunk 288 0x8000000000000000000f0cba7fffffffffffffffffecafc97fffffffffffffffffe6c6b0 <|
  consChunk 288 0x7ffffffffffffffffff688c2800000000000000000071c1b7ffffffffffffffffff39e56 <|
  consChunk 288 0x800000000000000000047bcf7ffffffffffffffffffa5cec80000000000000000008fa2c <|
  consChunk 288 0x7ffffffffffffffffffbc7687ffffffffffffffffffdb52a800000000000000000050fcf <|
  consChunk 288 0x7ffffffffffffffffffdfdf680000000000000000003b4d37fffffffffffffffffff3b6b <|
  consChunk 288 0x80000000000000000000503880000000000000000002e7097ffffffffffffffffffe9d45 <|
  consChunk 288 0x7ffffffffffffffffffe753e800000000000000000005a097ffffffffffffffffffda2e3 <|
  consChunk 288 0x8000000000000000292f5102800000000000000024e368fa7fffffffffffffffffff6c90 <|
  consChunk 288 0x800000000000000019e804a780000000000000001e812dab800000000000000026b41d8e <|
  consChunk 288 0x800000000000000002156929800000000000000011e75493800000000000000016af22de <|
  consChunk 288 0x800000000000000007720b2b80000000000000000b52cf9980000000000000000e8afa96 <|
  consChunk 288 0x8000000000000000000c3f62800000000000000005627693800000000000000002d3b62d <|
  consChunk 288 0x8000000000000000014c2e16800000000000000000b7b333800000000000000003f18411 <|
  consChunk 288 0x800000000000000001e889fb8000000000000000000f88e2800000000000000002172c60 <|
  consChunk 288 0x80000000000000000097fc51800000000000000000a5a83f8000000000000000008c6c7a <|
  consChunk 288 0x80000000000000000007ce4f8000000000000000005f2c59800000000000000000395ca9 <|
  0x80000000000000017f7a5888800000000000000e21a76cda800000000000000000166a89

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1837` pass. -/
theorem node1837_first : firstCheck 1837 node1837 = true := by
  cega

/-- The fields `13` to `24` of the node `1837` pass. -/
theorem node1837_second : fieldsCheck 13 12 1837 node1837 = true := by
  cega

/-- The stored value of the node `1838`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1838 : ℕ :=
  consChunk 288 0x8000000000000000000e81c58000000000000000004a0abc7fffffffffffffffffbe0128 <|
  consChunk 288 0x8000000000000000000c08277fffffffffffffffffeffebd7fffffffffffffffffea7fe0 <|
  consChunk 288 0x7ffffffffffffffffff8f1598000000000000000000613b67ffffffffffffffffff641e6 <|
  consChunk 288 0x80000000000000000003662f7ffffffffffffffffffc08de80000000000000000006d528 <|
  consChunk 288 0x7ffffffffffffffffffd00c27ffffffffffffffffffdbdb6800000000000000000039f56 <|
  consChunk 288 0x7ffffffffffffffffffee06780000000000000000002fc117fffffffffffffffffffc0be <|
  consChunk 288 0x7fffffffffffffffffffddef8000000000000000000210897ffffffffffffffffffe9fb9 <|
  consChunk 288 0x7ffffffffffffffffffeb41d7fffffffffffffffffffe6e77ffffffffffffffffffe1e6f <|
  consChunk 288 0x800000000000000004bb30878000000000000000051f21f77fffffffffffffffffffcda9 <|
  consChunk 288 0x8000000000000000035faee7800000000000000003a31470800000000000000004873e6c <|
  consChunk 288 0x8000000000000000003f27a8800000000000000002c506748000000000000000030841d4 <|
  consChunk 288 0x80000000000000000116be22800000000000000001775874800000000000000001b9029a <|
  consChunk 288 0x8000000000000000000173df800000000000000000c798558000000000000000005da9da <|
  consChunk 288 0x800000000000000000294caa80000000000000000018b90980000000000000000090a6c5 <|
  consChunk 288 0x8000000000000000004e7cdb800000000000000000017bf980000000000000000047fec2 <|
  consChunk 288 0x80000000000000000019e0fe800000000000000000132ff880000000000000000012b26f <|
  consChunk 288 0x8000000000000000000787bb8000000000000000000bf3a480000000000000000006e261 <|
  0x8000000000000001805f1876800000000000000df3c0ea4480000000000000000016050f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1838` pass. -/
theorem node1838_first : firstCheck 1838 node1838 = true := by
  cega

/-- The fields `13` to `24` of the node `1838` pass. -/
theorem node1838_second : fieldsCheck 13 12 1838 node1838 = true := by
  cega

/-- The stored value of the node `1839`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1839 : ℕ :=
  consChunk 288 0x8000000000000000000a976380000000000000000043f1d97fffffffffffffffffc396aa <|
  consChunk 288 0x80000000000000000008eadf7ffffffffffffffffff366e07fffffffffffffffffee534c <|
  consChunk 288 0x7ffffffffffffffffffb6f188000000000000000000504197ffffffffffffffffff8fbc5 <|
  consChunk 288 0x8000000000000000000247577ffffffffffffffffffdc44c800000000000000000049d56 <|
  consChunk 288 0x7ffffffffffffffffffe45697ffffffffffffffffffdc50d800000000000000000022186 <|
  consChunk 288 0x7fffffffffffffffffffcbaf800000000000000000023d84800000000000000000004b5f <|
  consChunk 288 0x7fffffffffffffffffff66d280000000000000000001323e7ffffffffffffffffffea15a <|
  consChunk 288 0x7ffffffffffffffffffef4d07fffffffffffffffffff6ede7ffffffffffffffffffe9df8 <|
  consChunk 288 0x80000000000000001e83786e80000000000000001d62c4928000000000000000000032c0 <|
  consChunk 288 0x80000000000000000ff5cd8480000000000000001424c04280000000000000001b813975 <|
  consChunk 288 0x8000000000000000011c6028800000000000000009a35c4380000000000000000d02514f <|
  consChunk 288 0x80000000000000000358f8ae8000000000000000054a29088000000000000000073eadbc <|
  consChunk 288 0x8000000000000000001731ce800000000000000002519e4680000000000000000136271b <|
  consChunk 288 0x800000000000000000cd32ab8000000000000000002ad653800000000000000001c21b31 <|
  consChunk 288 0x800000000000000000e07dc98000000000000000001fa575800000000000000000b7f1d6 <|
  consChunk 288 0x80000000000000000025e0798000000000000000007ec7d68000000000000000001d0ed6 <|
  consChunk 288 0x800000000000000000074345800000000000000000151e5b800000000000000000441c59 <|
  0x800000000000000185cc73ab800000000000000dcc9cc33380000000000000000015a0d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1839` pass. -/
theorem node1839_first : firstCheck 1839 node1839 = true := by
  cega

/-- The fields `13` to `24` of the node `1839` pass. -/
theorem node1839_second : fieldsCheck 13 12 1839 node1839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
