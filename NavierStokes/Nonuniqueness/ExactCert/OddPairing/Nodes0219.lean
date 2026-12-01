/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0207
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1752` to `1759` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1752` to `1759`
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

* `node1752` to `node1759`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1752_first`, `_second` to `node1759_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1752`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1752 : ℕ :=
  consChunk 288 0x800000000000000000aa08708000000000000000039a93a07ffffffffffffffffcca015f <|
  consChunk 288 0x8000000000000000008b49457fffffffffffffffff42e3747ffffffffffffffffefce7ef <|
  consChunk 288 0x7fffffffffffffffffaf7d008000000000000000004a08da7fffffffffffffffff91bf1a <|
  consChunk 288 0x80000000000000000026905e7fffffffffffffffffd5ff898000000000000000004d5fcb <|
  consChunk 288 0x7fffffffffffffffffdff3157fffffffffffffffffe300bc80000000000000000026dae7 <|
  consChunk 288 0x7ffffffffffffffffff5ec3c80000000000000000022f32c7fffffffffffffffffff4fbe <|
  consChunk 288 0x7ffffffffffffffffffc2a8480000000000000000015b3f37fffffffffffffffffee5320 <|
  consChunk 288 0x7ffffffffffffffffff08a757ffffffffffffffffffc1b147fffffffffffffffffe9e54c <|
  consChunk 288 0x8000000000000000152166018000000000000000146a34da7fffffffffffffffffff1639 <|
  consChunk 288 0x80000000000000000b54ad9d80000000000000000ddea956800000000000000012fd3b83 <|
  consChunk 288 0x800000000000000000aa730b8000000000000000073cae9e80000000000000000937630c <|
  consChunk 288 0x8000000000000000025ac3d380000000000000000379e224800000000000000004801587 <|
  consChunk 288 0x800000000000000000116ef58000000000000000019b15e2800000000000000000c46776 <|
  consChunk 288 0x8000000000000000008e106480000000000000000013d24b800000000000000001382f67 <|
  consChunk 288 0x800000000000000000a7aceb8000000000000000001809b38000000000000000006f0b29 <|
  consChunk 288 0x8000000000000000001919e68000000000000000005895d78000000000000000000b7d67 <|
  consChunk 288 0x8000000000000000005f341b8000000000000000000734fe80000000000000000033facd <|
  0x8000000000000001d57d3deb80000000000000301a3e932e8000000000000000004ddfcc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1752` pass. -/
theorem node1752_first : firstCheck 1752 node1752 = true := by
  cega

/-- The fields `13` to `24` of the node `1752` pass. -/
theorem node1752_second : fieldsCheck 13 12 1752 node1752 = true := by
  cega

/-- The stored value of the node `1753`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1753 : ℕ :=
  consChunk 288 0x800000000000000000b19b348000000000000000039014677ffffffffffffffffcd2da81 <|
  consChunk 288 0x800000000000000000912e337fffffffffffffffff3daff77ffffffffffffffffef8a698 <|
  consChunk 288 0x7fffffffffffffffffa9ba8c8000000000000000004b23f77fffffffffffffffff8c2fea <|
  consChunk 288 0x8000000000000000002912f57fffffffffffffffffd183a1800000000000000000525036 <|
  consChunk 288 0x7fffffffffffffffffdcb5fe7fffffffffffffffffe3e3fc8000000000000000002a9ff9 <|
  consChunk 288 0x7ffffffffffffffffff32157800000000000000000244d3f7ffffffffffffffffffd7d22 <|
  consChunk 288 0x7ffffffffffffffffffde20880000000000000000017edec7fffffffffffffffffeee792 <|
  consChunk 288 0x7ffffffffffffffffff034837ffffffffffffffffffdd6867fffffffffffffffffe8f286 <|
  consChunk 288 0x80000000000000004fecc0dd80000000000000004a1410ec7ffffffffffffffffffdc535 <|
  consChunk 288 0x80000000000000002b440354800000000000000035d884f78000000000000000487e9501 <|
  consChunk 288 0x80000000000000000303997f80000000000000001aa2957c800000000000000023b7fa41 <|
  consChunk 288 0x8000000000000000099e07e480000000000000000f1d3fa38000000000000000144d6d05 <|
  consChunk 288 0x80000000000000000035e4df800000000000000006bac626800000000000000003859268 <|
  consChunk 288 0x8000000000000000022b5d77800000000000000000934d3380000000000000000510d931 <|
  consChunk 288 0x8000000000000000027e5ec88000000000000000004a162c80000000000000000235199d <|
  consChunk 288 0x8000000000000000007c368e8000000000000000014a4ff0800000000000000000680cdf <|
  consChunk 288 0x8000000000000000005ce32080000000000000000048c8d7800000000000000000a8a1e8 <|
  0x8000000000000001d40459af800000000000002f8be1b1da8000000000000000004cec25

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1753` pass. -/
theorem node1753_first : firstCheck 1753 node1753 = true := by
  cega

/-- The fields `13` to `24` of the node `1753` pass. -/
theorem node1753_second : fieldsCheck 13 12 1753 node1753 = true := by
  cega

/-- The stored value of the node `1754`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1754 : ℕ :=
  consChunk 288 0x800000000000000000b5f50280000000000000000382b17c7ffffffffffffffffcde7099 <|
  consChunk 288 0x8000000000000000009487087fffffffffffffffff3b27957ffffffffffffffffef73ced <|
  consChunk 288 0x7fffffffffffffffffa61c598000000000000000004b77077fffffffffffffffff88e4a3 <|
  consChunk 288 0x8000000000000000002aa0677fffffffffffffffffce8ffa800000000000000000555e5c <|
  consChunk 288 0x7fffffffffffffffffda96e57fffffffffffffffffe4b65b8000000000000000002d161d <|
  consChunk 288 0x7ffffffffffffffffff130b6800000000000000000250cae7ffffffffffffffffffc3025 <|
  consChunk 288 0x7fffffffffffffffffff232c80000000000000000019642f7fffffffffffffffffef6ed0 <|
  consChunk 288 0x7ffffffffffffffffff00fc57fffffffffffffffffff1afa7fffffffffffffffffe86830 <|
  consChunk 288 0x80000000000000008d6554b08000000000000000810262b37ffffffffffffffffffcd4e3 <|
  consChunk 288 0x80000000000000004f313431800000000000000061a4b5328000000000000000816c2333 <|
  consChunk 288 0x800000000000000005dcc970800000000000000031c33a6380000000000000004272136e <|
  consChunk 288 0x800000000000000012f9398180000000000000001dd7c034800000000000000027d4a30d <|
  consChunk 288 0x80000000000000000050969f80000000000000000d734d9a80000000000000000722f434 <|
  consChunk 288 0x800000000000000003fc78f5800000000000000001673cf780000000000000000a09113b <|
  consChunk 288 0x800000000000000004d8fc768000000000000000006ddedf800000000000000004c0e868 <|
  consChunk 288 0x800000000000000001223a1780000000000000000243bc26800000000000000001085090 <|
  consChunk 288 0x8000000000000000005a9e8c800000000000000000b7d81c8000000000000000010cb6f9 <|
  0x8000000000000001ffe2cf63800000000000002eed7c5e718000000000000000004bfaa1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1754` pass. -/
theorem node1754_first : firstCheck 1754 node1754 = true := by
  cega

/-- The fields `13` to `24` of the node `1754` pass. -/
theorem node1754_second : fieldsCheck 13 12 1754 node1754 = true := by
  cega

/-- The stored value of the node `1755`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1755 : ℕ :=
  consChunk 288 0x800000000000000000b55c7a80000000000000000370a5757ffffffffffffffffcee6927 <|
  consChunk 288 0x80000000000000000093f6207fffffffffffffffff3cbbae7ffffffffffffffffefa39a5 <|
  consChunk 288 0x7fffffffffffffffffa5c5288000000000000000004a94127fffffffffffffffff891373 <|
  consChunk 288 0x8000000000000000002ab71a7fffffffffffffffffcdf3a7800000000000000000558935 <|
  consChunk 288 0x7fffffffffffffffffda2cfb7fffffffffffffffffe5711a8000000000000000002d8bcd <|
  consChunk 288 0x7ffffffffffffffffff08ca080000000000000000024de837ffffffffffffffffffbadc5 <|
  consChunk 288 0x7fffffffffffffffffffb10480000000000000000019af1b7fffffffffffffffffefe34d <|
  consChunk 288 0x7ffffffffffffffffff0371e7fffffffffffffffffffab047fffffffffffffffffe87e5d <|
  consChunk 288 0x80000000000000009b0203e180000000000000008c0ee28e7ffffffffffffffffffc77ab <|
  consChunk 288 0x80000000000000005993d24080000000000000006d3feca380000000000000008ef87c0c <|
  consChunk 288 0x800000000000000006dd405a8000000000000000399ce46780000000000000004c227eb1 <|
  consChunk 288 0x800000000000000016ba060a8000000000000000238a451580000000000000002f017e4c <|
  consChunk 288 0x8000000000000000004ba4218000000000000000103d0c48800000000000000008a2b3f4 <|
  consChunk 288 0x80000000000000000482f1c2800000000000000001e0cf3680000000000000000c0a2b66 <|
  consChunk 288 0x800000000000000005c805398000000000000000006610d8800000000000000005f9872e <|
  consChunk 288 0x800000000000000001825b1380000000000000000277d56d800000000000000001680589 <|
  consChunk 288 0x800000000000000000586627800000000000000000f8abb58000000000000000010e264b <|
  0x8000000000000002372f1c33800000000000002e41aca6b68000000000000000004b0b3c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1755` pass. -/
theorem node1755_first : firstCheck 1755 node1755 = true := by
  cega

/-- The fields `13` to `24` of the node `1755` pass. -/
theorem node1755_second : fieldsCheck 13 12 1755 node1755 = true := by
  cega

/-- The stored value of the node `1756`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1756 : ℕ :=
  consChunk 288 0x800000000000000000af399c8000000000000000035951917ffffffffffffffffd0355db <|
  consChunk 288 0x8000000000000000008f02e17fffffffffffffffff42ebc07fffffffffffffffff0226f3 <|
  consChunk 288 0x7fffffffffffffffffa918ee8000000000000000004854ec7fffffffffffffffff8d276e <|
  consChunk 288 0x800000000000000000292ab87fffffffffffffffffcff5e5800000000000000000527803 <|
  consChunk 288 0x7fffffffffffffffffdbac527fffffffffffffffffe611f18000000000000000002bc3bf <|
  consChunk 288 0x7ffffffffffffffffff15c5f80000000000000000023a6267ffffffffffffffffffc0d79 <|
  consChunk 288 0x7fffffffffffffffffff76cc80000000000000000018aaec7ffffffffffffffffff04330 <|
  consChunk 288 0x7ffffffffffffffffff0b3e97fffffffffffffffffff71a17fffffffffffffffffe9486c <|
  consChunk 288 0x80000000000000006d71fba7800000000000000062087daa7ffffffffffffffffffcbee1 <|
  consChunk 288 0x800000000000000041c62f7d80000000000000004f0437d1800000000000000065e0bb37 <|
  consChunk 288 0x80000000000000000530d0da80000000000000002ba3bdb2800000000000000038b88c1e <|
  consChunk 288 0x800000000000000011c13eda80000000000000001b799283800000000000000023e178d1 <|
  consChunk 288 0x8000000000000000002b27a780000000000000000cc68a53800000000000000006c6609c <|
  consChunk 288 0x8000000000000000034ef3b78000000000000000019b46f380000000000000000969808b <|
  consChunk 288 0x800000000000000004845553800000000000000000391b7a800000000000000004db9333 <|
  consChunk 288 0x8000000000000000014cc5ff800000000000000001bb441180000000000000000137e611 <|
  consChunk 288 0x8000000000000000005639bc800000000000000000d59ccb800000000000000000ab91a1 <|
  0x800000000000000217f15f53800000000000002d9142de688000000000000000004a1df2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1756` pass. -/
theorem node1756_first : firstCheck 1756 node1756 = true := by
  cega

/-- The fields `13` to `24` of the node `1756` pass. -/
theorem node1756_second : fieldsCheck 13 12 1756 node1756 = true := by
  cega

/-- The stored value of the node `1757`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1757 : ℕ :=
  consChunk 288 0x800000000000000000a42f788000000000000000033d58667ffffffffffffffffd1c9c3d <|
  consChunk 288 0x800000000000000000862e1f7fffffffffffffffff4d2fe07fffffffffffffffff0e7321 <|
  consChunk 288 0x7fffffffffffffffffafabf080000000000000000044e1aa7fffffffffffffffff94ae6a <|
  consChunk 288 0x800000000000000000262bb07fffffffffffffffffd44a138000000000000000004c8962 <|
  consChunk 288 0x7fffffffffffffffffdedd097fffffffffffffffffe69b7780000000000000000027ff47 <|
  consChunk 288 0x7ffffffffffffffffff3759980000000000000000021823a7ffffffffffffffffffd353e <|
  consChunk 288 0x7ffffffffffffffffffe8b6c800000000000000000167dcb7ffffffffffffffffff090a6 <|
  consChunk 288 0x7ffffffffffffffffff17c607ffffffffffffffffffe85c37fffffffffffffffffeab1c6 <|
  consChunk 288 0x800000000000000029f906698000000000000000254e3c6a7ffffffffffffffffffd97d9 <|
  consChunk 288 0x80000000000000001b2d15b280000000000000001fa403ed800000000000000027bd2413 <|
  consChunk 288 0x8000000000000000023726ee8000000000000000132ceaa5800000000000000018024a43 <|
  consChunk 288 0x80000000000000000817e00880000000000000000c37c73480000000000000000f8e0059 <|
  consChunk 288 0x80000000000000000009d27c800000000000000005df4c0e800000000000000003122cb5 <|
  consChunk 288 0x8000000000000000015bc89d800000000000000000cf38cd800000000000000004494cde <|
  consChunk 288 0x80000000000000000213edc08000000000000000000be21a8000000000000000024f9df2 <|
  consChunk 288 0x800000000000000000ac9b0d800000000000000000a83a4e8000000000000000009f276b <|
  consChunk 288 0x8000000000000000005419158000000000000000006b65b3800000000000000000357d79 <|
  0x8000000000000001ac6ba701800000000000002cf743621b8000000000000000004932c0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1757` pass. -/
theorem node1757_first : firstCheck 1757 node1757 = true := by
  cega

/-- The fields `13` to `24` of the node `1757` pass. -/
theorem node1757_second : fieldsCheck 13 12 1757 node1757 = true := by
  cega

/-- The stored value of the node `1758`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1758 : ℕ :=
  consChunk 288 0x80000000000000000095f10e8000000000000000031e724f7ffffffffffffffffd389ee4 <|
  consChunk 288 0x8000000000000000007ad0037fffffffffffffffff5a1cb47fffffffffffffffff1d973b <|
  consChunk 288 0x7fffffffffffffffffb85f3b80000000000000000040a5fd7fffffffffffffffff9e773b <|
  consChunk 288 0x800000000000000000223a657fffffffffffffffffda23ea80000000000000000044ba3b <|
  consChunk 288 0x7fffffffffffffffffe32a177fffffffffffffffffe7147580000000000000000022ed11 <|
  consChunk 288 0x7ffffffffffffffffff667808000000000000000001ec47c7ffffffffffffffffffee070 <|
  consChunk 288 0x7ffffffffffffffffffd2b6a800000000000000000138db57ffffffffffffffffff0d14f <|
  consChunk 288 0x7ffffffffffffffffff276327ffffffffffffffffffd24447fffffffffffffffffec8349 <|
  consChunk 288 0x800000000000000007cfbac8800000000000000007902c847ffffffffffffffffffed0d3 <|
  consChunk 288 0x8000000000000000054a7f1a800000000000000005defa4180000000000000000765a4aa <|
  consChunk 288 0x800000000000000000624ccb800000000000000004222e60800000000000000004b1f6bc <|
  consChunk 288 0x8000000000000000019ef9568000000000000000023e1b4e800000000000000002b096ed <|
  consChunk 288 0x80000000000000000002fc448000000000000000012904e38000000000000000008dd5a9 <|
  consChunk 288 0x80000000000000000041669580000000000000000023f39f800000000000000000d826fb <|
  consChunk 288 0x80000000000000000073015f800000000000000000036d3c8000000000000000006afbb2 <|
  consChunk 288 0x8000000000000000002483e88000000000000000001fbf3a8000000000000000001b296e <|
  consChunk 288 0x800000000000000000520400800000000000000000116d728000000000000000000c3694 <|
  0x8000000000000001aeb03f87800000000000002c7cece40f8000000000000000004849a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1758` pass. -/
theorem node1758_first : firstCheck 1758 node1758 = true := by
  cega

/-- The fields `13` to `24` of the node `1758` pass. -/
theorem node1758_second : fieldsCheck 13 12 1758 node1758 = true := by
  cega

/-- The stored value of the node `1759`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1759 : ℕ :=
  consChunk 288 0x80000000000000000086dc64800000000000000002ff06da7ffffffffffffffffd551db5 <|
  consChunk 288 0x8000000000000000006ec8377fffffffffffffffff67b7ca7fffffffffffffffff2d71d3 <|
  consChunk 288 0x7fffffffffffffffffc1a32f8000000000000000003c38327fffffffffffffffffa8d879 <|
  consChunk 288 0x8000000000000000001e09707fffffffffffffffffe066e28000000000000000003c6b18 <|
  consChunk 288 0x7fffffffffffffffffe7c3d57fffffffffffffffffe7865b8000000000000000001d809c <|
  consChunk 288 0x7ffffffffffffffffff994f68000000000000000001bdecc80000000000000000000afb2 <|
  consChunk 288 0x7ffffffffffffffffffbaaeb8000000000000000001068d67ffffffffffffffffff10cf6 <|
  consChunk 288 0x7ffffffffffffffffff37ca47ffffffffffffffffffba1d07fffffffffffffffffee7019 <|
  consChunk 288 0x800000000000000022b9741e800000000000000020f386ab800000000000000000002482 <|
  consChunk 288 0x800000000000000011d631d8800000000000000016a37c5280000000000000001f212617 <|
  consChunk 288 0x80000000000000000132dc3c80000000000000000aa4ceca80000000000000000e6ad5c8 <|
  consChunk 288 0x80000000000000000394bec8800000000000000005a91aa4800000000000000007ca9414 <|
  consChunk 288 0x8000000000000000001c2d7780000000000000000275a926800000000000000001460cba <|
  consChunk 288 0x800000000000000000e4ee01800000000000000000258eda800000000000000001e06167 <|
  consChunk 288 0x800000000000000000f237408000000000000000002683c3800000000000000000b8908f <|
  consChunk 288 0x800000000000000000231bcd80000000000000000090a4db800000000000000000180c26 <|
  consChunk 288 0x8000000000000000004ffa4680000000000000000011a4ea80000000000000000050c5e3 <|
  0x8000000000000001b29c759c800000000000002c0289b42b80000000000000000047629a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1759` pass. -/
theorem node1759_first : firstCheck 1759 node1759 = true := by
  cega

/-- The fields `13` to `24` of the node `1759` pass. -/
theorem node1759_second : fieldsCheck 13 12 1759 node1759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
