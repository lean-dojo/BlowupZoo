/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0156
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1344` to `1351` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1344` to `1351`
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

* `node1344` to `node1351`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1344_first`, `_second` to `node1351_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1344`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1344 : ℕ :=
  consChunk 288 0x8000000000000002c9bfa6c8800000000000000f4c47bf4f7ffffffffffffff25fd14ac3 <|
  consChunk 288 0x800000000000000245169efc7ffffffffffffffce6ffd2ef7ffffffffffffffbbb2640c7 <|
  consChunk 288 0x7ffffffffffffffeafba5a25800000000000000139ab8eea7ffffffffffffffe37c98a10 <|
  consChunk 288 0x8000000000000000a031bfe57fffffffffffffff551fc9258000000000000001418c33eb <|
  consChunk 288 0x7fffffffffffffff7d27a5347fffffffffffffff84141fd580000000000000009ec73f5f <|
  consChunk 288 0x7fffffffffffffffd8cede558000000000000000926784a77fffffffffffffffff58a446 <|
  consChunk 288 0x7fffffffffffffffedb5d4db800000000000000057e696087fffffffffffffffb476edfb <|
  consChunk 288 0x7fffffffffffffffbef9ae8e7fffffffffffffffec9fa17f7fffffffffffffffa31a4921 <|
  consChunk 288 0x8000000000000000343034eb80000000000000002f39b2f47ffffffffffffffffd4b7e27 <|
  consChunk 288 0x80000000000000001e6fb9d7800000000000000024c2c26480000000000000002fe6a0f6 <|
  consChunk 288 0x80000000000000000247e1fd80000000000000001449951580000000000000001a0452b5 <|
  consChunk 288 0x800000000000000007e024ce80000000000000000bf5d69380000000000000000f8e664f <|
  consChunk 288 0x8000000000000000001b44188000000000000000059b6298800000000000000002e3143d <|
  consChunk 288 0x80000000000000000184e98c8000000000000000009f6a3d800000000000000004292233 <|
  consChunk 288 0x80000000000000000210a25e80000000000000000024301380000000000000000202da08 <|
  consChunk 288 0x8000000000000000008b88e6800000000000000000d45de1800000000000000000772a6b <|
  consChunk 288 0x800000000000000195054fc98000000000000000005132658000000000000000005e71df <|
  0x8000000000000002498e5098800000000000061c4d97f45480000000000000000a1c80cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1344` pass. -/
theorem node1344_first : firstCheck 1344 node1344 = true := by
  cega

/-- The fields `13` to `24` of the node `1344` pass. -/
theorem node1344_second : fieldsCheck 13 12 1344 node1344 = true := by
  cega

/-- The stored value of the node `1345`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1345 : ℕ :=
  consChunk 288 0x8000000000000002bd7846d0800000000000000f0ed080677ffffffffffffff296a0fe26 <|
  consChunk 288 0x80000000000000023b1f347d7ffffffffffffffcf44774e97ffffffffffffffbcd1d5d0e <|
  consChunk 288 0x7ffffffffffffffeb5c3dfdc80000000000000013486cb217ffffffffffffffe3fb7fb61 <|
  consChunk 288 0x80000000000000009d58861b7fffffffffffffff585f434980000000000000013bd7db25 <|
  consChunk 288 0x7fffffffffffffff7f9e59aa7fffffffffffffff85f56b7680000000000000009bcf701a <|
  consChunk 288 0x7fffffffffffffffd9c0c06d80000000000000008fe864087fffffffffffffffff90d745 <|
  consChunk 288 0x7fffffffffffffffedce4fb78000000000000000563dc2587fffffffffffffffb59ad0fa <|
  consChunk 288 0x7fffffffffffffffc00d09647fffffffffffffffecbc41fc7fffffffffffffffa4b29510 <|
  consChunk 288 0x80000000000000004f881d1980000000000000004a398ee37ffffffffffffffffd7d4a8b <|
  consChunk 288 0x80000000000000002719b8c080000000000000003290da29800000000000000046734356 <|
  consChunk 288 0x8000000000000000028095008000000000000000164cd54280000000000000001f06d619 <|
  consChunk 288 0x8000000000000000070ef3ef80000000000000000b6379a080000000000000001008b24f <|
  consChunk 288 0x80000000000000000046f00a800000000000000004c2bd9880000000000000000276f978 <|
  consChunk 288 0x800000000000000001f720e080000000000000000026440d800000000000000003b2bddf <|
  consChunk 288 0x800000000000000001df8f1d80000000000000000061e6558000000000000000013b7c49 <|
  consChunk 288 0x800000000000000000278ebc8000000000000000014cd45a800000000000000000113084 <|
  consChunk 288 0x80000000000000018ecd84438000000000000000000f36d3800000000000000000c5a296 <|
  0x8000000000000002497111e1800000000000061003774d2e80000000000000000a08138f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1345` pass. -/
theorem node1345_first : firstCheck 1345 node1345 = true := by
  cega

/-- The fields `13` to `24` of the node `1345` pass. -/
theorem node1345_second : fieldsCheck 13 12 1345 node1345 = true := by
  cega

/-- The stored value of the node `1346`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1346 : ℕ :=
  consChunk 288 0x8000000000000002b157dccc800000000000000ed249854f7ffffffffffffff2cc98bce8 <|
  consChunk 288 0x800000000000000231479bee7ffffffffffffffd016233747ffffffffffffffbded5af46 <|
  consChunk 288 0x7ffffffffffffffebbbbbeea80000000000000012f7409f87ffffffffffffffe478e14eb <|
  consChunk 288 0x80000000000000009a88138a7fffffffffffffff5b96804480000000000000013634082e <|
  consChunk 288 0x7fffffffffffffff820ebde27fffffffffffffff87cee5cb800000000000000098df0068 <|
  consChunk 288 0x7fffffffffffffffdab19b6780000000000000008d715d4a7fffffffffffffffffc984e6 <|
  consChunk 288 0x7fffffffffffffffede5262280000000000000005498f8127fffffffffffffffb6b9fa74 <|
  consChunk 288 0x7fffffffffffffffc11cdbed7fffffffffffffffecd705787fffffffffffffffa645d7ed <|
  consChunk 288 0x80000000000000007f14909a800000000000000075b730ed7ffffffffffffffffdaf7a49 <|
  consChunk 288 0x800000000000000040ce95b4800000000000000052d3a6cb800000000000000071b7de80 <|
  consChunk 288 0x8000000000000000046ca115800000000000000025cf45ba8000000000000000345249bd <|
  consChunk 288 0x80000000000000000ce8cb8b800000000000000014c6f20080000000000000001ce27eda <|
  consChunk 288 0x800000000000000000646069800000000000000008dfa2fc800000000000000004b12b79 <|
  consChunk 288 0x8000000000000000034518558000000000000000008ed42d800000000000000006cb2024 <|
  consChunk 288 0x800000000000000003572b2a8000000000000000008a3ff9800000000000000002ab2d24 <|
  consChunk 288 0x800000000000000000771dea8000000000000000021116758000000000000000005d9af4 <|
  consChunk 288 0x800000000000000188af7416800000000000000000467c7a80000000000000000122edc5 <|
  0x8000000000000002481557a88000000000000603cc5566fa800000000000000009f3d540

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1346` pass. -/
theorem node1346_first : firstCheck 1346 node1346 = true := by
  cega

/-- The fields `13` to `24` of the node `1346` pass. -/
theorem node1346_second : fieldsCheck 13 12 1346 node1346 = true := by
  cega

/-- The stored value of the node `1347`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1347 : ℕ :=
  consChunk 288 0x8000000000000002a5a94865800000000000000e96fbd6e67ffffffffffffff301745b28 <|
  consChunk 288 0x800000000000000227cb20417ffffffffffffffd0e118a077ffffffffffffffbf00c2c46 <|
  consChunk 288 0x7ffffffffffffffec1705fc180000000000000012a85cf337ffffffffffffffe4f171a35 <|
  consChunk 288 0x800000000000000097d6698a7fffffffffffffff5ea1f9bb800000000000000130cc70c3 <|
  consChunk 288 0x7fffffffffffffff845eee9e7fffffffffffffff89a1f1ae800000000000000096143776 <|
  consChunk 288 0x7fffffffffffffffdb8ddaec80000000000000008b108a7c7ffffffffffffffffff6cac7 <|
  consChunk 288 0x7fffffffffffffffee04dff980000000000000005309e9f27fffffffffffffffb7d59350 <|
  consChunk 288 0x7fffffffffffffffc224bbf17fffffffffffffffecfa87577fffffffffffffffa7ca7f3e <|
  consChunk 288 0x80000000000000009bb118a980000000000000008de784397ffffffffffffffffdd955e8 <|
  consChunk 288 0x80000000000000005651fdc280000000000000006af24bd780000000000000008e12fd9f <|
  consChunk 288 0x8000000000000000067728ed800000000000000035f3c1428000000000000000484a40cd <|
  consChunk 288 0x800000000000000014925dd78000000000000000205b0ac080000000000000002b8090b4 <|
  consChunk 288 0x8000000000000000005b830580000000000000000e87fdfa800000000000000007b98a14 <|
  consChunk 288 0x8000000000000000045b334580000000000000000182113580000000000000000ae0b65f <|
  consChunk 288 0x8000000000000000053f27178000000000000000007c4003800000000000000005209f2f <|
  consChunk 288 0x8000000000000000013789508000000000000000027fa2408000000000000000011cca7b <|
  consChunk 288 0x800000000000000182aaabf1800000000000000000c9297080000000000000000129a709 <|
  0x80000000000000024ac6bbcf80000000000005f7a663ee4b800000000000000009dfc557

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1347` pass. -/
theorem node1347_first : firstCheck 1347 node1347 = true := by
  cega

/-- The fields `13` to `24` of the node `1347` pass. -/
theorem node1347_second : fieldsCheck 13 12 1347 node1347 = true := by
  cega

/-- The stored value of the node `1348`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1348 : ℕ :=
  consChunk 288 0x80000000000000029aa77d87800000000000000e5d20b57c7ffffffffffffff334fede6e <|
  consChunk 288 0x80000000000000021ed872307ffffffffffffffd1a2442a37ffffffffffffffc008bf273 <|
  consChunk 288 0x7ffffffffffffffec6baca72800000000000000125cab9167ffffffffffffffe56297b35 <|
  consChunk 288 0x80000000000000009554c48e7fffffffffffffff6165c43580000000000000012bc38ecb <|
  consChunk 288 0x7fffffffffffffff867a8e917fffffffffffffff8b6fa50480000000000000009386fb3d <|
  consChunk 288 0x7fffffffffffffffdc4616f9800000000000000088d1050d8000000000000000000f61d2 <|
  consChunk 288 0x7fffffffffffffffee35b7f78000000000000000519e8e287fffffffffffffffb8ee80bf <|
  consChunk 288 0x7fffffffffffffffc321246c7fffffffffffffffed2f19c87fffffffffffffffa938ff24 <|
  consChunk 288 0x80000000000000008dcdd4f280000000000000007ede0d307ffffffffffffffffdf405bb <|
  consChunk 288 0x800000000000000055ef0f1d8000000000000000671167ea8000000000000000842c74ce <|
  consChunk 288 0x800000000000000006f24d0b8000000000000000397090aa80000000000000004a7eea45 <|
  consChunk 288 0x800000000000000017bcfbb980000000000000002498623d80000000000000002fdb47fe <|
  consChunk 288 0x80000000000000000033893b80000000000000001113a38a800000000000000009111e02 <|
  consChunk 288 0x800000000000000004548fc580000000000000000237c40880000000000000000c96caef <|
  consChunk 288 0x80000000000000000605c2bc8000000000000000004354d580000000000000000695c40a <|
  consChunk 288 0x800000000000000001ca4b578000000000000000023d7605800000000000000001b15ddf <|
  consChunk 288 0x80000000000000017cbebaae8000000000000000012bbb75800000000000000000d43461 <|
  0x8000000000000002b3e9a18c80000000000005eb94d4e771800000000000000009cbe352

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1348` pass. -/
theorem node1348_first : firstCheck 1348 node1348 = true := by
  cega

/-- The fields `13` to `24` of the node `1348` pass. -/
theorem node1348_second : fieldsCheck 13 12 1348 node1348 = true := by
  cega

/-- The stored value of the node `1349`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1349 : ℕ :=
  consChunk 288 0x80000000000000029070d768800000000000000e24d4874e7ffffffffffffff3671e8a04 <|
  consChunk 288 0x800000000000000216879d147ffffffffffffffd2581167e7ffffffffffffffc1039c4c0 <|
  consChunk 288 0x7ffffffffffffffecb86ff028000000000000001214a532c7ffffffffffffffe5cafc1ae <|
  consChunk 288 0x8000000000000000930beab97fffffffffffffff63d3856c8000000000000001272b3bc9 <|
  consChunk 288 0x7fffffffffffffff8857202d7fffffffffffffff8d38955780000000000000009143b455 <|
  consChunk 288 0x7fffffffffffffffdcd25b12800000000000000086b882238000000000000000000e95b9 <|
  consChunk 288 0x7fffffffffffffffee7bde308000000000000000505e22847fffffffffffffffba05384a <|
  consChunk 288 0x7fffffffffffffffc41038f57fffffffffffffffed7903267fffffffffffffffaa8d71d2 <|
  consChunk 288 0x800000000000000060ca43de800000000000000054ea75af7ffffffffffffffffdfc0591 <|
  consChunk 288 0x80000000000000004004176480000000000000004a632a7d80000000000000005c225fa1 <|
  consChunk 288 0x800000000000000005784ee280000000000000002d7a4a768000000000000000392e229d <|
  consChunk 288 0x800000000000000013d5555f80000000000000001e09b9ab80000000000000002660e689 <|
  consChunk 288 0x8000000000000000000d01a280000000000000000e6feea48000000000000000079f2190 <|
  consChunk 288 0x800000000000000003370b6c8000000000000000021b12bb80000000000000000a88c3c9 <|
  consChunk 288 0x80000000000000000509ee3d8000000000000000000df436800000000000000005d981da <|
  consChunk 288 0x800000000000000001b754ea80000000000000000180cce7800000000000000001a18929 <|
  consChunk 288 0x800000000000000176eb31478000000000000000011d5deb80000000000000000068a4f9 <|
  0x80000000000000029401441580000000000005dfa8b6be1d800000000000000009b82eae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1349` pass. -/
theorem node1349_first : firstCheck 1349 node1349 = true := by
  cega

/-- The fields `13` to `24` of the node `1349` pass. -/
theorem node1349_second : fieldsCheck 13 12 1349 node1349 = true := by
  cega

/-- The stored value of the node `1350`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1350 : ℕ :=
  consChunk 288 0x80000000000000028700c0c9800000000000000dee102f977ffffffffffffff397dadfda <|
  consChunk 288 0x80000000000000020ed4ffa47ffffffffffffffd302c01707ffffffffffffffc1f19d6f0 <|
  consChunk 288 0x7ffffffffffffffecfd81ad180000000000000011d037a6f7ffffffffffffffe62ad0ae8 <|
  consChunk 288 0x800000000000000090fa59e57fffffffffffffff65ed69c680000000000000012300fae7 <|
  consChunk 288 0x7fffffffffffffff89f62fd97fffffffffffffff8efcc09f80000000000000008f48bd2a <|
  consChunk 288 0x7fffffffffffffffdd33c747800000000000000084c620ab7ffffffffffffffffff5398e <|
  consChunk 288 0x7fffffffffffffffeed69f4980000000000000004f47ad9b7fffffffffffffffbb19ac86 <|
  consChunk 288 0x7fffffffffffffffc4f22b0a7fffffffffffffffedd7a0797fffffffffffffffabc86821 <|
  consChunk 288 0x800000000000000039b5aa2f8000000000000000329308387ffffffffffffffffdf1dc02 <|
  consChunk 288 0x800000000000000026bb5c7980000000000000002c936da7800000000000000036f22536 <|
  consChunk 288 0x8000000000000000033fb71f80000000000000001c0f785c800000000000000022b8a5dc <|
  consChunk 288 0x80000000000000000c203957800000000000000012233c93800000000000000016e63c63 <|
  consChunk 288 0x800000000000000000074462800000000000000008d2fa9c800000000000000004978954 <|
  consChunk 288 0x800000000000000001eed0f98000000000000000014485d78000000000000000066ea86f <|
  consChunk 288 0x8000000000000000031f4dde80000000000000000007a7ca80000000000000000389e351 <|
  consChunk 288 0x8000000000000000010f6d87800000000000000000e4f821800000000000000000faedfb <|
  consChunk 288 0x8000000000000001712fa2d1800000000000000000aa2cdd8000000000000000003f709a <|
  0x800000000000000252ed476c80000000000005d3f294ab51800000000000000009a4a6e9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1350` pass. -/
theorem node1350_first : firstCheck 1350 node1350 = true := by
  cega

/-- The fields `13` to `24` of the node `1350` pass. -/
theorem node1350_second : fieldsCheck 13 12 1350 node1350 = true := by
  cega

/-- The stored value of the node `1351`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1351 : ℕ :=
  consChunk 288 0x80000000000000027e30fada800000000000000db8aa28fe7ffffffffffffff3c75b5e78 <|
  consChunk 288 0x800000000000000207a24dbd7ffffffffffffffd3a4533707ffffffffffffffc2d4ebd82 <|
  consChunk 288 0x7ffffffffffffffed3c773e7800000000000000118eca6847ffffffffffffffe683c2538 <|
  consChunk 288 0x80000000000000008f14b3627fffffffffffffff67c57f9c80000000000000011f2eb28c <|
  consChunk 288 0x7fffffffffffffff8b64de4e7fffffffffffffff90bb96eb80000000000000008d86e1e7 <|
  consChunk 288 0x7fffffffffffffffdd743684800000000000000082f2a7267fffffffffffffffffc96814 <|
  consChunk 288 0x7fffffffffffffffef409c5b80000000000000004e524a827fffffffffffffffbc2b561e <|
  consChunk 288 0x7fffffffffffffffc5c92c8b7fffffffffffffffee4599e47fffffffffffffffaceec0de <|
  consChunk 288 0x800000000000000038f306cd8000000000000000344df1937ffffffffffffffffdd9f031 <|
  consChunk 288 0x80000000000000001f209bba8000000000000000265e4b8b8000000000000000336fed4e <|
  consChunk 288 0x8000000000000000021cb92e800000000000000013bdcc1c800000000000000019d115f6 <|
  consChunk 288 0x800000000000000007084d3b80000000000000000ac54f1b80000000000000000e37e01e <|
  consChunk 288 0x80000000000000000026e5cb800000000000000004e876868000000000000000027d5643 <|
  consChunk 288 0x8000000000000000018c8625800000000000000000657249800000000000000003b23363 <|
  consChunk 288 0x800000000000000001df79a8800000000000000000358935800000000000000001914f36 <|
  consChunk 288 0x8000000000000000005df737800000000000000000eb274280000000000000000047133f <|
  consChunk 288 0x80000000000000016b8ba471800000000000000000310e9a8000000000000000007b17b2 <|
  0x800000000000000258a3bb5a80000000000005c85606626c800000000000000009914b85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1351` pass. -/
theorem node1351_first : firstCheck 1351 node1351 = true := by
  cega

/-- The fields `13` to `24` of the node `1351` pass. -/
theorem node1351_second : fieldsCheck 13 12 1351 node1351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
