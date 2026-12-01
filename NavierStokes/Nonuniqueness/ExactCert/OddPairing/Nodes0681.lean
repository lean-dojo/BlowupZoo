/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0669
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5448` to `5455` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5448` to `5455`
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

* `node5448` to `node5455`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5448_first`, `_second` to `node5455_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5448`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5448 : ℕ :=
  consChunk 288 0x8000000000000000e81e65a18000000000000003410ce94e7ffffffffffffff717e0b530 <|
  consChunk 288 0x80000000000000008def9ab87fffffffffffffff1f68616d7ffffffffffffffefd173939 <|
  consChunk 288 0x7fffffffffffffffb02f60d880000000000000006b96f9ea7fffffffffffffff89f98099 <|
  consChunk 288 0x80000000000000002b268b427fffffffffffffffd723b7b68000000000000000586c9273 <|
  consChunk 288 0x7fffffffffffffffdeeaec6a7fffffffffffffffdfb6e11480000000000000002aa2df31 <|
  consChunk 288 0x7ffffffffffffffff59ce0d6800000000000000026efab4d8000000000000000007ba36f <|
  consChunk 288 0x7ffffffffffffffff9ccce498000000000000000170079947fffffffffffffffed85e72a <|
  consChunk 288 0x7fffffffffffffffefc0648e7ffffffffffffffffb83d0ef7fffffffffffffffe74e10c9 <|
  consChunk 288 0x80000000000305fa1941e2498000000000832f539b62b6087ffffffffffffffffec8c99e <|
  consChunk 288 0x80000000000003db6603634280000000000011c61e098f59800000000000217b5b751ca1 <|
  consChunk 288 0x8000000000000aed95dd5d048000000000000031e9277d6980000000000002d054bfb2d0 <|
  consChunk 288 0x800000000000005eb65430e88000000000000036032a59ef800000000000019d99299cda <|
  consChunk 288 0x800000000000000298e23181800000000000000313e774d880000000000000031f0b5392 <|
  consChunk 288 0x8000000000000000e97f427a8000000000000001aa082c08800000000000000d2a101176 <|
  consChunk 288 0x8000000000000000df0850b3800000000000000c52fcde8180000000000000002b20bfe2 <|
  consChunk 288 0x80000000000000024a641030800000000000000075a668f28000000000000007dbbe4397 <|
  consChunk 288 0x80000000000000006b3e1138800000000000000160db02be8000000000000004fac75c58 <|
  0x8000000000008c4bd12f70c08000000000002932e6f73f03800000000000000020272431

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5448` pass. -/
theorem node5448_first : firstCheck 5448 node5448 = true := by
  cega

/-- The fields `13` to `24` of the node `5448` pass. -/
theorem node5448_second : fieldsCheck 13 12 5448 node5448 = true := by
  cega

/-- The stored value of the node `5449`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5449 : ℕ :=
  consChunk 288 0x8000000000000000e58e8a0c8000000000000003352b70897ffffffffffffff7365c1f7e <|
  consChunk 288 0x80000000000000008c6e47937fffffffffffffff220d3fb57fffffffffffffff0044dbd7 <|
  consChunk 288 0x7fffffffffffffffb0dfa3c680000000000000006a3c8f887fffffffffffffff8b2ed959 <|
  consChunk 288 0x80000000000000002abcc2f07fffffffffffffffd7639d8d800000000000000057919c9c <|
  consChunk 288 0x7fffffffffffffffdf2554507fffffffffffffffe033c15180000000000000002a508ca2 <|
  consChunk 288 0x7ffffffffffffffff591b8598000000000000000268176b38000000000000000005bf446 <|
  consChunk 288 0x7ffffffffffffffff9fe4eaf800000000000000016d75da77fffffffffffffffedceaa40 <|
  consChunk 288 0x7fffffffffffffffeff25b987ffffffffffffffffbb013a27fffffffffffffffe7925529 <|
  consChunk 288 0x80000000000300929fc5d67680000000008261cc1da3827a7ffffffffffffffffeb6ef0f <|
  consChunk 288 0x80000000000003d90ff20309800000000000119c2a3c516d800000000000215a0c191cd3 <|
  consChunk 288 0x8000000000000ade6a0a94288000000000000030ce74ee2880000000000002c7de81b773 <|
  consChunk 288 0x800000000000005d8262016280000000000000360ae01027800000000000019914ae955b <|
  consChunk 288 0x80000000000000028c4e50758000000000000003155ae0468000000000000003229c295e <|
  consChunk 288 0x8000000000000000e5d5a4528000000000000001a728eb6e800000000000000cead0e0e2 <|
  consChunk 288 0x8000000000000000d767a09d800000000000000c335ed3ac80000000000000002b4d4a48 <|
  consChunk 288 0x800000000000000248d0de88800000000000000073a1386d8000000000000007ce527887 <|
  consChunk 288 0x800000000000000069a7bced8000000000000001605590498000000000000004eaa83737 <|
  0x8000000000008c0bc2f4dd3e800000000000290a86828d8380000000000000002008de6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5449` pass. -/
theorem node5449_first : firstCheck 5449 node5449 = true := by
  cega

/-- The fields `13` to `24` of the node `5449` pass. -/
theorem node5449_second : fieldsCheck 13 12 5449 node5449 = true := by
  cega

/-- The stored value of the node `5450`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5450 : ℕ :=
  consChunk 288 0x8000000000000000e2dd3d278000000000000003294dc6dc7ffffffffffffff754991f39 <|
  consChunk 288 0x80000000000000008ad0ee8c7fffffffffffffff24cbf6757fffffffffffffff038c6a72 <|
  consChunk 288 0x7fffffffffffffffb1a996a1800000000000000068dc89957fffffffffffffff8c7d9a04 <|
  consChunk 288 0x80000000000000002a47d3987fffffffffffffffd7b6cd12800000000000000056a10960 <|
  consChunk 288 0x7fffffffffffffffdf6d9a617fffffffffffffffe0ae0849800000000000000029ee491c <|
  consChunk 288 0x7ffffffffffffffff591e2528000000000000000260cd771800000000000000000439f78 <|
  consChunk 288 0x7ffffffffffffffffa28ff9a800000000000000016a4d9617fffffffffffffffee15af6e <|
  consChunk 288 0x7ffffffffffffffff02608d67ffffffffffffffffbd59c087fffffffffffffffe7db03a3 <|
  consChunk 288 0x800000000002fb378aba23148000000000819588a4f391367ffffffffffffffffeaa547c <|
  consChunk 288 0x80000000000003d693f19d958000000000001172c36bee28800000000000213855d89d4e <|
  consChunk 288 0x8000000000000acf4bab89fb800000000000002fb65e822880000000000002bf87d0915d <|
  consChunk 288 0x800000000000005c54e8f70f80000000000000360e6156d18000000000000194a33defa0 <|
  consChunk 288 0x80000000000000027fe7d5b580000000000000031691097e800000000000000325e7e773 <|
  consChunk 288 0x8000000000000000e1a051f48000000000000001a4c93f6b800000000000000cad0faab9 <|
  consChunk 288 0x8000000000000000cfe4c6f5800000000000000c141f9d3380000000000000002bfccdcf <|
  consChunk 288 0x8000000000000002478f1ff4800000000000000071271cc38000000000000007c17908f4 <|
  consChunk 288 0x800000000000000068176c4480000000000000015ff598448000000000000004da7ded95 <|
  0x8000000000008bcbb1826d9c80000000000028e23e16a78b80000000000000001feac34d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5450` pass. -/
theorem node5450_first : firstCheck 5450 node5450 = true := by
  cega

/-- The fields `13` to `24` of the node `5450` pass. -/
theorem node5450_second : fieldsCheck 13 12 5450 node5450 = true := by
  cega

/-- The stored value of the node `5451`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5451 : ℕ :=
  consChunk 288 0x8000000000000000dfeb17fa80000000000000031d52fe407ffffffffffffff772b6e8b2 <|
  consChunk 288 0x800000000000000088feadfc7fffffffffffffff27bedea67fffffffffffffff070a66b9 <|
  consChunk 288 0x7fffffffffffffffb2a1dfcb8000000000000000676f064b7fffffffffffffff8dfbd7d2 <|
  consChunk 288 0x800000000000000029be95b17fffffffffffffffd82c006a8000000000000000558891b4 <|
  consChunk 288 0x7fffffffffffffffdfce7e817fffffffffffffffe1253f7e8000000000000000296f7680 <|
  consChunk 288 0x7ffffffffffffffff5a575fc8000000000000000258be40a800000000000000000378001 <|
  consChunk 288 0x7ffffffffffffffffa4896dd800000000000000016618e627fffffffffffffffee5a9139 <|
  consChunk 288 0x7ffffffffffffffff05d538a7ffffffffffffffffbf014047fffffffffffffffe82c1e39 <|
  consChunk 288 0x800000000002f5ecb292cb65800000000080ca6b2bd1a6077ffffffffffffffffea68e6e <|
  consChunk 288 0x80000000000003d3b644c972800000000000114a6f6ead85800000000000211579c00bbb <|
  consChunk 288 0x8000000000000ac01e198f8a800000000000002ea476ea9d80000000000002b77acb2ed4 <|
  consChunk 288 0x800000000000005b34a5eec28000000000000035ff14b35680000000000001905cb987b0 <|
  consChunk 288 0x80000000000000027398308b8000000000000003134f6acf8000000000000003261eea04 <|
  consChunk 288 0x8000000000000000dc5d7e7d8000000000000001a28376e9800000000000000c717c6c81 <|
  consChunk 288 0x8000000000000000c7ce7e79800000000000000bf51c90cf80000000000000002b798319 <|
  consChunk 288 0x8000000000000002458b05c780000000000000006e0d7c918000000000000007b55d1120 <|
  consChunk 288 0x8000000000000000668d078d80000000000000015f06efb88000000000000004ca973985 <|
  0x8000000000008b8bab82cdc280000000000028ba15bdc8bf80000000000000001fcccc1c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5451` pass. -/
theorem node5451_first : firstCheck 5451 node5451 = true := by
  cega

/-- The fields `13` to `24` of the node `5451` pass. -/
theorem node5451_second : fieldsCheck 13 12 5451 node5451 = true := by
  cega

/-- The stored value of the node `5452`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5452 : ℕ :=
  consChunk 288 0x8000000000000000dca9b1858000000000000003112b72877ffffffffffffff790c48220 <|
  consChunk 288 0x800000000000000086ec1d097fffffffffffffff2af216137fffffffffffffff0acc0717 <|
  consChunk 288 0x7fffffffffffffffb3d1e38e800000000000000065f05a2a7fffffffffffffff8fb3b24d <|
  consChunk 288 0x8000000000000000291ce6e17fffffffffffffffd8c9e7378000000000000000543fd51a <|
  consChunk 288 0x7fffffffffffffffe04ce4ed7fffffffffffffffe19939dd800000000000000028ce4e70 <|
  consChunk 288 0x7ffffffffffffffff5d01d59800000000000000024fbe6f980000000000000000039bd34 <|
  consChunk 288 0x7ffffffffffffffffa5b2dd68000000000000000160a1d5d7fffffffffffffffee9d2934 <|
  consChunk 288 0x7ffffffffffffffff09922c07ffffffffffffffffbfd8a7b7fffffffffffffffe8877cb5 <|
  consChunk 288 0x800000000002f0b4b6af7da9800000000080005ccb69d0f37ffffffffffffffffead391f <|
  consChunk 288 0x80000000000003d05f3cf23080000000000011239f323c9b80000000000020f1168c4e0b <|
  consChunk 288 0x8000000000000ab0cdbef521800000000000002da4602c5e80000000000002afe1f51b3e <|
  consChunk 288 0x800000000000005a29319e4b8000000000000035d7b04feb800000000000018c58cd2008 <|
  consChunk 288 0x80000000000000026765b0fa80000000000000030a9a1a6380000000000000032257a885 <|
  consChunk 288 0x8000000000000000d68a097b8000000000000001a020b8e0800000000000000c3a1e95be <|
  consChunk 288 0x8000000000000000bf67e9ec800000000000000bd656fbeb80000000000000002914d572 <|
  consChunk 288 0x800000000000000242074c0480000000000000006ac240cd8000000000000007aa266e89 <|
  consChunk 288 0x80000000000000006508778180000000000000015d11eb738000000000000004bb77aa1e <|
  0x8000000000008b4bdeb135da8000000000002892268668c680000000000000001faee4e6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5452` pass. -/
theorem node5452_first : firstCheck 5452 node5452 = true := by
  cega

/-- The fields `13` to `24` of the node `5452` pass. -/
theorem node5452_second : fieldsCheck 13 12 5452 node5452 = true := by
  cega

/-- The stored value of the node `5453`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5453 : ℕ :=
  consChunk 288 0x8000000000000000d91e77c1800000000000000304dbc3e87ffffffffffffff7aebe08ee <|
  consChunk 288 0x8000000000000000849d8d917fffffffffffffff2e611c427fffffffffffffff0ecc9d14 <|
  consChunk 288 0x7fffffffffffffffb535e75780000000000000006461c8077fffffffffffffff91a15213 <|
  consChunk 288 0x800000000000000028647b6a7fffffffffffffffd98dd28e800000000000000052ca02e8 <|
  consChunk 288 0x7fffffffffffffffe0e6dd7a7fffffffffffffffe20a1dec8000000000000000280d083c <|
  consChunk 288 0x7ffffffffffffffff6105a448000000000000000245de7b3800000000000000000495cfe <|
  consChunk 288 0x7ffffffffffffffffa61a28e8000000000000000159fd1cf7fffffffffffffffeedd9845 <|
  consChunk 288 0x7ffffffffffffffff0d92f8a7ffffffffffffffffbfed6b77fffffffffffffffe8ec6f57 <|
  consChunk 288 0x800000000002eb9066f2d3e680000000007f3751ffca2a9e7ffffffffffffffffebda645 <|
  consChunk 288 0x80000000000003cc9efa3ea080000000000010fe9461449480000000000020cb370aa77f <|
  consChunk 288 0x8000000000000aa154440130800000000000002cc838a12880000000000002a8df796a1b <|
  consChunk 288 0x80000000000000593a87344680000000000000359ebbf2218000000000000188ab5df034 <|
  consChunk 288 0x80000000000000025b6027b78000000000000002ffcf260480000000000000031c38051e <|
  consChunk 288 0x8000000000000000d1780b6b80000000000000019dec1e72800000000000000c0a81f6a5 <|
  consChunk 288 0x8000000000000000b81e4a01800000000000000bb7da6d30800000000000000025d97524 <|
  consChunk 288 0x80000000000000023cfe9086800000000000000068120a888000000000000007a02ca6ec <|
  consChunk 288 0x80000000000000006389a53d80000000000000015a1b81548000000000000004ad94b71e <|
  0x8000000000008b0c725a52e5800000000000286a85d4f94a80000000000000001f90fc8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5453` pass. -/
theorem node5453_first : firstCheck 5453 node5453 = true := by
  cega

/-- The fields `13` to `24` of the node `5453` pass. -/
theorem node5453_second : fieldsCheck 13 12 5453 node5453 = true := by
  cega

/-- The stored value of the node `5454`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5454 : ℕ :=
  consChunk 288 0x8000000000000000d56134e58000000000000002f87b661e7ffffffffffffff7cc8e15f1 <|
  consChunk 288 0x80000000000000008225dfe17fffffffffffffff31f80f2f7fffffffffffffff12f6e2e8 <|
  consChunk 288 0x7fffffffffffffffb6be116d800000000000000062c925c37fffffffffffffff93b3f359 <|
  consChunk 288 0x8000000000000000279c69ae7fffffffffffffffda6c6bfc80000000000000005134fdf3 <|
  consChunk 288 0x7fffffffffffffffe19428187fffffffffffffffe2785dca800000000000000027354095 <|
  consChunk 288 0x7ffffffffffffffff65feb69800000000000000023b662f18000000000000000006284c5 <|
  consChunk 288 0x7ffffffffffffffffa5f5e5f8000000000000000152849107fffffffffffffffef1c3f65 <|
  consChunk 288 0x7ffffffffffffffff11c19207ffffffffffffffffbf760647fffffffffffffffe957eec5 <|
  consChunk 288 0x800000000002e67e82397dea80000000007e6f4c5f1d48f67ffffffffffffffffed50ac6 <|
  consChunk 288 0x80000000000003c89d28a52380000000000010db444ca54080000000000020a438a614c7 <|
  consChunk 288 0x8000000000000a91b8d5395b800000000000002c1da7c07580000000000002a27c276d5a <|
  consChunk 288 0x80000000000000586ce5e8f580000000000000356107741680000000000001855acb284e <|
  consChunk 288 0x80000000000000024f8a4b008000000000000002f833d237800000000000000316a9f54b <|
  consChunk 288 0x8000000000000000ce645bdc80000000000000019c83bddb800000000000000be5a99702 <|
  consChunk 288 0x8000000000000000b39a2901800000000000000b999fd684800000000000000023c81313 <|
  consChunk 288 0x8000000000000002370c408d800000000000000066968539800000000000000797d053d6 <|
  consChunk 288 0x800000000000000062107a3f80000000000000015693bad88000000000000004a1066e8e <|
  0x8000000000008acd2300499680000000000028430f6717fd80000000000000001f732efc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5454` pass. -/
theorem node5454_first : firstCheck 5454 node5454 = true := by
  cega

/-- The fields `13` to `24` of the node `5454` pass. -/
theorem node5454_second : fieldsCheck 13 12 5454 node5454 = true := by
  cega

/-- The stored value of the node `5455`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5455 : ℕ :=
  consChunk 288 0x8000000000000000d196a1ce8000000000000002ec2f23337ffffffffffffff7ea12e538 <|
  consChunk 288 0x80000000000000007fa234f57fffffffffffffff359836d67fffffffffffffff1729da98 <|
  consChunk 288 0x7fffffffffffffffb85203f98000000000000000612f851c7fffffffffffffff95d1b7f4 <|
  consChunk 288 0x800000000000000026cf8d677fffffffffffffffdb5448fc80000000000000004f963303 <|
  consChunk 288 0x7fffffffffffffffe24814de7fffffffffffffffe2e49ee880000000000000002655ca02 <|
  consChunk 288 0x7ffffffffffffffff6b5376d8000000000000000230c44928000000000000000007f58b2 <|
  consChunk 288 0x7ffffffffffffffffa599092800000000000000014ac2b8f7fffffffffffffffef59aa99 <|
  consChunk 288 0x7ffffffffffffffff15fb5af7ffffffffffffffffbec5a787fffffffffffffffe9c54cec <|
  consChunk 288 0x800000000002e17bea0372c980000000007da859821c4ee37ffffffffffffffffeef20b8 <|
  consChunk 288 0x80000000000003c4829b1f3180000000000010b94b475903800000000000207ca1fbca4b <|
  consChunk 288 0x8000000000000a820d36c744800000000000002ba1cb140a800000000000029c9a0b69e9 <|
  consChunk 288 0x8000000000000057bbfb897a800000000000003528aa6dc4800000000000018256c3f454 <|
  consChunk 288 0x800000000000000243d409858000000000000002f6e78072800000000000000313a8d17a <|
  consChunk 288 0x8000000000000000cd83464080000000000000019c4b731d800000000000000bcb4ebf22 <|
  consChunk 288 0x8000000000000000b264ab76800000000000000b7b88e1ae8000000000000000243af2a9 <|
  consChunk 288 0x800000000000000230f5719a800000000000000066400998800000000000000791147bb2 <|
  consChunk 288 0x8000000000000000609ce061800000000000000153037b83800000000000000495697dd1 <|
  0x8000000000008a8de2dfa7e0800000000000281bbafe59f780000000000000001f55823a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5455` pass. -/
theorem node5455_first : firstCheck 5455 node5455 = true := by
  cega

/-- The fields `13` to `24` of the node `5455` pass. -/
theorem node5455_second : fieldsCheck 13 12 5455 node5455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
