/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0222
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1872` to `1879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1872` to `1879`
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

* `node1872` to `node1879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1872_first`, `_second` to `node1879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1872 : ℕ :=
  consChunk 288 0x8000000000000000000420d48000000000000000001356ad7fffffffffffffffffeeb8ee <|
  consChunk 288 0x80000000000000000003763a7ffffffffffffffffffb824f7ffffffffffffffffffa1e47 <|
  consChunk 288 0x7ffffffffffffffffffdebdf80000000000000000001a3f47ffffffffffffffffffd2148 <|
  consChunk 288 0x80000000000000000001022b7ffffffffffffffffffebe51800000000000000000020468 <|
  consChunk 288 0x7fffffffffffffffffff0f407fffffffffffffffffff6f15800000000000000000012167 <|
  consChunk 288 0x7fffffffffffffffffff969280000000000000000000d9397fffffffffffffffffffdc04 <|
  consChunk 288 0x80000000000000000000088780000000000000000000a8037fffffffffffffffffffa7fa <|
  consChunk 288 0x7fffffffffffffffffffa40d800000000000000000000de67fffffffffffffffffff77b0 <|
  consChunk 288 0x80000000000000000f31d7bc80000000000000000fc3bcff7fffffffffffffffffffe6cb <|
  consChunk 288 0x8000000000000000087c0aca80000000000000000a2fe9c080000000000000000dce374c <|
  consChunk 288 0x80000000000000000081a0c18000000000000000059a2305800000000000000006fe47f8 <|
  consChunk 288 0x800000000000000001e47ba9800000000000000002c04c508000000000000000037ac7a6 <|
  consChunk 288 0x8000000000000000000bbc6c8000000000000000014dea378000000000000000009f562a <|
  consChunk 288 0x80000000000000000069f9cb800000000000000000158874800000000000000000fb229e <|
  consChunk 288 0x800000000000000000867bb5800000000000000000100de780000000000000000060b5a1 <|
  consChunk 288 0x80000000000000000018f7488000000000000000003fb28f8000000000000000000e024f <|
  consChunk 288 0x80000000000000000001ed1b80000000000000000008b4cf80000000000000000023f54a <|
  0x80000000000001cf8ae4934a8000000000000007c073fdc9800000000000000171fd3539

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1872` pass. -/
theorem node1872_first : firstCheck 1872 node1872 = true := by
  cega

/-- The fields `13` to `24` of the node `1872` pass. -/
theorem node1872_second : fieldsCheck 13 12 1872 node1872 = true := by
  cega

/-- The stored value of the node `1873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1873 : ℕ :=
  consChunk 288 0x800000000000000000058a23800000000000000000141ce57fffffffffffffffffedf724 <|
  consChunk 288 0x8000000000000000000492a27ffffffffffffffffffa5f6f7ffffffffffffffffff8f0d6 <|
  consChunk 288 0x7ffffffffffffffffffcf6ab80000000000000000001f6987ffffffffffffffffffc2261 <|
  consChunk 288 0x800000000000000000016ee87ffffffffffffffffffe0cb880000000000000000002db39 <|
  consChunk 288 0x7ffffffffffffffffffe8de57fffffffffffffffffff7bbe80000000000000000001b8e8 <|
  consChunk 288 0x7fffffffffffffffffff3174800000000000000000011c5b7fffffffffffffffffff9d95 <|
  consChunk 288 0x8000000000000000000040a380000000000000000001009b7fffffffffffffffffffb0fa <|
  consChunk 288 0x7fffffffffffffffffff8f3b80000000000000000000464f7fffffffffffffffffff49f3 <|
  consChunk 288 0x80000000000000004a34aeef8000000000000000454db9117fffffffffffffffffffb960 <|
  consChunk 288 0x8000000000000000290a833f800000000000000032b7da86800000000000000043b9052a <|
  consChunk 288 0x800000000000000002f1d3e5800000000000000019a0ae418000000000000000223056b3 <|
  consChunk 288 0x80000000000000000986cb6580000000000000000ef07468800000000000000013efec67 <|
  consChunk 288 0x8000000000000000002e0bfb800000000000000006b714fb80000000000000000388095b <|
  consChunk 288 0x8000000000000000020f55ea800000000000000000a4cef480000000000000000506f49c <|
  consChunk 288 0x8000000000000000027484698000000000000000003f04658000000000000000024b36de <|
  consChunk 288 0x800000000000000000888f4980000000000000000131bbf8800000000000000000774595 <|
  consChunk 288 0x80000000000000000001d76a80000000000000000052f2fd80000000000000000094cfb0 <|
  0x80000000000001ce5339960f8000000000000007a3dfbe0980000000000000016f22961c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1873` pass. -/
theorem node1873_first : firstCheck 1873 node1873 = true := by
  cega

/-- The fields `13` to `24` of the node `1873` pass. -/
theorem node1873_second : fieldsCheck 13 12 1873 node1873 = true := by
  cega

/-- The stored value of the node `1874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1874 : ℕ :=
  consChunk 288 0x800000000000000000066718800000000000000000145abf7fffffffffffffffffedb5ab <|
  consChunk 288 0x8000000000000000000540157ffffffffffffffffff9b1607ffffffffffffffffff840bb <|
  consChunk 288 0x7ffffffffffffffffffc5e338000000000000000000226bf7ffffffffffffffffffb85ee <|
  consChunk 288 0x80000000000000000001b22f7ffffffffffffffffffd9d38800000000000000000036057 <|
  consChunk 288 0x7ffffffffffffffffffe3cc47fffffffffffffffffff86048000000000000000000217e2 <|
  consChunk 288 0x7ffffffffffffffffffef0f08000000000000000000145287fffffffffffffffffff756f <|
  consChunk 288 0x80000000000000000000651180000000000000000001382e7fffffffffffffffffffb80f <|
  consChunk 288 0x7fffffffffffffffffff82e5800000000000000000006aec7fffffffffffffffffff2dfd <|
  consChunk 288 0x80000000000000008a7b5a0080000000000000007e6c2bb87fffffffffffffffffff9c1a <|
  consChunk 288 0x80000000000000004e13e3328000000000000000601dce2680000000000000007f05c6ae <|
  consChunk 288 0x800000000000000005d9f6fe80000000000000003137cadb800000000000000041b4cb83 <|
  consChunk 288 0x800000000000000012f55eec80000000000000001dd82c5f800000000000000027ca7cbe <|
  consChunk 288 0x8000000000000000004c0a0d80000000000000000d794ef48000000000000000072b4dd8 <|
  consChunk 288 0x800000000000000003eef91a80000000000000000173560e80000000000000000a09390b <|
  consChunk 288 0x800000000000000004d449fb800000000000000000677aeb800000000000000004d2b81d <|
  consChunk 288 0x80000000000000000129d96080000000000000000236fbdc80000000000000000112bb25 <|
  consChunk 288 0x80000000000000000001c286800000000000000000bf195d800000000000000001016e6a <|
  0x80000000000001f42503db9f800000000000000772eb2774800000000000000170374e3d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1874` pass. -/
theorem node1874_first : firstCheck 1874 node1874 = true := by
  cega

/-- The fields `13` to `24` of the node `1874` pass. -/
theorem node1874_second : fieldsCheck 13 12 1874 node1874 = true := by
  cega

/-- The stored value of the node `1875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1875 : ℕ :=
  consChunk 288 0x80000000000000000006868680000000000000000013ddb37fffffffffffffffffee2375 <|
  consChunk 288 0x80000000000000000005579e7ffffffffffffffffff9a1497ffffffffffffffffff83a64 <|
  consChunk 288 0x7ffffffffffffffffffc42db8000000000000000000228277ffffffffffffffffffb6e80 <|
  consChunk 288 0x80000000000000000001bd8f7ffffffffffffffffffd86e280000000000000000003771d <|
  consChunk 288 0x7ffffffffffffffffffe2cb57fffffffffffffffffff8d26800000000000000000022a8e <|
  consChunk 288 0x7ffffffffffffffffffee1c0800000000000000000014a607fffffffffffffffffff6b3f <|
  consChunk 288 0x800000000000000000006f0b8000000000000000000143317fffffffffffffffffffbc9c <|
  consChunk 288 0x7fffffffffffffffffff820d8000000000000000000074e77fffffffffffffffffff2a0e <|
  consChunk 288 0x80000000000000009b30e10780000000000000008c2c4b377fffffffffffffffffff9496 <|
  consChunk 288 0x80000000000000005923fda780000000000000006d0e0bd780000000000000008ef4d36a <|
  consChunk 288 0x800000000000000006d579a8800000000000000038f859fd80000000000000004b9fecbc <|
  consChunk 288 0x8000000000000000166cb73f80000000000000002332b75e80000000000000002eb32e3a <|
  consChunk 288 0x8000000000000000004d148c8000000000000000100424fb8000000000000000088a629e <|
  consChunk 288 0x8000000000000000047e77e9800000000000000001d6b06f80000000000000000be26c6f <|
  consChunk 288 0x800000000000000005b1936b800000000000000000683af4800000000000000005e1acb5 <|
  consChunk 288 0x80000000000000000177b62d80000000000000000278b85a800000000000000001600906 <|
  consChunk 288 0x80000000000000000001ae69800000000000000000f3e13a80000000000000000110af85 <|
  0x80000000000002104aad1e6b80000000000000073086705f800000000000000174fc1f36

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1875` pass. -/
theorem node1875_first : firstCheck 1875 node1875 = true := by
  cega

/-- The fields `13` to `24` of the node `1875` pass. -/
theorem node1875_second : fieldsCheck 13 12 1875 node1875 = true := by
  cega

/-- The stored value of the node `1876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1876 : ℕ :=
  consChunk 288 0x80000000000000000005e283800000000000000000129f527fffffffffffffffffef4634 <|
  consChunk 288 0x80000000000000000004d4867ffffffffffffffffffa342b7ffffffffffffffffff8e348 <|
  consChunk 288 0x7ffffffffffffffffffca88380000000000000000001f94c7ffffffffffffffffffbe04b <|
  consChunk 288 0x800000000000000000018f557ffffffffffffffffffdcc7c800000000000000000031c11 <|
  consChunk 288 0x7ffffffffffffffffffe5fbf7fffffffffffffffffff910d80000000000000000001ee83 <|
  consChunk 288 0x7fffffffffffffffffff056d800000000000000000012ae87fffffffffffffffffff7fe9 <|
  consChunk 288 0x800000000000000000005dc380000000000000000001203d7fffffffffffffffffffbe8e <|
  consChunk 288 0x7fffffffffffffffffff8d108000000000000000000063707fffffffffffffffffff3ee7 <|
  consChunk 288 0x80000000000000006e85fdef8000000000000000633157627fffffffffffffffffffa382 <|
  consChunk 288 0x8000000000000000410a928080000000000000004ed2175c800000000000000066581446 <|
  consChunk 288 0x8000000000000000051511bf80000000000000002a6b0318800000000000000037b39d73 <|
  consChunk 288 0x8000000000000000110a089a80000000000000001a8e9e8c800000000000000022f36509 <|
  consChunk 288 0x8000000000000000003052a180000000000000000c39d3e1800000000000000006820a4c <|
  consChunk 288 0x80000000000000000346d7468000000000000000017c5ef580000000000000000908c5f1 <|
  consChunk 288 0x80000000000000000453aeb180000000000000000040a9708000000000000000049705ec <|
  consChunk 288 0x8000000000000000013123b4800000000000000001c095748000000000000000011f0295 <|
  consChunk 288 0x800000000000000000019b0e800000000000000000c599e6800000000000000000b5e93d <|
  0x80000000000001fd854f09408000000000000006e45142dc80000000000000017c5994a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1876` pass. -/
theorem node1876_first : firstCheck 1876 node1876 = true := by
  cega

/-- The fields `13` to `24` of the node `1876` pass. -/
theorem node1876_second : fieldsCheck 13 12 1876 node1876 = true := by
  cega

/-- The stored value of the node `1877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1877 : ℕ :=
  consChunk 288 0x800000000000000000049fbf80000000000000000010c49d7ffffffffffffffffff0fb05 <|
  consChunk 288 0x80000000000000000003d3ca7ffffffffffffffffffb4b6a7ffffffffffffffffffa1a7f <|
  consChunk 288 0x7ffffffffffffffffffd76ff80000000000000000001a33c7ffffffffffffffffffcc1a0 <|
  consChunk 288 0x8000000000000000000132577ffffffffffffffffffe5cd580000000000000000002647a <|
  consChunk 288 0x7ffffffffffffffffffec9577fffffffffffffffffff9248800000000000000000017272 <|
  consChunk 288 0x7fffffffffffffffffff527780000000000000000000eda27fffffffffffffffffffada4 <|
  consChunk 288 0x80000000000000000000365380000000000000000000d7e77fffffffffffffffffffbe5d <|
  consChunk 288 0x7fffffffffffffffffffa1b6800000000000000000003ba77fffffffffffffffffff67e6 <|
  consChunk 288 0x800000000000000029153002800000000000000025128b037fffffffffffffffffffc4b0 <|
  consChunk 288 0x800000000000000019725f2e80000000000000001e28315180000000000000002672eb42 <|
  consChunk 288 0x80000000000000000209a52a800000000000000011612e3a8000000000000000162ebff3 <|
  consChunk 288 0x8000000000000000072dfe7980000000000000000af9455980000000000000000e2c3190 <|
  consChunk 288 0x8000000000000000000d655f8000000000000000052f25f2800000000000000002bb1800 <|
  consChunk 288 0x80000000000000000146ca14800000000000000000adfb33800000000000000003cdb842 <|
  consChunk 288 0x800000000000000001d638e48000000000000000001143e1800000000000000002002995 <|
  consChunk 288 0x8000000000000000008f078b800000000000000000a56d2b80000000000000000084aed8 <|
  consChunk 288 0x8000000000000000000188708000000000000000005a3b8c8000000000000000003b5c8d <|
  0x80000000000001b088cba50a80000000000000069f4b5b59800000000000000182dfd918

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1877` pass. -/
theorem node1877_first : firstCheck 1877 node1877 = true := by
  cega

/-- The fields `13` to `24` of the node `1877` pass. -/
theorem node1877_second : fieldsCheck 13 12 1877 node1877 = true := by
  cega

/-- The stored value of the node `1878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1878 : ℕ :=
  consChunk 288 0x8000000000000000000303a88000000000000000000e940c7ffffffffffffffffff2ffd8 <|
  consChunk 288 0x800000000000000000028c577ffffffffffffffffffcad0b7ffffffffffffffffffba195 <|
  consChunk 288 0x7ffffffffffffffffffe808c8000000000000000000137297ffffffffffffffffffde1cd <|
  consChunk 288 0x80000000000000000000bb0c7fffffffffffffffffff175d8000000000000000000178b3 <|
  consChunk 288 0x7fffffffffffffffffff51ba7fffffffffffffffffff91e780000000000000000000d238 <|
  consChunk 288 0x7fffffffffffffffffffb6e5800000000000000000009f997fffffffffffffffffffe985 <|
  consChunk 288 0x80000000000000000000025b800000000000000000007a747fffffffffffffffffffbce8 <|
  consChunk 288 0x7fffffffffffffffffffbbc580000000000000000000073b7fffffffffffffffffff9c3d <|
  consChunk 288 0x800000000000000003c5e80d800000000000000004b6aa157ffffffffffffffffffff035 <|
  consChunk 288 0x800000000000000002b6856a800000000000000002e93a828000000000000000039d3cc4 <|
  consChunk 288 0x800000000000000000344fe980000000000000000240b52280000000000000000272e919 <|
  consChunk 288 0x800000000000000000e3f762800000000000000001321ed680000000000000000168f927 <|
  consChunk 288 0x80000000000000000000f8ca800000000000000000a34c1a8000000000000000004cf52e <|
  consChunk 288 0x800000000000000000213e7d800000000000000000149f0f800000000000000000764603 <|
  consChunk 288 0x80000000000000000040461480000000000000000000e95b8000000000000000003b59db <|
  consChunk 288 0x8000000000000000001577e98000000000000000000f38ed8000000000000000000f9b0a <|
  consChunk 288 0x8000000000000000000176898000000000000000000a155b800000000000000000052fd6 <|
  0x80000000000001a8e76e0df3800000000000000688c5ba1680000000000000017f247384

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1878` pass. -/
theorem node1878_first : firstCheck 1878 node1878 = true := by
  cega

/-- The fields `13` to `24` of the node `1878` pass. -/
theorem node1878_second : fieldsCheck 13 12 1878 node1878 = true := by
  cega

/-- The stored value of the node `1879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1879 : ℕ :=
  consChunk 288 0x8000000000000000000163fe8000000000000000000c64cf7ffffffffffffffffff5031b <|
  consChunk 288 0x8000000000000000000142077ffffffffffffffffffe11687ffffffffffffffffffd2b5a <|
  consChunk 288 0x7fffffffffffffffffff8caa80000000000000000000ca597fffffffffffffffffff04a9 <|
  consChunk 288 0x8000000000000000000042b27fffffffffffffffffffd3de800000000000000000008a97 <|
  consChunk 288 0x7fffffffffffffffffffdb8f7fffffffffffffffffff9139800000000000000000003044 <|
  consChunk 288 0x800000000000000000001c828000000000000000000050e8800000000000000000002616 <|
  consChunk 288 0x7fffffffffffffffffffcdbb800000000000000000001c007fffffffffffffffffffbb43 <|
  consChunk 288 0x7fffffffffffffffffffd6077fffffffffffffffffffd2227fffffffffffffffffffd10e <|
  consChunk 288 0x80000000000000001cfaddfe80000000000000001c72a25b800000000000000000001c48 <|
  consChunk 288 0x80000000000000000f4699c48000000000000000133ffab280000000000000001a326f53 <|
  consChunk 288 0x80000000000000000116196c80000000000000000940263480000000000000000c7fc45d <|
  consChunk 288 0x800000000000000003445b2e8000000000000000052d11188000000000000000071654f6 <|
  consChunk 288 0x80000000000000000015319380000000000000000245c739800000000000000001322f4f <|
  consChunk 288 0x800000000000000000c4bcf68000000000000000002d8f2d800000000000000001b7fc38 <|
  consChunk 288 0x800000000000000000d9b5cc8000000000000000001ce86f800000000000000000b94851 <|
  consChunk 288 0x800000000000000000270d5f8000000000000000007839ea8000000000000000001f8b55 <|
  consChunk 288 0x80000000000000000001655480000000000000000016f5c48000000000000000003f25f7 <|
  0x80000000000001acbb834d6f800000000000000680adb4f0800000000000000178298053

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1879` pass. -/
theorem node1879_first : firstCheck 1879 node1879 = true := by
  cega

/-- The fields `13` to `24` of the node `1879` pass. -/
theorem node1879_second : fieldsCheck 13 12 1879 node1879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
