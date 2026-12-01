/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0814
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6608` to `6615` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6608` to `6615`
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

* `node6608` to `node6615`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6608_first`, `_second` to `node6615_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6608`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6608 : ℕ :=
  consChunk 288 0x7fffffffffffffeac2fb2c3f7fffffffffffffd7edc85e5d8000000000000007f3b1ebf7 <|
  consChunk 288 0x7ffffffffffffff45eb84312800000000000000c3f02726e800000000000001213aed6d2 <|
  consChunk 288 0x8000000000000006fb6e1f5a7ffffffffffffffc2cc152be80000000000000072972d3a8 <|
  consChunk 288 0x7ffffffffffffffe37c0a7d7800000000000000435707be17ffffffffffffffb6f54acd6 <|
  consChunk 288 0x8000000000000002de4249df8000000000000001feeff73c7ffffffffffffffd854b75ea <|
  consChunk 288 0x8000000000000000c177400d7ffffffffffffffdf43ed0997fffffffffffffffaca4c7d9 <|
  consChunk 288 0x80000000000000006be687d77ffffffffffffffe4fc971908000000000000001746167c3 <|
  consChunk 288 0x80000000000000013e304d04800000000000000035a9833580000000000000017108c0e8 <|
  consChunk 288 0x800000000048ebfc58be459280000000000525901f13d7e97ffffffffffffffff91e11da <|
  consChunk 288 0x800000000006a5c847daaa5e80000000000de558de9f35a7800000000012d6bb56bf527f <|
  consChunk 288 0x8000000000009c9198be98338000000000025042460d666b8000000000059e0587c03267 <|
  consChunk 288 0x800000000000b96c6ae12ae1800000000000efb8bfda6ed680000000000207b68a1a3d01 <|
  consChunk 288 0x8000000000002c19e26ddf5e8000000000004997caac15f08000000000002319e21d5353 <|
  consChunk 288 0x8000000000002ff4beef35ed8000000000000137220684e980000000000054a8bba200e0 <|
  consChunk 288 0x8000000000001d4140c72183800000000000178c9554da408000000000000765eca67759 <|
  consChunk 288 0x800000000000008755a52b4e8000000000001827f6080a9b80000000000001bdbbe2c7af <|
  consChunk 288 0x800000000000000078d4e0c1800000000000000a0d0d642b80000000000010383e6f2b63 <|
  0x800000000000880fb29de15e80000000000021061d5f6f5080000000000000002a99f593

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6608` pass. -/
theorem node6608_first : firstCheck 6608 node6608 = true := by
  cega

/-- The fields `13` to `24` of the node `6608` pass. -/
theorem node6608_second : fieldsCheck 13 12 6608 node6608 = true := by
  cega

/-- The stored value of the node `6609`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6609 : ℕ :=
  consChunk 288 0x7fffffffffffffea7a4ecd497fffffffffffffd7626058db8000000000000008110ef5c2 <|
  consChunk 288 0x7ffffffffffffff43679debd800000000000000c68ba54a18000000000000012524d7ea6 <|
  consChunk 288 0x8000000000000007136adc227ffffffffffffffc1f0e41ae80000000000000074184c8d8 <|
  consChunk 288 0x7ffffffffffffffe31897606800000000000000443e103cd7ffffffffffffffb5ff30a3d <|
  consChunk 288 0x8000000000000002e83861f6800000000000000205e0e7c47ffffffffffffffd7d2b5a16 <|
  consChunk 288 0x8000000000000000c3c69be87ffffffffffffffded4bb7537fffffffffffffffab7d887e <|
  consChunk 288 0x80000000000000006d81c3a57ffffffffffffffe49e3af3980000000000000017962ff8a <|
  consChunk 288 0x8000000000000001428aee9a80000000000000003676ff7c800000000000000175dffc45 <|
  consChunk 288 0x800000000049e2dc8a20398880000000000538e6c6c6243f7ffffffffffffffff9027f91 <|
  consChunk 288 0x800000000006bbe78c01d82080000000000e13f95e86406580000000001315d3e1fe8308 <|
  consChunk 288 0x8000000000009eadc09dc2fe80000000000257dc3fe9246a800000000005b0c4e6d39a36 <|
  consChunk 288 0x800000000000bbcd8ddf8199800000000000f2c6b892f9b08000000000020e6aeaa87ded <|
  consChunk 288 0x8000000000002cb06e6308698000000000004a84e9f9e053800000000000238d9d71c560 <|
  consChunk 288 0x80000000000030930bcc4238800000000000013c04212e3a80000000000055c04000e0ce <|
  consChunk 288 0x8000000000001da1ea2a591980000000000017dcac29ee92800000000000077cbe054070 <|
  consChunk 288 0x800000000000008983071c108000000000001877aa06191f80000000000001c48625a61e <|
  consChunk 288 0x80000000000000007aa5c769800000000000000a55e7748d800000000000106efc23a215 <|
  0x800000000000888628110093800000000000213fc0375fb480000000000000002aa202b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6609` pass. -/
theorem node6609_first : firstCheck 6609 node6609 = true := by
  cega

/-- The fields `13` to `24` of the node `6609` pass. -/
theorem node6609_second : fieldsCheck 13 12 6609 node6609 = true := by
  cega

/-- The stored value of the node `6610`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6610 : ℕ :=
  consChunk 288 0x7fffffffffffffea305d1e4d7fffffffffffffd6d4cbdecc80000000000000082f28753f <|
  consChunk 288 0x7ffffffffffffff40d6e6d80800000000000000c9343f8198000000000000012920d33d1 <|
  consChunk 288 0x80000000000000072bf221da7ffffffffffffffc1115049980000000000000075a2220b3 <|
  consChunk 288 0x7ffffffffffffffe2b2288a2800000000000000452ab8b227ffffffffffffffb502bf647 <|
  consChunk 288 0x8000000000000002f26eff5180000000000000020ce7626d7ffffffffffffffd74ce576c <|
  consChunk 288 0x8000000000000000c63393c27ffffffffffffffde63154dc7fffffffffffffffaa60cf55 <|
  consChunk 288 0x80000000000000006f165d827ffffffffffffffe43d49d2280000000000000017e73ae23 <|
  consChunk 288 0x800000000000000146f9c2368000000000000000373abca880000000000000017ad1df8c <|
  consChunk 288 0x80000000004ade0c72a854748000000000054cd394fb10da7ffffffffffffffff8f11676 <|
  consChunk 288 0x800000000006d29aa9cde00080000000000e43a74ed5799d800000000013565145d8be43 <|
  consChunk 288 0x800000000000a0d7c437546b8000000000025fb4bf560bba800000000005c40370845fef <|
  consChunk 288 0x800000000000be449a63e5a8800000000000f5f29cb40891800000000002155657936c8c <|
  consChunk 288 0x8000000000002d48a071f4de8000000000004b7cbe1b3dd08000000000002406ad1e09e2 <|
  consChunk 288 0x80000000000031363b05777c800000000000014093cb187980000000000056e25001f279 <|
  consChunk 288 0x8000000000001e069ed5d3b7800000000000182d9e01a6de80000000000007956ed57932 <|
  consChunk 288 0x800000000000008b7d3982d180000000000018c9c20f59f880000000000001cb01afe915 <|
  consChunk 288 0x80000000000000007c7db664800000000000000a978f220c80000000000010a6f6bb48d1 <|
  0x80000000000088fcfad86ef38000000000002179c452eab480000000000000002aaa1a78

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6610` pass. -/
theorem node6610_first : firstCheck 6610 node6610 = true := by
  cega

/-- The fields `13` to `24` of the node `6610` pass. -/
theorem node6610_second : fieldsCheck 13 12 6610 node6610 = true := by
  cega

/-- The stored value of the node `6611`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6611 : ℕ :=
  consChunk 288 0x7fffffffffffffe9e5161c197fffffffffffffd644f74cfd80000000000000084e0bed98 <|
  consChunk 288 0x7ffffffffffffff3e389ab69800000000000000cbeac20088000000000000012d2fca0d7 <|
  consChunk 288 0x8000000000000007450dc8047ffffffffffffffc02d1a4bb800000000000000773552dc0 <|
  consChunk 288 0x7ffffffffffffffe2487b12f800000000000000461d70a5f7ffffffffffffffb3ff70993 <|
  consChunk 288 0x8000000000000002fceb3397800000000000000214036b307ffffffffffffffd6c2eba2f <|
  consChunk 288 0x8000000000000000c8c1b9897ffffffffffffffddeece1897fffffffffffffffa950b3ff <|
  consChunk 288 0x800000000000000070a281c87ffffffffffffffe3d98cf92800000000000000183936843 <|
  consChunk 288 0x80000000000000014b7db664800000000000000037f2dd3b80000000000000017fe04bf8 <|
  consChunk 288 0x80000000004bddc9ca660c98800000000005615fb00c877c7ffffffffffffffff8eb7052 <|
  consChunk 288 0x800000000006e9ef4063c58f80000000000e747855d12e22800000000013984f97f65e26 <|
  consChunk 288 0x800000000000a310cd4ff01a80000000000267d270479b0d800000000005d7ccdfce29ca <|
  consChunk 288 0x800000000000c0d40145555c800000000000f93fdd78bef18000000000021c7e97644c7e <|
  consChunk 288 0x8000000000002de27498a7558000000000004c809a6b2c298000000000002485b21c64be <|
  consChunk 288 0x80000000000031decdf9b62a8000000000000144c02ebd9180000000000058101a10df06 <|
  consChunk 288 0x8000000000001e6fd607f1bc800000000000187f6826430f80000000000007b043bdb7c6 <|
  consChunk 288 0x800000000000008d3a66eda1800000000000191e7d2579d580000000000001d11e4ac1e2 <|
  consChunk 288 0x80000000000000007e5cca31800000000000000ad03609f680000000000010e0468b2427 <|
  0x80000000000089743a9c5c7080000000000021b431e80b5d80000000000000002ab23384

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6611` pass. -/
theorem node6611_first : firstCheck 6611 node6611 = true := by
  cega

/-- The fields `13` to `24` of the node `6611` pass. -/
theorem node6611_second : fieldsCheck 13 12 6611 node6611 = true := by
  cega

/-- The stored value of the node `6612`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6612 : ℕ :=
  consChunk 288 0x7fffffffffffffe9987f74d97fffffffffffffd5b2e52fbe80000000000000086db2365e <|
  consChunk 288 0x7ffffffffffffff3b8d09617800000000000000ceaed64d480000000000000131516cf9b <|
  consChunk 288 0x80000000000000075eb941417ffffffffffffffbf445881880000000000000078d18f924 <|
  consChunk 288 0x7ffffffffffffffe1dbb24bb8000000000000004716033947ffffffffffffffb2f588427 <|
  consChunk 288 0x800000000000000307aa92c780000000000000021b35621b7ffffffffffffffd634f8f8c <|
  consChunk 288 0x8000000000000000cb6ef76c7ffffffffffffffdd77faa777fffffffffffffffa84be1c9 <|
  consChunk 288 0x8000000000000000722763f47ffffffffffffffe3731fa12800000000000000188c26ed4 <|
  consChunk 288 0x800000000000000150166adf800000000000000038a091b08000000000000001850a60a5 <|
  consChunk 288 0x80000000004ce20567d8521880000000000576815ac168cd7ffffffffffffffff8f0a366 <|
  consChunk 288 0x80000000000701dfc60a4aee80000000000ea66459861f41800000000013dbc4459ac37b <|
  consChunk 288 0x800000000000a5585afd2dba80000000000270327d142251800000000005ec1c57e38c50 <|
  consChunk 288 0x800000000000c37aab62f14d800000000000fcaceeefd81980000000000223e121ec7204 <|
  consChunk 288 0x8000000000002e7df56ebb128000000000004d8fe7d26a6c800000000000250a5c80ac18 <|
  consChunk 288 0x800000000000328c8d5a1301800000000000014891adb5448000000000005949125abcb5 <|
  consChunk 288 0x8000000000001edd564db5af80000000000018d21097cd4d80000000000007cd1e1e67ff <|
  consChunk 288 0x800000000000008ebfa5b7688000000000001975c15d3f0080000000000001d6e5505b68 <|
  consChunk 288 0x800000000000000080431fc9800000000000000b009892fe800000000000111ae15712f2 <|
  0x80000000000089ebd918433780000000000021ef0131de3c80000000000000002aba58c3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6612` pass. -/
theorem node6612_first : firstCheck 6612 node6612 = true := by
  cega

/-- The fields `13` to `24` of the node `6612` pass. -/
theorem node6612_second : fieldsCheck 13 12 6612 node6612 = true := by
  cega

/-- The stored value of the node `6613`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6613 : ℕ :=
  consChunk 288 0x7fffffffffffffe94ab2ee927fffffffffffffd51eacab4480000000000000088e011436 <|
  consChunk 288 0x7ffffffffffffff38d582d61800000000000000d17f183638000000000000013584494cb <|
  consChunk 288 0x800000000000000778e2a3357ffffffffffffffbe5770eff8000000000000007a75a58e6 <|
  consChunk 288 0x7ffffffffffffffe16c504d38000000000000004813a2b687ffffffffffffffb1e6067cc <|
  consChunk 288 0x800000000000000312a3bb028000000000000002227e00137ffffffffffffffd5a3c0863 <|
  consChunk 288 0x8000000000000000ce33f4c27ffffffffffffffdcfeec6ad7fffffffffffffffa74dd4bc <|
  consChunk 288 0x800000000000000073a90a167ffffffffffffffe30a691c180000000000000018e014d14 <|
  consChunk 288 0x800000000000000154c24c6480000000000000003947e24480000000000000018a4cacad <|
  consChunk 288 0x80000000004dea67bcd753708000000000058c1e1583cd137ffffffffffffffff8fd6d60 <|
  consChunk 288 0x8000000000071a54b1e103ac80000000000ed9474db31481800000000014208072f5bf84 <|
  consChunk 288 0x800000000000a7ac5d9cab7880000000000278c91ef2e37480000000000600dd68763a61 <|
  consChunk 288 0x800000000000c6342fe9a03c80000000000100339496da978000000000022b73a15eb233 <|
  consChunk 288 0x8000000000002f1b3b61f22a8000000000004ea841408a5e80000000000025937ada72a5 <|
  consChunk 288 0x800000000000333e946989fa800000000000014c284726a78000000000005a8b0e00111f <|
  consChunk 288 0x8000000000001f4e40a54e598000000000001925a5a21ae180000000000007eb81729303 <|
  consChunk 288 0x80000000000000901ff1ec5580000000000019cf2145705680000000000001dc77e4e52c <|
  consChunk 288 0x80000000000000008230d4ae800000000000000b2bc9817b80000000000011569cc59f0e <|
  0x8000000000008a63be4e130b800000000000222a26a6fa3d80000000000000002ac299ae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6613` pass. -/
theorem node6613_first : firstCheck 6613 node6613 = true := by
  cega

/-- The fields `13` to `24` of the node `6613` pass. -/
theorem node6613_second : fieldsCheck 13 12 6613 node6613 = true := by
  cega

/-- The stored value of the node `6614`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6614 : ℕ :=
  consChunk 288 0x7fffffffffffffe8fbd85f027fffffffffffffd4887356ea8000000000000008aed105e4 <|
  consChunk 288 0x7ffffffffffffff36140ac71800000000000000d4596638980000000000000139c61ff78 <|
  consChunk 288 0x8000000000000007936ea03b7ffffffffffffffbd67018758000000000000007c1fc26e3 <|
  consChunk 288 0x7ffffffffffffffe0fb19a56800000000000000491515cc37ffffffffffffffb0d26fb7a <|
  consChunk 288 0x80000000000000031dc864f5800000000000000229de40507ffffffffffffffd51051148 <|
  consChunk 288 0x8000000000000000d105a36c7ffffffffffffffdc841f6937fffffffffffffffa64fca1d <|
  consChunk 288 0x8000000000000000752d795f7ffffffffffffffe2a00635d80000000000000019350c69d <|
  consChunk 288 0x8000000000000001597ef456800000000000000039eed89c80000000000000018fa1f1c0 <|
  consChunk 288 0x80000000004ef6652e8932bb800000000005a21060ca20c67ffffffffffffffff90ce280 <|
  consChunk 288 0x80000000000733298e5e562280000000000f0ce9185e6b80800000000014663b423778f5 <|
  consChunk 288 0x800000000000aa09a992b14080000000000281841dcabe6480000000000615f074710db2 <|
  consChunk 288 0x800000000000c8f9c23a36cb80000000000103ca30dd2493800000000002332623f5d17f <|
  consChunk 288 0x8000000000002fba68e0bab08000000000004fc5f366fa92800000000000261f39f1e956 <|
  consChunk 288 0x80000000000033f381bb74e2800000000000014fb4851c028000000000005bd2b7d88932 <|
  consChunk 288 0x8000000000001fc13f3ac7bf800000000000197a3b92fb2c800000000000080aac7563e3 <|
  consChunk 288 0x800000000000009177e0f2278000000000001a29f350afbd80000000000001e207bde7bc <|
  consChunk 288 0x8000000000000000842606e8800000000000000b5654332a800000000000119337bfce81 <|
  0x8000000000008adbe90cc7c08000000000002265a274a2c680000000000000002acaf6d1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6614` pass. -/
theorem node6614_first : firstCheck 6614 node6614 = true := by
  cega

/-- The fields `13` to `24` of the node `6614` pass. -/
theorem node6614_second : fieldsCheck 13 12 6614 node6614 = true := by
  cega

/-- The stored value of the node `6615`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6615 : ℕ :=
  consChunk 288 0x7fffffffffffffe8ac1c77e57fffffffffffffd3f063d4078000000000000008cff60ef8 <|
  consChunk 288 0x7ffffffffffffff334ae3af5800000000000000d73b5c8b88000000000000013e146aa09 <|
  consChunk 288 0x8000000000000007ae3e9e457ffffffffffffffbc73bbcef8000000000000007dcddb712 <|
  consChunk 288 0x7ffffffffffffffe088ea0f68000000000000004a18fd0147ffffffffffffffafbc7727f <|
  consChunk 288 0x800000000000000329088e71800000000000000231573b327ffffffffffffffd47bda080 <|
  consChunk 288 0x8000000000000000d3d7a2977ffffffffffffffdc081ea067fffffffffffffffa54a3213 <|
  consChunk 288 0x800000000000000076bb6fea7ffffffffffffffe234a68b2800000000000000198b1b8ea <|
  consChunk 288 0x80000000000000015e49b82a80000000000000003a9c361b800000000000000195044e99 <|
  consChunk 288 0x800000000050055e1196d6d6800000000005b82ff011f0f67ffffffffffffffff9197c50 <|
  consChunk 288 0x8000000000074c34ebf3035480000000000f4109ee3b5e61800000000014aca1e4af22fe <|
  consChunk 288 0x800000000000ac6ca97f58df8000000000028a4ebf00def28000000000062b31962838c8 <|
  consChunk 288 0x800000000000cbc3a86e251f8000000000010765d570ffe68000000000023ae68dc5a67f <|
  consChunk 288 0x800000000000305ba4375ce980000000000050e4c707045680000000000026ab8898db66 <|
  consChunk 288 0x80000000000034a9c39558d680000000000001536cc611f18000000000005d1c47cf71ae <|
  consChunk 288 0x8000000000002034cea207da80000000000019cfe8ff45168000000000000829c1b23d6a <|
  consChunk 288 0x8000000000000092e73db0278000000000001a857678192b80000000000001e7cc43061e <|
  consChunk 288 0x80000000000000008622d50f800000000000000b85155e3e80000000000011d068be8aeb <|
  0x8000000000008b545ba7a0ec80000000000022a175248c3e80000000000000002ad37033

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6615` pass. -/
theorem node6615_first : firstCheck 6615 node6615 = true := by
  cega

/-- The fields `13` to `24` of the node `6615` pass. -/
theorem node6615_second : fieldsCheck 13 12 6615 node6615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
