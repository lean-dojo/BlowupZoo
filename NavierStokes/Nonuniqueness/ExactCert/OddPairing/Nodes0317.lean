/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0305
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2536` to `2543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2536` to `2543`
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

* `node2536` to `node2543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2536_first`, `_second` to `node2543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2536 : ℕ :=
  consChunk 288 0x7ffffffffffffff60ecd3b577fffffffffffffede218619f8000000000000005d583bebe <|
  consChunk 288 0x7ffffffffffffffaa9756e738000000000000005b84e23da800000000000000848bed421 <|
  consChunk 288 0x8000000000000003353d40c57ffffffffffffffe3b5c73fa800000000000000358027554 <|
  consChunk 288 0x7fffffffffffffff300206378000000000000001ef27bc217ffffffffffffffdde39c0f7 <|
  consChunk 288 0x80000000000000014f6c50df8000000000000000ec020e2b7ffffffffffffffed45d3a28 <|
  consChunk 288 0x80000000000000005d486fcc7fffffffffffffff0c6911967fffffffffffffffd8293da9 <|
  consChunk 288 0x800000000000000030e615467fffffffffffffff3b4314998000000000000000ac998c0a <|
  consChunk 288 0x80000000000000009162803f8000000000000000186fd0148000000000000000acc9bbd5 <|
  consChunk 288 0x80000000002204d4aeae7b9f800000000066af151aeea6257ffffffffffffffffc41151c <|
  consChunk 288 0x8000000000032f35844cb8d880000000000666e26034fb9b80000000000934d6c81fe8ca <|
  consChunk 288 0x80000000000056a66a9cad3d800000000001155661a07eec800000000002996c7ed3b348 <|
  consChunk 288 0x80000000000055e5497fb11f8000000000007207207329f7800000000000f045a3005bdb <|
  consChunk 288 0x80000000000014943b4f244c80000000000022cd782cf3bd8000000000001069bd8417c5 <|
  consChunk 288 0x800000000000168f03966d80800000000000009407ab3ad38000000000002742142612e9 <|
  consChunk 288 0x8000000000000d95f0427a228000000000000aec04810b1e800000000000037b2b5bfdc2 <|
  consChunk 288 0x800000000000003d8d547df28000000000000b5fb14dfa6480000000000000da28bc12d0 <|
  consChunk 288 0x8000000000000000344d02bd8000000000000003aae9ea4d800000000000077ff14a8dbd <|
  0x8000000000008b40c3ab3a0c800000000000241c5b9a049b800000000000000019792a47

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2536` pass. -/
theorem node2536_first : firstCheck 2536 node2536 = true := by
  cega

/-- The fields `13` to `24` of the node `2536` pass. -/
theorem node2536_second : fieldsCheck 13 12 2536 node2536 = true := by
  cega

/-- The stored value of the node `2537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2537 : ℕ :=
  consChunk 288 0x7ffffffffffffff5eb5c29f67fffffffffffffeda097ea8d8000000000000005eb0f0769 <|
  consChunk 288 0x7ffffffffffffffa9666a8e58000000000000005cc8b23a98000000000000008667559f3 <|
  consChunk 288 0x80000000000000034092bc907ffffffffffffffe34e6cf75800000000000000363a9b70c <|
  consChunk 288 0x7fffffffffffffff2d28fc038000000000000001f5f559a87ffffffffffffffdd6d540e4 <|
  consChunk 288 0x8000000000000001540e957c8000000000000000ef5d71047ffffffffffffffed0669370 <|
  consChunk 288 0x80000000000000005e6b97ac7fffffffffffffff091181a97fffffffffffffffd7876fa7 <|
  consChunk 288 0x800000000000000031afe6b17fffffffffffffff388c0c008000000000000000af0a2a40 <|
  consChunk 288 0x8000000000000000936f7d00800000000000000018daf9448000000000000000af2548be <|
  consChunk 288 0x800000000022790ca8c9f2458000000000675d0a1c5548da7ffffffffffffffffc272fe7 <|
  consChunk 288 0x8000000000033a23f91601e18000000000067d18d1cce84980000000000954b55f39e5dd <|
  consChunk 288 0x80000000000057c77eecf35a80000000000118fc8413e6c9800000000002a25cb27504e9 <|
  consChunk 288 0x8000000000005703f64cf8db80000000000073808950448f800000000000f36ff2163a0c <|
  consChunk 288 0x80000000000014de74268d17800000000000233e1fddadb5800000000000109f70b6f396 <|
  consChunk 288 0x80000000000016db725177a68000000000000096b357b41c80000000000027c52a45d5fe <|
  consChunk 288 0x8000000000000dc2ec9542f48000000000000b1346ffa744800000000000038542b42d0a <|
  consChunk 288 0x800000000000003ebd1ca31b8000000000000b8646c99d1c80000000000000ddda8dd527 <|
  consChunk 288 0x8000000000000000351829b98000000000000003c6264283800000000000079a2434f8f4 <|
  0x8000000000008b8c42af4a1180000000000024424fcb51918000000000000000198fb161

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2537` pass. -/
theorem node2537_first : firstCheck 2537 node2537 = true := by
  cega

/-- The fields `13` to `24` of the node `2537` pass. -/
theorem node2537_second : fieldsCheck 13 12 2537 node2537 = true := by
  cega

/-- The stored value of the node `2538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2538 : ℕ :=
  consChunk 288 0x7ffffffffffffff5c77ef0117fffffffffffffed5e43730b800000000000000600db715d <|
  consChunk 288 0x7ffffffffffffffa831f7db08000000000000005e102e3e6800000000000000884873242 <|
  consChunk 288 0x80000000000000034c07920e7ffffffffffffffe2e5d175980000000000000036f6ffc44 <|
  consChunk 288 0x7fffffffffffffff2a4923db8000000000000001fcd4f4517ffffffffffffffdcf5e63c3 <|
  consChunk 288 0x800000000000000158bd19968000000000000000f2c4683d7ffffffffffffffecc676867 <|
  consChunk 288 0x80000000000000005f8f6efe7fffffffffffffff05b0c50e7fffffffffffffffd6e1e066 <|
  consChunk 288 0x8000000000000000327e0e537fffffffffffffff35ce1ac58000000000000000b1832526 <|
  consChunk 288 0x80000000000000009582f13a80000000000000001949171c8000000000000000b1874240 <|
  consChunk 288 0x800000000022ee974479c9988000000000680c04f5dda5637ffffffffffffffffc0bba3f <|
  consChunk 288 0x800000000003452af7d270f58000000000069387ecf176dc80000000000974e522245513 <|
  consChunk 288 0x80000000000058eb424d80518000000000011ca917a84534800000000002ab6119c31b57 <|
  consChunk 288 0x80000000000058245806327380000000000074fbdaa058c6800000000000f6a00a672acb <|
  consChunk 288 0x8000000000001529aa58244f80000000000023af176fdc0480000000000010d551cfac3a <|
  consChunk 288 0x800000000000172870caeab7800000000000009977c5db4d8000000000002848fc8838e7 <|
  consChunk 288 0x8000000000000df01cd71a808000000000000b3b0f1e32ad800000000000038f40965c26 <|
  consChunk 288 0x800000000000003ff93e57678000000000000bad262503cf80000000000000e1a841408d <|
  consChunk 288 0x800000000000000035e64f718000000000000003e3729d8880000000000007b49af9b6bc <|
  0x8000000000008bd7d1d6a02f80000000000024685d08544e800000000000000019a65274

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2538` pass. -/
theorem node2538_first : firstCheck 2538 node2538 = true := by
  cega

/-- The fields `13` to `24` of the node `2538` pass. -/
theorem node2538_second : fieldsCheck 13 12 2538 node2538 = true := by
  cega

/-- The stored value of the node `2539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2539 : ℕ :=
  consChunk 288 0x7ffffffffffffff5a3146e687fffffffffffffed1af7c38880000000000000061708109a <|
  consChunk 288 0x7ffffffffffffffa6f85f48c8000000000000005f5d0b87f8000000000000008a312400e <|
  consChunk 288 0x800000000000000357b1339b7ffffffffffffffe27b7253f80000000000000037b6c0403 <|
  consChunk 288 0x7fffffffffffffff275907f1800000000000000203d5c9bb7ffffffffffffffdc7c267b9 <|
  consChunk 288 0x80000000000000015d82f96c8000000000000000f63694687ffffffffffffffec852cfff <|
  consChunk 288 0x800000000000000060bc3ccd7fffffffffffffff0240c4c07fffffffffffffffd63d883e <|
  consChunk 288 0x8000000000000000334c2c027fffffffffffffff3301ab448000000000000000b40428e9 <|
  consChunk 288 0x8000000000000000979edd65800000000000000019b5bb228000000000000000b3f3c51f <|
  consChunk 288 0x80000000002365e602192a69800000000068bc39e6b366597ffffffffffffffffbf25b52 <|
  consChunk 288 0x80000000000350673af11b7b800000000006aa5ba88c1a2580000000000995a0b02df0e4 <|
  consChunk 288 0x8000000000005a1450b871b3800000000001206a2b55b2aa800000000002b492375799da <|
  consChunk 288 0x800000000000594b9f6bf9c7800000000000768082217a2f800000000000f9e22198c1e6 <|
  consChunk 288 0x8000000000001575cbebec2b8000000000002423363c704d800000000000110cc83e408b <|
  consChunk 288 0x80000000000017771164de5a800000000000009c30e23a1280000000000028d01799ec22 <|
  consChunk 288 0x8000000000000e1e86cc7e638000000000000b6352091e198000000000000399b8d1011b <|
  consChunk 288 0x80000000000000412d2d585d8000000000000bd4d37e269b80000000000000e56c9ec706 <|
  consChunk 288 0x800000000000000036b77f588000000000000003ffe61eea80000000000007cf89459172 <|
  0x8000000000008c2378415c52800000000000248e877aab02800000000000000019bd0ad6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2539` pass. -/
theorem node2539_first : firstCheck 2539 node2539 = true := by
  cega

/-- The fields `13` to `24` of the node `2539` pass. -/
theorem node2539_second : fieldsCheck 13 12 2539 node2539 = true := by
  cega

/-- The stored value of the node `2540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2540 : ℕ :=
  consChunk 288 0x7ffffffffffffff57dff4c247fffffffffffffecd6956edc80000000000000062db05401 <|
  consChunk 288 0x7ffffffffffffffa5b830e8a80000000000000060b0cd3a98000000000000008c23105a4 <|
  consChunk 288 0x800000000000000363a29a747ffffffffffffffe20edbe70800000000000000387b1ee97 <|
  consChunk 288 0x7fffffffffffffff24504e8180000000000000020b0557727ffffffffffffffdbff0b59e <|
  consChunk 288 0x8000000000000001626a09a98000000000000000f9b3a2777ffffffffffffffec41d5f2f <|
  consChunk 288 0x800000000000000061f951c87ffffffffffffffefebc1da97fffffffffffffffd59eca00 <|
  consChunk 288 0x8000000000000000341662367fffffffffffffff302008a58000000000000000b68ceb1d <|
  consChunk 288 0x800000000000000099c504a480000000000000001a1cfba98000000000000000b66e7506 <|
  consChunk 288 0x800000000023df5e4c84a69e8000000000696ddd514b9cbe7ffffffffffffffffbde4f31 <|
  consChunk 288 0x8000000000035bf27889ab29800000000006c1bb43a36a72800000000009b71ca37a5682 <|
  consChunk 288 0x8000000000005b45023ed6ee800000000001244c4abb5130800000000002be05e5036584 <|
  consChunk 288 0x8000000000005a7e6a84c2a480000000000078151f69d3ae800000000000fd4114f6b57b <|
  consChunk 288 0x80000000000015c2c91d2f0a800000000000249d0464b2398000000000001147126c828c <|
  consChunk 288 0x80000000000017c848f6d191800000000000009ebdb2772d800000000000295cbf7637d9 <|
  consChunk 288 0x8000000000000e4f12b4416b8000000000000b8c063ecf1680000000000003a52e6c2092 <|
  consChunk 288 0x800000000000004246280dce8000000000000bfdc4e52c9080000000000000e905f7b1c7 <|
  consChunk 288 0x8000000000000000378bc50780000000000000041895a76280000000000007eb1d117a94 <|
  0x8000000000008c6f4bbbd08680000000000024b4dafa0a72800000000000000019d3d26e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2540` pass. -/
theorem node2540_first : firstCheck 2540 node2540 = true := by
  cega

/-- The fields `13` to `24` of the node `2540` pass. -/
theorem node2540_second : fieldsCheck 13 12 2540 node2540 = true := by
  cega

/-- The stored value of the node `2541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2541 : ℕ :=
  consChunk 288 0x7ffffffffffffff5582c202d7fffffffffffffec910721eb800000000000000644e62a85 <|
  consChunk 288 0x7ffffffffffffffa4707ac79800000000000000620c71c1d8000000000000008e1f51192 <|
  consChunk 288 0x80000000000000036fe830937ffffffffffffffe19fc1b8b8000000000000003944ee531 <|
  consChunk 288 0x7fffffffffffffff21298aff8000000000000002126c70267ffffffffffffffdb7de7aa9 <|
  consChunk 288 0x80000000000000016778b6d28000000000000000fd3b663d7ffffffffffffffebfbfa68a <|
  consChunk 288 0x8000000000000000634b6c527ffffffffffffffefb1f49a17fffffffffffffffd5087965 <|
  consChunk 288 0x800000000000000034da32eb7fffffffffffffff2d24d3508000000000000000b91d40e1 <|
  consChunk 288 0x80000000000000009bf68e2980000000000000001a7c524f8000000000000000b8f9b3f1 <|
  consChunk 288 0x8000000000245b441d34400780000000006a2118c7bdd5f07ffffffffffffffffbd1afb1 <|
  consChunk 288 0x80000000000367ddd2776d4e800000000006d9c0d1c49dd9800000000009d97c3faded0a <|
  consChunk 288 0x8000000000005c7ee9d02fdf8000000000012857c586aec4800000000002c7ca99cc38ac <|
  consChunk 288 0x8000000000005bbfc484826f80000000000079be145ad4c380000000000100c40e9df24a <|
  consChunk 288 0x8000000000001610987577ad800000000000251e2e888ca1800000000000118500e5b0de <|
  consChunk 288 0x800000000000181cb9a7aaa980000000000000a10802b9d480000000000029f071c97e3a <|
  consChunk 288 0x8000000000000e8258ff3b408000000000000bb525f2e9af80000000000003b1f7b313af <|
  consChunk 288 0x800000000000004337aaa9b78000000000000c2848ad6d6a80000000000000ec5debb3a8 <|
  consChunk 288 0x800000000000000038632c4780000000000000042b6c406a800000000000080774a70aa7 <|
  0x8000000000008cbb6c3545be80000000000024db6aa617f5800000000000000019ea9c12

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2541` pass. -/
theorem node2541_first : firstCheck 2541 node2541 = true := by
  cega

/-- The fields `13` to `24` of the node `2541` pass. -/
theorem node2541_second : fieldsCheck 13 12 2541 node2541 = true := by
  cega

/-- The stored value of the node `2542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2542 : ℕ :=
  consChunk 288 0x7ffffffffffffff5319581c27fffffffffffffec4a45d0ba80000000000000065cae296a <|
  consChunk 288 0x7ffffffffffffffa320fcc3d80000000000000063703c2f7800000000000000902634f16 <|
  consChunk 288 0x80000000000000037c851c797ffffffffffffffe12e0ebcd8000000000000003a146393f <|
  consChunk 288 0x7fffffffffffffff1de3715c80000000000000021a0d4c9f7ffffffffffffffdaf890b15 <|
  consChunk 288 0x80000000000000016cb09c85800000000000000100cdecdd7ffffffffffffffebb37d91c <|
  consChunk 288 0x800000000000000064b3a73c7ffffffffffffffef76963f07fffffffffffffffd47b357f <|
  consChunk 288 0x80000000000000003597129d7fffffffffffffff2a0ef78f8000000000000000bbb52e80 <|
  consChunk 288 0x80000000000000009e33c78f80000000000000001ad32fbb8000000000000000bb961d59 <|
  consChunk 288 0x800000000024d9abbf1d73ed80000000006ad6026a70129c7ffffffffffffffffbccfa5d <|
  consChunk 288 0x800000000003742e1e261965800000000006f273999a3ac4800000000009fcc9d7fb0081 <|
  consChunk 288 0x8000000000005dc27e1fa71e8000000000012c8ee02b7e6c800000000002d1e44571d1a3 <|
  consChunk 288 0x8000000000005d107c27d5d58000000000007b7c9120d10c800000000001046cf6127115 <|
  consChunk 288 0x800000000000165f39a8b5b780000000000025a728ce50f880000000000011c6c941e51a <|
  consChunk 288 0x80000000000018748fac73f280000000000000a309dc1a748000000000002a8b92f51a65 <|
  consChunk 288 0x8000000000000eb881444f088000000000000bdeb0c464d780000000000003c02bf75bc5 <|
  consChunk 288 0x8000000000000043fe9abce28000000000000c54746f313780000000000000ef6ed44a16 <|
  consChunk 288 0x8000000000000000393dc10c800000000000000437dc1d0a80000000000008249824aa9f <|
  0x8000000000008d07d7ec58778000000000002502363b627280000000000000001a016845

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2542` pass. -/
theorem node2542_first : firstCheck 2542 node2542 = true := by
  cega

/-- The fields `13` to `24` of the node `2542` pass. -/
theorem node2542_second : fieldsCheck 13 12 2542 node2542 = true := by
  cega

/-- The stored value of the node `2543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2543 : ℕ :=
  consChunk 288 0x7ffffffffffffff50a4514507fffffffffffffec0259ceb5800000000000000674fe932a <|
  consChunk 288 0x7ffffffffffffffa1ca3611280000000000000064dba5f90800000000000000923730ff7 <|
  consChunk 288 0x800000000000000389728bcf7ffffffffffffffe0b9e994b8000000000000003ae90a276 <|
  consChunk 288 0x7fffffffffffffff1a8125b8800000000000000221e3089e7ffffffffffffffda6f68351 <|
  consChunk 288 0x8000000000000001720e26338000000000000001046b83137ffffffffffffffeb68a3cba <|
  consChunk 288 0x8000000000000000662f30ef7ffffffffffffffef39c5cb37fffffffffffffffd3f53cb0 <|
  consChunk 288 0x8000000000000000364e8ff27fffffffffffffff26e0ee708000000000000000be54ed07 <|
  consChunk 288 0x8000000000000000a07c163080000000000000001b2323108000000000000000be426344 <|
  consChunk 288 0x8000000000255a75d584137680000000006b8c9874c5eb587ffffffffffffffffbceef1e <|
  consChunk 288 0x80000000000380dacf196bb78000000000070bc67d1fd2a680000000000a20f491c0e4c6 <|
  consChunk 288 0x8000000000005f0eff5204c880000000000130ed4e85d571800000000002dc4b6cd057db <|
  consChunk 288 0x8000000000005e6ef3718e688000000000007d4e4d8e03778000000000010837ff963c69 <|
  consChunk 288 0x80000000000016aeb686e6cd800000000000263713c2ed7b800000000000120bf9b11cdc <|
  consChunk 288 0x80000000000018cf7746166e80000000000000a4cf3132b98000000000002b2d56a65757 <|
  consChunk 288 0x8000000000000ef1390e0c3c8000000000000c08ac5b6bff80000000000003cf9e300dac <|
  consChunk 288 0x8000000000000044a22f71bc8000000000000c82204140cb80000000000000f2455996d4 <|
  consChunk 288 0x80000000000000003a1b8f7e80000000000000043f12474d800000000000084277dd80af <|
  0x8000000000008d546d57e00c80000000000025292adf99e680000000000000001a184486

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2543` pass. -/
theorem node2543_first : firstCheck 2543 node2543 = true := by
  cega

/-- The fields `13` to `24` of the node `2543` pass. -/
theorem node2543_second : fieldsCheck 13 12 2543 node2543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
