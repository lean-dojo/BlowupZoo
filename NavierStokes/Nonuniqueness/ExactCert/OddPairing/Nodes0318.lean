/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0306
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2544` to `2551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2544` to `2551`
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

* `node2544` to `node2551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2544_first`, `_second` to `node2551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2544 : ℕ :=
  consChunk 288 0x7ffffffffffffff4e25148cf7fffffffffffffebb958894b80000000000000068dc18014 <|
  consChunk 288 0x7ffffffffffffffa06d48e98800000000000000664d7cc5b800000000000000945100fac <|
  consChunk 288 0x800000000000000396a12be47ffffffffffffffe043abc5d8000000000000003bc1dcdd7 <|
  consChunk 288 0x7fffffffffffffff170993d2800000000000000229e2ada07ffffffffffffffd9e347e09 <|
  consChunk 288 0x80000000000000017789521280000000000000010814adb57ffffffffffffffeb1c046ad <|
  consChunk 288 0x800000000000000067b7ddfc7ffffffffffffffeefbc8de37fffffffffffffffd372c587 <|
  consChunk 288 0x8000000000000000370406057fffffffffffffff23a038118000000000000000c0fce472 <|
  consChunk 288 0x8000000000000000a2ce1b4380000000000000001b6f8afe8000000000000000c0fb964d <|
  consChunk 288 0x800000000025dd5696f2f26680000000006c44c1ed28c85c7ffffffffffffffffbd4d025 <|
  consChunk 288 0x8000000000038dcfc0349b00800000000007259ac639f12a80000000000a45d40296bcd3 <|
  consChunk 288 0x80000000000060629f5cb33a80000000000135691467cdca800000000002e6eeb8de1655 <|
  consChunk 288 0x8000000000005fd7730f47718000000000007f2dfe6865c58000000000010c1c7252bcf4 <|
  consChunk 288 0x80000000000016ff21b73ba380000000000026cbe88c90a880000000000012538f93af78 <|
  consChunk 288 0x800000000000192cae046c0d80000000000000a6733d39068000000000002bd3e8e75213 <|
  consChunk 288 0x8000000000000f2bc45817b78000000000000c3323b24acd80000000000003dfe563ed5a <|
  consChunk 288 0x800000000000004532499a558000000000000cb0ef0d349d80000000000000f4fdba5df2 <|
  consChunk 288 0x80000000000000003afca3fd8000000000000004439400d88000000000000860efd3799b <|
  0x8000000000008da11f4083d88000000000002550419ed32f80000000000000001a2f360d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2544` pass. -/
theorem node2544_first : firstCheck 2544 node2544 = true := by
  cega

/-- The fields `13` to `24` of the node `2544` pass. -/
theorem node2544_second : fieldsCheck 13 12 2544 node2544 = true := by
  cega

/-- The stored value of the node `2545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2545 : ℕ :=
  consChunk 288 0x7ffffffffffffff4b9d846d77fffffffffffffeb6f5f58408000000000000006a6d9bab8 <|
  consChunk 288 0x7ffffffffffffff9f0bba08580000000000000067c4266498000000000000009671f09a9 <|
  consChunk 288 0x8000000000000003a3fc85687ffffffffffffffdfcbcda288000000000000003c9d7ee7a <|
  consChunk 288 0x7fffffffffffffff1385efb5800000000000000231fd96a37ffffffffffffffd95552068 <|
  consChunk 288 0x80000000000000017d176fa580000000000000010bca15ee7ffffffffffffffeace691d7 <|
  consChunk 288 0x8000000000000000694579ef7ffffffffffffffeebcfc7317fffffffffffffffd2eecae1 <|
  consChunk 288 0x800000000000000037bbe8847fffffffffffffff205429ea8000000000000000c3ad9b90 <|
  consChunk 288 0x8000000000000000a52803ab80000000000000001bbcdff98000000000000000c3bdca53 <|
  consChunk 288 0x80000000002661e6cbc95e0880000000006cfe545e1ad4d87ffffffffffffffffbdaf688 <|
  consChunk 288 0x8000000000039af182268f2d8000000000073fc6c9cc868680000000000a6b30f16dd36b <|
  consChunk 288 0x80000000000061bae559df1480000000000139f4a14177da800000000002f1b6aab1aa7c <|
  consChunk 288 0x8000000000006144f214c6098000000000008114711d0c3b800000000001100e7fe5f285 <|
  consChunk 288 0x8000000000001750936f69618000000000002762e4a345ec800000000000129c2d21a093 <|
  consChunk 288 0x800000000000198b2beb794c80000000000000a81a55b99f8000000000002c7cd02a9aaa <|
  consChunk 288 0x8000000000000f6724c075348000000000000c5e251aea8e80000000000003f071b5fbcb <|
  consChunk 288 0x8000000000000045c3bf98f58000000000000ce06248495280000000000000f7bd8166f3 <|
  consChunk 288 0x80000000000000003be10b1d80000000000000044879ea13800000000000087fcf80810d <|
  0x8000000000008dede8b99d35800000000000257777ecdb3880000000000000001a463ed6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2545` pass. -/
theorem node2545_first : firstCheck 2545 node2545 = true := by
  cega

/-- The fields `13` to `24` of the node `2545` pass. -/
theorem node2545_second : fieldsCheck 13 12 2545 node2545 = true := by
  cega

/-- The stored value of the node `2546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2546 : ℕ :=
  consChunk 288 0x7ffffffffffffff490f910f07fffffffffffffeb248c7c628000000000000006c02948de <|
  consChunk 288 0x7ffffffffffffff9da71993f800000000000000693dfc8ac80000000000000098983ea72 <|
  consChunk 288 0x8000000000000003b16f858e7ffffffffffffffdf52cb2408000000000000003d7a88f3c <|
  consChunk 288 0x7fffffffffffffff0fffb0a180000000000000023a24ab9e7ffffffffffffffd8c6b1c71 <|
  consChunk 288 0x800000000000000182ad7b6580000000000000010f8c6d4e7ffffffffffffffea80a1c9e <|
  consChunk 288 0x80000000000000006acf8f417ffffffffffffffee7dc04537fffffffffffffffd2642036 <|
  consChunk 288 0x8000000000000000387acfd17fffffffffffffff1d04519f8000000000000000c667a0fc <|
  consChunk 288 0x8000000000000000a787f27b80000000000000001c0fbe198000000000000000c684f501 <|
  consChunk 288 0x800000000026e7bb0a43f39580000000006db91d743c5fa17ffffffffffffffffbdd9c17 <|
  consChunk 288 0x800000000003a8235116b6718000000000075a1f0733ba0a80000000000a90d171675d30 <|
  consChunk 288 0x800000000000631537cc07aa8000000000013e81bc8b1a1b800000000002fc8ab60f6c0b <|
  consChunk 288 0x80000000000062b22b40c87280000000000082fa1721d6f98000000000011401d06c0295 <|
  consChunk 288 0x80000000000017a324d9713980000000000027f920c994df80000000000012e4641cf086 <|
  consChunk 288 0x80000000000019e9dc56656980000000000000a9e9db98aa8000000000002d257567bd1a <|
  consChunk 288 0x8000000000000fa24ffc6b5c8000000000000c89bf6c7fbe8000000000000400aaa7eb23 <|
  consChunk 288 0x80000000000000466bb033398000000000000d0ff5270d1a80000000000000faab461ed8 <|
  consChunk 288 0x80000000000000003cc8d1b0800000000000000450a4e937800000000000089ee458feec <|
  0x8000000000008e3ad62c156d800000000000259ed45fc90b80000000000000001a5d5a9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2546` pass. -/
theorem node2546_first : firstCheck 2546 node2546 = true := by
  cega

/-- The fields `13` to `24` of the node `2546` pass. -/
theorem node2546_second : fieldsCheck 13 12 2546 node2546 = true := by
  cega

/-- The stored value of the node `2547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2547 : ℕ :=
  consChunk 288 0x7ffffffffffffff467cc5ef47fffffffffffffead8f7cf6e8000000000000006d9983802 <|
  consChunk 288 0x7ffffffffffffff9c40a84048000000000000006ab9ac8f78000000000000009ac284599 <|
  consChunk 288 0x8000000000000003bee93a267ffffffffffffffded9079178000000000000003e57d9b13 <|
  consChunk 288 0x7fffffffffffffff0c7e75d48000000000000002424bc22c7ffffffffffffffd838585b9 <|
  consChunk 288 0x8000000000000001884295688000000000000001135c4fbb7ffffffffffffffea33566e5 <|
  consChunk 288 0x80000000000000006c4f44027ffffffffffffffee3e614e57fffffffffffffffd1ce9263 <|
  consChunk 288 0x80000000000000003944799c7fffffffffffffff19b6c5958000000000000000c92b7218 <|
  consChunk 288 0x8000000000000000a9ec6f2d80000000000000001c6be3a68000000000000000c94dd631 <|
  consChunk 288 0x8000000000276e7c45511a9680000000006e74ee84d3029d7ffffffffffffffffbd9aef0 <|
  consChunk 288 0x800000000003b54d7560f1de800000000007747fdc88b29780000000000ab685cfaa9c9d <|
  consChunk 288 0x800000000000646f70f43b4f8000000000014304a950e5028000000000030756b35ae74b <|
  consChunk 288 0x800000000000641ac6ee54af80000000000084d8b072896780000000000117ec3cca9b86 <|
  consChunk 288 0x80000000000017f6eb336474800000000000288c34c7bb47800000000000132b068dd19f <|
  consChunk 288 0x8000000000001a47daf8794b80000000000000ac003c14968000000000002dcbb67a2ce0 <|
  consChunk 288 0x8000000000000fdc6a8e1ea98000000000000cb5ff07d80d800000000000041010c490c1 <|
  consChunk 288 0x80000000000000473b06aba08000000000000d3f39cdde5e80000000000000fde665e51e <|
  consChunk 288 0x80000000000000003db404bf80000000000000045e33b9f180000000000008be04f016a4 <|
  0x8000000000008e87fe5c099780000000000025c66401310f80000000000000001a74807d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2547` pass. -/
theorem node2547_first : firstCheck 2547 node2547 = true := by
  cega

/-- The fields `13` to `24` of the node `2547` pass. -/
theorem node2547_second : fieldsCheck 13 12 2547 node2547 = true := by
  cega

/-- The stored value of the node `2548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2548 : ℕ :=
  consChunk 288 0x7ffffffffffffff43e5ebee07fffffffffffffea8cacbebf8000000000000006f31a3068 <|
  consChunk 288 0x7ffffffffffffff9ad90c8ab8000000000000006c368633a8000000000000009cf00a6ac <|
  consChunk 288 0x8000000000000003cc60b77a7ffffffffffffffde5eb62688000000000000003f34d8246 <|
  consChunk 288 0x7fffffffffffffff09064b2580000000000000024a6c664b7ffffffffffffffd7aac6217 <|
  consChunk 288 0x80000000000000018dd208fc8000000000000001173a29c77ffffffffffffffe9e6e1190 <|
  consChunk 288 0x80000000000000006dc0e3077ffffffffffffffedff0812b7fffffffffffffffd12bd5dd <|
  consChunk 288 0x80000000000000003a1af5e97fffffffffffffff166ec1968000000000000000cbf9658c <|
  consChunk 288 0x8000000000000000ac54bf8380000000000000001cd35cad8000000000000000cc16b747 <|
  consChunk 288 0x800000000027f5fc5b3dbbd680000000006f31a7842d55737ffffffffffffffffbcd8089 <|
  consChunk 288 0x800000000003c262aebadbdd8000000000078ed5b6d642a680000000000adc338a60833e <|
  consChunk 288 0x80000000000065c85cfad1118000000000014776d2ce35dc800000000003120f7b077d1c <|
  consChunk 288 0x800000000000657c58a7ec6880000000000086acb84bd81e8000000000011bc81f74b54d <|
  consChunk 288 0x800000000000184bf3c920f5800000000000291ac41a138f800000000000136f6bdf8773 <|
  consChunk 288 0x8000000000001aa4a7dd472a80000000000000ae6ea06dff8000000000002e6e62cc40d7 <|
  consChunk 288 0x8000000000001014f9ec3c438000000000000ce2eb6ea050800000000000041e5b2cdd02 <|
  consChunk 288 0x80000000000000483b1037cd8000000000000d6df24d8e1c800000000000010180690f05 <|
  consChunk 288 0x80000000000000003ea2b18d800000000000000472454c1880000000000008dd1a7398eb <|
  0x8000000000008ed57e83802280000000000025ee38e87f6580000000000000001a8ba421

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2548` pass. -/
theorem node2548_first : firstCheck 2548 node2548 = true := by
  cega

/-- The fields `13` to `24` of the node `2548` pass. -/
theorem node2548_second : fieldsCheck 13 12 2548 node2548 = true := by
  cega

/-- The stored value of the node `2549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2549 : ℕ :=
  consChunk 288 0x7ffffffffffffff414ad4a6c7fffffffffffffea3fa6e79680000000000000070cb1914a <|
  consChunk 288 0x7ffffffffffffff997028b1b8000000000000006db4a7efd8000000000000009f20f8e74 <|
  consChunk 288 0x8000000000000003d9d749fe7ffffffffffffffdde3ccec4800000000000000401199077 <|
  consChunk 288 0x7fffffffffffffff0596b00d800000000000000252876ca07ffffffffffffffd71deb9c4 <|
  consChunk 288 0x8000000000000001935c71b580000000000000011b26292c7ffffffffffffffe99b386db <|
  consChunk 288 0x80000000000000006f24ba207ffffffffffffffedbfaeab27fffffffffffffffd07c0d3f <|
  consChunk 288 0x80000000000000003afe2f5c7fffffffffffffff132bdea08000000000000000ced19dfc <|
  consChunk 288 0x8000000000000000aec118eb80000000000000001d460ad88000000000000000cedfd707 <|
  consChunk 288 0x8000000000287e420996a6c180000000006fef3ef820f47c7ffffffffffffffffbb92947 <|
  consChunk 288 0x800000000003cf636e4ab679800000000007a921e4643c4e80000000000b01dbd808d2b4 <|
  consChunk 288 0x8000000000006720052f60138000000000014bd8645bf1b68000000000031cb59d909e40 <|
  consChunk 288 0x80000000000066d6f54a3bf980000000000088763eff81698000000000011f95b2c8bb81 <|
  consChunk 288 0x80000000000018a241b125cf80000000000029a4d24ac17580000000000013b199eb2d13 <|
  consChunk 288 0x8000000000001b00467b86fd80000000000000b1355903408000000000002f0d852577d1 <|
  consChunk 288 0x800000000000104c024846aa8000000000000d1085fd3829800000000000042b8991c8f9 <|
  consChunk 288 0x80000000000000496b9db6038000000000000d9c1fbb94be800000000000010579445567 <|
  consChunk 288 0x80000000000000003f94e59180000000000000048ce5867980000000000008fc26646b21 <|
  0x8000000000008f233ccc2b88800000000000261642485a9280000000000000001aa2d191

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2549` pass. -/
theorem node2549_first : firstCheck 2549 node2549 = true := by
  cega

/-- The fields `13` to `24` of the node `2549` pass. -/
theorem node2549_second : fieldsCheck 13 12 2549 node2549 = true := by
  cega

/-- The stored value of the node `2550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2550 : ℕ :=
  consChunk 288 0x7ffffffffffffff3eaa5b3887fffffffffffffe9f1d21cc98000000000000007266f5e98 <|
  consChunk 288 0x7ffffffffffffff98051b1588000000000000006f34fe935800000000000000a15656c35 <|
  consChunk 288 0x8000000000000003e75872777ffffffffffffffdd6804ca780000000000000040eede9cd <|
  consChunk 288 0x7fffffffffffffff022a9a8280000000000000025aa4f1af7ffffffffffffffd6912991e <|
  consChunk 288 0x800000000000000198e7ba6b80000000000000011f203ae27ffffffffffffffe94fefaa3 <|
  consChunk 288 0x8000000000000000707f1a357ffffffffffffffed8020d757fffffffffffffffcfc1c94d <|
  consChunk 288 0x80000000000000003bebea5d7fffffffffffffff0fea13ea8000000000000000d1b40808 <|
  consChunk 288 0x8000000000000000b1329e1d80000000000000001dc1a52d8000000000000000d1ab6904 <|
  consChunk 288 0x800000000029078971401826800000000070adc508c920017ffffffffffffffffb9e89b4 <|
  consChunk 288 0x800000000003dc5e1580be8d800000000007c37ade2cf30380000000000b279c2b9dadc9 <|
  consChunk 288 0x8000000000006877b620f91b800000000001503066facde580000000000327558d5d440b <|
  consChunk 288 0x800000000000682d3bfa89d88000000000008a38f9c2a492800000000001235b25bc8de6 <|
  consChunk 288 0x80000000000018f9cdc789348000000000002a2bc9467fad80000000000013f2474142f3 <|
  consChunk 288 0x8000000000001b5b4014f74b80000000000000b4438d5bee8000000000002faa67ee326d <|
  consChunk 288 0x8000000000001082084b49938000000000000d3eca04a8ef8000000000000437e59a6372 <|
  consChunk 288 0x800000000000004ac2e6d4488000000000000dca0396566c8000000000000109bf1bccb6 <|
  consChunk 288 0x8000000000000000408aae778000000000000004ad02aadc800000000000091b43167d23 <|
  0x8000000000008f7118f1af9b800000000000263e6dee787e80000000000000001aba15e3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2550` pass. -/
theorem node2550_first : firstCheck 2550 node2550 = true := by
  cega

/-- The fields `13` to `24` of the node `2550` pass. -/
theorem node2550_second : fieldsCheck 13 12 2550 node2550 = true := by
  cega

/-- The stored value of the node `2551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2551 : ℕ :=
  consChunk 288 0x7ffffffffffffff3c029b1047fffffffffffffe9a30de0ec8000000000000007406ff8d5 <|
  consChunk 288 0x7ffffffffffffff96966987380000000000000070b917a9f800000000000000a391d8988 <|
  consChunk 288 0x8000000000000003f4f7a5737ffffffffffffffdceae6fd680000000000000041cdf2769 <|
  consChunk 288 0x7ffffffffffffffefeb97881800000000000000262d2c0747ffffffffffffffd60370aac <|
  consChunk 288 0x80000000000000019e7df23780000000000000012328178d7ffffffffffffffe9044c770 <|
  consChunk 288 0x800000000000000071d7761c7ffffffffffffffed40063a67fffffffffffffffcf018077 <|
  consChunk 288 0x80000000000000003ce03cef7fffffffffffffff0ca283c68000000000000000d4a06429 <|
  consChunk 288 0x8000000000000000b3ab28a980000000000000001e4231758000000000000000d47d2741 <|
  consChunk 288 0x8000000000299238d377e8588000000000716d60e35488ff7ffffffffffffffffb80e7b6 <|
  consChunk 288 0x800000000003e96c1977e25d800000000007de07dda85cc480000000000b4da874248633 <|
  consChunk 288 0x80000000000069d1bdca2adb800000000001548b54b804688000000000033205223e3116 <|
  consChunk 288 0x8000000000006983ccde290c8000000000008bfb8034cf7980000000000127235ab9988a <|
  consChunk 288 0x800000000000195288e00e178000000000002ab22e76918a8000000000001432b541ff33 <|
  consChunk 288 0x8000000000001bb68812a87380000000000000b77a53df29800000000000304751696045 <|
  consChunk 288 0x80000000000010b7f5b957f88000000000000d6dae2d35528000000000000443f308694c <|
  consChunk 288 0x800000000000004c2f40bfc88000000000000df812af5ae0800000000000010e31a86e55 <|
  consChunk 288 0x800000000000000041841a1f8000000000000004d0717709800000000000093a9e9d0ad9 <|
  0x8000000000008fbf0bbddfdf8000000000002666b7998ee380000000000000001ad17450

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2551` pass. -/
theorem node2551_first : firstCheck 2551 node2551 = true := by
  cega

/-- The fields `13` to `24` of the node `2551` pass. -/
theorem node2551_second : fieldsCheck 13 12 2551 node2551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
