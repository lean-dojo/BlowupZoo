/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0039
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `408` to `415` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `408` to `415`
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

* `node0408` to `node0415`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0408_first`, `_second` to `node0415_first`, `_second`: the two tests of a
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

/-- The stored value of the node `408`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0408 : ℕ :=
  consChunk 288 0x8000000000000010402bcf267fffffffffffffeffb0d07f7800000000000002a2429f1e0 <|
  consChunk 288 0x7ffffffffffffff495d2e9467ffffffffffffffb7e035ebb7fffffffffffffebff4582dd <|
  consChunk 288 0x7fffffffffffffffa68773b07ffffffffffffffd623e16d6800000000000000bba1c8244 <|
  consChunk 288 0x80000000000000032cce95117ffffffffffffff839fdc8fc800000000000000a57d5e13b <|
  consChunk 288 0x800000000000000772d8be0e8000000000000003e41aff187ffffffffffffffdfbcb01ad <|
  consChunk 288 0x80000000000000062bca21cc7ffffffffffffffee730c79d800000000000000552f44ad6 <|
  consChunk 288 0x800000000000000336e7419f800000000000000249bde2247ffffffffffffffc9d76f378 <|
  consChunk 288 0x7fffffffffffffff53dc95dc8000000000000006cca671967ffffffffffffffc0cc7e5b4 <|
  consChunk 288 0x8000000000e6fed4660b6d9680000000047ce6947e5d8bd17ffffffffffffffc78ac09ba <|
  consChunk 288 0x80000000001389842b30703e8000000000ce868704e31bfa80000000007f112b306062e6 <|
  consChunk 288 0x800000000004e0753a38353880000000004f16761dc7469f80000000004211d2d81ade9f <|
  consChunk 288 0x80000000001fe2045d67569a80000000002ddf9585bdcbca800000000004bdc08885b0b9 <|
  consChunk 288 0x80000000000bd1ab3e4862bb8000000000040f33e856da7b8000000000056a83b0ba8c92 <|
  consChunk 288 0x800000000004633e08183f4380000000000f074c4688670180000000001d4d1b2747e8e9 <|
  consChunk 288 0x80000000000516501dc3f7bb80000000000c68893664c1ba800000000013707401d2b014 <|
  consChunk 288 0x800000000014a3dcdbf366e780000000000af038cd86a4828000000000090b0bb84801ad <|
  consChunk 288 0x800000000000000051687369800000000006ac6978b1471d80000000000790cf6f9f9224 <|
  0x8000000000007feb0481623e8000000000007eb984fa417580000000000000000330f7a3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `408` pass. -/
theorem node0408_first : firstCheck 408 node0408 = true := by
  cega

/-- The fields `13` to `24` of the node `408` pass. -/
theorem node0408_second : fieldsCheck 13 12 408 node0408 = true := by
  cega

/-- The stored value of the node `409`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0409 : ℕ :=
  consChunk 288 0x8000000000000010d525ee157fffffffffffffef851a33f8800000000000002b83f686b0 <|
  consChunk 288 0x7ffffffffffffff422dd060c7ffffffffffffffb8d61f2ec7fffffffffffffeb7a1f643e <|
  consChunk 288 0x7fffffffffffffff6a7359967ffffffffffffffd5c62026d800000000000000bf5a69ae5 <|
  consChunk 288 0x80000000000000031ef6bc497ffffffffffffff829f7a49c800000000000000ab4d5e154 <|
  consChunk 288 0x8000000000000007b25e59688000000000000003e50e31247ffffffffffffffdb033c74f <|
  consChunk 288 0x800000000000000620295fce7ffffffffffffffef524fcc780000000000000058429a3d5 <|
  consChunk 288 0x800000000000000379eb8091800000000000000291d5ebea7ffffffffffffffca13fa693 <|
  consChunk 288 0x7fffffffffffffff6e945acd8000000000000006ec1642cc7ffffffffffffffbf75414ce <|
  consChunk 288 0x8000000000e4242a46b0c54980000000047d1f6b31b3e05d7ffffffffffffffc9e22b607 <|
  consChunk 288 0x8000000000126af4258341748000000000cda26679fd23a4800000000081a359ecc99a18 <|
  consChunk 288 0x800000000004b72545249ddf80000000004e17942ef117c1800000000043ed821bdb282d <|
  consChunk 288 0x80000000001f007361a15beb80000000002f10ddb6434b4f8000000000048f0d006191f1 <|
  consChunk 288 0x80000000000bbabae515ff178000000000046102c20bd909800000000005095cd6ac754b <|
  consChunk 288 0x8000000000045678d69d44ee80000000000f1ed28311960e80000000001df73cd7a74c8e <|
  consChunk 288 0x8000000000058acf6e23813680000000000c52eaaf7b47f38000000000126b4e363f64fd <|
  consChunk 288 0x800000000014694ea4d2a46980000000000b06839d4bbf238000000000096a021c05fdef <|
  consChunk 288 0x8000000000000000529cc6e480000000000612f706b75536800000000007977ad33602ef <|
  0x800000000000801e41eb30c18000000000007ee75c217caa800000000000000003301617

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `409` pass. -/
theorem node0409_first : firstCheck 409 node0409 = true := by
  cega

/-- The fields `13` to `24` of the node `409` pass. -/
theorem node0409_second : fieldsCheck 13 12 409 node0409 = true := by
  cega

/-- The stored value of the node `410`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0410 : ℕ :=
  consChunk 288 0x80000000000000116e8b3b517fffffffffffffef119d6b3b800000000000002ce4f4052b <|
  consChunk 288 0x7ffffffffffffff3ae793add7ffffffffffffffb9ecc5a4c7fffffffffffffeaf3d9a580 <|
  consChunk 288 0x7fffffffffffffff2a3b84347ffffffffffffffd57ba8266800000000000000c2efedf75 <|
  consChunk 288 0x80000000000000030f2ba61c7ffffffffffffff81c14beb8800000000000000b13381052 <|
  consChunk 288 0x8000000000000007f1689bdf8000000000000003e59baf677ffffffffffffffd6207825f <|
  consChunk 288 0x800000000000000610c7fbf07fffffffffffffff0515f93b8000000000000005b49ff52a <|
  consChunk 288 0x8000000000000003bd8a265a8000000000000002dcbf800c7ffffffffffffffca5d203df <|
  consChunk 288 0x7fffffffffffffff8ba74906800000000000000708e846127ffffffffffffffbe2f986aa <|
  consChunk 288 0x8000000000e14fa49090984180000000047d5cb06753119f7ffffffffffffffcc71967f9 <|
  consChunk 288 0x800000000011573304a53cc18000000000ccafb32c17b3f38000000000843588949988ed <|
  consChunk 288 0x8000000000048dd8b79bc05680000000004d0ee2967b5cb8800000000045ca16e8b0207e <|
  consChunk 288 0x80000000001e16fea34c932980000000003037cf451e3d84800000000004713f32777ead <|
  consChunk 288 0x80000000000ba4596270dab8800000000004c1b93b86a00e800000000004ab36ced02324 <|
  consChunk 288 0x8000000000044a64a29e0f1680000000000f31b13b1de6a180000000001e9781439b0f1a <|
  consChunk 288 0x8000000000060c632054bac380000000000c3c9d2c9944a5800000000011659c8f515b2a <|
  consChunk 288 0x8000000000142167ae6ecb4480000000000b17900f3ed11a800000000009ca0c317e8d47 <|
  consChunk 288 0x800000000000000053d7e4c88000000000058044616d5241800000000007a056b1fc2664 <|
  0x8000000000008051ddc32e788000000000007f15873e954d8000000000000000032f4294

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `410` pass. -/
theorem node0410_first : firstCheck 410 node0410 = true := by
  cega

/-- The fields `13` to `24` of the node `410` pass. -/
theorem node0410_second : fieldsCheck 13 12 410 node0410 = true := by
  cega

/-- The stored value of the node `411`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0411 : ℕ :=
  consChunk 288 0x80000000000000120c85fd9c7fffffffffffffeea0c6257c800000000000002e46fd2e76 <|
  consChunk 288 0x7ffffffffffffff338ce16a17ffffffffffffffbb22eb5857fffffffffffffea6c5df1dd <|
  consChunk 288 0x7ffffffffffffffee5c4533f7ffffffffffffffd545844e1800000000000000c65f4afb5 <|
  consChunk 288 0x8000000000000002fd6d8a6f7ffffffffffffff81061aa73800000000000000b72f46225 <|
  consChunk 288 0x80000000000000082fc6a6ee8000000000000003e5c677867ffffffffffffffd115e0ab2 <|
  consChunk 288 0x8000000000000005fd8930487fffffffffffffff171e677f8000000000000005e43c2870 <|
  consChunk 288 0x800000000000000401a6176f80000000000000032a6a838c7ffffffffffffffcab2d5be9 <|
  consChunk 288 0x7fffffffffffffffab1a6d54800000000000000722f923e17ffffffffffffffbcfdab386 <|
  consChunk 288 0x8000000000de7f8d50a8da1e80000000047d9a7093ce9b207ffffffffffffffcf38ed554 <|
  consChunk 288 0x8000000000104ed6a92250488000000000cbb03b753beca7800000000086c911b19a074f <|
  consChunk 288 0x8000000000046490ed89ba6080000000004bfbe42650c04f800000000047a63986371bba <|
  consChunk 288 0x80000000001d26b7a4ebbaf7800000000031543336cee89c800000000004644de2209cf6 <|
  consChunk 288 0x80000000000b8e863a8be0c780000000000530f9177a07df800000000004507853bebc12 <|
  consChunk 288 0x8000000000043f39abc433be80000000000f3fbec0128fb980000000001f2cff18ad1422 <|
  consChunk 288 0x8000000000069a7a4a8d736280000000000c25a4d71151ce8000000000106050d5357fcb <|
  consChunk 288 0x800000000013cca56e79407d80000000000b2342229bf92e80000000000a2a867c189826 <|
  consChunk 288 0x80000000000000005519edf7800000000004f52fab1a61d7800000000007abccc3fe991e <|
  0x800000000000808583fcc8ac8000000000007f43b23874a48000000000000000033983f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `411` pass. -/
theorem node0411_first : firstCheck 411 node0411 = true := by
  cega

/-- The fields `13` to `24` of the node `411` pass. -/
theorem node0411_second : fieldsCheck 13 12 411 node0411 = true := by
  cega

/-- The stored value of the node `412`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0412 : ℕ :=
  consChunk 288 0x8000000000000012aef501987fffffffffffffee32746e60800000000000002faa3899aa <|
  consChunk 288 0x7ffffffffffffff2c1cec35d7ffffffffffffffbc7ae60607fffffffffffffe9e3d6ea1c <|
  consChunk 288 0x7ffffffffffffffe9d1a230f7ffffffffffffffd523ca4d8800000000000000c9a8323a7 <|
  consChunk 288 0x8000000000000002e9ad771c7ffffffffffffff807048ead800000000000000bd3e0c974 <|
  consChunk 288 0x80000000000000086d599cf48000000000000003e594f52d7ffffffffffffffcbe3b17ec <|
  consChunk 288 0x8000000000000005e65d9eec7fffffffffffffff2b4b8dc3800000000000000612e83591 <|
  consChunk 288 0x8000000000000004461d8e8f80000000000000037ab769a97ffffffffffffffcb154cfe1 <|
  consChunk 288 0x7fffffffffffffffccf7c9b880000000000000073a220bee7ffffffffffffffbbe246ae5 <|
  consChunk 288 0x8000000000dbb1ea76c6d48d80000000047dd3e48a5cc2a37ffffffffffffffd2382c592 <|
  consChunk 288 0x80000000000f5272e86356a18000000000caa631e842c4688000000000895fcb441c11ea <|
  consChunk 288 0x8000000000043b4ded5e23a180000000004addf2730821d9800000000049804f3d5a8d31 <|
  consChunk 288 0x80000000001c30c5b112a60580000000003265fe7d0be6ef80000000000468365b5ec373 <|
  consChunk 288 0x80000000000b7941088c26d7800000000005ae4d155bf471800000000003f98306814fa6 <|
  consChunk 288 0x800000000004352f746708ad80000000000f48d712ebd7a480000000001fb6c462d8ea66 <|
  consChunk 288 0x80000000000734777055e50b80000000000c0e05b622d0d780000000000f5c574e822d64 <|
  consChunk 288 0x8000000000136b9b1a76618680000000000b298f1dddf6c280000000000a8ad12b664724 <|
  consChunk 288 0x8000000000000000566303dc800000000004728714dec627800000000007ba415d5750e0 <|
  0x80000000000080b8d6aa1d688000000000007f717f14a73d800000000000000003446128

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `412` pass. -/
theorem node0412_first : firstCheck 412 node0412 = true := by
  cega

/-- The fields `13` to `24` of the node `412` pass. -/
theorem node0412_second : fieldsCheck 13 12 412 node0412 = true := by
  cega

/-- The stored value of the node `413`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0413 : ℕ :=
  consChunk 288 0x800000000000001355731ca47fffffffffffffedc640fdf380000000000000310f1104a7 <|
  consChunk 288 0x7ffffffffffffff2493fcfe97ffffffffffffffbdfa47d747fffffffffffffe95aa9d1ae <|
  consChunk 288 0x7ffffffffffffffe506de99e7ffffffffffffffd515b0245800000000000000ccccd21f5 <|
  consChunk 288 0x8000000000000002d3ce98b47ffffffffffffff8003af99b800000000000000c35b405cb <|
  consChunk 288 0x8000000000000008aa13215b8000000000000003e5107b297ffffffffffffffc688ffdcc <|
  consChunk 288 0x8000000000000005cb428fda7fffffffffffffff419e7abe800000000000000640930088 <|
  consChunk 288 0x80000000000000048aca37208000000000000003cd784ca27ffffffffffffffcb84eb13b <|
  consChunk 288 0x7ffffffffffffffff14d6c1a80000000000000074e38f47e7ffffffffffffffbae0cae5b <|
  consChunk 288 0x8000000000d8e4efd5b9b8f480000000047e047e7b831d8b7ffffffffffffffd56f5e6d0 <|
  consChunk 288 0x80000000000e6281af47a6718000000000c993b62b9e910c80000000008bfb94fd2578d9 <|
  consChunk 288 0x8000000000041212c545fef1800000000049b47921c69cff80000000004b56b90b2f566f <|
  consChunk 288 0x80000000001b364b74a814868000000000336d2c7da180908000000000047cfed1586c77 <|
  consChunk 288 0x80000000000b648948fe691d800000000006392b5da63933800000000003a6ae3e238c32 <|
  consChunk 288 0x8000000000042c7fdbd1a63c80000000000f4cde9f01a19280000000002033e951512371 <|
  consChunk 288 0x800000000007d9ae9111b04780000000000bf5c3cb316e9a80000000000e5a9fead94f6b <|
  consChunk 288 0x800000000012feeb88cc10fc80000000000b2a7a177ef05980000000000aea4f0f9d7a99 <|
  consChunk 288 0x800000000000000057b3486a800000000003f90592048c1d800000000007cc11440c2435 <|
  0x80000000000080eb83e0b9998000000000007f9e9bdc21958000000000000000034f5289

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `413` pass. -/
theorem node0413_first : firstCheck 413 node0413 = true := by
  cega

/-- The fields `13` to `24` of the node `413` pass. -/
theorem node0413_second : fieldsCheck 13 12 413 node0413 = true := by
  cega

/-- The stored value of the node `414`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0414 : ℕ :=
  consChunk 288 0x8000000000000013ff6d6d8b7fffffffffffffed5b94d1e28000000000000032761ed949 <|
  consChunk 288 0x7ffffffffffffff1cec630317ffffffffffffffbfa8d3bd67fffffffffffffe8d16387f8 <|
  consChunk 288 0x7ffffffffffffffe000a0e377ffffffffffffffd519d1eb2800000000000000cfd10ce6c <|
  consChunk 288 0x8000000000000002bbaaadb27ffffffffffffff7fc528c2e800000000000000c980f0d25 <|
  consChunk 288 0x8000000000000008e5f018808000000000000003e444212a7ffffffffffffffc1041b766 <|
  consChunk 288 0x8000000000000005ac3ec6307fffffffffffffff5a0fbc6980000000000000066d2f27d7 <|
  consChunk 288 0x8000000000000004cf82134380000000000000042274a2287ffffffffffffffcc023269e <|
  consChunk 288 0x8000000000000000182b295280000000000000075f11c0b77ffffffffffffffb9fcf966a <|
  consChunk 288 0x8000000000d617650efb3b8780000000047e28e96a0e9b707ffffffffffffffd8de8e74f <|
  consChunk 288 0x80000000000d7f52e32649fd8000000000c87a639cf66ba780000000008e9de30e3ac308 <|
  consChunk 288 0x800000000003e8e90513cb538000000000487f2cd9493c8e80000000004d28149734ce27 <|
  consChunk 288 0x80000000001a384fa5d55a118000000000346998fc1592a2800000000004a2b2b53f86c9 <|
  consChunk 288 0x80000000000b505e247e7322800000000006d0faeece75ea8000000000035843f5b166a6 <|
  consChunk 288 0x8000000000042569d656e64980000000000f4bc46d373a2d800000000020a3a386855271 <|
  consChunk 288 0x80000000000889616df4d4e980000000000bdce3363a45ec80000000000d5c253a36cbd3 <|
  consChunk 288 0x8000000000128743abdbe1b480000000000b261044b3ee8480000000000b48643b069873 <|
  consChunk 288 0x8000000000000000590ade268000000000038950a6fd235b800000000007e18fcdd062b9 <|
  0x800000000000811d5bbbce4e8000000000007fcad89d7c278000000000000000035a5831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `414` pass. -/
theorem node0414_first : firstCheck 414 node0414 = true := by
  cega

/-- The fields `13` to `24` of the node `414` pass. -/
theorem node0414_second : fieldsCheck 13 12 414 node0414 = true := by
  cega

/-- The stored value of the node `415`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0415 : ℕ :=
  consChunk 288 0x8000000000000014ac43957a7fffffffffffffecf1cb370c8000000000000033e007ba5e <|
  consChunk 288 0x7ffffffffffffff151fd3f687ffffffffffffffc18ef6aa07fffffffffffffe8489ce0fb <|
  consChunk 288 0x7ffffffffffffffdac41dd5d7ffffffffffffffd52e98fa3800000000000000d2b94ffea <|
  consChunk 288 0x8000000000000002a118b3837ffffffffffffff7fb9e0a67800000000000000cfa8b1108 <|
  consChunk 288 0x800000000000000920f0c7f98000000000000003e33b46047ffffffffffffffbb531f8f5 <|
  consChunk 288 0x8000000000000005895d9b7e7fffffffffffffff7494d250800000000000000698b1051d <|
  consChunk 288 0x8000000000000005141901d98000000000000004796ec2a57ffffffffffffffcc8da6231 <|
  consChunk 288 0x8000000000000000419f75d280000000000000076c8017097ffffffffffffffb93aae659 <|
  consChunk 288 0x8000000000d348ea007daa3980000000047e3fc39c18a8b47ffffffffffffffdc85b00ba <|
  consChunk 288 0x80000000000ca90792006f9e8000000000c75aff24897ed18000000000914760588504ea <|
  consChunk 288 0x800000000003bfe29ad11fab8000000000473e31ef7a7cd080000000004ef3711989b00a <|
  consChunk 288 0x80000000001937add235b3738000000000355ae256253f92800000000004d95a61fa25b6 <|
  consChunk 288 0x80000000000b3cbe473a41fe800000000007751abb19e3ae8000000000030e806eb50ed4 <|
  consChunk 288 0x80000000000420331541f01f80000000000f4583493e94a48000000000210555b1993fb1 <|
  consChunk 288 0x80000000000942bb44b9807f80000000000bc3685a8a099b80000000000c61ef6c209152 <|
  consChunk 288 0x8000000000120556b7fed1ba80000000000b1c65ff45423f80000000000ba474e743b7df <|
  consChunk 288 0x80000000000000005a69e82b80000000000323f7841dddfb800000000007fb0575a767a4 <|
  0x800000000000814e558f19e58000000000007ff62c9fe27d80000000000000000365723a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `415` pass. -/
theorem node0415_first : firstCheck 415 node0415 = true := by
  cega

/-- The fields `13` to `24` of the node `415` pass. -/
theorem node0415_second : fieldsCheck 13 12 415 node0415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
