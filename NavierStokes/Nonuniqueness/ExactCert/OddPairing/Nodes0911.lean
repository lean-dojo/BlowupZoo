/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0899
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7288` to `7295` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7288` to `7295`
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

* `node7288` to `node7295`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7288_first`, `_second` to `node7295_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7288`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7288 : ℕ :=
  consChunk 288 0x7fffffffffffcb5ef33746837fffffffffff6f2cd8a511b380000000000077cbae7214b7 <|
  consChunk 288 0x7fffffffffffe40a0f6b91ad8000000000002c68336c7ae38000000000001eed389fcf31 <|
  consChunk 288 0x800000000000164781c5e1747ffffffffffff52fff3adc4e8000000000000cbaff620faa <|
  consChunk 288 0x7ffffffffffffccda5008c5680000000000005f21c85b7cb7ffffffffffff3810c7a8940 <|
  consChunk 288 0x80000000000005baa7a2de25800000000000046f2f95bad17ffffffffffff3de1f2cfda6 <|
  consChunk 288 0x7fffffffffffff2de85f7b637ffffffffffffa443673e9777ffffffffffffe52a8821507 <|
  consChunk 288 0x7ffffffffffffe485c59a3237ffffffffffff9e5287b598380000000000002e92cc89ece <|
  consChunk 288 0x800000000000031f245b2d57800000000000032948bedc4e80000000000003d74eb238a6 <|
  consChunk 288 0x80000005f88f14d4988ab0e680000003c17a846610adfb2d7ffffffffffffdfcfcbd21ad <|
  consChunk 288 0x80000000c06a16511051625f80000000cc0dc30bf6e5706480000001e28c3ee7a4c930ef <|
  consChunk 288 0x8000000009364e99e62609c38000000033b8b599cd5379d9800000005f7455efce537b3a <|
  consChunk 288 0x800000000b2527485454eb8180000000138e454e726bbc35800000002e986359928372d1 <|
  consChunk 288 0x80000000038b83f478a968578000000009a293913f44c2c58000000003dce4746841266a <|
  consChunk 288 0x800000000465cd6b3bf842a080000000004db16676f29743800000000489fd3754b421b5 <|
  consChunk 288 0x8000000002e1f5f51a93307680000000019bd929d81d1a7b8000000000d1d19727f16369 <|
  consChunk 288 0x80000000005588327d7fa233800000000220c7acb403ebc980000000005788ab1fca5565 <|
  consChunk 288 0x800000000000010610a28997800000000027f4630051c25c80000000010d9dd4ba2cf240 <|
  0x800000000011f1b39b0fad3b800000000012068e31471c588000000000000000a987fe23

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7288` pass. -/
theorem node7288_first : firstCheck 7288 node7288 = true := by
  cega

/-- The fields `13` to `24` of the node `7288` pass. -/
theorem node7288_second : fieldsCheck 13 12 7288 node7288 = true := by
  cega

/-- The stored value of the node `7289`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7289 : ℕ :=
  consChunk 288 0x7fffffffffffcd38580991537fffffffffff73e7be31252880000000000074881ebcf6e3 <|
  consChunk 288 0x7fffffffffffe4d59e850c148000000000002acb6e2efcc18000000000001da69fcd7af9 <|
  consChunk 288 0x80000000000015768504d0037ffffffffffff5a12bb8c3f68000000000000c1aebda76eb <|
  consChunk 288 0x7ffffffffffffd0e679aac61800000000000059ba0a629cf7ffffffffffff3c425760358 <|
  consChunk 288 0x80000000000005a636ccd03b80000000000004437e9635787ffffffffffff445c7ace609 <|
  consChunk 288 0x7fffffffffffff1229cf906a7ffffffffffffa7c0fc7a9d87ffffffffffffe73ccd9b04d <|
  consChunk 288 0x7ffffffffffffe37e8820d687ffffffffffffa2a087824e080000000000002da03dfd6a2 <|
  consChunk 288 0x80000000000002fbce911f4280000000000002ffa57468b480000000000003c5fb1bf2b9 <|
  consChunk 288 0x80000005f0da39d3ffda18ff80000003be288ba9cda3b19e7ffffffffffffde968c1e779 <|
  consChunk 288 0x80000000bfd13b1d303267b780000000cc05fc6a40fa89a880000001e35a100d156d064a <|
  consChunk 288 0x8000000009265187b28c6a51800000003396d0790d8a1456800000005fbb171f29da6336 <|
  consChunk 288 0x800000000b0fdccdbf652c5e8000000013a7df4bb031495b800000002e86792ad38a3eb3 <|
  consChunk 288 0x80000000038a78a39bcd814c8000000009a42a6775108c0a8000000003d7b2948782076a <|
  consChunk 288 0x800000000460e8ceb39c790d80000000004ce98bce7fa444800000000492cb43a009fc74 <|
  consChunk 288 0x8000000002e14f4407367dfb80000000019c3deca2f4d6638000000000ce6c54b2494548 <|
  consChunk 288 0x80000000005462d8f31390b28000000002249681b6aacd5e8000000000561cb4ea3148bc <|
  consChunk 288 0x80000000000000ff07b248ad8000000000283b14c487f25180000000010a19445c7d1e86 <|
  0x800000000011e8a8d0da6f7b800000000011fdee930dccff8000000000000000a67c5b57

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7289` pass. -/
theorem node7289_first : firstCheck 7289 node7289 = true := by
  cega

/-- The fields `13` to `24` of the node `7289` pass. -/
theorem node7289_second : fieldsCheck 13 12 7289 node7289 = true := by
  cega

/-- The stored value of the node `7290`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7290 : ℕ :=
  consChunk 288 0x7fffffffffffcf0282b15e4b7fffffffffff787d72bea76b800000000000715eddfdfb97 <|
  consChunk 288 0x7fffffffffffe59baee03cc8800000000000293ba6352f5d8000000000001c6b83e149e9 <|
  consChunk 288 0x80000000000014ab40f0aa957ffffffffffff60ec7b771418000000000000b81eb8b7a5e <|
  consChunk 288 0x7ffffffffffffd4c8d7c3dca8000000000000549e18389397ffffffffffff405cc5cc6ce <|
  consChunk 288 0x8000000000000591dc5e345d8000000000000419685d8f707ffffffffffff4abc74b70be <|
  consChunk 288 0x7ffffffffffffef90af78e6c7ffffffffffffab13191aa6c7ffffffffffffe943c5b3e73 <|
  consChunk 288 0x7ffffffffffffe2973613d827ffffffffffffa6dfa713b5680000000000002cb55d31d7c <|
  consChunk 288 0x80000000000002da8ff9a5bb80000000000002d62ada154c80000000000003b4ea73b257 <|
  consChunk 288 0x80000005e907eab4d3a1754180000003bad372ce67d1fb307ffffffffffffdd7c7ba8e67 <|
  consChunk 288 0x80000000bf32576c4c00eebb80000000cbf8db9f6ae6ebdd80000001e41917bc5e75d49f <|
  consChunk 288 0x800000000916406f6cc084a68000000033742d875c2ea7e6800000005fff591245345bad <|
  consChunk 288 0x800000000afaca771811fbe38000000013c173925292a464800000002e7213255679f383 <|
  consChunk 288 0x80000000038954b5f7f1b8298000000009a4d2d1e2ff4f488000000003d24d91dcc0f989 <|
  consChunk 288 0x80000000045c27accf497e9680000000004c18c16735f3e680000000049bba8e44288923 <|
  consChunk 288 0x8000000002e02bb1317c33ed80000000019c9fe0e9a3a9318000000000cb1553ceb6490b <|
  consChunk 288 0x8000000000532a08b1bf54828000000002287ea300313b92800000000054b25174e19fd2 <|
  consChunk 288 0x80000000000000f8326f7f3280000000002887d7003809fd800000000106afd24fcd5716 <|
  0x800000000011dee135b4852b800000000011f48be4a48a0a8000000000000000a37946bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7290` pass. -/
theorem node7290_first : firstCheck 7290 node7290 = true := by
  cega

/-- The fields `13` to `24` of the node `7290` pass. -/
theorem node7290_second : fieldsCheck 13 12 7290 node7290 = true := by
  cega

/-- The stored value of the node `7291`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7291 : ℕ :=
  consChunk 288 0x7fffffffffffd0bd8bc2e1d67fffffffffff7cee73d43c128000000000006e4f697999a8 <|
  consChunk 288 0x7fffffffffffe65c3ddba8e280000000000027b8b67241db8000000000001b3bc2e51b3b <|
  consChunk 288 0x80000000000013e5b5f9a0677ffffffffffff678d9fbd1fe8000000000000aefd718aa5b <|
  consChunk 288 0x7ffffffffffffd881a17980380000000000004fcbb24015b7ffffffffffff446003b243d <|
  consChunk 288 0x800000000000057d9498cf2a80000000000003f0e7a82ec07ffffffffffff510079c275f <|
  consChunk 288 0x7ffffffffffffee278672ad57ffffffffffffae3b1977a907ffffffffffffeb3eedbc4e5 <|
  consChunk 288 0x7ffffffffffffe1cebb94dab7ffffffffffffab0e299459780000000000002bd21cd0762 <|
  consChunk 288 0x80000000000002bb5f5b874580000000000002acf2fb46a480000000000003a40f6939b7 <|
  consChunk 288 0x80000005e119eac5fa83252180000003b77c0aff2343fd6b7ffffffffffffdc812fdedda <|
  consChunk 288 0x80000000be8d9d2f31b9477680000000cbe673f5d759d80a80000001e4c9570203cb1428 <|
  consChunk 288 0x8000000009061db36894aa05800000003350d609c5e1785b80000000604112df1f4cad8b <|
  consChunk 288 0x800000000ae5f32d2a954d2b8000000013dafbf6387953aa800000002e5b3cb2464d60a2 <|
  consChunk 288 0x800000000388190171d6feec8000000009a48e132aee03c18000000003ccb7e472dd0f49 <|
  consChunk 288 0x8000000004578b13309fd67d80000000004b3fe0f508356f8000000004a4c78b440752b7 <|
  consChunk 288 0x8000000002de8d122c255dc280000000019cff03a02778f58000000000c7cccfbb13f28e <|
  consChunk 288 0x800000000051df55bd8732b980000000022c7de028fba003800000000053493e1cf920cb <|
  consChunk 288 0x80000000000000f18f6303b9800000000028d98845f69d048000000001036369c5339512 <|
  0x800000000011d464620900c6800000000011ea6df27e99da8000000000000000a07ee09f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7291` pass. -/
theorem node7291_first : firstCheck 7291 node7291 = true := by
  cega

/-- The fields `13` to `24` of the node `7291` pass. -/
theorem node7291_second : fieldsCheck 13 12 7291 node7291 = true := by
  cega

/-- The stored value of the node `7292`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7292 : ℕ :=
  consChunk 288 0x7fffffffffffd2699693a21c7fffffffffff813b4d3ef2068000000000006b5936fd6387 <|
  consChunk 288 0x7fffffffffffe7174ecbc8c5800000000000264272c799f48000000000001a1733bc1882 <|
  consChunk 288 0x8000000000001325df77fc207ffffffffffff6df6b8b3b778000000000000a648398ce4a <|
  consChunk 288 0x7ffffffffffffdc1134106ea80000000000004b407b6fd0e7ffffffffffff484c2be9ee4 <|
  consChunk 288 0x80000000000005695b49811980000000000003c9f68e7c517ffffffffffff572758c00d6 <|
  consChunk 288 0x7ffffffffffffece5d0ffee87ffffffffffffb13a68d100e7ffffffffffffed2dc932f46 <|
  consChunk 288 0x7ffffffffffffe124027bf207ffffffffffffaf2a7da43a980000000000002af66a7b0e9 <|
  consChunk 288 0x800000000000029e31bd19c2800000000000028416d4827d80000000000003935d8a5e11 <|
  consChunk 288 0x80000005d911e09f1ce95d1d80000003b42312f35d588cbf7ffffffffffffdba42246baa <|
  consChunk 288 0x80000000bde3393b26ba19f180000000cbced5c4881ef7eb80000001e56ace3000cfeb33 <|
  consChunk 288 0x8000000008f5eb411d951ba380000000332cd203e67c5a228000000060803a2dc0aa1802 <|
  consChunk 288 0x800000000ad1595b61d826168000000013f47178a4584282800000002e41ffe034c70e96 <|
  consChunk 288 0x800000000386c65e7c6f94d78000000009a35d43cbd3db2e8000000003c6f3e58c52eb7f <|
  consChunk 288 0x80000000045313d1d7903e5680000000004a5fce00f0184f8000000004adee4f5c1a88c1 <|
  consChunk 288 0x8000000002dc75666ddafe8880000000019d5b525745b49b8000000000c492f676de80ec <|
  consChunk 288 0x800000000050847165064ae480000000023091d2b06aad67800000000051e12f088a29ef <|
  consChunk 288 0x80000000000000eb1d1ea4518000000000292eff05741b1580000000010035c8742c5526 <|
  0x800000000011c939ba55e1b4800000000011df9c53d4f9fc80000000000000009d8d55a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7292` pass. -/
theorem node7292_first : firstCheck 7292 node7292 = true := by
  cega

/-- The fields `13` to `24` of the node `7292` pass. -/
theorem node7292_second : fieldsCheck 13 12 7292 node7292 = true := by
  cega

/-- The stored value of the node `7293`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7293 : ℕ :=
  consChunk 288 0x7fffffffffffd406d02a821c7fffffffffff8564977b54d1800000000000687bb5e93b97 <|
  consChunk 288 0x7fffffffffffe7ccea682bd380000000000024d8a8c63c9b80000000000018fda6ea09c6 <|
  consChunk 288 0x800000000000126bb425147b7ffffffffffff7428774936080000000000009dfc3107e76 <|
  consChunk 288 0x7ffffffffffffdf780f58ebc800000000000046f9fe507767ffffffffffff4c217ecd929 <|
  consChunk 288 0x80000000000005552be2d98d80000000000003a48e95c7237ffffffffffff5d3012828f8 <|
  consChunk 288 0x7ffffffffffffebca27d04587ffffffffffffb4127e763707ffffffffffffef0fe246285 <|
  consChunk 288 0x7ffffffffffffe095f307ffa7ffffffffffffb3333ba3f3580000000000002a222f4ffad <|
  consChunk 288 0x8000000000000282fa907bab800000000000025bae442e8a8000000000000382c9498b4c <|
  consChunk 288 0x80000005d0f15e39bfbd366780000003b0c93d42c23032a77ffffffffffffdae4b2e0027 <|
  consChunk 288 0x80000000bd33555083fd5cd980000000cbb210caba3c382380000001e5fd80afda394105 <|
  consChunk 288 0x8000000008e5aab605112b078000000033082916262d235f8000000060bcc47cd4e42bc1 <|
  consChunk 288 0x800000000abcff398885f6c480000000140dcca580912f51800000002e266618023db123 <|
  consChunk 288 0x8000000003855da99fa5f75e8000000009a14181932502658000000003c103e3ea73decb <|
  consChunk 288 0x80000000044ec28e753ad946800000000049797226e578ca8000000004b72aa9e4cc800f <|
  consChunk 288 0x8000000002d9e6e530a9577d80000000019db4cd5a85b3988000000000c167f3babdafac <|
  consChunk 288 0x80000000004f1b2421c86388800000000234b7e700e43a9f80000000005079ce4992e649 <|
  consChunk 288 0x80000000000000e4da3d10f8800000000029870d6c5cbb288000000000fd2883b7541732 <|
  0x800000000011bd6871c4ab96800000000011d41e6d447b0180000000000000009aa4b0e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7293` pass. -/
theorem node7293_first : firstCheck 7293 node7293 = true := by
  cega

/-- The fields `13` to `24` of the node `7293` pass. -/
theorem node7293_second : fieldsCheck 13 12 7293 node7293 = true := by
  cega

/-- The stored value of the node `7294`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7294 : ℕ :=
  consChunk 288 0x7fffffffffffd5956da36a977fffffffffff896af59b27ab80000000000065b650bff448 <|
  consChunk 288 0x7fffffffffffe87d1dc72894800000000000237b20e5f61480000000000017eee7d93eaa <|
  consChunk 288 0x80000000000011b726f2a4297ffffffffffff7a23a75e2a0800000000000096165509b9f <|
  consChunk 288 0x7ffffffffffffe2b6cf662d0800000000000042f5b611ac67ffffffffffff4fe0585882a <|
  consChunk 288 0x800000000000054101c91d398000000000000380a8be80467ffffffffffff6319d297dc0 <|
  consChunk 288 0x7ffffffffffffead312eb4f77ffffffffffffb6c4d9558657fffffffffffff0e4cbc3b4f <|
  consChunk 288 0x7ffffffffffffe02373399f97ffffffffffffb72721c00688000000000000295550532f3 <|
  consChunk 288 0x8000000000000269abe879708000000000000233cfe89180800000000000037248154ec0 <|
  consChunk 288 0x80000005c8b9eba46effa67680000003ad6f384e21b90cb87ffffffffffffda422b852f1 <|
  consChunk 288 0x80000000bc7e1ac77224710b80000000cb9036e9b1fce44880000001e681799ccfc468ff <|
  consChunk 288 0x8000000008d55d90e8d6e0088000000032e2e36ebd8087738000000060f6a8c0e40ba00f <|
  consChunk 288 0x800000000aa8e7175281a76c8000000014270611c92433f7800000002e0879100b881e19 <|
  consChunk 288 0x800000000383dfc5460d573880000000099e3c3603950a848000000003baea3a2ebe27fd <|
  consChunk 288 0x80000000044a97db964c204f8000000000488db7f2b0a1838000000004c07847f81f6f03 <|
  consChunk 288 0x8000000002d6e410ef9e015080000000019e0b7a2d4d114a8000000000be4bf7fe622b5e <|
  consChunk 288 0x80000000004da544f958b0e9800000000238ed68532c2caa80000000004f12bd932488fb <|
  consChunk 288 0x80000000000000dec561c3f0800000000029e083580903298000000000fa3d0eb1305cbe <|
  0x800000000011b0f78ba2390a800000000011c7fb724b20af800000000000000097c52145

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7294` pass. -/
theorem node7294_first : firstCheck 7294 node7294 = true := by
  cega

/-- The fields `13` to `24` of the node `7294` pass. -/
theorem node7294_second : fieldsCheck 13 12 7294 node7294 = true := by
  cega

/-- The stored value of the node `7295`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7295 : ℕ :=
  consChunk 288 0x7fffffffffffd715aa3f502a7fffffffffff8d4f12e0f38d80000000000063086f0864c9 <|
  consChunk 288 0x7fffffffffffe927f914acca8000000000002229a002fedb80000000000016eabe6c41ab <|
  consChunk 288 0x8000000000001108281b67887ffffffffffff7fe928c04f880000000000008e939110d6c <|
  consChunk 288 0x7ffffffffffffe5ce249c7a780000000000003f311a1255f7ffffffffffff53892301809 <|
  consChunk 288 0x800000000000052cd8bca24f800000000000035e3d908ae57ffffffffffff68e3e5b5258 <|
  consChunk 288 0x7ffffffffffffe9ff10d46b27ffffffffffffb952fa989087fffffffffffff2ac23ea92a <|
  consChunk 288 0x7ffffffffffffdfcb65558327ffffffffffffbb050e901768000000000000288faec406f <|
  consChunk 288 0x800000000000025236b27851800000000000020c90f2ab628000000000000361d079d257 <|
  consChunk 288 0x80000005c06d11e4ecff920880000003aa15b5fb7c37d1977ffffffffffffd9bbc3e64b9 <|
  consChunk 288 0x80000000bbc3b5430bf204d080000000cb695e98fa7147b680000001e6f6d00668583c74 <|
  consChunk 288 0x8000000008c50564265e3db78000000032bd0a95efd0007880000000612de0fbf3ec726e <|
  consChunk 288 0x800000000a951398bf18249480000000144016de92fb5936800000002de843c30d02a960 <|
  consChunk 288 0x8000000003824d9b514d5ae380000000099a4f621e136d9a8000000003b4a961866ab338 <|
  consChunk 288 0x800000000446944e949502268000000000479d857ee755058000000004c9d2d986e6fab9 <|
  consChunk 288 0x8000000002d36fcaa7d4866680000000019e5f65c5d4805d8000000000bb3f3a4200333d <|
  consChunk 288 0x80000000004c24afd168183b80000000023d2f8d150b1aa380000000004dab9a88822b2b <|
  consChunk 288 0x80000000000000d8dd38e80e80000000002a3a2e6d9961e78000000000f774c03a9d7916 <|
  0x800000000011a3eddb9a36f0800000000011bb3a6589316f80000000000000009507a664

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7295` pass. -/
theorem node7295_first : firstCheck 7295 node7295 = true := by
  cega

/-- The fields `13` to `24` of the node `7295` pass. -/
theorem node7295_second : fieldsCheck 13 12 7295 node7295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
