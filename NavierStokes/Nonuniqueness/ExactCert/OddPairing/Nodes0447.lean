/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0435
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3576` to `3583` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3576` to `3583`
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

* `node3576` to `node3583`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3576_first`, `_second` to `node3583_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3576`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3576 : ℕ :=
  consChunk 288 0x800000000000060b31648778800000000000073ba5b3e5d27ffffffffffff8a7c5547589 <|
  consChunk 288 0x8000000000000267752a97b37ffffffffffffce675e254787ffffffffffffbb4bc471c0d <|
  consChunk 288 0x7ffffffffffffe565d0e982980000000000000a7f5e28e937ffffffffffffe1bcaff0512 <|
  consChunk 288 0x80000000000000723ea207fd7fffffffffffff1adff30523800000000000014baf96e2b9 <|
  consChunk 288 0x7fffffffffffff706523751e7fffffffffffff78bb3b962d800000000000009c2a934e42 <|
  consChunk 288 0x7fffffffffffffbfd79932e580000000000000867bc1a0e98000000000000017b7c5e7ce <|
  consChunk 288 0x7ffffffffffffff3688713bb800000000000006625c7f4437fffffffffffffafcffef985 <|
  consChunk 288 0x7fffffffffffffba561bf5d97ffffffffffffff079a064647fffffffffffff9ae2d781b6 <|
  consChunk 288 0x800000063fc814dd1e8db34f800000067dde761bd8987f6b80000000000000121c4ceae7 <|
  consChunk 288 0x800000011e146a0d15f7582d80000002265d05ad7d06965f8000000450a883707c7b18b8 <|
  consChunk 288 0x800000000c21ced3558801ca800000006a407de14e3d494480000000ab877f433e5471ad <|
  consChunk 288 0x8000000017868cb7a9f27fd380000000313e3934f22d8abe800000005119fa4c59998976 <|
  consChunk 288 0x8000000008dff7b058ee6eac800000000b2fb547322d483c8000000006585f31eec6f1ca <|
  consChunk 288 0x8000000008238be764724d7c80000000008995549ff571488000000009d0ff2d1e4b3612 <|
  consChunk 288 0x80000000047da17bd5260ffe8000000002b06d8beaf929d38000000001ecfe3ca1569569 <|
  consChunk 288 0x8000000000248dfdcb1900618000000004877fa22ab606b18000000000348ca13a56b417 <|
  consChunk 288 0x800000000000000087edeb6380000000003f3fee70f0987180000000027bc6d6618a11bf <|
  0x80000000000ca7554de06c6680000000000ca973a7ed3302800000000000000004963010

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3576` pass. -/
theorem node3576_first : firstCheck 3576 node3576 = true := by
  cega

/-- The fields `13` to `24` of the node `3576` pass. -/
theorem node3576_second : fieldsCheck 13 12 3576 node3576 = true := by
  cega

/-- The stored value of the node `3577`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3577 : ℕ :=
  consChunk 288 0x8000000000000601248e2f07800000000000072d79ee64c27ffffffffffff8b7029a0513 <|
  consChunk 288 0x80000000000002644fa5e7a87ffffffffffffce9d44e1e9c7ffffffffffffbba4aa475ff <|
  consChunk 288 0x7ffffffffffffe596ba1f52580000000000000a6b46e9cf57ffffffffffffe1f12198d84 <|
  consChunk 288 0x800000000000007215ba67a67fffffffffffff1ba75e94938000000000000149eab34c15 <|
  consChunk 288 0x7fffffffffffff7151f272257fffffffffffff797fc49a98800000000000009b8d7933b2 <|
  consChunk 288 0x7fffffffffffffc0b3c9b70b8000000000000085928763a7800000000000001810991fbe <|
  consChunk 288 0x7ffffffffffffff3cf63c29b80000000000000655bb727bd7fffffffffffffb053f5eac0 <|
  consChunk 288 0x7fffffffffffffba62b48e457ffffffffffffff1096b69227fffffffffffff9b5030034b <|
  consChunk 288 0x8000000640dc7039f0e387ca800000067e0dc6fa375bb3108000000000000011d4e73e47 <|
  consChunk 288 0x800000011f55300e4c5f07a1800000022863f23c067868718000000452e5ca913dc7342a <|
  consChunk 288 0x800000000c223ebe7e619237800000006a4d4667d3fbf2be80000000ac065b48f8de839b <|
  consChunk 288 0x8000000017ae2dba8beddaf280000000316da709b7377f7e800000005125151b75b83fe6 <|
  consChunk 288 0x8000000008e57257c10066d9800000000b3cbfeca575fae08000000006649a1ffa3a5e37 <|
  consChunk 288 0x800000000825a2ef067b777d80000000008be81d13cedfb98000000009d0d6da4a1cc37f <|
  consChunk 288 0x80000000047f19d36df1be328000000002b272b62de437608000000001e7c72b9f580d4a <|
  consChunk 288 0x800000000022eb9a3788abc180000000048ea0388a893d1e8000000000343a8519aa46a6 <|
  consChunk 288 0x800000000000000085a057e880000000003e265573d9487980000000027f8a666195a6e3 <|
  0x80000000000ca56d327a1c9880000000000ca783c971c3c180000000000000000488f257

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3577` pass. -/
theorem node3577_first : firstCheck 3577 node3577 = true := by
  cega

/-- The fields `13` to `24` of the node `3577` pass. -/
theorem node3577_second : fieldsCheck 13 12 3577 node3577 = true := by
  cega

/-- The stored value of the node `3578`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3578 : ℕ :=
  consChunk 288 0x80000000000005f70c995f88800000000000071f494418257ffffffffffff8c642c6ec8f <|
  consChunk 288 0x800000000000026127f85ef67ffffffffffffced3c87edf97ffffffffffffbbfe6a75d87 <|
  consChunk 288 0x7ffffffffffffe5c7cc31dce80000000000000a5739ffdf47ffffffffffffe2257c76b4a <|
  consChunk 288 0x8000000000000071ea981dc67fffffffffffff1c747e34cb80000000000001481e39d208 <|
  consChunk 288 0x7fffffffffffff723ac517007fffffffffffff7a467d4d6b800000000000009af1d22c70 <|
  consChunk 288 0x7fffffffffffffc18f7f44ab8000000000000084aae6c46d8000000000000018660f1919 <|
  consChunk 288 0x7ffffffffffffff432485ec880000000000000648d009ec87fffffffffffffb0d6e374ef <|
  consChunk 288 0x7fffffffffffffba705aa5057ffffffffffffff19792787d7fffffffffffff9bc30ef376 <|
  consChunk 288 0x8000000641e8930079d8c84f800000067e359abd599d617580000000000000118a49682e <|
  consChunk 288 0x8000000120967d68a8602692800000022a68e53b5d3495a180000004551ca45ed040e4f0 <|
  consChunk 288 0x800000000c22a35c1fd9f9cd800000006a5a2bc2cb7e3e0a80000000ac8633e2347434e9 <|
  consChunk 288 0x8000000017d5d77987d50e0180000000319c18e9c3cb63f380000000512efc7177dccf8c <|
  consChunk 288 0x8000000008eacf5dc912e31b800000000b4a405bdc409fdc800000000670fbd6d458e096 <|
  consChunk 288 0x800000000827bb227dadffee80000000008e400ec142e29b8000000009d105b6ebe2a355 <|
  consChunk 288 0x800000000480287531fda89e8000000002b4869f8a0650448000000001e278da7c35d32c <|
  consChunk 288 0x8000000000215823fce5a84b8000000004959fac19898326800000000033f108cbfbdb6c <|
  consChunk 288 0x8000000000000000835e863d80000000003cf8f77366f79a8000000002837180073c6dc2 <|
  0x80000000000ca37d2f320e4680000000000ca58c13d9d9b08000000000000000047bcc03

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3578` pass. -/
theorem node3578_first : firstCheck 3578 node3578 = true := by
  cega

/-- The fields `13` to `24` of the node `3578` pass. -/
theorem node3578_second : fieldsCheck 13 12 3578 node3578 = true := by
  cega

/-- The stored value of the node `3579`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3579 : ℕ :=
  consChunk 288 0x80000000000005ecea2a83528000000000000711145764447ffffffffffff8d5853b4171 <|
  consChunk 288 0x800000000000025dfe67d47e7ffffffffffffcf0ae2b504d7ffffffffffffbc58fc3ce79 <|
  consChunk 288 0x7ffffffffffffe5f9006f57c80000000000000a4339478727ffffffffffffe259bbdb3a6 <|
  consChunk 288 0x8000000000000071bd3ca7687fffffffffffff1d4732b07380000000000001464a85d0b9 <|
  consChunk 288 0x7fffffffffffff731f8f8b0c7fffffffffffff7b0f58fc67800000000000009a57909678 <|
  consChunk 288 0x7fffffffffffffc26a72071d8000000000000083c5071c218000000000000018b819845a <|
  consChunk 288 0x7ffffffffffffff4913fa8bf8000000000000063b9f8fbc17fffffffffffffb158c14df0 <|
  consChunk 288 0x7fffffffffffffba7f3f3b8f7ffffffffffffff223ef2d837fffffffffffff9c3b61fbec <|
  consChunk 288 0x8000000642ec32d1f150cb21800000067e55aa90e4d9b61a80000000000000113ca8cb97 <|
  consChunk 288 0x8000000121d8392645d3a638800000022c6bb3dbfd9787d880000004574cd077f727c7b7 <|
  consChunk 288 0x800000000c22fc2dab7cb62c800000006a6728abad6264ed80000000ad06fbed027965d6 <|
  consChunk 288 0x8000000017fd8176e16ff37f8000000031c983717a31b3c1800000005137ab28d3aa0511 <|
  consChunk 288 0x8000000008f00e730cc69d0b800000000b583459244406a280000000067d82461dbea196 <|
  consChunk 288 0x800000000829d6461e58908b8000000000909c971316c3818000000009d18c7441ac06a5 <|
  consChunk 288 0x800000000480ccab8cf4e1648000000002b6a999fa1a3f7d8000000001dd1547056e4eed <|
  consChunk 288 0x80000000001fd4a0077baa3880000000049c79c27a3f02d2800000000033afb9adc838ad <|
  consChunk 288 0x8000000000000000812840df80000000003bb905d146159c8000000002877b1bac288d1d <|
  0x80000000000ca1850036354280000000000ca38c4331ec898000000000000000046ebcf2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3579` pass. -/
theorem node3579_first : firstCheck 3579 node3579 = true := by
  cega

/-- The fields `13` to `24` of the node `3579` pass. -/
theorem node3579_second : fieldsCheck 13 12 3579 node3579 = true := by
  cega

/-- The stored value of the node `3580`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3580 : ℕ :=
  consChunk 288 0x80000000000005e2bda2a63d8000000000000702db844f5f7ffffffffffff8e4c99a4d1c <|
  consChunk 288 0x800000000000025ad30ae1f17ffffffffffffcf429078a427ffffffffffffbcb45a805b0 <|
  consChunk 288 0x7ffffffffffffe62a5279be480000000000000a2f45b654e7ffffffffffffe28ddda8318 <|
  consChunk 288 0x80000000000000718d9b45117fffffffffffff1e1f73d53b80000000000001446fd3fa91 <|
  consChunk 288 0x7fffffffffffff740059654f7fffffffffffff7bda4d22bd8000000000000099be928a19 <|
  consChunk 288 0x7fffffffffffffc34467a48b8000000000000082e1029753800000000000001906b0d709 <|
  consChunk 288 0x7ffffffffffffff4ec51d7c48000000000000062e2e934ae7fffffffffffffb1d98c333f <|
  consChunk 288 0x7fffffffffffffba8f97e1547ffffffffffffff2ae58cd917fffffffffffff9cb91cc0dc <|
  consChunk 288 0x8000000643e6f6c4cc219eb3800000067e6da1c2250685b38000000000000010ec3e9a80 <|
  consChunk 288 0x80000001231a44fc5220f169800000022e6c2b6fe5f5844f8000000459760272dcefd4ff <|
  consChunk 288 0x800000000c2348630ebfaf64800000006a74353a583877ee80000000ad88a26aa78e0f26 <|
  consChunk 288 0x8000000018252241429b6ee68000000031f5d9d678dcdf3780000000513f1a1c90f0ec1e <|
  consChunk 288 0x8000000008f52f4f6ddb85c1800000000b669913f5361e5680000000068a2b073f2a1e63 <|
  consChunk 288 0x80000000082bf5eba1488a89800000000092fd2896e128548000000009d26b4edb0d33bf <|
  consChunk 288 0x80000000048105ced13a2b8b8000000002b8dbf88c4166128000000001d79e542e580cba <|
  consChunk 288 0x80000000001e61fe3b79d8658000000004a32a2d8d3879628000000000337622743dceec <|
  consChunk 288 0x80000000000000007efd532d80000000003a67c918ef981c80000000028ba60b03fc3b71 <|
  0x80000000000c9f84543e656f80000000000ca1840610a93880000000000000000461c504

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3580` pass. -/
theorem node3580_first : firstCheck 3580 node3580 = true := by
  cega

/-- The fields `13` to `24` of the node `3580` pass. -/
theorem node3580_second : fieldsCheck 13 12 3580 node3580 = true := by
  cega

/-- The stored value of the node `3581`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3581 : ℕ :=
  consChunk 288 0x80000000000005d88713d3c980000000000006f49ed40ad37ffffffffffff8f40fd65783 <|
  consChunk 288 0x8000000000000257a5c1547c7ffffffffffffcf7ad2824d17ffffffffffffbd108465c13 <|
  consChunk 288 0x7ffffffffffffe65bc09e5c280000000000000a1b5f388857ffffffffffffe2c1e2b3946 <|
  consChunk 288 0x80000000000000715b96ed237fffffffffffff1efd53f10480000000000001428e3dcbc4 <|
  consChunk 288 0x7fffffffffffff74dd4021bf7fffffffffffff7ca7522d048000000000000099269f146c <|
  consChunk 288 0x7fffffffffffffc41d34b2308000000000000081fee447b0800000000000001951d4a93b <|
  consChunk 288 0x7ffffffffffffff543845b098000000000000062080cac927fffffffffffffb25944cd4f <|
  consChunk 288 0x7fffffffffffffbaa19fcfd67ffffffffffffff336a400f17fffffffffffff9d3c3a8835 <|
  consChunk 288 0x8000000644d88b675afc0a6c800000067e7d31acc86e495080000000000000109947f26c <|
  consChunk 288 0x80000001245c82e135df8d9980000002306a1a4ef3aa3145800000045b97f133d74f4b71 <|
  consChunk 288 0x800000000c2387375c933d36800000006a8149ddac24dff880000000ae0b1695effe1516 <|
  consChunk 288 0x80000000184cb06a4f4935888000000032210fad7fd8f4c680000000514542b5ae90b704 <|
  consChunk 288 0x8000000008fa31ad495af6e8800000000b756bae1ac4df7e800000000696f3a6c5b3f40a <|
  consChunk 288 0x80000000082e1ba3d27a81e180000000009561364bc8cedc8000000009d3a2760287a1b9 <|
  consChunk 288 0x800000000480d37e6df70d558000000002bb1e0d0e00a7948000000001d215f1d1ce186e <|
  consChunk 288 0x80000000001d01122dfc19418000000004a9acae9c8afe0780000000003343c7c98bc8b8 <|
  consChunk 288 0x80000000000000007cdd8966800000000039069941ce990c80000000028ff10284304498 <|
  0x80000000000c9d7ae1abcbe180000000000c9f7312b66f3d80000000000000000454e418

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3581` pass. -/
theorem node3581_first : firstCheck 3581 node3581 = true := by
  cega

/-- The fields `13` to `24` of the node `3581` pass. -/
theorem node3581_second : fieldsCheck 13 12 3581 node3581 = true := by
  cega

/-- The stored value of the node `3582`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3582 : ℕ :=
  consChunk 288 0x80000000000005ce46468bef80000000000006e65e02714d7ffffffffffff903582b59d6 <|
  consChunk 288 0x8000000000000254763881377ffffffffffffcfb3ad05e477ffffffffffffbd6d7d06223 <|
  consChunk 288 0x7ffffffffffffe68d4b9c2e080000000000000a0784c716e7ffffffffffffe2f5ce89c9d <|
  consChunk 288 0x80000000000000712703f3f17fffffffffffff1fe0fd45838000000000000140a5bcb866 <|
  consChunk 288 0x7fffffffffffff75b67530987fffffffffffff7d766392fe80000000000000988f687eb1 <|
  consChunk 288 0x7fffffffffffffc4f4bb50c080000000000000811ea929548000000000000019998acd03 <|
  consChunk 288 0x7ffffffffffffff596da90f28000000000000061299259fc7fffffffffffffb2d7efc2d0 <|
  consChunk 288 0x7fffffffffffffbab59776fe7ffffffffffffff3bca3a00f7fffffffffffff9dc4bd9d74 <|
  consChunk 288 0x8000000645c0b5ba6f7be46f800000067e842478c724bfc980000000000000104405166e <|
  consChunk 288 0x80000001259edaa129c94b40800000023265589ca472c8b1800000045db265b568d963d9 <|
  consChunk 288 0x800000000c23b84b96f252c6800000006a8e6243e78d565880000000ae8e4bf2b73df803 <|
  consChunk 288 0x800000001874237c89fa200580000000324b1aa9fdde2cc380000000514a216682c20f3b <|
  consChunk 288 0x8000000008ff1544dceadf39800000000b84a9c2f1c3ac148000000006a3d9ef0b355c53 <|
  consChunk 288 0x80000000083049301e976275800000000097c82d04690e0a8000000009d53271e1c443d5 <|
  consChunk 288 0x80000000048035d8118a09808000000002bd7025dfd861f68000000001cc7e412b40dc1a <|
  consChunk 288 0x80000000001bb28d7d1b35fa8000000004affd38d9c207478000000000331825e0f08f26 <|
  consChunk 288 0x80000000000000007ac8b09d80000000003796d672c75fdb8000000002945aa32f7888d4 <|
  0x80000000000c9b68750b8cd380000000000c9d59358ff2dc800000000000000004481a0e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3582` pass. -/
theorem node3582_first : firstCheck 3582 node3582 = true := by
  cega

/-- The fields `13` to `24` of the node `3582` pass. -/
theorem node3582_second : fieldsCheck 13 12 3582 node3582 = true := by
  cega

/-- The stored value of the node `3583`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3583 : ℕ :=
  consChunk 288 0x80000000000005c3facf10ec80000000000006d8189439f77ffffffffffff912a309cd1e <|
  consChunk 288 0x800000000000025143fa810e7ffffffffffffcfed26a890c7ffffffffffffbdcb4a4596b <|
  consChunk 288 0x7ffffffffffffe6bef5e6493800000000000009f3b4b11d27ffffffffffffe329a69c662 <|
  consChunk 288 0x8000000000000070efad097b7fffffffffffff20caaa086d800000000000013eb63458ef <|
  consChunk 288 0x7fffffffffffff768c380d617fffffffffffff7e477f41568000000000000097f89320bc <|
  consChunk 288 0x7fffffffffffffc5cae7452480000000000000804043e0878000000000000019dddd53eb <|
  consChunk 288 0x7ffffffffffffff5e6574672800000000000006047a0afaf7fffffffffffffb35594f6e9 <|
  consChunk 288 0x7fffffffffffffbacbc28c6c7ffffffffffffff4402a677b7fffffffffffff9e52ac98dd <|
  consChunk 288 0x80000006469f60ed5a0ce48d800000067e826a80c1c34fb8800000000000000fecb7ebf7 <|
  consChunk 288 0x8000000126e13e337ac347ae80000002345dcefb73dcff67800000045fc545f83622814a <|
  consChunk 288 0x800000000c23dbeb7929658e800000006a9b7f8dd0fad62a80000000af123d7003976a65 <|
  consChunk 288 0x80000000189b74b9de68debb800000003273f3f3c602682380000000514db786d62c0ab8 <|
  consChunk 288 0x800000000903d9c8e77196d6800000000b9451d0a04ed9f98000000006b0dc2378bf5a38 <|
  consChunk 288 0x80000000083280a8e3d9f15780000000009a316c78f305ce8000000009d71c71dfd0e66a <|
  consChunk 288 0x80000000047f2da04a0e49b58000000002bfd28c67f6dd138000000001c6d9ad9242afd6 <|
  consChunk 288 0x80000000001a76fcde16dd488000000004b6180c0f52f2c2800000000032f2afac15ab1d <|
  consChunk 288 0x800000000000000078be96bf80000000003619e384b641a2800000000298e18275889f36 <|
  0x80000000000c994cf9f6107180000000000c9b365a158b218000000000000000043b66c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3583` pass. -/
theorem node3583_first : firstCheck 3583 node3583 = true := by
  cega

/-- The fields `13` to `24` of the node `3583` pass. -/
theorem node3583_second : fieldsCheck 13 12 3583 node3583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
