/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0911
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7384` to `7391` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7384` to `7391`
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

* `node7384` to `node7391`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7384_first`, `_second` to `node7391_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7384`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7384 : ℕ :=
  consChunk 288 0x7ffffffffffff3fa6ee8137b7fffffffffffeb52639ff31f800000000000191522b87669 <|
  consChunk 288 0x7ffffffffffff9c60553790e80000000000005640abe4223800000000000060fe938a991 <|
  consChunk 288 0x800000000000020b704651b57ffffffffffffee15900e4d180000000000003cb02365433 <|
  consChunk 288 0x7fffffffffffff5026ac0f4b80000000000002688afca50c7ffffffffffffd50fd618f64 <|
  consChunk 288 0x80000000000000aeba7a1df2800000000000011f05909d767fffffffffffff2521ee9ed2 <|
  consChunk 288 0x80000000000000e50cba0a597ffffffffffffedcca18108c800000000000004189e9ebcf <|
  consChunk 288 0x800000000000004dcd5407767fffffffffffff3c59cade2d800000000000012d07d02721 <|
  consChunk 288 0x80000000000000a5014320177ffffffffffffff9d09be853800000000000001144e3a863 <|
  consChunk 288 0x8000000379075c7140bf777e8000000351980b2823033e7a8000000000000025f6ac4dcd <|
  consChunk 288 0x80000000751d6aaae27a325680000000b00b843de5aa20d880000001c2f258a9c05dc813 <|
  consChunk 288 0x8000000004f9b846b5c745c9800000002d8d6fdaacfe88eb800000005ea01d2d53c46616 <|
  consChunk 288 0x800000000a4d5ccdd6227dac800000001548ecf4f395b28c800000001ab34ca36fdaaee4 <|
  consChunk 288 0x80000000032090b96d4207a48000000004ae5a02f49aa6798000000002789e8b6fe5c45d <|
  consChunk 288 0x800000000439ed8e5d23418980000000001e7340f7564f668000000004368344130afe2e <|
  consChunk 288 0x80000000015d5b16f44ca1fd8000000001bfb00356d0e8978000000000dcb60bc4c65f31 <|
  consChunk 288 0x80000000000e492a43b3fdf18000000001881fe43654421b800000000032748b0eb800b2 <|
  consChunk 288 0x800000000000001a3a384caa80000000000cde175343d3a080000000014be8d10fcc6bf6 <|
  0x80000000000a737cd4d94f7180000000000a83b1dc784e9980000000000000002bb5bbe3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7384` pass. -/
theorem node7384_first : firstCheck 7384 node7384 = true := by
  cega

/-- The fields `13` to `24` of the node `7384` pass. -/
theorem node7384_second : fieldsCheck 13 12 7384 node7384 = true := by
  cega

/-- The stored value of the node `7385`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7385 : ℕ :=
  consChunk 288 0x7ffffffffffff3fa782f92a87fffffffffffeb749097c9c580000000000018dd0f4f8e99 <|
  consChunk 288 0x7ffffffffffff9cd670f14258000000000000560b1d104f68000000000000616a02c476b <|
  consChunk 288 0x800000000000020d706fc8a37ffffffffffffedf9e3d794a80000000000003cf4ce5343d <|
  consChunk 288 0x7fffffffffffff4bb2a7f1f480000000000002680679c6257ffffffffffffd57f9828e82 <|
  consChunk 288 0x80000000000000acc5c11e90800000000000011ed7a5127b7fffffffffffff21813e7498 <|
  consChunk 288 0x80000000000000e39a2099627ffffffffffffee0c47c5597800000000000003dad233884 <|
  consChunk 288 0x800000000000004d3a5661de7fffffffffffff37b99de701800000000000012b13428d3d <|
  consChunk 288 0x800000000000009f199a8bed7ffffffffffffffcfa4cec9c8000000000000014064fd0aa <|
  consChunk 288 0x8000000376bccae7d0e8e0168000000353a1d5d8cd9c6e078000000000000024f4d97a94 <|
  consChunk 288 0x8000000074bdabef591bcd2080000000b02401fbf29fffa480000001c32652c9911f369b <|
  consChunk 288 0x8000000004f85fecc1450224800000002daf18a12162d4a3800000005e93e8fe10f3b02e <|
  consChunk 288 0x800000000a5b55f7ef216933800000001534ccf5ba9736f3800000001a9d36a92b0b56be <|
  consChunk 288 0x800000000321d2fd332bfec98000000004ac702fd9402e3d80000000027c42d24ed01422 <|
  consChunk 288 0x800000000436974d36751f3b80000000001e0c5e9b43beed80000000042d2740eb48347c <|
  consChunk 288 0x800000000161a62f618d195c8000000001c0498a80539de98000000000def7a73b602d97 <|
  consChunk 288 0x80000000000e2290640b26d2800000000184abe2fc83d8c1800000000033223400597d4c <|
  consChunk 288 0x8000000000000019af128cc080000000000d13c6dc3de5e980000000014969f3722642bc <|
  0x80000000000a6420f41fa50a80000000000a742ce92edec380000000000000002b317f8c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7385` pass. -/
theorem node7385_first : firstCheck 7385 node7385 = true := by
  cega

/-- The fields `13` to `24` of the node `7385` pass. -/
theorem node7385_second : fieldsCheck 13 12 7385 node7385 = true := by
  cega

/-- The stored value of the node `7386`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7386 : ℕ :=
  consChunk 288 0x7ffffffffffff3faa59659187fffffffffffeb9624fc48c080000000000018a5a75320ac <|
  consChunk 288 0x7ffffffffffff9d4b84985f9800000000000055d74b996e2800000000000061d327bec52 <|
  consChunk 288 0x800000000000020f81a105007ffffffffffffedde7bc305d80000000000003d3691ac426 <|
  consChunk 288 0x7fffffffffffff4763bb3dfc80000000000002675c2de46a7ffffffffffffd5ed240752e <|
  consChunk 288 0x80000000000000aafc70a4db800000000000011ea270bfb47fffffffffffff1dda589d6c <|
  consChunk 288 0x80000000000000e2053e25407ffffffffffffee4b45cc0428000000000000039e40b7d5c <|
  consChunk 288 0x800000000000004c92a6cb637fffffffffffff33474d5ebe80000000000001291e5e86b8 <|
  consChunk 288 0x80000000000000994cb9b30f7ffffffffffffffffff40d718000000000000016e8467c09 <|
  consChunk 288 0x80000003748d13e0d25976128000000355bbb200ea2edd548000000000000023de2edacd <|
  consChunk 288 0x80000000746165314db7517a80000000b040adc1fe76cddf80000001c362a90b0541566e <|
  consChunk 288 0x8000000004f7444d2e75ddd0800000002dd1eccb6b8db88b800000005e8871d5de45cc5a <|
  consChunk 288 0x800000000a69504f74c54ca98000000015208057623af541800000001a887918c1fd30a5 <|
  consChunk 288 0x80000000032322fbf92bc24f8000000004aafa1d427924dc8000000002800faf14ad24ee <|
  consChunk 288 0x8000000004331498a08e5a6980000000001da777ef3c1ede800000000423fb46688a3355 <|
  consChunk 288 0x800000000166241182edf5078000000001c0e3efdb8527538000000000e11dfd2ab31032 <|
  consChunk 288 0x80000000000e0576698bd5408000000001816d69bac78b5f800000000033c54f1bed532d <|
  consChunk 288 0x8000000000000019271d29d280000000000d445340ac830b800000000146c5ca9f0b712d <|
  0x80000000000a54e0f701499380000000000a64c4076ef54480000000000000002aae59f7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7386` pass. -/
theorem node7386_first : firstCheck 7386 node7386 = true := by
  cega

/-- The fields `13` to `24` of the node `7386` pass. -/
theorem node7386_second : fieldsCheck 13 12 7386 node7386 = true := by
  cega

/-- The stored value of the node `7387`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7387 : ℕ :=
  consChunk 288 0x7ffffffffffff3fafb56d6ca7fffffffffffebb72bc9c48f800000000000186ee373737f <|
  consChunk 288 0x7ffffffffffff9dbfbc7bf7e800000000000055a4f35429a80000000000006239d1b95b2 <|
  consChunk 288 0x8000000000000211a0c9c3337ffffffffffffedc36abd18d80000000000003d755d67522 <|
  consChunk 288 0x7fffffffffffff433a2174ac80000000000002668c5501497ffffffffffffd65894b482f <|
  consChunk 288 0x80000000000000a95ccc5165800000000000011e65e8509f7fffffffffffff1a2fb87754 <|
  consChunk 288 0x80000000000000e04f856fa77ffffffffffffee89997f39e80000000000000362ec06d6f <|
  consChunk 288 0x800000000000004bd7eabb4b7fffffffffffff2f03a8090c8000000000000127292c2eaa <|
  consChunk 288 0x80000000000000939bcfd7758000000000000002e1dc5e7a8000000000000019e877f2c7 <|
  consChunk 288 0x800000037277ec8e134ed7a28000000357e55b0aac4247d78000000000000022b483259d <|
  consChunk 288 0x8000000074088c62c0380d4180000000b061818df7ced30e80000001c3a750c0eb8d7212 <|
  consChunk 288 0x8000000004f66496d7b36134800000002df5e51a4b7cae7d800000005e7db1993fa8fd50 <|
  consChunk 288 0x800000000a774665830bafeb80000000150c094f009c77ef800000001a7511ba0da7b037 <|
  consChunk 288 0x8000000003248083880a5e938000000004a9f6a6a7491c2480000000028403e3bf734e07 <|
  consChunk 288 0x80000000042f65dc3eb1a6cc80000000001d44ce9fda657f80000000041b01b381950a02 <|
  consChunk 288 0x80000000016ad308b0a705f08000000001c17f1a6870f35d8000000000e3274dc3e3546b <|
  consChunk 288 0x80000000000df1d6c1fc9de380000000017e654da15041ed8000000000345d8fb50df49e <|
  consChunk 288 0x8000000000000018a24328a780000000000d6f88b50eacc4800000000143fe215452ff2f <|
  0x80000000000a48646f2accea80000000000a557711ecc10480000000000000002a2c4bad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7387` pass. -/
theorem node7387_first : firstCheck 7387 node7387 = true := by
  cega

/-- The fields `13` to `24` of the node `7387` pass. -/
theorem node7387_second : fieldsCheck 13 12 7387 node7387 = true := by
  cega

/-- The stored value of the node `7388`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7388 : ℕ :=
  consChunk 288 0x7ffffffffffff3fb7d6c991a7fffffffffffebd7af78f48b8000000000001838bcaa2bbc <|
  consChunk 288 0x7ffffffffffff9e3342f8cf580000000000005573d36567f8000000000000629dd2a5d74 <|
  consChunk 288 0x8000000000000213cafd9ab07ffffffffffffeda8c2a56f980000000000003db122ae581 <|
  consChunk 288 0x7fffffffffffff3f360a3e858000000000000265973288a27ffffffffffffd6c20487587 <|
  consChunk 288 0x80000000000000a7e51d6ba9800000000000011e2203a2df7fffffffffffff1683be2702 <|
  consChunk 288 0x80000000000000de7a63e3ef7ffffffffffffeec740e649580000000000000328d582a3f <|
  consChunk 288 0x800000000000004b0bbb1bbe7fffffffffffff2aef62807a800000000000012533b3bcc7 <|
  consChunk 288 0x800000000000008e07f6e1008000000000000005a05ff21b800000000000001d049ebc1e <|
  consChunk 288 0x80000003707d152fbbb33645800000035a1e94f333e08fa08000000000000021799e253b <|
  consChunk 288 0x8000000073b31b29e69c40ad80000000b0867cd800e9342e80000001c3f44783615e1af2 <|
  consChunk 288 0x8000000004f5c03a8363573e800000002e1afc1492c97ce8800000005e73a4cbcdfbe0ba <|
  consChunk 288 0x800000000a85334de383a7ab8000000014f76affdd08360b800000001a62ffc7e1e7e583 <|
  consChunk 288 0x800000000325eb66293ee6378000000004a965043142fb7f8000000002881e4c713b6d92 <|
  consChunk 288 0x80000000042b8bc0b350171980000000001ce4a1e92b9de78000000004123d19b2e3b2f0 <|
  consChunk 288 0x80000000016fb158f340ea0b8000000001c21af4ffc9026e8000000000e511fa6c05dd4a <|
  consChunk 288 0x80000000000de79b1b3dc35b80000000017b946b0b808764800000000034eab3cd7761f2 <|
  consChunk 288 0x80000000000000182070279880000000000d9541d0e4ec4580000000014114e3c95bc6e2 <|
  0x80000000000a47bc9336437480000000000a4645e52fcbf0800000000000000029ab5519

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7388` pass. -/
theorem node7388_first : firstCheck 7388 node7388 = true := by
  cega

/-- The fields `13` to `24` of the node `7388` pass. -/
theorem node7388_second : fieldsCheck 13 12 7388 node7388 = true := by
  cega

/-- The stored value of the node `7389`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7389 : ℕ :=
  consChunk 288 0x7ffffffffffff3fc2f514e0d7fffffffffffebf7b9bee07880000000000018032c7b543c <|
  consChunk 288 0x7ffffffffffff9ea63d08e0880000000000005543b1cb97a800000000000062ff02f81c3 <|
  consChunk 288 0x8000000000000215fda1dad17ffffffffffffed8e933f9d980000000000003de9d6ecb54 <|
  consChunk 288 0x7fffffffffffff3b578478aa80000000000002647d3241ff7ffffffffffffd7298a915a9 <|
  consChunk 288 0x80000000000000a693cb8e5b800000000000011dd6bbfbe97fffffffffffff12d892466b <|
  consChunk 288 0x80000000000000dc875472667ffffffffffffef043953eda800000000000002effed88aa <|
  consChunk 288 0x800000000000004a2f99befd7fffffffffffff270b078e2380000000000001233dfc2786 <|
  consChunk 288 0x80000000000000889237b86f80000000000000083bdc3ff980000000000000203a88aae8 <|
  consChunk 288 0x800000036e9c6087ccd9de73800000035c67337e7345bf4880000000000000202f410736 <|
  consChunk 288 0x80000000736110929be3bfa180000000b0afa68fc54a480f80000001c449979c8a50b847 <|
  consChunk 288 0x8000000004f556fbb79f5910800000002e412ed89838e0f6800000005e6a4c37f0cb13ae <|
  consChunk 288 0x800000000a9312ec6397423b8000000014e2aa01fb4a5f46800000001a52445b04f2e794 <|
  consChunk 288 0x800000000327637e0f5fa86b8000000004a944dfca42c93480000000028c5def158b30af <|
  consChunk 288 0x800000000427874025c896aa80000000001c873121b2163d800000000409b050d12f79a8 <|
  consChunk 288 0x800000000174bd49f3936cb68000000001c2b7714730bc468000000000e6dc96591c399e <|
  consChunk 288 0x80000000000de69ce6bcf8b6800000000178fba98f8dcc218000000000356c825ce590b4 <|
  consChunk 288 0x8000000000000017a19059bf80000000000db5686965768a80000000013e0c230e6b76cd <|
  0x80000000000a470dd3c5f04080000000000a3f7c650bdd928000000000000000292b7685

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7389` pass. -/
theorem node7389_first : firstCheck 7389 node7389 = true := by
  cega

/-- The fields `13` to `24` of the node `7389` pass. -/
theorem node7389_second : fieldsCheck 13 12 7389 node7389 = true := by
  cega

/-- The stored value of the node `7390`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7390 : ℕ :=
  consChunk 288 0x7ffffffffffff3fd13cd86737fffffffffffec17535ffed880000000000017ce2d23565d <|
  consChunk 288 0x7ffffffffffff9f18c7d06af800000000000055145dde7ca8000000000000635d445e46d <|
  consChunk 288 0x8000000000000218368decbb7ffffffffffffed74e97203680000000000003e1f75fdc57 <|
  consChunk 288 0x7fffffffffffff379e6f58fc80000000000002633eff954c7ffffffffffffd78f38bdd6e <|
  consChunk 288 0x80000000000000a5676e4efb800000000000011d840ac2bc7fffffffffffff0f3011b4f2 <|
  consChunk 288 0x80000000000000da77ed02997ffffffffffffef407ed0ddc800000000000002b86a8e0b7 <|
  consChunk 288 0x800000000000004944e9eb9e7fffffffffffff2356ed2c578000000000000121480a35e1 <|
  consChunk 288 0x80000000000000833b8da238800000000000000ab4a9a3a78000000000000023881d53da <|
  consChunk 288 0x800000036cd5b7203a5d3910800000035ebf1defb2efd404800000000000001ed72c4ba8 <|
  consChunk 288 0x800000007312718e89325af380000000b0dd0d76b8f5247a80000001c4a7599fb9862d03 <|
  consChunk 288 0x8000000004f528ef20188dac800000002e687d5e4338693b800000005e61ada7afdf49d5 <|
  consChunk 288 0x800000000aa0e2190c49bd038000000014cdcc98f5fef1f4800000001a42e268a1fa9b21 <|
  consChunk 288 0x800000000328e8af4245360d8000000004a996504c28e9b9800000000290c200c7f3c4a7 <|
  consChunk 288 0x80000000042359ae661a8f1680000000001c2cbd910dfad48000000004015e75002db0c1 <|
  consChunk 288 0x800000000179f52ba9da2ac48000000001c3548927875b908000000000e885f1b3392e68 <|
  consChunk 288 0x80000000000deea604db2c858000000001769bfa211f0d00800000000035e2caaa2130c2 <|
  consChunk 288 0x80000000000000172590824d80000000000dcff62e33f56380000000013ae6150d199a6b <|
  0x80000000000a4657d58094e680000000000a3eea3a633339800000000000000028acb020

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7390` pass. -/
theorem node7390_first : firstCheck 7390 node7390 = true := by
  cega

/-- The fields `13` to `24` of the node `7390` pass. -/
theorem node7390_second : fieldsCheck 13 12 7390 node7390 = true := by
  cega

/-- The stored value of the node `7391`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7391 : ℕ :=
  consChunk 288 0x7ffffffffffff3fe2ce774417fffffffffffec368420dc3d8000000000001799b9a7dd27 <|
  consChunk 288 0x7ffffffffffff9f8af7acf0d800000000000054e5b13b2e9800000000000063b882cb0a7 <|
  consChunk 288 0x800000000000021a7417503d7ffffffffffffed5bcefce1f80000000000003e5203053df <|
  consChunk 288 0x7fffffffffffff340a74da998000000000000261dd8e3e9a7ffffffffffffd7f31b0fac4 <|
  consChunk 288 0x80000000000000a45ed4492a800000000000011d29e8f60f7fffffffffffff0b8bc5dd01 <|
  consChunk 288 0x80000000000000d84de3a87d7ffffffffffffef7c0be19ec800000000000002821c3aa3e <|
  consChunk 288 0x80000000000000484ced89d57fffffffffffff1fd330b29a800000000000011f51e03180 <|
  consChunk 288 0x800000000000007e04e7f895800000000000000d0b17825f8000000000000026eb60ad87 <|
  consChunk 288 0x800000036b2915a938638c628000000361264e6ff93f2c13800000000000001d73221239 <|
  consChunk 288 0x8000000072c748266fb71ee380000000b10ec6bf95fbb42480000001c50db2cbcb9a493e <|
  consChunk 288 0x8000000004f53666ca47802b800000002e90ea198612d89d800000005e59d384558f7c6e <|
  consChunk 288 0x800000000aae9e92f17d034f8000000014b8da8e66906cfb800000001a34de542e2f5c6e <|
  consChunk 288 0x80000000032a7ae7a4631c398000000004aa59bbcd8e285980000000029549df940bfd03 <|
  consChunk 288 0x80000000041f04b2aa84928880000000001bd58b1b7558e88000000003f94acf3a78f96e <|
  consChunk 288 0x80000000017f57537c7a53de8000000001c3f23e71274edd8000000000ea0d1cdb203ec2 <|
  consChunk 288 0x80000000000dff7194de2bf9800000000174764fe786a5cb8000000000364d64e5daf48e <|
  consChunk 288 0x8000000000000016ac5df00980000000000de4f4cd40ca99800000000137a510a26293db <|
  0x80000000000a459a7137959780000000000a3e4fd3d6229c8000000000000000282f01fb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7391` pass. -/
theorem node7391_first : firstCheck 7391 node7391 = true := by
  cega

/-- The fields `13` to `24` of the node `7391` pass. -/
theorem node7391_second : fieldsCheck 13 12 7391 node7391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
