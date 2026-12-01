/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0421
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3464` to `3471` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3464` to `3471`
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

* `node3464` to `node3471`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3464_first`, `_second` to `node3471_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3464`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3464 : ℕ :=
  consChunk 288 0x80000000000008b7cda28c8e8000000000000c93dab6e4617ffffffffffff2cc01110af4 <|
  consChunk 288 0x80000000000003b89fba0aa67ffffffffffffc5b6adba4d27ffffffffffffb1862be58bf <|
  consChunk 288 0x7ffffffffffffdfef57d889b80000000000001128b2ef91c7ffffffffffffcf602f473ae <|
  consChunk 288 0x80000000000000ac9f12a5347ffffffffffffec0fe4157ea800000000000014b997c3884 <|
  consChunk 288 0x7fffffffffffff355d247e617fffffffffffff5ab79d6aec800000000000012dab1ed0f1 <|
  consChunk 288 0x7fffffffffffffe7574323c080000000000000a1b55616ec8000000000000010b2072089 <|
  consChunk 288 0x7ffffffffffffff11815232080000000000000731c927b9c7fffffffffffff73ac0e3752 <|
  consChunk 288 0x7fffffffffffffa108e35bca8000000000000013b521700a7fffffffffffff666d9cd107 <|
  consChunk 288 0x80000004f3c2a0bbbdf44af48000000594dc59f347f00b748000000000000003a0d39573 <|
  consChunk 288 0x80000000a324f1adaaf29443800000012eca9f43d8f2588d80000002d02374c0fca3a984 <|
  consChunk 288 0x8000000008b4fe86e859efd2800000005331fc8dff5a09c8800000007dce8b393a62eddd <|
  consChunk 288 0x800000000e4edd5172fc569b8000000017bfeece089ff6e4800000002ff3dc14391db240 <|
  consChunk 288 0x8000000005652229a4812b85800000000a6db0ff60599d5d800000000482f6e450d38a79 <|
  consChunk 288 0x800000000414c02cc4f34b77800000000015c700c4741ab780000000074e6f52e993a2e0 <|
  consChunk 288 0x80000000023511a87a7868d080000000025a7178cb909c8b8000000000d3d85bda6b8cfc <|
  consChunk 288 0x8000000000213d457d7d3e938000000003d91856ebb537f780000000004bec15ac263fdf <|
  consChunk 288 0x80000000000000041220938a8000000000040b848010746280000000016b3cf1729f953d <|
  0x80000000000c95bc4ee0f44380000000000c9d89bec6851480000000000000000ec55628

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3464` pass. -/
theorem node3464_first : firstCheck 3464 node3464 = true := by
  cega

/-- The fields `13` to `24` of the node `3464` pass. -/
theorem node3464_second : fieldsCheck 13 12 3464 node3464 = true := by
  cega

/-- The stored value of the node `3465`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3465 : ℕ :=
  consChunk 288 0x80000000000008b686227a938000000000000c895d7cee6b7ffffffffffff2d72354a63b <|
  consChunk 288 0x80000000000003b5624213c17ffffffffffffc5b50d0f8e57ffffffffffffb1513ed9f19 <|
  consChunk 288 0x7ffffffffffffdfc7fe634f9800000000000011269ee12e87ffffffffffffcf6811e933c <|
  consChunk 288 0x80000000000000ab9b3fcfb87ffffffffffffec3350ddb3d800000000000014bd2c79122 <|
  consChunk 288 0x7fffffffffffff339147a81e7fffffffffffff5aaef8e27e800000000000012d2c8ef102 <|
  consChunk 288 0x7fffffffffffffe6bec0362180000000000000a2214a752a800000000000000fb2df8ed2 <|
  consChunk 288 0x7fffffffffffffefc3dc4aa080000000000000716effd7517fffffffffffff73dca5554d <|
  consChunk 288 0x7fffffffffffff9fff3dcc688000000000000013a93bdeab7fffffffffffff66e3c72a47 <|
  consChunk 288 0x80000004f85efaaa5265c2248000000598d0c545b8f50ead80000000000000024acb56b2 <|
  consChunk 288 0x80000000a412d7cf968e6e258000000130eb5ac50434712680000002d45726f390177e05 <|
  consChunk 288 0x8000000008c446ed4d52b8f98000000053a30795956c304d800000007e3f2a333dd4f173 <|
  consChunk 288 0x800000000e5307f53590204f8000000017e640a0c3f6bc16800000003059d9d7e289fba7 <|
  consChunk 288 0x80000000056cbabd4d4526e8800000000a7a4502ece15912800000000484ddad94947c8f <|
  consChunk 288 0x80000000041e3954d5b752cd800000000016029fd9dd5d7a800000000762a551fedec0c5 <|
  consChunk 288 0x800000000232434bb273e0b180000000025b4d30504c42948000000000d60926fa1f8ed4 <|
  consChunk 288 0x800000000021eb088ccb564b8000000003dbeade3fe1c48e80000000004cac753a9771cb <|
  consChunk 288 0x8000000000000003ff02747e8000000000040b6de0c41f2e8000000001725321412688bb <|
  0x80000000000c980f772a4c2380000000000c9fc8bec684ea80000000000000000e9d1a6c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3465` pass. -/
theorem node3465_first : firstCheck 3465 node3465 = true := by
  cega

/-- The fields `13` to `24` of the node `3465` pass. -/
theorem node3465_second : fieldsCheck 13 12 3465 node3465 = true := by
  cega

/-- The stored value of the node `3466`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3466 : ℕ :=
  consChunk 288 0x80000000000008b524c2c4578000000000000c7ede08e3bb7ffffffffffff2e24f0fdd56 <|
  consChunk 288 0x80000000000003b2255ea4757ffffffffffffc5b377bb3e07ffffffffffffb11dc81cb2f <|
  consChunk 288 0x7ffffffffffffdfa18bf6d6280000000000001124251d7417ffffffffffffcf71314c5f2 <|
  consChunk 288 0x80000000000000aa937c7fbe7ffffffffffffec564e061a6800000000000014c17364e2c <|
  consChunk 288 0x7fffffffffffff31d3c363627fffffffffffff5aa68e62bc800000000000012c9b7f923c <|
  consChunk 288 0x7fffffffffffffe617d04e4580000000000000a2926aef5f800000000000000eb66507e0 <|
  consChunk 288 0x7fffffffffffffee6fc1dfbe800000000000006fce11aa2a7fffffffffffff7410d4877d <|
  consChunk 288 0x7fffffffffffff9efe5db98b80000000000000138c6405a47fffffffffffff6768124dc3 <|
  consChunk 288 0x80000004fcf59517067bb7bb800000059cbd320e72e2b5408000000000000000fd39c724 <|
  consChunk 288 0x80000000a5016aa31005bde580000001330d71031efa2cad80000002d88985b22771d90f <|
  consChunk 288 0x8000000008d37ddbc198d9ef800000005413155d5de77044800000007eaf222b3f9dc9b1 <|
  consChunk 288 0x800000000e573a3f86e8f50980000000180d136ceec246518000000030c02e06fe313a2c <|
  consChunk 288 0x80000000057458be244fd621800000000a8661bd7ba421c5800000000486a52c41135120 <|
  consChunk 288 0x800000000427defcfd10046880000000001642f264f72475800000000776df76cd7e6887 <|
  consChunk 288 0x80000000022f92f66ae09e3280000000025c257f9f6f9fd58000000000d84ac92c8e6eb0 <|
  consChunk 288 0x800000000022965990063dec8000000003de6a4c6c1a57ec80000000004d74de8c4d544b <|
  consChunk 288 0x8000000000000003ec3fbaa8800000000004142b32ae509f800000000179791cc0925d43 <|
  0x80000000000c9a584db40b7b80000000000ca1fd9a83623c80000000000000000e753836

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3466` pass. -/
theorem node3466_first : firstCheck 3466 node3466 = true := by
  cega

/-- The fields `13` to `24` of the node `3466` pass. -/
theorem node3466_second : fieldsCheck 13 12 3466 node3466 = true := by
  cega

/-- The stored value of the node `3467`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3467 : ℕ :=
  consChunk 288 0x80000000000008b3a98403b38000000000000c745bedfb357ffffffffffff2ed84775b0e <|
  consChunk 288 0x80000000000003aee9219d9b7ffffffffffffc5b1f1cd9667ffffffffffffb0ebc86fb8c <|
  consChunk 288 0x7ffffffffffffdf7c04835af800000000000011214653ea87ffffffffffffcf7b8875d46 <|
  consChunk 288 0x80000000000000a9882c8a8a7ffffffffffffec78d6c43cb800000000000014c6665be83 <|
  consChunk 288 0x7fffffffffffff3024eadc397fffffffffffff5a9e6409a0800000000000012bf86572ee <|
  consChunk 288 0x7fffffffffffffe562f7352a80000000000000a30844bb93800000000000000dbce47e36 <|
  consChunk 288 0x7fffffffffffffed1c5da898800000000000006e3a3ec7c07fffffffffffff744893b01e <|
  consChunk 288 0x7fffffffffffff9e06ccc45180000000000000135ef3bc947fffffffffffff67f9dd5bd2 <|
  consChunk 288 0x8000000501868919d9450aa580000005a0a1c4651208a9067fffffffffffffffb8b47ac8 <|
  consChunk 288 0x80000000a5f0b50733b277ed800000013530eb3a4d7501ac80000002dcba9cedae6e79ec <|
  consChunk 288 0x8000000008e2a357629ea4518000000054822886c5b136e6800000007f1e7ed7f5d890be <|
  consChunk 288 0x800000000e5b793d7865915d8000000018346adcb9d9fa08800000003126d9403760f48b <|
  consChunk 288 0x80000000057bfc3dc98df816800000000a92075ad5b62b2e8000000004884f14c7858941 <|
  consChunk 288 0x800000000431b1354f03cbf38000000000168829c7f32ca280000000078b1b590c388ae6 <|
  consChunk 288 0x80000000022d02d6b7b7290480000000025cfa6284a3a9478000000000da9da9e25325af <|
  consChunk 288 0x8000000000233f0da40e84188000000003e0979d6b670c7c80000000004e454b6bcb9f92 <|
  consChunk 288 0x8000000000000003d9d6988d80000000000425b5d8be4ac4800000000180aca37ad60f62 <|
  0x80000000000c9c970d8c820b80000000000ca4288c98a4f280000000000000000e4daede

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3467` pass. -/
theorem node3467_first : firstCheck 3467 node3467 = true := by
  cega

/-- The fields `13` to `24` of the node `3467` pass. -/
theorem node3467_second : fieldsCheck 13 12 3467 node3467 = true := by
  cega

/-- The stored value of the node `3468`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3468 : ℕ :=
  consChunk 288 0x80000000000008b214c3ebb18000000000000c69d722cc5d7ffffffffffff2f8c3638436 <|
  consChunk 288 0x80000000000003abaddf2a2c7ffffffffffffc5b07ab64fe7ffffffffffffb0bb3b762db <|
  consChunk 288 0x7ffffffffffffdf57687fc148000000000000111e04886c77ffffffffffffcf870ec97ce <|
  consChunk 288 0x80000000000000a879c880c67ffffffffffffec9ae44e0d5800000000000014cc0200ab3 <|
  consChunk 288 0x7fffffffffffff2e84f0cb237fffffffffffff5a967e62c2800000000000012b43d651db <|
  consChunk 288 0x7fffffffffffffe4a0aa32fa80000000000000a38275c928800000000000000cc69f4e10 <|
  consChunk 288 0x7fffffffffffffebca4c8202800000000000006cb406c0397fffffffffffff7483d7aa56 <|
  consChunk 288 0x7fffffffffffff9d1903f88c800000000000001321540e3d7fffffffffffff6898784d9d <|
  consChunk 288 0x800000050611f1d147c297c780000005a47ea1bbc956d5c37ffffffffffffffe7dc2c274 <|
  consChunk 288 0x80000000a6e0c2e59efbffb4800000013755d42be33e0fd380000002e0ea7a9cd7349991 <|
  consChunk 288 0x8000000008f1b77700c833ee8000000054f04460d54dee22800000007f8d4cc45aacdc3d <|
  consChunk 288 0x800000000e5fca13ea80556e80000000185c4ad7b1d495d480000000318ddc6e5cd87e42 <|
  consChunk 288 0x800000000583a54d070bb3b3800000000a9d364ce701d4c3800000000489dd32c257c002 <|
  consChunk 288 0x80000000043bb00c814fc1c2800000000016d2720e98e45280000000079f56954aa1520e <|
  consChunk 288 0x80000000022a9504fb454c4780000000025dcbd5475e9f528000000000dd0240b7bd905d <|
  consChunk 288 0x800000000023e505e96c13ef8000000003e274051def948f80000000004f1da90b95c9e0 <|
  consChunk 288 0x8000000000000003c7c54af58000000000043ff92de24caa800000000187eb5ee870ed9c <|
  0x80000000000c9ecbf2e44d6580000000000ca649d0c55b1e80000000000000000e267dbd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3468` pass. -/
theorem node3468_first : firstCheck 3468 node3468 = true := by
  cega

/-- The fields `13` to `24` of the node `3468` pass. -/
theorem node3468_second : fieldsCheck 13 12 3468 node3468 = true := by
  cega

/-- The stored value of the node `3469`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3469 : ℕ :=
  consChunk 288 0x80000000000008b06726a2958000000000000c5f4fea18387ffffffffffff3040b66b689 <|
  consChunk 288 0x80000000000003a8741c396a7ffffffffffffc5af0e6f62c7ffffffffffffb08c18f8acf <|
  consChunk 288 0x7ffffffffffffdf33b5cf35c8000000000000111a62b98d37ffffffffffffcf93b901ee8 <|
  consChunk 288 0x80000000000000a768d73f1f7ffffffffffffecbc6e7a9c4800000000000014d244f943c <|
  consChunk 288 0x7fffffffffffff2cf3eed1a47fffffffffffff5a8ee04e43800000000000012a7e8006bc <|
  consChunk 288 0x7fffffffffffffe3d1553c6280000000000000a400a8bbf7800000000000000bd3ce6661 <|
  consChunk 288 0x7fffffffffffffea7a2d5738800000000000006b3beccfd57fffffffffffff74c2925684 <|
  consChunk 288 0x7fffffffffffff9c356d375f8000000000000012d3fa1a1e7fffffffffffff6943273d28 <|
  consChunk 288 0x800000050a97e0c7a53e200d80000005a853e514e57b29ac7ffffffffffffffd4cdfc697 <|
  consChunk 288 0x80000000a7d19e934b8b502880000001397c3435637bbede80000002e51926fe0516394b <|
  consChunk 288 0x800000000900ba2bf18bf28680000000555d6b19b06bae29800000007ffb96e23b91720f <|
  consChunk 288 0x800000000e643187ced76f97800000001884b6d3e83517ae8000000031f53792d3c5c742 <|
  consChunk 288 0x80000000058b53fe143a33e0800000000aa7eee8cfdf45d280000000048b513fef8769c9 <|
  consChunk 288 0x800000000445db774168b08880000000001721f0883f24798000000007b38e8effcbbf3d <|
  consChunk 288 0x8000000002284b6f13e9a80a80000000025e99d618b710f48000000000df790ac6bb51b5 <|
  consChunk 288 0x800000000024882efa97dcb28000000003e400dd25ffead780000000004ffddc2c4a2e8a <|
  consChunk 288 0x8000000000000003b60a18a080000000000462d1fe68948b80000000018f32df1b98f789 <|
  0x80000000000ca0f7349536f980000000000ca8619d72f1ac80000000000000000dffa42b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3469` pass. -/
theorem node3469_first : firstCheck 3469 node3469 = true := by
  cega

/-- The fields `13` to `24` of the node `3469` pass. -/
theorem node3469_second : fieldsCheck 13 12 3469 node3469 = true := by
  cega

/-- The stored value of the node `3470`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3470 : ℕ :=
  consChunk 288 0x80000000000008aea1713e9a8000000000000c54c6abec4c7ffffffffffff30f5bf212f5 <|
  consChunk 288 0x80000000000003a53c7270d27ffffffffffffc5ada760b7b7ffffffffffffb05e56f86f8 <|
  consChunk 288 0x7ffffffffffffdf10e928d77800000000000011166453feb7ffffffffffffcfa17ab8887 <|
  consChunk 288 0x80000000000000a655e4222b7ffffffffffffecdd6cba58a800000000000014d92eb5443 <|
  consChunk 288 0x7fffffffffffff2b71f0da8d7fffffffffffff5a878b5ffc8000000000000129a91afee9 <|
  consChunk 288 0x7fffffffffffffe2f562c44480000000000000a4828e4f2e800000000000000ae4a6b470 <|
  consChunk 288 0x7fffffffffffffe92c9d1d8a8000000000000069d2700a247fffffffffffff7504b33ce4 <|
  consChunk 288 0x7fffffffffffff9b5c65f86280000000000000127762debd7fffffffffffff69f927a199 <|
  consChunk 288 0x800000050f1854759295a56880000005ac219585459310387ffffffffffffffc267d8d37 <|
  consChunk 288 0x80000000a8c34e844883bba6800000013ba40ddd772e016e80000002e9469e0b98d32f1b <|
  consChunk 288 0x80000000090fab12c51ee0de8000000055c99c318c7b627b8000000080696476f25306d9 <|
  consChunk 288 0x800000000e68b399a46fc97d8000000018adb13bcbb2b4fd80000000325ce8b6c2f05d5d <|
  consChunk 288 0x80000000059308665fbb763f800000000ab2311328ac464780000000048cacc0edac891e <|
  consChunk 288 0x800000000450333a3f3834fe80000000001776c2e2910e4f8000000007c7c0393e3ce101 <|
  consChunk 288 0x80000000022627c76494c91680000000025f64663a37a7968000000000e202802074b96a <|
  consChunk 288 0x8000000000252880cba9e3bb8000000003e53f9562b77c51800000000050e5c517debeae <|
  consChunk 288 0x8000000000000003a4a3520e8000000000048e0e00372a488000000001968097ebd5fe80 <|
  0x80000000000ca318e66fef3c80000000000caa700602e8f980000000000000000dd92182

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3470` pass. -/
theorem node3470_first : firstCheck 3470 node3470 = true := by
  cega

/-- The fields `13` to `24` of the node `3470` pass. -/
theorem node3470_second : fieldsCheck 13 12 3470 node3470 = true := by
  cega

/-- The stored value of the node `3471`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3471 : ℕ :=
  consChunk 288 0x80000000000008acc45d82318000000000000c4a3bc785c47ffffffffffff31ab480e16d <|
  consChunk 288 0x80000000000003a2076fa93e7ffffffffffffc5ac40941f47ffffffffffffb031ec1e95c <|
  consChunk 288 0x7ffffffffffffdeeeffb3938800000000000011120c915987ffffffffffffcfb0482903d <|
  consChunk 288 0x80000000000000a54173f96c7ffffffffffffecfdd731077800000000000014e0be0802e <|
  consChunk 288 0x7fffffffffffff29ff0208647fffffffffffff5a8080a2a28000000000000128c45b0220 <|
  consChunk 288 0x7fffffffffffffe20d446f1f80000000000000a507d597398000000000000009f95dd8bd <|
  consChunk 288 0x7fffffffffffffe7e232a77d8000000000000068780274557fffffffffffff754a28a484 <|
  consChunk 288 0x7fffffffffffff9a8e42c3f280000000000000120c0ec47a7fffffffffffff6ab9b675ea <|
  consChunk 288 0x8000000513933303741a1e6580000005afe7a1256f7ee8f97ffffffffffffffb0b08384e <|
  consChunk 288 0x80000000a9b5d3d68b7a76e4800000013dcd5b9ea5009ef180000002ed72cb9d06fb5582 <|
  consChunk 288 0x80000000091e895690b7ccb9800000005634d388c36add318000000080d6b7d9287f16f6 <|
  consChunk 288 0x800000000e6d534a5b8f30e08000000018d73b0b4942cf2f8000000032c4eb408c06fb79 <|
  consChunk 288 0x80000000059ac29f74c57eb6800000000abbfc0e74e2a78680000000048df0ef7818c929 <|
  consChunk 288 0x80000000045ab6dbcb739f7f800000000017d0fef9abbab58000000007dbe7f318b39d2f <|
  consChunk 288 0x8000000002242b7b7b74eb388000000002602b8a9bfa90448000000000e49f0bb1f3aa00 <|
  consChunk 288 0x800000000025c5ff0b3b6da98000000003e631aa3be49473800000000051d5426294f191 <|
  consChunk 288 0x8000000000000003938f5139800000000004c16b925d065a80000000019dd1dfc8def295 <|
  0x80000000000ca530fe1abfad80000000000cac74ffad875080000000000000000db2f519

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3471` pass. -/
theorem node3471_first : firstCheck 3471 node3471 = true := by
  cega

/-- The fields `13` to `24` of the node `3471` pass. -/
theorem node3471_second : fieldsCheck 13 12 3471 node3471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
