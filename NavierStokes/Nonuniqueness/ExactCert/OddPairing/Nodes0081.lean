/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0069
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `648` to `655` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `648` to `655`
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

* `node0648` to `node0655`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0648_first`, `_second` to `node0655_first`, `_second`: the two tests of a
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

/-- The stored value of the node `648`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0648 : ℕ :=
  consChunk 288 0x80000000000001cd1e88f3d38000000000000205ff50a3e880000000000002bd32fa7ef5 <|
  consChunk 288 0x8000000000000159f93b0ebb800000000000002655ff4147800000000000014a9bbb0957 <|
  consChunk 288 0x80000000000000c6e49298d17fffffffffffffc4893f092d8000000000000000e0b2b4f5 <|
  consChunk 288 0x80000000000000241507dc547fffffffffffff8ec723aae080000000000000afb05c0894 <|
  consChunk 288 0x800000000000000ff4fda7597fffffffffffffea7097d89d7fffffffffffff530ce0193e <|
  consChunk 288 0x7fffffffffffff63760521348000000000000034bd0835f980000000000000039a0f9701 <|
  consChunk 288 0x7fffffffffffff9e6066f4727ffffffffffffff4518521f0800000000000000682095328 <|
  consChunk 288 0x7fffffffffffffdfce135f637fffffffffffffd93d94d4e9800000000000004139553e89 <|
  consChunk 288 0x800000000052f8cc3f5c002f8000000003bcf7d64f3365e27fffffffffffffa6d65e2eac <|
  consChunk 288 0x80000000000e794dbb367ac08000000000bd6af45b1bc9208000000000c972e970caef64 <|
  consChunk 288 0x80000000000afd6af6959710800000000004ab8c8b1fe4d880000000007181befed77fe6 <|
  consChunk 288 0x80000000000f0dfc935bde4d8000000000218b1157b331eb80000000003b4a65f37da2dd <|
  consChunk 288 0x8000000000017f9a6195d55680000000002efe65772f040e800000000001cafbfc776016 <|
  consChunk 288 0x8000000000091b8dd2460f1580000000000470e2ee6297f080000000000988d5c745aec0 <|
  consChunk 288 0x800000000006401945a5914d800000000005f855f53537058000000000211bbe531e2c72 <|
  consChunk 288 0x800000000005074fd5ad9904800000000008ae974ffc65d480000000000c8b6583115bb4 <|
  consChunk 288 0x800000000000001a3a384caa80000000000c5327062c19ae800000000002a27c07e5b136 <|
  0x8000000000011c8af1f03e808000000000008f3e6195a90e80000000000000004b5ea2dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `648` pass. -/
theorem node0648_first : firstCheck 648 node0648 = true := by
  cega

/-- The fields `13` to `24` of the node `648` pass. -/
theorem node0648_second : fieldsCheck 13 12 648 node0648 = true := by
  cega

/-- The stored value of the node `649`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0649 : ℕ :=
  consChunk 288 0x80000000000001cf7c1fb1708000000000000210914e5e1680000000000002c0f9af59c5 <|
  consChunk 288 0x800000000000015dfed82f15800000000000002175e6a78a800000000000014f3764bebb <|
  consChunk 288 0x80000000000000c5dfe4c84a7fffffffffffffc2aea727858000000000000005973e97b8 <|
  consChunk 288 0x80000000000000212adefe677fffffffffffff91634e501880000000000000b5c8ad9b2a <|
  consChunk 288 0x800000000000000b4143aa487fffffffffffffea49c2deaf7fffffffffffff5001f11bf6 <|
  consChunk 288 0x7fffffffffffff62c8602cd18000000000000036882c2f3d8000000000000000cae96f84 <|
  consChunk 288 0x7fffffffffffff9c413a02ea7fffffffffffffef0277a4f18000000000000005e235a1ed <|
  consChunk 288 0x7fffffffffffffdc9621c2fc7fffffffffffffdcdcdbf007800000000000004073316aca <|
  consChunk 288 0x80000000005486c14b40be038000000003bc2f6b80d378a67fffffffffffffa43ecf6a64 <|
  consChunk 288 0x80000000000d974cd9b348448000000000bf7951bc50effe8000000000c711620114916c <|
  consChunk 288 0x80000000000b466e895aff1d800000000005139926c79063800000000071af59ee67b0e7 <|
  consChunk 288 0x80000000000e4efb2ee242ca800000000023046884c461ee800000000039fb7d57b4709e <|
  consChunk 288 0x8000000000017c8a38b9aa8d80000000002f7e949217ed9980000000000194c35f50a816 <|
  consChunk 288 0x800000000009644b3d2c55cf8000000000044df53c5ad5168000000000098a4b715f0abc <|
  consChunk 288 0x80000000000696f30b588bd1800000000005fa2194310e6e80000000002095bb44ccdbc4 <|
  consChunk 288 0x80000000000498ebea2b857a8000000000089bdac907b80680000000000cc9a34dafc9db <|
  consChunk 288 0x800000000000001ac8a4035480000000000ca8d752700bbb800000000002d8f885d06655 <|
  0x8000000000011c9e1baa20148000000000008f3bb096cf2e80000000000000004c3a5165

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `649` pass. -/
theorem node0649_first : firstCheck 649 node0649 = true := by
  cega

/-- The fields `13` to `24` of the node `649` pass. -/
theorem node0649_second : fieldsCheck 13 12 649 node0649 = true := by
  cega

/-- The stored value of the node `650`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0650 : ℕ :=
  consChunk 288 0x80000000000001d1d939b2cc800000000000021b56ce78b380000000000002c4b90bebc7 <|
  consChunk 288 0x8000000000000161fd099019800000000000001c753df9608000000000000153d4a76d3a <|
  consChunk 288 0x80000000000000c4b44c6a207fffffffffffffc0d49ca06a800000000000000a5f1783e6 <|
  consChunk 288 0x800000000000001e366a69bc7fffffffffffff94273c012f80000000000000bbe334d6eb <|
  consChunk 288 0x800000000000000666d483d87fffffffffffffea261ec75f7fffffffffffff4d16e0b59e <|
  consChunk 288 0x7fffffffffffff624a1d5cee80000000000000384078ab537ffffffffffffffdf71c4c14 <|
  consChunk 288 0x7fffffffffffff9a3b59ebc37fffffffffffffe9a2a221ac80000000000000053da55996 <|
  consChunk 288 0x7fffffffffffffd96e300ad87fffffffffffffe0a09ab387800000000000003f7c44957a <|
  consChunk 288 0x80000000005617df47a2237d8000000003bb6abfb26da5667fffffffffffffa1c4f81a88 <|
  consChunk 288 0x80000000000cc0d8b759c4728000000000c1831cde03cf308000000000c4af3f652652bf <|
  consChunk 288 0x80000000000b8f429597bde780000000000589d4e31bc08c800000000071ce6ba48d21c2 <|
  consChunk 288 0x80000000000d93e38da089258000000000247dcce7ef6986800000000038a4471db05636 <|
  consChunk 288 0x800000000001797e9187ce7080000000002fed7ca7723b5b80000000000165d0cd3a9183 <|
  consChunk 288 0x800000000009ab9ce2ea60548000000000043050cb3e5c5080000000000997f38b3ea71c <|
  consChunk 288 0x800000000006fb5752def10a800000000005fc220b827d308000000000200055834a64e0 <|
  consChunk 288 0x80000000000434176c82eca380000000000884f2f2de0d1e80000000000d00d1c82a4692 <|
  consChunk 288 0x800000000000001b5a6bee3880000000000cf6af0c2863b780000000000311e8c72a0a56 <|
  0x8000000000011cb1587243338000000000008f39162247c980000000000000004d179e37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `650` pass. -/
theorem node0650_first : firstCheck 650 node0650 = true := by
  cega

/-- The fields `13` to `24` of the node `650` pass. -/
theorem node0650_second : fieldsCheck 13 12 650 node0650 = true := by
  cega

/-- The stored value of the node `651`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0651 : ℕ :=
  consChunk 288 0x80000000000001d436dd2c68800000000000022651f23c5f80000000000002c86f86a1d0 <|
  consChunk 288 0x8000000000000165f43273b4800000000000001752baaaf080000000000001587248bb66 <|
  consChunk 288 0x80000000000000c360712eee7fffffffffffffbefbafb709800000000000000f3730dec4 <|
  consChunk 288 0x800000000000001b38af2a447fffffffffffff9712993ba580000000000000c1ff842195 <|
  consChunk 288 0x8000000000000001660b59867fffffffffffffea05ae0fbd7fffffffffffff4a4d93ce39 <|
  consChunk 288 0x7fffffffffffff61fbfaa1718000000000000039e4fd070f7ffffffffffffffb1f6435f1 <|
  consChunk 288 0x7fffffffffffff98503836f37fffffffffffffe43465739f8000000000000004944f415a <|
  consChunk 288 0x7fffffffffffffd658714de07fffffffffffffe487e6f3e6800000000000003e53f43f1e <|
  consChunk 288 0x800000000057ace0b44e01048000000003baa76d935e14317fffffffffffff9f6ab6919a <|
  consChunk 288 0x80000000000bf5ecc98bc9b58000000000c3872e4726fa9c8000000000c24dc0afacc3db <|
  consChunk 288 0x80000000000bd7c4979fd80b8000000000060e008192806f800000000071df966a5357cd <|
  consChunk 288 0x80000000000cdd9aeda44509800000000025f696ef2a72de8000000000374508136b22ae <|
  consChunk 288 0x8000000000017678c8f9057b8000000000304a7d691627338000000000013e161bb3211b <|
  consChunk 288 0x800000000009f14f3092d33480000000000417c73a26ed80800000000009b2280d8f24db <|
  consChunk 288 0x8000000000076cb134a1c3f6800000000005fe59b3584a2d80000000001f5c3b98049d6b <|
  consChunk 288 0x800000000003d9586dc6acd88000000000086a61591134f880000000000d309b0985efb9 <|
  consChunk 288 0x800000000000001befa6f3d380000000000d3c212ca2e81f8000000000034cb03f67aed0 <|
  0x8000000000011cc46f81ec7b8000000000008f3653952be480000000000000004df6a831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `651` pass. -/
theorem node0651_first : firstCheck 651 node0651 = true := by
  cega

/-- The fields `13` to `24` of the node `651` pass. -/
theorem node0651_second : fieldsCheck 13 12 651 node0651 = true := by
  cega

/-- The stored value of the node `652`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0652 : ℕ :=
  consChunk 288 0x80000000000001d695c1dcd38000000000000231848d535880000000000002cc1bd9d6a2 <|
  consChunk 288 0x8000000000000169e477a93a80000000000000120d51e4b1800000000000015d0f543cb0 <|
  consChunk 288 0x80000000000000c1e32e08247fffffffffffffbd2460752b80000000000000141eafa51e <|
  consChunk 288 0x800000000000001832a374767fffffffffffff9a252b48d380000000000000c81cfc28b1 <|
  consChunk 288 0x7ffffffffffffffc3f6c8eb07fffffffffffffe9e871c01e7fffffffffffff47a7cf7577 <|
  consChunk 288 0x7fffffffffffff61deba8291800000000000003b74bc4ae67ffffffffffffff8448cecce <|
  consChunk 288 0x7fffffffffffff968137deb67fffffffffffffdeba2265598000000000000003e62b17a8 <|
  consChunk 288 0x7fffffffffffffd3571f737b7fffffffffffffe891b626e2800000000000003cf9c65cc4 <|
  consChunk 288 0x8000000000594671c2fbec198000000003b9e3670ba01dd67fffffffffffff9d31ea681c <|
  consChunk 288 0x80000000000b369200303baa8000000000c584791e483a3c8000000000bfedfa120911a5 <|
  consChunk 288 0x80000000000c1fd3293c440c8000000000069fd273a45ab1800000000071e36c86c02ef8 <|
  consChunk 288 0x80000000000c2cfca43c68438000000000276e1b8c0cb34f800000000035de18b1820578 <|
  consChunk 288 0x800000000001737a05c5bcb8800000000030950c4c47a5818000000000011d7c66eac008 <|
  consChunk 288 0x80000000000a353487bb432b800000000004042729b9f98e800000000009d937489cb305 <|
  consChunk 288 0x800000000007ea53abe04c6f80000000000600ca0199201b80000000001eaa28c66ce844 <|
  consChunk 288 0x8000000000038925e5a4f0db8000000000084cb1bb870dc180000000000d58b4e7b79e83 <|
  consChunk 288 0x800000000000001c886ca92980000000000d78ae8c58220880000000000388b341f20a27 <|
  0x8000000000011cd7351c845c8000000000008f3338b89bc080000000000000004ed78780

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `652` pass. -/
theorem node0652_first : firstCheck 652 node0652 = true := by
  cega

/-- The fields `13` to `24` of the node `652` pass. -/
theorem node0652_second : fieldsCheck 13 12 652 node0652 = true := by
  cega

/-- The stored value of the node `653`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0653 : ℕ :=
  consChunk 288 0x80000000000001d8f62830e4800000000000023ceffe644880000000000002cfbd2c5061 <|
  consChunk 288 0x800000000000016dcd9f8a10800000000000000ca45a710a8000000000000161ab3f3b69 <|
  consChunk 288 0x80000000000000c03bac32337fffffffffffffbb4f14841380000000000000191506b5f0 <|
  consChunk 288 0x800000000000001525221d7e7fffffffffffff9d5ee2f67d80000000000000ce3ab45196 <|
  consChunk 288 0x7ffffffffffffff6f3b3b2bd7fffffffffffffe9ce68c1867fffffffffffff452728265d <|
  consChunk 288 0x7fffffffffffff61f32e2635800000000000003ceea5fc1e7ffffffffffffff567786304 <|
  consChunk 288 0x7fffffffffffff94cfa6c23f7fffffffffffffd9362faa76800000000000000333310618 <|
  consChunk 288 0x7fffffffffffffd06c7c513d7fffffffffffffecbcd7a6a2800000000000003b6d671788 <|
  consChunk 288 0x80000000005ae509c49db9e28000000003b91d6c415894fc7fffffffffffff9b1c77df1b <|
  consChunk 288 0x80000000000a82e56c3fbb0b8000000000c77a3e1b247aef8000000000bd909e8914da1f <|
  consChunk 288 0x80000000000c67503bddde2f8000000000073efd4ddc3790800000000071da4e77ea6e7b <|
  consChunk 288 0x80000000000b82d3f8aa002a800000000028e39ecb2e6c248000000000346ff7124f85d2 <|
  consChunk 288 0x800000000001708348a60488800000000030ccbe6c40732c80000000000103e4d57d0b5f <|
  consChunk 288 0x80000000000a7723b73b21ff800000000003f53bf6ec958c80000000000a0d63bcb67a8a <|
  consChunk 288 0x800000000008737c39bb28bc8000000000060373a387e6f180000000001deadf9420f1ab <|
  consChunk 288 0x80000000000343e6d56e0fc58000000000082c7a238a7b4680000000000d78e308b8e811 <|
  consChunk 288 0x800000000000001d24d5577580000000000dabe56d9c8c96800000000003c558133507cb <|
  0x8000000000011ce99cfd0c078000000000008f2fb848a42780000000000000004fba41cc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `653` pass. -/
theorem node0653_first : firstCheck 653 node0653 = true := by
  cega

/-- The fields `13` to `24` of the node `653` pass. -/
theorem node0653_second : fieldsCheck 13 12 653 node0653 = true := by
  cega

/-- The stored value of the node `654`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0654 : ℕ :=
  consChunk 288 0x80000000000001db57c8e2c48000000000000248952132fb80000000000002d353227623 <|
  consChunk 288 0x8000000000000171af05230a8000000000000007179a7c3a800000000000016645f63c68 <|
  consChunk 288 0x80000000000000be696ea4177fffffffffffffb97c12dec3800000000000001e1a0231d9 <|
  consChunk 288 0x800000000000001210e516067fffffffffffffa0bfe4791880000000000000d4577127dd <|
  consChunk 288 0x7ffffffffffffff183d967547fffffffffffffe9b78f4ae57fffffffffffff42ccfa9de5 <|
  consChunk 288 0x7fffffffffffff623a3951ba800000000000003e51936ece7ffffffffffffff28921b96d <|
  consChunk 288 0x7fffffffffffff933cba206d7fffffffffffffd3aad56d6280000000000000027b591227 <|
  consChunk 288 0x7fffffffffffffcd9ad0f9047ffffffffffffff107f21a858000000000000039aeab8461 <|
  consChunk 288 0x80000000005c88cff6073d828000000003b85554930dbc467fffffffffffff992c48b3b6 <|
  consChunk 288 0x800000000009db19321f0b848000000000c9682d9d55c4258000000000bb35dfd4604d44 <|
  consChunk 288 0x80000000000cae22a67377e8800000000007eb36cc88c87e800000000071c4553610e408 <|
  consChunk 288 0x80000000000adfd9577a514480000000002a5649f1373412800000000032fb50d584f4c1 <|
  consChunk 288 0x8000000000016d95884d9403800000000030f14ed6ffec0b800000000000f12a268e4c90 <|
  consChunk 288 0x80000000000ab6f68e96519b800000000003eacd4160a00e80000000000a4ee2e351395a <|
  consChunk 288 0x8000000000090755e7a62c818000000000060656be61f98380000000001d1f2686b6b267 <|
  consChunk 288 0x80000000000309f1068875848000000000080a5a57fe210780000000000d90f8395a801b <|
  consChunk 288 0x800000000000001dc4fa020f80000000000dd5616ce1e9d78000000000040207f3b08c8c <|
  0x8000000000011cfbaf5851418000000000008f2bdbc2f51f8000000000000000509ecff0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `654` pass. -/
theorem node0654_first : firstCheck 654 node0654 = true := by
  cega

/-- The fields `13` to `24` of the node `654` pass. -/
theorem node0654_second : fieldsCheck 13 12 654 node0654 = true := by
  cega

/-- The stored value of the node `655`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0655 : ℕ :=
  consChunk 288 0x80000000000001ddb9e0f6d58000000000000254745da91380000000000002d6ddd4266f <|
  consChunk 288 0x800000000000017587a19c578000000000000001673de1cf800000000000016adfd0fab1 <|
  consChunk 288 0x80000000000000bc6c4b35087fffffffffffffb7ab86658f80000000000000232dbf3307 <|
  consChunk 288 0x800000000000000ef68834f07fffffffffffffa4488288f580000000000000da71ab1ac0 <|
  consChunk 288 0x7fffffffffffffebf10fdac27fffffffffffffe9a3de867c7fffffffffffff409a6fdf17 <|
  consChunk 288 0x7fffffffffffff62b4cf4c22800000000000003f9c4a59827fffffffffffffefaa9bf709 <|
  consChunk 288 0x7fffffffffffff91c98ec65d7fffffffffffffce1a4f5ae18000000000000001be9aad02 <|
  consChunk 288 0x7fffffffffffffcae46b0ea17ffffffffffffff57184ac908000000000000037bd90d705 <|
  consChunk 288 0x80000000005e3192101c2bd68000000003b78c1a068f282e7fffffffffffff976349e5ae <|
  consChunk 288 0x8000000000093f70221a00ab8000000000cb4e71672c4b9b8000000000b8dd6b7d27fab0 <|
  consChunk 288 0x80000000000cf436a9e8386b800000000008a43d821a6807800000000071a14d52fd9917 <|
  consChunk 288 0x80000000000a44b329d95fca80000000002bc527b6f7de068000000000318102f28be304 <|
  consChunk 288 0x8000000000016ab1d29381a7800000000031029fe3ca195d800000000000e5229a1f27bf <|
  consChunk 288 0x80000000000af488f5fb1be8800000000003e49e789f76d480000000000a9ddb475689f9 <|
  consChunk 288 0x800000000009a4fc1a46983c8000000000060973493b8e2280000000001c47c796cf84c0 <|
  consChunk 288 0x800000000002db879609db20800000000007e6fa8a44513080000000000da0d6c946bd85 <|
  consChunk 288 0x800000000000001e68f46c8480000000000df4cc1300dca68000000000043e3043fd3f4f <|
  0x8000000000011d0d944060348000000000008f27d01bd34d800000000000000051851619

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `655` pass. -/
theorem node0655_first : firstCheck 655 node0655 = true := by
  cega

/-- The fields `13` to `24` of the node `655` pass. -/
theorem node0655_second : fieldsCheck 13 12 655 node0655 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
