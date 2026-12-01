/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0701
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5704` to `5711` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5704` to `5711`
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

* `node5704` to `node5711`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5704_first`, `_second` to `node5711_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5704`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5704 : ℕ :=
  consChunk 288 0x800000000000000003c78b3280000000000000000b9c35527fffffffffffffffda222929 <|
  consChunk 288 0x80000000000000000236520d7ffffffffffffffffc7df5e37ffffffffffffffffc215542 <|
  consChunk 288 0x7ffffffffffffffffeb90ade800000000000000001b2b7d37ffffffffffffffffe210297 <|
  consChunk 288 0x800000000000000000b136417fffffffffffffffff4f3e948000000000000000016cccf0 <|
  consChunk 288 0x7fffffffffffffffff71d2807fffffffffffffffff88b8cc800000000000000000b68788 <|
  consChunk 288 0x7fffffffffffffffffcaac0b8000000000000000009babe47ffffffffffffffffffa0feb <|
  consChunk 288 0x7fffffffffffffffffef310c80000000000000000063647d7fffffffffffffffffbcbdb9 <|
  consChunk 288 0x7fffffffffffffffffc09f717ffffffffffffffffff7eb3e7fffffffffffffffff9cdd91 <|
  consChunk 288 0x800000000000850e9073a8cb800000000018921498379c817ffffffffffffffffff4ff47 <|
  consChunk 288 0x80000000000000fed7644940800000000000027e8113593f80000000000007b78d8c79dc <|
  consChunk 288 0x800000000000022c26b72d828000000000000001a3e619aa8000000000000050fa8f3614 <|
  consChunk 288 0x800000000000000a9d9220be80000000000000102e0d0c9f8000000000000034841ad985 <|
  consChunk 288 0x80000000000000000809a27080000000000000014a14fd4a8000000000000001191f50fa <|
  consChunk 288 0x800000000000000052c566d880000000000000006878082d8000000000000000d5c8022f <|
  consChunk 288 0x8000000000000000078ea6e18000000000000001653891c7800000000000000013c7aec8 <|
  consChunk 288 0x800000000000000060bab6648000000000000000275323c38000000000000001ad2bf7c5 <|
  consChunk 288 0x8000000000000000018bb91780000000000000003ff4c25f800000000000000078cd45d2 <|
  0x8000000000005743dfe2a0438000000000000f3401b929ab80000000000000000a71811f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5704` pass. -/
theorem node5704_first : firstCheck 5704 node5704 = true := by
  cega

/-- The fields `13` to `24` of the node `5704` pass. -/
theorem node5704_second : fieldsCheck 13 12 5704 node5704 = true := by
  cega

/-- The stored value of the node `5705`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5705 : ℕ :=
  consChunk 288 0x800000000000000003b5868780000000000000000b61b1d37fffffffffffffffdae249e8 <|
  consChunk 288 0x8000000000000000022c0a587ffffffffffffffffc8ed22f7ffffffffffffffffc33ff1e <|
  consChunk 288 0x7ffffffffffffffffebebaf3800000000000000001aa5aff7ffffffffffffffffe29a2aa <|
  consChunk 288 0x800000000000000000ae09ef7fffffffffffffffff522505800000000000000001664a5f <|
  consChunk 288 0x7fffffffffffffffff7433477fffffffffffffffff8b2443800000000000000000b36f5e <|
  consChunk 288 0x7fffffffffffffffffcb62cc80000000000000000098cd627ffffffffffffffffff9fb3a <|
  consChunk 288 0x7fffffffffffffffffefb52f80000000000000000061bb857fffffffffffffffffbe1c12 <|
  consChunk 288 0x7fffffffffffffffffc1ceb17ffffffffffffffffff845f47fffffffffffffffff9eae46 <|
  consChunk 288 0x8000000000008409916c69ff80000000001862d4a76c22dc7ffffffffffffffffff51000 <|
  consChunk 288 0x80000000000000fd13ff8d8480000000000002793974f32980000000000007a96c46140f <|
  consChunk 288 0x80000000000002280ea1c0bc800000000000000196c4205e80000000000000503760edd8 <|
  consChunk 288 0x800000000000000a8200aa69800000000000001013204733800000000000003408babbf2 <|
  consChunk 288 0x800000000000000007d41af5800000000000000147ba475580000000000000011743ff4a <|
  consChunk 288 0x800000000000000051d56cc980000000000000006788aafc8000000000000000d225ecde <|
  consChunk 288 0x8000000000000000070eb5b180000000000000016238e98e80000000000000001393b470 <|
  consChunk 288 0x8000000000000000603ac12b800000000000000026b4ea488000000000000001a9ae4c7c <|
  consChunk 288 0x80000000000000000183c2fa80000000000000003f9ee5ed8000000000000000776a59b9 <|
  0x800000000000571567c3e3298000000000000f2352bfd04480000000000000000a61e9bb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5705` pass. -/
theorem node5705_first : firstCheck 5705 node5705 = true := by
  cega

/-- The fields `13` to `24` of the node `5705` pass. -/
theorem node5705_second : fieldsCheck 13 12 5705 node5705 = true := by
  cega

/-- The stored value of the node `5706`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5706 : ℕ :=
  consChunk 288 0x80000000000000000398690280000000000000000b1c92017fffffffffffffffdba9f32a <|
  consChunk 288 0x80000000000000000218e7047ffffffffffffffffca8ee647ffffffffffffffffc509ec0 <|
  consChunk 288 0x7ffffffffffffffffecbd8348000000000000000019f4d927ffffffffffffffffe3a20bf <|
  consChunk 288 0x800000000000000000a7900e7fffffffffffffffff5a5b0b800000000000000001593ff6 <|
  consChunk 288 0x7fffffffffffffffff7a73247fffffffffffffffff8d5730800000000000000000abce06 <|
  consChunk 288 0x7fffffffffffffffffcf0bf180000000000000000093d6837ffffffffffffffffffbb1cf <|
  consChunk 288 0x7fffffffffffffffffeea1d08000000000000000005d6bf97fffffffffffffffffbf4e6e <|
  consChunk 288 0x7fffffffffffffffffc3a9947ffffffffffffffffff707177fffffffffffffffffa1e9c7 <|
  consChunk 288 0x8000000000008305c02a31a080000000001833d6459607a27ffffffffffffffffff66ef1 <|
  consChunk 288 0x80000000000000fb3fd99dcf8000000000000273d9c000b4800000000000079b489e4c12 <|
  consChunk 288 0x8000000000000223fd4717f480000000000000017a0a3381800000000000004f5f86d973 <|
  consChunk 288 0x800000000000000a5fa8d0e4800000000000000feedb4f4180000000000000337f8b8dd3 <|
  consChunk 288 0x800000000000000007988013800000000000000140b1a79e800000000000000112f67b04 <|
  consChunk 288 0x80000000000000004fc81f5b800000000000000065dd637c8000000000000000caebac44 <|
  consChunk 288 0x800000000000000004e5df8880000000000000015f37a3d4800000000000000011736338 <|
  consChunk 288 0x80000000000000005f3ce4118000000000000000258b33878000000000000001a596c5a3 <|
  consChunk 288 0x8000000000000000017bf0ce80000000000000003ef08d9c800000000000000075d6a8d0 <|
  0x80000000000056e727cab5098000000000000f12c114773580000000000000000a525080

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5706` pass. -/
theorem node5706_first : firstCheck 5706 node5706 = true := by
  cega

/-- The fields `13` to `24` of the node `5706` pass. -/
theorem node5706_second : fieldsCheck 13 12 5706 node5706 = true := by
  cega

/-- The stored value of the node `5707`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5707 : ℕ :=
  consChunk 288 0x80000000000000000372d3b080000000000000000acf7d667fffffffffffffffdc76b07f <|
  consChunk 288 0x800000000000000001fefd037ffffffffffffffffcca18387ffffffffffffffffc74d7c0 <|
  consChunk 288 0x7ffffffffffffffffedea59b8000000000000000019235bc7ffffffffffffffffe50a43a <|
  consChunk 288 0x8000000000000000009e8fef7fffffffffffffffff66a3b9800000000000000001473555 <|
  consChunk 288 0x7fffffffffffffffff83aafa7fffffffffffffffff8f5c68800000000000000000a0b20a <|
  consChunk 288 0x7fffffffffffffffffd4f86e8000000000000000008d45e07ffffffffffffffffffec8bf <|
  consChunk 288 0x7fffffffffffffffffec55438000000000000000005713d37fffffffffffffffffc05dd8 <|
  consChunk 288 0x7fffffffffffffffffc607b17ffffffffffffffffff48d467fffffffffffffffffa63ac5 <|
  consChunk 288 0x80000000000082039cdd030880000000001805134af90f247ffffffffffffffffff8cec5 <|
  consChunk 288 0x80000000000000f9711aef83800000000000026e92afe6d3800000000000078d39ca101d <|
  consChunk 288 0x800000000000021ff0d954c180000000000000016082bec2800000000000004e8fcd56bc <|
  consChunk 288 0x800000000000000a3e6b53d5800000000000000fcb1fd69a8000000000000032fa5d9c9f <|
  consChunk 288 0x800000000000000007740916800000000000000139bb70e680000000000000010eb8ac4f <|
  consChunk 288 0x80000000000000004e0e4f1a8000000000000000640e32d18000000000000000c4027aa1 <|
  consChunk 288 0x800000000000000002d8eb7680000000000000015c5a1e2680000000000000000f2956c1 <|
  consChunk 288 0x80000000000000005e1e1569800000000000000024aa535f8000000000000001a163f0ba <|
  consChunk 288 0x80000000000000000174420880000000000000003e29e3c18000000000000000747b634d <|
  0x80000000000056b95d007ed98000000000000f0261784a3e80000000000000000a42a72d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5707` pass. -/
theorem node5707_first : firstCheck 5707 node5707 = true := by
  cega

/-- The fields `13` to `24` of the node `5707` pass. -/
theorem node5707_second : fieldsCheck 13 12 5707 node5707 = true := by
  cega

/-- The stored value of the node `5708`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5708 : ℕ :=
  consChunk 288 0x8000000000000000034940f180000000000000000a7effd67fffffffffffffffdd4449e9 <|
  consChunk 288 0x800000000000000001e1d83e7ffffffffffffffffcee91547ffffffffffffffffc9ca263 <|
  consChunk 288 0x7ffffffffffffffffef42e2d800000000000000001842f887ffffffffffffffffe6a07cd <|
  consChunk 288 0x800000000000000000945be77fffffffffffffffff74e3dd80000000000000000132c5d1 <|
  consChunk 288 0x7fffffffffffffffff8e51687fffffffffffffffff91461480000000000000000093e870 <|
  consChunk 288 0x7fffffffffffffffffdbfe9080000000000000000085f30c800000000000000000028b0a <|
  consChunk 288 0x7fffffffffffffffffe96f458000000000000000004fc03e7fffffffffffffffffc15968 <|
  consChunk 288 0x7fffffffffffffffffc8a3db7ffffffffffffffffff179177fffffffffffffffffab0fc9 <|
  consChunk 288 0x800000000000810392f909ff800000000017d6872e72161e7ffffffffffffffffffbabff <|
  consChunk 288 0x80000000000000f7b8f2b00e80000000000002698b52d66b800000000000077f4d3b67a1 <|
  consChunk 288 0x800000000000021be783520c80000000000000015a84aaeb800000000000004de0818b53 <|
  consChunk 288 0x800000000000000a25b3ea1d800000000000000fb12327808000000000000032892f26df <|
  consChunk 288 0x80000000000000000771708980000000000000013779175e80000000000000010cf98252 <|
  consChunk 288 0x80000000000000004dcf3ed2800000000000000062d2c2778000000000000000c122ba2a <|
  consChunk 288 0x80000000000000000294b898800000000000000159ac027a80000000000000000e98a2a3 <|
  consChunk 288 0x80000000000000005d565398800000000000000024a8a35980000000000000019db01a21 <|
  consChunk 288 0x8000000000000000016cb61e80000000000000003d9db5c580000000000000007393ab9e <|
  0x800000000000568b95f2f3388000000000000ef20d6dfb1f80000000000000000a33082b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5708` pass. -/
theorem node5708_first : firstCheck 5708 node5708 = true := by
  cega

/-- The fields `13` to `24` of the node `5708` pass. -/
theorem node5708_second : fieldsCheck 13 12 5708 node5708 = true := by
  cega

/-- The stored value of the node `5709`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5709 : ℕ :=
  consChunk 288 0x80000000000000000321026380000000000000000a3082b57fffffffffffffffde0db9a5 <|
  consChunk 288 0x800000000000000001c5af3a7ffffffffffffffffd11e7287ffffffffffffffffcc333fc <|
  consChunk 288 0x7fffffffffffffffff08ef4b800000000000000001768cd37ffffffffffffffffe828ebb <|
  consChunk 288 0x8000000000000000008a852e7fffffffffffffffff829b508000000000000000011f0a49 <|
  consChunk 288 0x7fffffffffffffffff98934e7fffffffffffffffff9329ac8000000000000000008794f9 <|
  consChunk 288 0x7fffffffffffffffffe2bcf28000000000000000007ede1080000000000000000006224d <|
  consChunk 288 0x7fffffffffffffffffe6ad1b80000000000000000048b1057fffffffffffffffffc252e9 <|
  consChunk 288 0x7fffffffffffffffffcb2bb47fffffffffffffffffee89007fffffffffffffffffafbbf7 <|
  consChunk 288 0x8000000000008005cb15c001800000000017a82fd42cba9a7ffffffffffffffffffe6a8f <|
  consChunk 288 0x80000000000000f6117786ef8000000000000264c783585f80000000000007716dac3c3e <|
  consChunk 288 0x8000000000000217de95e2fc800000000000000168d4b8c3800000000000004d53b3f91e <|
  consChunk 288 0x800000000000000a16d1d574800000000000000fa11ce41780000000000000322e79120d <|
  consChunk 288 0x8000000000000000077fd07b80000000000000013a7bd20380000000000000010df97432 <|
  consChunk 288 0x80000000000000004eeee87e80000000000000006273e41f8000000000000000c2de266f <|
  consChunk 288 0x8000000000000000044d31a580000000000000015713ecfb800000000000000010327029 <|
  consChunk 288 0x80000000000000005d0dc53380000000000000002560563c80000000000000019ac12652 <|
  consChunk 288 0x800000000000000001654c8780000000000000003d6920c480000000000000007300333f <|
  0x800000000000565db72785ac8000000000000ee1bbb30b0d80000000000000000a2379b8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5709` pass. -/
theorem node5709_first : firstCheck 5709 node5709 = true := by
  cega

/-- The fields `13` to `24` of the node `5709` pass. -/
theorem node5709_second : fieldsCheck 13 12 5709 node5709 = true := by
  cega

/-- The stored value of the node `5710`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5710 : ℕ :=
  consChunk 288 0x800000000000000002ff1556800000000000000009e91b887fffffffffffffffdece4987 <|
  consChunk 288 0x800000000000000001ae75e87ffffffffffffffffd2fed647ffffffffffffffffce40cce <|
  consChunk 288 0x7fffffffffffffffff199e488000000000000000016a8aed7ffffffffffffffffe96b73b <|
  consChunk 288 0x8000000000000000008283aa7fffffffffffffffff8d71b08000000000000000010eeac2 <|
  consChunk 288 0x7fffffffffffffffffa0ba7b7fffffffffffffffff951b488000000000000000007db9b2 <|
  consChunk 288 0x7fffffffffffffffffe7e82a80000000000000000078f71580000000000000000008c5df <|
  consChunk 288 0x7fffffffffffffffffe4bffd8000000000000000004312457fffffffffffffffffc35aef <|
  consChunk 288 0x7fffffffffffffffffcd51cf7fffffffffffffffffec6f767fffffffffffffffffb39d13 <|
  consChunk 288 0x8000000000007f0a270aeebb8000000000177a0df00773a480000000000000000000781e <|
  consChunk 288 0x80000000000000f45fddc2088000000000000260291fa32980000000000007636b43e926 <|
  consChunk 288 0x8000000000000213d30ac29880000000000000017c3f4c5b800000000000004cd50c1ca0 <|
  consChunk 288 0x800000000000000a0c2f012f800000000000000f91975d0d8000000000000031de1e5ed7 <|
  consChunk 288 0x8000000000000000078036f980000000000000013eb6e62880000000000000010f8258ac <|
  consChunk 288 0x80000000000000005020ce4d8000000000000000629669ed8000000000000000c639eb98 <|
  consChunk 288 0x80000000000000000692f6d280000000000000015467004b80000000000000001295f25c <|
  consChunk 288 0x80000000000000005cf5ac8d8000000000000000260d08158000000000000001985a9168 <|
  consChunk 288 0x8000000000000000015e04b780000000000000003d58d6b5800000000000000072648d19 <|
  0x800000000000562fb9308f698000000000000ed169bc8d3080000000000000000a13fd88

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5710` pass. -/
theorem node5710_first : firstCheck 5710 node5710 = true := by
  cega

/-- The fields `13` to `24` of the node `5710` pass. -/
theorem node5710_second : fieldsCheck 13 12 5710 node5710 = true := by
  cega

/-- The stored value of the node `5711`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5711 : ℕ :=
  consChunk 288 0x800000000000000002e70fa6800000000000000009ac72ee7fffffffffffffffdf829947 <|
  consChunk 288 0x8000000000000000019f03ad7ffffffffffffffffd45a4277ffffffffffffffffcfbf042 <|
  consChunk 288 0x7fffffffffffffffff23ddd6800000000000000001610e2a7ffffffffffffffffea3fbd4 <|
  consChunk 288 0x8000000000000000007d64fd7fffffffffffffffff93b7a3800000000000000001047e33 <|
  consChunk 288 0x7fffffffffffffffffa58c0d7fffffffffffffffff97295580000000000000000077c844 <|
  consChunk 288 0x7fffffffffffffffffea921e80000000000000000074eaae80000000000000000009e5f9 <|
  consChunk 288 0x7fffffffffffffffffe426f38000000000000000003fbbcf7fffffffffffffffffc47d53 <|
  consChunk 288 0x7fffffffffffffffffcede5c7fffffffffffffffffebac8e7fffffffffffffffffb63e6f <|
  consChunk 288 0x8000000000007e10652082898000000000174c24e341f166800000000000000000016b8d <|
  consChunk 288 0x80000000000000f289c13bba800000000000025b8a1a4b3480000000000007552017f010 <|
  consChunk 288 0x800000000000020fc34bb53780000000000000018234ee88800000000000004c4b041d49 <|
  consChunk 288 0x8000000000000009fdfc9514800000000000000f770e9cc2800000000000003187ad7e4b <|
  consChunk 288 0x8000000000000000075ed9d380000000000000013ecf8bc580000000000000010eb256e8 <|
  consChunk 288 0x80000000000000004ff8ef3180000000000000006289bee18000000000000000c729517b <|
  consChunk 288 0x80000000000000000782c03a8000000000000001518b9309800000000000000013b29951 <|
  consChunk 288 0x80000000000000005c86a284800000000000000025ed2380800000000000000195f516f1 <|
  consChunk 288 0x80000000000000000156de2880000000000000003d1297a9800000000000000071755e83 <|
  0x80000000000056019f5a849a8000000000000ec11889825780000000000000000a0492e4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5711` pass. -/
theorem node5711_first : firstCheck 5711 node5711 = true := by
  cega

/-- The fields `13` to `24` of the node `5711` pass. -/
theorem node5711_second : fieldsCheck 13 12 5711 node5711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
