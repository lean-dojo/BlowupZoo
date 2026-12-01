/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0321
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2664` to `2671` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2664` to `2671`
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

* `node2664` to `node2671`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2664_first`, `_second` to `node2671_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2664`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2664 : ℕ :=
  consChunk 288 0x7fffffffffffffc944dc88387fffffffffffff9953b5efb3800000000000002221604f15 <|
  consChunk 288 0x7fffffffffffffe1be627b17800000000000001f6f3a5944800000000000002ed2b9b6df <|
  consChunk 288 0x800000000000001213e33e9d7ffffffffffffff55d1445c2800000000000001216166992 <|
  consChunk 288 0x7ffffffffffffffb309ee692800000000000000aec6ed5567ffffffffffffff451271df3 <|
  consChunk 288 0x80000000000000079769c2ab8000000000000005289412a77ffffffffffffff9d91cc3f5 <|
  consChunk 288 0x8000000000000001c7f7059a7ffffffffffffffac281bc837fffffffffffffff393f7e6c <|
  consChunk 288 0x8000000000000001292f193b7ffffffffffffffb79108c028000000000000003b25c0883 <|
  consChunk 288 0x800000000000000346eca7d0800000000000000089ecac798000000000000003a1a177b7 <|
  consChunk 288 0x8000000000b213666fbee7968000000000f6f8046860c7687ffffffffffffffffd9c5693 <|
  consChunk 288 0x800000000011109900fa19518000000000227b8515949efb8000000000310f5ec24268e1 <|
  consChunk 288 0x800000000001ce755d759554800000000005cb46014bc58c80000000000e0b7e4f32edef <|
  consChunk 288 0x800000000001cf24832ba4b380000000000262f4c4c3d51a8000000000050d0e17aec017 <|
  consChunk 288 0x8000000000006eea385c77c0800000000000ba75baab039c8000000000005b924d11bd97 <|
  consChunk 288 0x8000000000007923815fc6da800000000000034ee23d2d66800000000000d6afb0658681 <|
  consChunk 288 0x8000000000004b386fbced6c8000000000003a63ff27bf8e80000000000013243c8ed975 <|
  consChunk 288 0x800000000000014ee8bfddbe8000000000003cf2cca3a84580000000000004d2a31b3877 <|
  consChunk 288 0x800000000000000165fecd5b800000000000003a972d9a2280000000000028e70f7787f1 <|
  0x800000000000b7aa70c946108000000000003dc72d50becb800000000000000027560d48

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2664` pass. -/
theorem node2664_first : firstCheck 2664 node2664 = true := by
  cega

/-- The fields `13` to `24` of the node `2664` pass. -/
theorem node2664_second : fieldsCheck 13 12 2664 node2664 = true := by
  cega

/-- The stored value of the node `2665`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2665 : ℕ :=
  consChunk 288 0x7fffffffffffffc88f3ac0107fffffffffffff97f588e77180000000000000229608308b <|
  consChunk 288 0x7fffffffffffffe1568d7262800000000000001fd7be02b2800000000000002f7298f7f3 <|
  consChunk 288 0x800000000000001251d76d0b7ffffffffffffff536b25ff580000000000000125197f1f2 <|
  consChunk 288 0x7ffffffffffffffb1f251235800000000000000b12046ce67ffffffffffffff42a066a39 <|
  consChunk 288 0x8000000000000007b23698df800000000000000539dd3ea47ffffffffffffff9c54ea7f8 <|
  consChunk 288 0x8000000000000001cd6531ef7ffffffffffffffab0f79dad7fffffffffffffff373a6490 <|
  consChunk 288 0x80000000000000012d28377b7ffffffffffffffb68ca21c78000000000000003be7e3ac1 <|
  consChunk 288 0x800000000000000352585ee880000000000000008b9773448000000000000003ad78a012 <|
  consChunk 288 0x8000000000b457920eb5da438000000000f8c36207457a5b7ffffffffffffffffe06b336 <|
  consChunk 288 0x80000000001148f0bdf10ac5800000000022ed5dc6cb3884800000000031afba8b3faca3 <|
  consChunk 288 0x800000000001d48f8d30b1b0800000000005de8f64b9757680000000000e3a3063c9e734 <|
  consChunk 288 0x800000000001d53c3ca84eed8000000000026afad27e08248000000000051df2f5401997 <|
  consChunk 288 0x8000000000007050a1ca8fdb800000000000bcf1ef4ce83b8000000000005cd530fbfb52 <|
  consChunk 288 0x8000000000007ab6da9823558000000000000359202be8ba800000000000d98cb91d6334 <|
  consChunk 288 0x8000000000004c3da77ee4608000000000003b1f7b9c7000800000000000136b596753d4 <|
  consChunk 288 0x80000000000001526ea700f98000000000003dbd969e73e480000000000004e177ed8c4e <|
  consChunk 288 0x80000000000000016b8ba471800000000000003c1085279f800000000000296f5001665f <|
  0x800000000000b813b4c7f9808000000000003e0c2cad947080000000000000002779777b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2665` pass. -/
theorem node2665_first : firstCheck 2665 node2665 = true := by
  cega

/-- The fields `13` to `24` of the node `2665` pass. -/
theorem node2665_second : fieldsCheck 13 12 2665 node2665 = true := by
  cega

/-- The stored value of the node `2666`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2666 : ℕ :=
  consChunk 288 0x7fffffffffffffc7d79868127fffffffffffff969307d38580000000000000230bea2aad <|
  consChunk 288 0x7fffffffffffffe0ed8e666080000000000000204157db97800000000000003014550f2e <|
  consChunk 288 0x8000000000000012906ff48a7ffffffffffffff50fd4af2480000000000000128da4d950 <|
  consChunk 288 0x7ffffffffffffffb0d7e6dd5800000000000000b37f9a9247ffffffffffffff4028e43c7 <|
  consChunk 288 0x8000000000000007cd4b026980000000000000054b5feff97ffffffffffffff9b16079c7 <|
  consChunk 288 0x8000000000000001d2cfe8427ffffffffffffffa9f4150c97fffffffffffffff352788cf <|
  consChunk 288 0x800000000000000131380cd17ffffffffffffffb585877e18000000000000003cac762f7 <|
  consChunk 288 0x80000000000000035de792ab80000000000000008d50c6928000000000000003b96bb69c <|
  consChunk 288 0x8000000000b6a21e9318d6f58000000000fa924efdac76ab7ffffffffffffffffe6d713c <|
  consChunk 288 0x80000000001181c548f3799d800000000023604d0b765cdf80000000003251a0152098ee <|
  consChunk 288 0x800000000001dab95b41c18f800000000005f1fbe1aba8e680000000000e6948ffe8c63f <|
  consChunk 288 0x800000000001db5dba40f48a800000000002730cad654b6d8000000000052ef6b4e25605 <|
  consChunk 288 0x80000000000071bb8c1cc5f4800000000000bf70fd99e37f8000000000005e19bb359d0f <|
  consChunk 288 0x8000000000007c4d37d981d88000000000000363c7f2d67e800000000000dc6e4a2855db <|
  consChunk 288 0x8000000000004d4456ce1fb18000000000003bdd51df273480000000000013b2688ae909 <|
  consChunk 288 0x80000000000001562784e0b18000000000003e89f5d5855e80000000000004f0c2f67573 <|
  consChunk 288 0x8000000000000001712fa2d1800000000000003d9b6971b280000000000029f8e383d9a5 <|
  0x800000000000b87d425d3ca98000000000003e5185d5400f8000000000000000279d0e7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2666` pass. -/
theorem node2666_first : firstCheck 2666 node2666 = true := by
  cega

/-- The fields `13` to `24` of the node `2666` pass. -/
theorem node2666_second : fieldsCheck 13 12 2666 node2666 = true := by
  cega

/-- The stored value of the node `2667`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2667 : ℕ :=
  consChunk 288 0x7fffffffffffffc71e2cb9af7fffffffffffff952c6350cc800000000000002382cfda41 <|
  consChunk 288 0x7fffffffffffffe083925e958000000000000020abd7a2118000000000000030b7bc8490 <|
  consChunk 288 0x8000000000000012cf8610577ffffffffffffff4e8888beb8000000000000012ca133065 <|
  consChunk 288 0x7ffffffffffffffafbbc4c57800000000000000b5e3276e27ffffffffffffff3dae19c26 <|
  consChunk 288 0x8000000000000007e892ade580000000000000055d1e00f47ffffffffffffff99d6aecb3 <|
  consChunk 288 0x8000000000000001d826def47ffffffffffffffa8d69e2a27fffffffffffffff32fd12ef <|
  consChunk 288 0x800000000000000135678fdd7ffffffffffffffb47c977d98000000000000003d738ea4b <|
  consChunk 288 0x8000000000000003699724f580000000000000008f2193ed8000000000000003c5732b99 <|
  consChunk 288 0x8000000000b8f2467466da148000000000fc646e45f8e6847ffffffffffffffffec959c0 <|
  consChunk 288 0x800000000011badf8bd10652800000000023d40035244257800000000032f4a16030f430 <|
  consChunk 288 0x800000000001e0edee1d2b8e800000000006056ffc077d8980000000000e98992ccb37f3 <|
  consChunk 288 0x800000000001e17ecbe597698000000000027b1bb788575080000000000540018fcaafc6 <|
  consChunk 288 0x800000000000732b302660b1800000000000c1ed400a6e0b8000000000005f5d30a7bc30 <|
  consChunk 288 0x8000000000007de4847cdc22800000000000036f23645a5a800000000000df4f6681f828 <|
  consChunk 288 0x8000000000004e4a7df63e1b8000000000003c9da299666580000000000013f83f072ad9 <|
  consChunk 288 0x800000000000015a3cb7eaad8000000000003f56ea0471378000000000000500ceb4612c <|
  consChunk 288 0x800000000000000176eb3147800000000000003f3e2bdc2e8000000000002a836abb48f5 <|
  0x800000000000b8e723664e788000000000003e973e742aca800000000000000027c0cf80

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2667` pass. -/
theorem node2667_first : firstCheck 2667 node2667 = true := by
  cega

/-- The fields `13` to `24` of the node `2667` pass. -/
theorem node2667_second : fieldsCheck 13 12 2667 node2667 = true := by
  cega

/-- The stored value of the node `2668`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2668 : ℕ :=
  consChunk 288 0x7fffffffffffffc6631566667fffffffffffff93c1b1b9fb8000000000000023fa9b33d0 <|
  consChunk 288 0x7fffffffffffffe018b2189c80000000000000211722588280000000000000315cb4fda8 <|
  consChunk 288 0x80000000000000130f03db147ffffffffffffff4c0d503eb800000000000001306caddab <|
  consChunk 288 0x7ffffffffffffffae9e883ab800000000000000b849ec58c7ffffffffffffff3b314a4e2 <|
  consChunk 288 0x80000000000000080402102780000000000000056f18eb967ffffffffffffff9897c8749 <|
  consChunk 288 0x8000000000000001dd605cd87ffffffffffffffa7b779d217fffffffffffffff30b52418 <|
  consChunk 288 0x800000000000000139bc39797ffffffffffffffb3725087b8000000000000003e3d3ecd3 <|
  consChunk 288 0x800000000000000375658f1b8000000000000000910f3c5d8000000000000003d18aa495 <|
  consChunk 288 0x8000000000bb4799cba7b6cc8000000000fe398390a7c8287fffffffffffffffff161eea <|
  consChunk 288 0x800000000011f41e5914df3180000000002448463429b6f5800000000033987cd5073fc9 <|
  consChunk 288 0x800000000001e72a63f2146380000000000618db0426ba9180000000000ec804c9114fb7 <|
  consChunk 288 0x800000000001e799447017bf800000000002831f0986e98380000000000551052b847fe7 <|
  consChunk 288 0x800000000000749fb627b872800000000000c46342265521800000000000609debc56768 <|
  consChunk 288 0x8000000000007f7b7d9e92b4800000000000037b6049bdbb800000000000e22d09e72ae6 <|
  consChunk 288 0x8000000000004f4ee7e0c7198000000000003d60846cdb18800000000000143c2468674b <|
  consChunk 288 0x800000000000015ec77677198000000000004023d74f68698000000000000511c8c3b263 <|
  consChunk 288 0x80000000000000017cbebaae8000000000000040fcd60c928000000000002b0eadd4de93 <|
  0x800000000000b951687646f78000000000003edd62be0597800000000000000027e4b39d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2668` pass. -/
theorem node2668_first : firstCheck 2668 node2668 = true := by
  cega

/-- The fields `13` to `24` of the node `2668` pass. -/
theorem node2668_second : fieldsCheck 13 12 2668 node2668 = true := by
  cega

/-- The stored value of the node `2669`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2669 : ℕ :=
  consChunk 288 0x7fffffffffffffc5a64e43177fffffffffffff9252e680b28000000000000024734e5c27 <|
  consChunk 288 0x7fffffffffffffdfaceb590b800000000000002183394d8b80000000000000320342d9cb <|
  consChunk 288 0x80000000000000134ee9e6337ffffffffffffff498b8c535800000000000001343cb8ea7 <|
  consChunk 288 0x7ffffffffffffffad802f8a3800000000000000bab3e8cfb7ffffffffffffff38b27e430 <|
  consChunk 288 0x80000000000000081f99508b800000000000000581519f297ffffffffffffff975963878 <|
  consChunk 288 0x8000000000000001e27b6f957ffffffffffffffa696a723f7fffffffffffffff2e4f2c90 <|
  consChunk 288 0x80000000000000013e36d3657ffffffffffffffb266b102d8000000000000003f09914bc <|
  consChunk 288 0x800000000000000381535c3d8000000000000000931a61928000000000000003ddb20fa7 <|
  consChunk 288 0x8000000000bda21cf973b51e800000000100118306cbadf27fffffffffffffffff535ba8 <|
  consChunk 288 0x8000000000122d7e77ff6444800000000024bd1bc1a59eff8000000000343d2d8d3a23be <|
  consChunk 288 0x800000000001ed6e8a6621cf8000000000062c3b11966baf80000000000ef7895b495fe6 <|
  consChunk 288 0x800000000001edac7124ff968000000000028b158e4dea348000000000056200074b46a1 <|
  consChunk 288 0x80000000000076192fc49562800000000000c6d29186de0d80000000000061dbc0d3259b <|
  consChunk 288 0x8000000000008111ff551bbd8000000000000388869f55e7800000000000e506e073ed9e <|
  consChunk 288 0x8000000000005051739048f58000000000003e26006a6aec800000000000147dfe8432b9 <|
  consChunk 288 0x8000000000000163cb78e6ef80000000000040f0aba66aae8000000000000523b8066f98 <|
  consChunk 288 0x800000000000000182aaabf18000000000000042d89041be8000000000002b9aaa682cb3 <|
  0x800000000000b9bc0c2a6f808000000000003f23ed9535ca80000000000000002808bef2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2669` pass. -/
theorem node2669_first : firstCheck 2669 node2669 = true := by
  cega

/-- The fields `13` to `24` of the node `2669` pass. -/
theorem node2669_second : fieldsCheck 13 12 2669 node2669 = true := by
  cega

/-- The stored value of the node `2670`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2670 : ℕ :=
  consChunk 288 0x7fffffffffffffc4e7b039ad7fffffffffffff90dfd0fe878000000000000024ed0c948e <|
  consChunk 288 0x7fffffffffffffdf402007628000000000000021f03b0ede8000000000000032ab8a3644 <|
  consChunk 288 0x80000000000000138f4ffd7c7ffffffffffffff47029d5558000000000000013812d8bf2 <|
  consChunk 288 0x7ffffffffffffffac6014df9800000000000000bd22261297ffffffffffffff36307849d <|
  consChunk 288 0x80000000000000083b64b1c2800000000000000593c874187ffffffffffffff961aad983 <|
  consChunk 288 0x8000000000000001e7803e477ffffffffffffffa573bc42d7fffffffffffffff2bd01d0a <|
  consChunk 288 0x800000000000000142d349177ffffffffffffffb15932f818000000000000003fd888e0b <|
  consChunk 288 0x80000000000000038d6331cf8000000000000000953eb8b58000000000000003e9edcae0 <|
  consChunk 288 0x8000000000c0024e5cbad860800000000101ec96a5a8203b7fffffffffffffffff84bc3b <|
  consChunk 288 0x800000000012671c3e821e1080000000002532adb2836139800000000034e2ee92f18be4 <|
  consChunk 288 0x800000000001f3bd0235f32f8000000000063f9dcdc85cf780000000000f273f5e167f7d <|
  consChunk 288 0x800000000001f3bd61c656bd80000000000293066d99b04f80000000000572fe231cd64a <|
  consChunk 288 0x800000000000779796f06905800000000000c93de7c995f98000000000006318101e5483 <|
  consChunk 288 0x80000000000082a9142001cd800000000000039676969f43800000000000e7df6935e2d1 <|
  consChunk 288 0x800000000000515321c2c3568000000000003eee118ffe0f80000000000014be5a729910 <|
  consChunk 288 0x800000000000016935f92e0f80000000000041bde69a6d0980000000000005367ad70d5a <|
  consChunk 288 0x800000000000000188af74168000000000000044cf746a168000000000002c2796155be0 <|
  0x800000000000ba270019ad1c8000000000003f6ad6095df88000000000000000282cf80a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2670` pass. -/
theorem node2670_first : firstCheck 2670 node2670 = true := by
  cega

/-- The fields `13` to `24` of the node `2670` pass. -/
theorem node2670_second : fieldsCheck 13 12 2670 node2670 = true := by
  cega

/-- The stored value of the node `2671`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2671 : ℕ :=
  consChunk 288 0x7fffffffffffffc426f7d4207fffffffffffff8f6823190d80000000000000256813f057 <|
  consChunk 288 0x7fffffffffffffded21b5a1c80000000000000225e5dfdc4800000000000003355c90bc9 <|
  consChunk 288 0x8000000000000013d060dbc47ffffffffffffff4471729cd8000000000000013bf1d30d7 <|
  consChunk 288 0x7ffffffffffffffab3d0cf40800000000000000bf96867f27ffffffffffffff33a8f1440 <|
  consChunk 288 0x8000000000000008577a57ea8000000000000005a67d41117ffffffffffffff94da1c20b <|
  consChunk 288 0x8000000000000001ec7e60127ffffffffffffffa44df9b437fffffffffffffff294164f9 <|
  consChunk 288 0x8000000000000001478988687ffffffffffffffb048e48ec80000000000000040aa21610 <|
  consChunk 288 0x8000000000000003999962f880000000000000009773f0278000000000000003f645d453 <|
  consChunk 288 0x8000000000c2691175525d59800000000103cb17d4fe9efa7fffffffffffffffffb143ea <|
  consChunk 288 0x800000000012a12e414f6122800000000025a950c510ec5d8000000000358a30261aded1 <|
  consChunk 288 0x800000000001fa1ac476cc61800000000006531dd2e34a4680000000000f5755a3f113b1 <|
  consChunk 288 0x800000000001f9d5ebed40c58000000000029affa5aef4c28000000000058416aef44cab <|
  consChunk 288 0x800000000000791ad20e409e800000000000cbaaa106c53e800000000000645580875888 <|
  consChunk 288 0x8000000000008442c1ef013c80000000000003a4eedcddb8800000000000eabb795ff041 <|
  consChunk 288 0x8000000000005255e292fd098000000000003fb8a75e3a5580000000000014fe4ffeefdf <|
  consChunk 288 0x800000000000016ee146eb27800000000000428c813f90928000000000000549cdbf6a63 <|
  consChunk 288 0x80000000000000018ecd84438000000000000046dcd43f2c8000000000002cb5d4e3ae3a <|
  0x800000000000ba92369b8e5e8000000000003fb212189cd780000000000000002851660a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2671` pass. -/
theorem node2671_first : firstCheck 2671 node2671 = true := by
  cega

/-- The fields `13` to `24` of the node `2671` pass. -/
theorem node2671_second : fieldsCheck 13 12 2671 node2671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
