/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0312
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `2592` to `2599` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `2592` to `2599`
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

* `node2592` to `node2599`: the stored value of a node, `54` signed slots of
  width `96`.
* `node2592_first`, `_second` to `node2599_first`, `_second`: the two tests of a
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

/-- The stored value of the node `2592`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2592 : ℕ :=
  consChunk 288 0x7fffffffffffffea9f0769fb7fffffffffffffd8b5c18eed800000000000000cf00d8415 <|
  consChunk 288 0x7ffffffffffffff46c4dfd7c800000000000000c4a47292a8000000000000011f351c3e9 <|
  consChunk 288 0x8000000000000006f1670a6c7ffffffffffffffc16574e69800000000000000725688fcf <|
  consChunk 288 0x7ffffffffffffffe3755499e8000000000000004307ee2087ffffffffffffffb6d117f59 <|
  consChunk 288 0x8000000000000002dc41de148000000000000001fdfdf4697ffffffffffffffd852fed01 <|
  consChunk 288 0x8000000000000000c15ef3747ffffffffffffffdf47a2bd77fffffffffffffffac28b6b4 <|
  consChunk 288 0x80000000000000006d0ba6bc7ffffffffffffffe50572fec8000000000000001729ba74f <|
  consChunk 288 0x80000000000000013d060ee6800000000000000034f88338800000000000000170d7a38b <|
  consChunk 288 0x80000000004734526aef017680000000009563648c1f4def7ffffffffffffffff9a3b21b <|
  consChunk 288 0x800000000006c664a9770f4980000000000da3ff9c6fc1bc8000000000138a8fcaf7613e <|
  consChunk 288 0x800000000000b5c92be570b18000000000024d819c3eeaa38000000000058c149ff4199d <|
  consChunk 288 0x800000000000b7103d00b230800000000000f26f912e2c9e800000000001ffb7e96a00b3 <|
  consChunk 288 0x8000000000002bf1913aa5aa80000000000049e4a8e831458000000000002354f0df977d <|
  consChunk 288 0x80000000000030083fefd39f80000000000001413d37aa118000000000005414b215d4e4 <|
  consChunk 288 0x8000000000001d34dd39e321800000000000173f6ad5c0d780000000000007693cb99244 <|
  consChunk 288 0x8000000000000083ee2f047a800000000000183096acb39e80000000000001da41b337c1 <|
  consChunk 288 0x800000000000000078d4e0c1800000000000000a8b45eeeb800000000000100f97e5e6a4 <|
  0x8000000000009ce42f5c30b48000000000002d7ee6fd209c80000000000000001ecaf9da

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2592` pass. -/
theorem node2592_first : firstCheck 2592 node2592 = true := by
  cega

/-- The fields `13` to `24` of the node `2592` pass. -/
theorem node2592_second : fieldsCheck 13 12 2592 node2592 = true := by
  cega

/-- The stored value of the node `2593`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2593 : ℕ :=
  consChunk 288 0x7fffffffffffffea55fc4df67fffffffffffffd82d0bf7ff800000000000000d1db83411 <|
  consChunk 288 0x7ffffffffffffff4444871d6800000000000000c7416e78b800000000000001231742c8f <|
  consChunk 288 0x8000000000000007093b26787ffffffffffffffc085e951580000000000000073d653189 <|
  consChunk 288 0x7ffffffffffffffe311ec9db80000000000000043eda5f8d7ffffffffffffffb5dadcf92 <|
  consChunk 288 0x8000000000000002e62e1f43800000000000000204e9fb317ffffffffffffffd7d12a37f <|
  consChunk 288 0x8000000000000000c3acb68b7ffffffffffffffded8a100d7fffffffffffffffaafff135 <|
  consChunk 288 0x80000000000000006eaa84707ffffffffffffffe4a7537d7800000000000000177961187 <|
  consChunk 288 0x8000000000000001415b978a800000000000000035c3d4a7800000000000000175aca5d1 <|
  consChunk 288 0x800000000048200a22a71b18800000000096671d37ae44c87ffffffffffffffff989ae7b <|
  consChunk 288 0x800000000006dcd951ccb82580000000000dd196f452e4e0800000000013cb8c2d3e0cf8 <|
  consChunk 288 0x800000000000b8229c02bb4f800000000002550dba2a07fc8000000000059e8ac5ada3b7 <|
  consChunk 288 0x800000000000b967a3226cfb800000000000f583b8d437a9800000000002064bd2225fae <|
  consChunk 288 0x8000000000002c87550e5c4b8000000000004ad20183e93580000000000023c911c3fc9a <|
  consChunk 288 0x80000000000030a66b538f48800000000000014640bb0a6780000000000055298ceb7742 <|
  consChunk 288 0x8000000000001d9519ba9a07800000000000178e4d33e0d9800000000000077ffe463998 <|
  consChunk 288 0x80000000000000860b6bc051800000000000188035b0746880000000000001e1601d2744 <|
  consChunk 288 0x80000000000000007aa5c769800000000000000ad224d6a48000000000001045ac10b748 <|
  0x8000000000009d3a836639788000000000002daf7596785280000000000000001ee57dfa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2593` pass. -/
theorem node2593_first : firstCheck 2593 node2593 = true := by
  cega

/-- The fields `13` to `24` of the node `2593` pass. -/
theorem node2593_second : fieldsCheck 13 12 2593 node2593 = true := by
  cega

/-- The stored value of the node `2594`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2594 : ℕ :=
  consChunk 288 0x7fffffffffffffea0bab971d7fffffffffffffd7a23332bd800000000000000d4c4fc8a9 <|
  consChunk 288 0x7ffffffffffffff41b770fc3800000000000000c9eb81e8b800000000000001270b572db <|
  consChunk 288 0x80000000000000072198e9287ffffffffffffffbfa1f02fe800000000000000755ec8a8d <|
  consChunk 288 0x7ffffffffffffffe2ab8aed480000000000000044d8f52517ffffffffffffffb4de4f4d5 <|
  consChunk 288 0x8000000000000002f05a94ed80000000000000020beb74f37ffffffffffffffd74b8aec8 <|
  consChunk 288 0x8000000000000000c617f5037ffffffffffffffde672d0d67fffffffffffffffa9e1a2e4 <|
  consChunk 288 0x80000000000000007042d5167ffffffffffffffe446a1ab780000000000000017c9f7785 <|
  consChunk 288 0x800000000000000145c5393a800000000000000036856aad80000000000000017a9c3409 <|
  consChunk 288 0x8000000000490fdcef26d4a68000000000976d3aa08191fb7ffffffffffffffff979cb9a <|
  consChunk 288 0x800000000006f3e284ce470380000000000e00362a77f0128000000000140df2ad4aa3c7 <|
  consChunk 288 0x800000000000ba8ab4e851a38000000000025cd7cd18fe3e800000000005b17e362328e2 <|
  consChunk 288 0x800000000000bbd4a00e0427800000000000f8b5c8b9d0758000000000020d15dd94e46b <|
  consChunk 288 0x8000000000002d1ebbb2d95c8000000000004bca02ee07bc800000000000244284b66a03 <|
  consChunk 288 0x800000000000314972a70a72800000000000014af1e9eb808000000000005648d6b7789d <|
  consChunk 288 0x8000000000001df95a00d1d480000000000017de0686282180000000000007989c811597 <|
  consChunk 288 0x8000000000000087f66f3c3480000000000018d23542b6d080000000000001e82fb3060c <|
  consChunk 288 0x80000000000000007c7db664800000000000000b1266f6b8800000000000107cf95f96ba <|
  0x8000000000009d911cc4e91c8000000000002de044b8731980000000000000001f0013e0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2594` pass. -/
theorem node2594_first : firstCheck 2594 node2594 = true := by
  cega

/-- The fields `13` to `24` of the node `2594` pass. -/
theorem node2594_second : fieldsCheck 13 12 2594 node2594 = true := by
  cega

/-- The stored value of the node `2595`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2595 : ℕ :=
  consChunk 288 0x7fffffffffffffe9c004c6ee7fffffffffffffd715234124800000000000000d7be2ea1f <|
  consChunk 288 0x7ffffffffffffff3f1cd3605800000000000000cca37f6a18000000000000012b124a885 <|
  consChunk 288 0x80000000000000073a8a773d7ffffffffffffffbeb947eba80000000000000076f0940f8 <|
  consChunk 288 0x7ffffffffffffffe241ea5db80000000000000045ca4e9997ffffffffffffffb3dae4026 <|
  consChunk 288 0x8000000000000002facc79988000000000000002130263147ffffffffffffffd6c1c29b9 <|
  consChunk 288 0x8000000000000000c8a460b17ffffffffffffffddf3190457fffffffffffffffa8cff681 <|
  consChunk 288 0x800000000000000071d2b4717ffffffffffffffe3e324fc9800000000000000181b7cbee <|
  consChunk 288 0x80000000000000014a43ea968000000000000000373b55f780000000000000017fa83e22 <|
  consChunk 288 0x80000000004a0406f7c8692a80000000009875e4aa2512df7ffffffffffffffff975b10a <|
  consChunk 288 0x8000000000070b8ebbadc4f980000000000e2ff36194cf5880000000001451e17fb57808 <|
  consChunk 288 0x800000000000bd02cc6b126780000000000264e6c92df808800000000005c4fb1051f7d6 <|
  consChunk 288 0x800000000000be59b9d70be6800000000000fc0965a119ba800000000002141bfeea16a3 <|
  consChunk 288 0x8000000000002db7c08c2c6f8000000000004cce123d8abd80000000000024c1f3c29fb8 <|
  consChunk 288 0x80000000000031f1dd79d158800000000000014f3eb1fb3a8000000000005773ca742cc5 <|
  consChunk 288 0x8000000000001e621b20725e800000000000182e93b2798d80000000000007b35f877872 <|
  consChunk 288 0x8000000000000089a53a99038000000000001926d74ad81580000000000001ee9ec2bf0e <|
  consChunk 288 0x80000000000000007e5cca31800000000000000b4a5c6bcd80000000000010b59928353b <|
  0x8000000000009de80d19de7f8000000000002e1160bcf80d80000000000000001f1ab3a2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2595` pass. -/
theorem node2595_first : firstCheck 2595 node2595 = true := by
  cega

/-- The fields `13` to `24` of the node `2595` pass. -/
theorem node2595_second : fieldsCheck 13 12 2595 node2595 = true := by
  cega

/-- The stored value of the node `2596`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2596 : ℕ :=
  consChunk 288 0x7fffffffffffffe9730d13837fffffffffffffd685de53d7800000000000000dac6b95f9 <|
  consChunk 288 0x7ffffffffffffff3c74f85f9800000000000000cf6916bcd8000000000000012f2bd3e3d <|
  consChunk 288 0x8000000000000007540b90667ffffffffffffffbdcc04db9800000000000000788b6b0b8 <|
  consChunk 288 0x7ffffffffffffffe1d52c1c980000000000000046c180f3c7ffffffffffffffb2d0dabd6 <|
  consChunk 288 0x800000000000000305818a4680000000000000021a2f22fb7ffffffffffffffd633ff124 <|
  consChunk 288 0x8000000000000000cb5002d27ffffffffffffffdd7c785747fffffffffffffffa7c9a9ac <|
  consChunk 288 0x8000000000000000735b45d27ffffffffffffffe37cf6e0b800000000000000186df4d5a <|
  consChunk 288 0x80000000000000014ed75292800000000000000037e6b5f9800000000000000184cff219 <|
  consChunk 288 0x80000000004afc79b98ec6928000000000998122c021167b7ffffffffffffffff97c833a <|
  consChunk 288 0x80000000000723d92211107d80000000000e60c745f05d2b800000000014974fb00906c5 <|
  consChunk 288 0x800000000000bf8a7b306b0b8000000000026d38253b72be800000000005d8fcf3b3327e <|
  consChunk 288 0x800000000000c0f5f4824d32800000000000ff7d308b06dd8000000000021b5bea9d3234 <|
  consChunk 288 0x8000000000002e526d8e019a8000000000004ddda90690b4800000000000254716ec04b2 <|
  consChunk 288 0x800000000000329f7a7e0fb280000000000001532e8220b480000000000058a9ea5457b6 <|
  consChunk 288 0x8000000000001ecf298ade12800000000000187ffa42d2da80000000000007d02c103d0c <|
  consChunk 288 0x800000000000008b1c8081b0800000000000197e04bf10d880000000000001f4b5abd54a <|
  consChunk 288 0x800000000000000080431fc9800000000000000b7ab7cd3180000000000010ef823c6c82 <|
  0x8000000000009e3f4297d6688000000000002e42be917b1a80000000000000001f356536

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2596` pass. -/
theorem node2596_first : firstCheck 2596 node2596 = true := by
  cega

/-- The fields `13` to `24` of the node `2596` pass. -/
theorem node2596_second : fieldsCheck 13 12 2596 node2596 = true := by
  cega

/-- The stored value of the node `2597`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2597 : ℕ :=
  consChunk 288 0x7fffffffffffffe924dde8637fffffffffffffd5f47b4cb9800000000000000dddd09591 <|
  consChunk 288 0x7ffffffffffffff39c12b92c800000000000000d23ae86e5800000000000001335685724 <|
  consChunk 288 0x80000000000000076e0a85ca7ffffffffffffffbcda8b8888000000000000007a2e1ef51 <|
  consChunk 288 0x7ffffffffffffffe165d0b8780000000000000047bdc142d7ffffffffffffffb1c13053d <|
  consChunk 288 0x80000000000000031070852f800000000000000221726b477ffffffffffffffd5a2f1140 <|
  consChunk 288 0x8000000000000000ce139a267ffffffffffffffdd039b68d7fffffffffffffffa6ca45f1 <|
  consChunk 288 0x800000000000000074e083177ffffffffffffffe3147d4e480000000000000018c1684dc <|
  consChunk 288 0x8000000000000001537de2938000000000000000388b867280000000000000018a0feac3 <|
  consChunk 288 0x80000000004bf8e046f695a280000000009a8edad514754c7ffffffffffffffff98b0b58 <|
  consChunk 288 0x8000000000073caa98ac166880000000000e928eaea07d0d800000000014de0f2786ee86 <|
  consChunk 288 0x800000000000c21fb345581b80000000000275c05ac34d31800000000005ed6fe94762bb <|
  consChunk 288 0x800000000000c3a5027e9283800000000001030b09ae0a8e80000000000222cb8a7bf771 <|
  consChunk 288 0x8000000000002eeeda9752d88000000000004ef66e465d2e80000000000025d0c1ddc10c <|
  consChunk 288 0x8000000000003351697c8da58000000000000156e0e9caf480000000000059e917f72f31 <|
  consChunk 288 0x8000000000001f3faaf038ac80000000000018d24810adfd80000000000007ee881bf273 <|
  consChunk 288 0x800000000000008c6eb6b7cb80000000000019d7526c6a7e80000000000001fa95533113 <|
  consChunk 288 0x80000000000000008230d4ae800000000000000ba65d677b800000000000112a8b218347 <|
  0x8000000000009e96a5f798538000000000002e7450b713c080000000000000001f503221

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2597` pass. -/
theorem node2597_first : firstCheck 2597 node2597 = true := by
  cega

/-- The fields `13` to `24` of the node `2597` pass. -/
theorem node2597_second : fieldsCheck 13 12 2597 node2597 = true := by
  cega

/-- The stored value of the node `2598`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2598 : ℕ :=
  consChunk 288 0x7fffffffffffffe8d59ef2f07fffffffffffffd5611fafac800000000000000e0feb2fdc <|
  consChunk 288 0x7ffffffffffffff37036eb1e800000000000000d516d52ae80000000000000137902252d <|
  consChunk 288 0x8000000000000007886c25d97ffffffffffffffbbe57943c8000000000000007bd6df42d <|
  consChunk 288 0x7ffffffffffffffe0f49c27d80000000000000048bdd79f57ffffffffffffffb0ad67c22 <|
  consChunk 288 0x80000000000000031b8b32ca800000000000000228cd35af7ffffffffffffffd50fa660b <|
  consChunk 288 0x8000000000000000d0e422ff7ffffffffffffffdc88fdc217fffffffffffffffa5cb0e41 <|
  consChunk 288 0x800000000000000076686bfb7ffffffffffffffe2aa547218000000000000001915e3460 <|
  consChunk 288 0x8000000000000001583534f08000000000000000392fcbdc80000000000000018f62efb9 <|
  consChunk 288 0x80000000004cf8b2f062608280000000009b9ed7a6f1b9cf7ffffffffffffffff99c63ec <|
  consChunk 288 0x80000000000755deafe75dee80000000000ec5124d4726db80000000001525d6c8ba28a9 <|
  consChunk 288 0x800000000000c4bf329546318000000000027e6d5737229e8000000000060234ae986295 <|
  consChunk 288 0x800000000000c6602c6d14cb80000000000106a9596fc87f8000000000022a5b20ec5781 <|
  consChunk 288 0x8000000000002f8d29b81bd48000000000005014b363165f800000000000265d227b0465 <|
  consChunk 288 0x80000000000034064b0cbdcb800000000000015a869f845a8000000000005b2e065cfd1b <|
  consChunk 288 0x8000000000001fb24bec9d3280000000000019259110391b800000000000080db387d9a0 <|
  consChunk 288 0x800000000000008db7e631678000000000001a3217df006f80000000000002006ffa395b <|
  consChunk 288 0x8000000000000000842606e8800000000000000bd18f3cca8000000000001166733b7e9b <|
  0x8000000000009eee30c9bfb48000000000002ea613b13b4280000000000000001f6b1d2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2598` pass. -/
theorem node2598_first : firstCheck 2598 node2598 = true := by
  cega

/-- The fields `13` to `24` of the node `2598` pass. -/
theorem node2598_second : fieldsCheck 13 12 2598 node2598 = true := by
  cega

/-- The stored value of the node `2599`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node2599 : ℕ :=
  consChunk 288 0x7fffffffffffffe8857cf8cd7fffffffffffffd4cbf64531800000000000000e428fe5b6 <|
  consChunk 288 0x7ffffffffffffff343e0531c800000000000000d7fa783a88000000000000013bd622fd9 <|
  consChunk 288 0x8000000000000007a311cbbf7ffffffffffffffbaed7ff468000000000000007d83a072d <|
  consChunk 288 0x7ffffffffffffffe0826aa9580000000000000049c0644357ffffffffffffffaf9734fb5 <|
  consChunk 288 0x800000000000000326c18c65800000000000000230409a157ffffffffffffffd47b4ed72 <|
  consChunk 288 0x8000000000000000d3b5376a7ffffffffffffffdc0d2a9437fffffffffffffffa4c46f2f <|
  consChunk 288 0x800000000000000077f9c1327ffffffffffffffe23f2c2ec800000000000000196b73882 <|
  consChunk 288 0x80000000000000015cfa9c00800000000000000039da4afe800000000000000194c31e4b <|
  consChunk 288 0x80000000004dfb5643af26c580000000009cb0d50421e7a87ffffffffffffffff9ab0614 <|
  consChunk 288 0x8000000000076f4b97608c3e80000000000ef812d8fe4f8c8000000000156e528c33e970 <|
  consChunk 288 0x800000000000c7653a0f67e0800000000002872a616745be800000000006172783d2ba7c <|
  consChunk 288 0x800000000000c91fc28ecd6e8000000000010a4d1ec29df980000000000231f8ae3ebf0b <|
  consChunk 288 0x800000000000302d811fbb7080000000000051343d2edf8380000000000026ea244f0c62 <|
  consChunk 288 0x80000000000034bc8c704495800000000000015e56bee1b28000000000005c74ef42a482 <|
  consChunk 288 0x800000000000202588a16ed98000000000001979eba574bb800000000000082cd04b58ac <|
  consChunk 288 0x800000000000008f1762cd058000000000001a8d93bd31b780000000000002067e40d691 <|
  consChunk 288 0x80000000000000008622d50f800000000000000c00d3960e80000000000011a2f0f9f58c <|
  0x8000000000009f45ea6eb9d88000000000002ed80bc8687c80000000000000001f8623ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `2599` pass. -/
theorem node2599_first : firstCheck 2599 node2599 = true := by
  cega

/-- The fields `13` to `24` of the node `2599` pass. -/
theorem node2599_second : fieldsCheck 13 12 2599 node2599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
