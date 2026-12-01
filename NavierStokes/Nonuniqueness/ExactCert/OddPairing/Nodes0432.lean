/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0420
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3456` to `3463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3456` to `3463`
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

* `node3456` to `node3463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3456_first`, `_second` to `node3463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3456 : ℕ :=
  consChunk 288 0x80000000000008beae07a8198000000000000ce7f4868c047ffffffffffff273e2dbbbac <|
  consChunk 288 0x80000000000003d2ccba9f087ffffffffffffc5bfb1fcd057ffffffffffffb35dd5f831a <|
  consChunk 288 0x7ffffffffffffe145d4b40c58000000000000112bd052c957ffffffffffffcf4d04b60af <|
  consChunk 288 0x80000000000000b41241996f7ffffffffffffeae579e408c800000000000014bb3137802 <|
  consChunk 288 0x7fffffffffffff457b84156c7fffffffffffff5b02403783800000000000012eecab4e04 <|
  consChunk 288 0x7fffffffffffffe9cbc1d186800000000000009f529815e88000000000000018dbbebc59 <|
  consChunk 288 0x7ffffffffffffffb7c38072780000000000000821bb2cc4d7fffffffffffff72ab418b0e <|
  consChunk 288 0x7fffffffffffffaa411d564a80000000000000119a2860a17fffffffffffff64f5d6b690 <|
  consChunk 288 0x80000004ce1c53a66f4d6d2080000005741faa4df908acd4800000000000000f2c299eb3 <|
  consChunk 288 0x800000009bce40913b465a29800000011df8f8e00fdd788280000002ae5ff172513083ff <|
  consChunk 288 0x800000000838b2f0482062ff800000004f88896876738f0b800000007a3191a282bd19c3 <|
  consChunk 288 0x800000000e2d264be6c1adc580000000169f21132a41383b800000002cd2044e03f55e1a <|
  consChunk 288 0x8000000005291360977ac5138000000009f930bf13193c7080000000046eed2bb117806b <|
  consChunk 288 0x8000000003cf54c8589159a4800000000014797f7d08cc1c8000000006aed219eaa7cf5d <|
  consChunk 288 0x80000000024ec1018b6a884780000000025319130ab0d88c8000000000c4a120537aa0c9 <|
  consChunk 288 0x80000000001b9baf6abbdb978000000003b6c52a46355019800000000046f97d422ec657 <|
  consChunk 288 0x8000000000000004b8d21e338000000000053b148f703de9800000000135b794689bc4a6 <|
  0x80000000000c81b403ef7f3680000000000c8a2961b110998000000000000000101419c9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3456` pass. -/
theorem node3456_first : firstCheck 3456 node3456 = true := by
  cega

/-- The fields `13` to `24` of the node `3456` pass. -/
theorem node3456_second : fieldsCheck 13 12 3456 node3456 = true := by
  cega

/-- The stored value of the node `3457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3457 : ℕ :=
  consChunk 288 0x80000000000008be20e19d768000000000000cdd638004f67ffffffffffff27ed5aa5167 <|
  consChunk 288 0x80000000000003cf7df7783e7ffffffffffffc5bf5b0181f7ffffffffffffb31e7b223d8 <|
  consChunk 288 0x7ffffffffffffe118b10e2d68000000000000112caed9b957ffffffffffffcf4b2a65e73 <|
  consChunk 288 0x80000000000000b3370ca8297ffffffffffffeb0c264bee8800000000000014b7accea09 <|
  consChunk 288 0x7fffffffffffff4351e9ac5d7fffffffffffff5af8776e4f800000000000012f0982a8a7 <|
  consChunk 288 0x7fffffffffffffe9bbdd84df800000000000009f815952708000000000000017d5b69b40 <|
  consChunk 288 0x7ffffffffffffffa3ae90346800000000000008019a480577fffffffffffff72be416839 <|
  consChunk 288 0x7fffffffffffffa90a0df98380000000000000121c583b577fffffffffffff64e8f9e191 <|
  consChunk 288 0x80000004d2e1ee3cccbbcf04800000057850c02a36a3067e800000000000000daca36493 <|
  consChunk 288 0x800000009cb66df2b251a02c80000001200d75633476c1ca80000002b29a7fbbaec24873 <|
  consChunk 288 0x80000000084860de2630019e8000000050008cc346cd0eab800000007aa74f3a8c3e230d <|
  consChunk 288 0x800000000e31775ab72e7e2e8000000016c17807ccb698d9800000002d349e9d26d28e1d <|
  consChunk 288 0x80000000053084e7aab24461800000000a092c8c73cfd7db800000000471e9e4ea9045ac <|
  consChunk 288 0x8000000003d75ffdca05fac8800000000014974799ce9fe68000000006c270e166b6ada7 <|
  consChunk 288 0x80000000024b4dfa6a63d0e9800000000254102837e1ffe58000000000c64e115188e354 <|
  consChunk 288 0x80000000001c51186a3b834d8000000003bc2ee2988ccb0d8000000000477f9cb755e2a9 <|
  consChunk 288 0x8000000000000004a292cb45800000000004fa09f98eb66680000000013c087a0700dd82 <|
  0x80000000000c84570edfc38c80000000000c8cb6c753ea7180000000000000000fe8fa31

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3457` pass. -/
theorem node3457_first : firstCheck 3457 node3457 = true := by
  cega

/-- The fields `13` to `24` of the node `3457` pass. -/
theorem node3457_second : fieldsCheck 13 12 3457 node3457 = true := by
  cega

/-- The stored value of the node `3458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3458 : ℕ :=
  consChunk 288 0x80000000000008bd7d5679048000000000000cd2d7826d797ffffffffffff289ccb1f515 <|
  consChunk 288 0x80000000000003cc31c77d127ffffffffffffc5bebf3bd827ffffffffffffb2e05d96aad <|
  consChunk 288 0x7ffffffffffffe0ec2ad2cde8000000000000112d3170bde7ffffffffffffcf4a8e299eb <|
  consChunk 288 0x80000000000000b25599fdb07ffffffffffffeb32795c0d6800000000000014b528a191b <|
  consChunk 288 0x7fffffffffffff41320c14417fffffffffffff5aeed2de6b800000000000012f11ff923f <|
  consChunk 288 0x7fffffffffffffe999331030800000000000009fb977b6378000000000000016cf22f59a <|
  consChunk 288 0x7ffffffffffffff8f533a7e0800000000000007e1ffdf4457fffffffffffff72d5151342 <|
  consChunk 288 0x7fffffffffffffa7d61500f380000000000000128c6336fe7fffffffffffff64ee32e540 <|
  consChunk 288 0x80000004d7a343a3705bec08800000057c7b0573a1635819800000000000000c2f94ff82 <|
  consChunk 288 0x800000009d9f6ec59f76d36d800000012223b9a91195988280000002b6d4d17214a70cdb <|
  consChunk 288 0x8000000008580796bc787851800000005077d80085bffcfc800000007b1c800130af3743 <|
  consChunk 288 0x800000000e35bdce5152de458000000016e45201859011c5800000002d97be78e5f5c2a0 <|
  consChunk 288 0x800000000537fac8b930a0df800000000a18c7fd87e08ce9800000000474c2e2f56f6a01 <|
  consChunk 288 0x8000000003df9a4b0a60e854800000000014b805f113b0788000000006d62ebd3122f23e <|
  consChunk 288 0x800000000247e7ff2e91ad0b80000000025503c7937729708000000000c80bce4fa1177c <|
  consChunk 288 0x80000000001d071951ec25d98000000003c14864325cf0468000000000480c145566e16d <|
  consChunk 288 0x80000000000000048cbeda6e800000000004c00976091e4980000000014277e49b5204be <|
  0x80000000000c86f0db2bfd2b80000000000c8f3b1f9612c480000000000000000fbe3962

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3458` pass. -/
theorem node3458_first : firstCheck 3458 node3458 = true := by
  cega

/-- The fields `13` to `24` of the node `3458` pass. -/
theorem node3458_second : fieldsCheck 13 12 3458 node3458 = true := by
  cega

/-- The stored value of the node `3459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3459 : ℕ :=
  consChunk 288 0x80000000000008bcc3bf49d88000000000000cc8506fb8477ffffffffffff294c7da281f <|
  consChunk 288 0x80000000000003c8e8809d0b7ffffffffffffc5bddeece947ffffffffffffb2a37990b4f <|
  consChunk 288 0x7ffffffffffffe0c044b95428000000000000112d598966b7ffffffffffffcf4b2808003 <|
  consChunk 288 0x80000000000000b16e66b92a7ffffffffffffeb586a8e6a8800000000000014b3a17c3f2 <|
  consChunk 288 0x7fffffffffffff3f1c5b606a7fffffffffffff5ae54e9bf6800000000000012f06930df6 <|
  consChunk 288 0x7fffffffffffffe964143528800000000000009ffa935a898000000000000015c85dc5e5 <|
  consChunk 288 0x7ffffffffffffff7abbbe600800000000000007c2f8de69a7fffffffffffff72efaf56e5 <|
  consChunk 288 0x7fffffffffffffa6a5f1f60b8000000000000012ea611d057fffffffffffff6504fcdb4d <|
  consChunk 288 0x80000004dc6018139459a77180000005809e45f33827b3dd800000000000000ab5c4b837 <|
  consChunk 288 0x800000009e893d31c1669ea880000001243bb708f32b7b1c80000002bb0ebe32b8446efe <|
  consChunk 288 0x800000000867a5b19a902d988000000050ee6139224ad0e8800000007b911f19c4529eff <|
  consChunk 288 0x800000000e39fba5b034f477800000001707ae9b95712c62800000002dfb5df8026170f7 <|
  consChunk 288 0x80000000053f752a8b88af52800000000a27ff796d771c8880000000047778777ad544bf <|
  consChunk 288 0x8000000003e80372a27c67c5800000000014dbf37353f55d8000000006ea08ab078257a1 <|
  consChunk 288 0x8000000002449176be522993800000000255f3f212bc471d8000000000c9da3913640da0 <|
  consChunk 288 0x80000000001dbd31563699708000000003c6108b2e3ff4208000000000489f2e8d6be703 <|
  consChunk 288 0x8000000000000004775422618000000000048d7eb2724632800000000149047027f974d5 <|
  0x80000000000c89813953365480000000000c91b63a79693380000000000000000f93d6b3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3459` pass. -/
theorem node3459_first : firstCheck 3459 node3459 = true := by
  cega

/-- The fields `13` to `24` of the node `3459` pass. -/
theorem node3459_second : fieldsCheck 13 12 3459 node3459 = true := by
  cega

/-- The stored value of the node `3460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3460 : ℕ :=
  consChunk 288 0x80000000000008bbf4198cbc8000000000000cbdcdcd0afa7ffffffffffff29fc763408d <|
  consChunk 288 0x80000000000003c5a233098e7ffffffffffffc5bcbee857f7ffffffffffffb267d0555b2 <|
  consChunk 288 0x7ffffffffffffe09504b52d78000000000000112d2747b557ffffffffffffcf4cf3be065 <|
  consChunk 288 0x80000000000000b081d79f9e7ffffffffffffeb7df3fa8bf800000000000014b3110ca5c <|
  consChunk 288 0x7fffffffffffff3d115d2d5d7fffffffffffff5adbe851c1800000000000012ee7918d79 <|
  consChunk 288 0x7fffffffffffffe91cec544e80000000000000a0443aa9298000000000000014c1ca2222 <|
  consChunk 288 0x7ffffffffffffff65f1c2c6f800000000000007a490730277fffffffffffff730e049aa4 <|
  consChunk 288 0x7fffffffffffffa57a64702980000000000000133669ea297fffffffffffff652cd81303 <|
  consChunk 288 0x80000004e11820a795c8ba4b8000000584ba3e8bd0656d0a80000000000000093ffb76d5 <|
  consChunk 288 0x800000009f73cf88125e461b80000001265559149bfea8ab80000002bf4812efb355aa78 <|
  consChunk 288 0x8000000008773978240696018000000051641c04274b7ba0800000007c05243774664838 <|
  consChunk 288 0x800000000e3e32331834b66b80000000172b8c6aaafe82bc800000002e5f7555e798f20b <|
  consChunk 288 0x800000000546f436808793e7800000000a36cefae2a10e5680000000047a0ac46e53a66c <|
  consChunk 288 0x8000000003f09b0cb19b40a780000000001503482eaa40058000000006fdfb2d992cadf3 <|
  consChunk 288 0x8000000002414c90b3477ff4800000000256e0ab339d88118000000000cbb92d5e6bae6c <|
  consChunk 288 0x80000000001e72e4a6d553748000000003ca865085e31efc8000000000493937a9330d1c <|
  consChunk 288 0x80000000000000046250865780000000000462c7aa0bcf2180000000014fac8f021a9d0a <|
  0x80000000000c8c07e126278f80000000000c9427cf52c3b080000000000000000f69d17c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3460` pass. -/
theorem node3460_first : firstCheck 3460 node3460 = true := by
  cega

/-- The fields `13` to `24` of the node `3460` pass. -/
theorem node3460_second : fieldsCheck 13 12 3460 node3460 = true := by
  cega

/-- The stored value of the node `3461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3461 : ℕ :=
  consChunk 288 0x80000000000008bb0e03e86a8000000000000cb34ebed6ff7ffffffffffff2aacbe966b9 <|
  consChunk 288 0x80000000000003c25ea7f3887ffffffffffffc5bb68b13877ffffffffffffb22d685b0e1 <|
  consChunk 288 0x7ffffffffffffe06a73fd1638000000000000112c997f4887ffffffffffffcf4ff0cc8a8 <|
  consChunk 288 0x80000000000000af903915817ffffffffffffeba31255daf800000000000014b36de272d <|
  consChunk 288 0x7fffffffffffff3b11aca3067fffffffffffff5ad29fea6e800000000000012eb532ed6f <|
  consChunk 288 0x7fffffffffffffe8c43fb3b080000000000000a095ea25468000000000000013bbd37f63 <|
  consChunk 288 0x7ffffffffffffff50fe5cb7380000000000000786d008be87fffffffffffff73300b8d85 <|
  consChunk 288 0x7fffffffffffffa4542c5e52800000000000001370961cee7fffffffffffff65654b04a3 <|
  consChunk 288 0x80000004e5cb0d4c1a3828178000000588cea786dd1ff33a8000000000000007cf03e80b <|
  consChunk 288 0x80000000a05f1a4a24061374800000012870888b7642fe2980000002c3809836a58ad2c1 <|
  consChunk 288 0x800000000886c1119fdc31df8000000051d8fae7c552d7b1800000007c7885962ec9e7af <|
  consChunk 288 0x800000000e4262809ec2bf7280000000174fe9828b79af2f800000002ec3fbdccf250626 <|
  consChunk 288 0x80000000054e7816726bf305800000000a453262c193b86980000000047c79dcc2e209b8 <|
  consChunk 288 0x8000000003f9609893c4ede48000000000152e3be3623f2b800000000712027a2e127845 <|
  consChunk 288 0x80000000023e1b57c96069c8800000000257c9f7bf0062ce8000000000cda887acf9e0ab <|
  consChunk 288 0x80000000001f27becd73fb088000000003cea8d8d2e55366800000000049da7a720ea090 <|
  consChunk 288 0x80000000000000044db1f5be8000000000044033bf7860ea8000000001566e8d6eaab5ca <|
  0x80000000000c8e848561b11d80000000000c968f906469f480000000000000000f402914

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3461` pass. -/
theorem node3461_first : firstCheck 3461 node3461 = true := by
  cega

/-- The fields `13` to `24` of the node `3461` pass. -/
theorem node3461_second : fieldsCheck 13 12 3461 node3461 = true := by
  cega

/-- The stored value of the node `3462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3462 : ℕ :=
  consChunk 288 0x80000000000008ba10cf89838000000000000ca8d21a76867ffffffffffff2b5d6536d27 <|
  consChunk 288 0x80000000000003bf1d6f62347ffffffffffffc5b9e990c9c7ffffffffffffb1f44c4f32a <|
  consChunk 288 0x7ffffffffffffe0409e53f1f8000000000000112badfb29a7ffffffffffffcf5421b4c46 <|
  consChunk 288 0x80000000000000ae99c42a557ffffffffffffebc7c471832800000000000014b4ac14d39 <|
  consChunk 288 0x7fffffffffffff391df481fd7fffffffffffff5ac977d55b800000000000012e6f9964d6 <|
  consChunk 288 0x7fffffffffffffe85aa6a20b80000000000000a0ef0fdf0e8000000000000012b6eaccce <|
  consChunk 288 0x7ffffffffffffff3bea3268e80000000000000769bf886887fffffffffffff7355bd4630 <|
  consChunk 288 0x7fffffffffffffa33408aa9180000000000000139900de8e7fffffffffffff65ade09a2b <|
  consChunk 288 0x80000004ea789411b758f567800000058cdb4022b87c6b8f800000000000000663a81963 <|
  consChunk 288 0x80000000a14b12a3086f302f800000012a8d2efc7213eab880000002c7b819928dd87fa3 <|
  consChunk 288 0x8000000008963ab7bc51096580000000524cf1129ea5778a800000007ceb3a520e7ecd45 <|
  consChunk 288 0x800000000e468dc5234f98fe800000001774c41968dc3287800000002f28e903b37f87b7 <|
  consChunk 288 0x80000000055600f265100122800000000a5325d95326754b80000000047ec5eb951159e0 <|
  consChunk 288 0x8000000004025392a88bc0578000000000155d067539436a8000000007261ab2587ea6f7 <|
  consChunk 288 0x80000000023affc712235e20800000000258afdc5f71eb378000000000cfa82e0a8df059 <|
  consChunk 288 0x80000000001fdb54fd3e946f8000000003d277854c4f1d0f80000000004a833bd29cfe45 <|
  consChunk 288 0x800000000000000439766be9800000000004260358e2aca180000000015d4896aa859f26 <|
  0x80000000000c90f6e0cb8ab580000000000c98ed37facb4a80000000000000000f16dcd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3462` pass. -/
theorem node3462_first : firstCheck 3462 node3462 = true := by
  cega

/-- The fields `13` to `24` of the node `3462` pass. -/
theorem node3462_second : fieldsCheck 13 12 3462 node3462 = true := by
  cega

/-- The stored value of the node `3463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3463 : ℕ :=
  consChunk 288 0x80000000000008b8fba255168000000000000c9e5689757d7ffffffffffff2c0e7b13b8e <|
  consChunk 288 0x80000000000003bbddfa1ca07ffffffffffffc5b850da0867ffffffffffffb1bc89303c2 <|
  consChunk 288 0x7ffffffffffffe01790bb6718000000000000112a620075d7ffffffffffffcf598a8e984 <|
  consChunk 288 0x80000000000000ad9ea7949c7ffffffffffffebec0a5267b800000000000014b6be6a687 <|
  consChunk 288 0x7fffffffffffff3736e489057fffffffffffff5ac074d68b800000000000012e16ddd6cf <|
  consChunk 288 0x7fffffffffffffe7e0c5781a80000000000000a14f11db578000000000000011b3820404 <|
  consChunk 288 0x7ffffffffffffff26bdb27818000000000000074d65cb0607fffffffffffff737f14cf57 <|
  consChunk 288 0x7fffffffffffffa21ab471f78000000000000013afcb7e7e7fffffffffffff6606244505 <|
  consChunk 288 0x80000004ef207b5ef6809a9a8000000590dfd8d4977458098000000000000004feadff9d <|
  consChunk 288 0x80000000a237b0c652759338800000012cab3a49a0f1340b80000002cbee6c67c85e9895 <|
  consChunk 288 0x8000000008a5a4e7f838d7988000000052bff3fc0025f47a800000007d5d3c98f68cad46 <|
  consChunk 288 0x800000000e4ab5cfb5e717ea80000000179a1b24f18e08b1800000002f8e358101025dbb <|
  consChunk 288 0x80000000055d8eee7b44979d800000000a60a62928c2bce7800000000480ef5900790239 <|
  consChunk 288 0x80000000040b73896034918e8000000000158fe00c7451da80000000073a401d20ca17f1 <|
  consChunk 288 0x800000000237fbdd11e75ea6800000000259925c5d94133d8000000000d1b8192c3bb4d7 <|
  consChunk 288 0x8000000000208d47ff821ade8000000003d5f2034c9750c680000000004b33b63aee3668 <|
  consChunk 288 0x8000000000000004259befc48000000000041467f2aadc7780000000016438ba5f7913e2 <|
  0x80000000000c935ec7d1ea9680000000000c9b409a0c24de80000000000000000eedec13

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3463` pass. -/
theorem node3463_first : firstCheck 3463 node3463 = true := by
  cega

/-- The fields `13` to `24` of the node `3463` pass. -/
theorem node3463_second : fieldsCheck 13 12 3463 node3463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
