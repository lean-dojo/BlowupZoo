/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0038
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `400` to `407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `400` to `407`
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

* `node0400` to `node0407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0400_first`, `_second` to `node0407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0400 : ℕ :=
  consChunk 288 0x800000000000000bff3448e57ffffffffffffff3c67634ce800000000000001f86d9f454 <|
  consChunk 288 0x7ffffffffffffff7d04040127ffffffffffffffb7104c4ae7ffffffffffffff029a461c0 <|
  consChunk 288 0x800000000000000112062f087ffffffffffffffdad93f3968000000000000009b9bf65aa <|
  consChunk 288 0x80000000000000034efd864e7ffffffffffffff90ca0d3fb8000000000000007954b7180 <|
  consChunk 288 0x8000000000000005837f4fc18000000000000003cee557637fffffffffffffffe897a6a3 <|
  consChunk 288 0x8000000000000006160025777ffffffffffffffeac0b67d48000000000000003bcd5b3d7 <|
  consChunk 288 0x80000000000000013f88e35180000000000000006d0d4a987ffffffffffffffc9dfcf496 <|
  consChunk 288 0x7ffffffffffffffed1b8a991800000000000000582b448a47ffffffffffffffcd56134f2 <|
  consChunk 288 0x8000000000fe874b6dda152c80000000047b51031e3cc8b97ffffffffffffffbc9e35db8 <|
  consChunk 288 0x80000000001ded61defc86488000000000d3c7403ae5038080000000006ad611a794a5c7 <|
  consChunk 288 0x800000000006217d20b82d308000000000556a0f7227fc6e8000000000336cd66e2764b1 <|
  consChunk 288 0x80000000002592901a4d670d80000000002351dff64eaf68800000000008866c60d8bec3 <|
  consChunk 288 0x80000000000c9dc5d5bad353800000000003aff968f6d58d800000000008b6bc7c16f2f2 <|
  consChunk 288 0x800000000004c3e47026ddae80000000000db9618cc09060800000000016eac411c48106 <|
  consChunk 288 0x80000000000375f67ef9375580000000000cfad6e00abfdb80000000001aff96398165f6 <|
  consChunk 288 0x8000000000148235dfe5aaa1800000000009a56e86c95f518000000000068901c8be4cb3 <|
  consChunk 288 0x800000000000000048ab8e8a80000000000bf8b9b4bf64218000000000077725e0ab2da2 <|
  0x8000000000007e57a9d0ca268000000000007d4fe93ad60f800000000000000003373cac

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `400` pass. -/
theorem node0400_first : firstCheck 400 node0400 = true := by
  cega

/-- The fields `13` to `24` of the node `400` pass. -/
theorem node0400_second : fieldsCheck 13 12 400 node0400 = true := by
  cega

/-- The stored value of the node `401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0401 : ℕ :=
  consChunk 288 0x800000000000000c7f988f1c7ffffffffffffff34cd96df08000000000000020cef88fbe <|
  consChunk 288 0x7ffffffffffffff773be40757ffffffffffffffb66c528687fffffffffffffefa2ceaf05 <|
  consChunk 288 0x8000000000000000ee9517b47ffffffffffffffda21dc3ca8000000000000009fb3c7a68 <|
  consChunk 288 0x80000000000000035222090e7ffffffffffffff8eaa30ed98000000000000007ea04e17e <|
  consChunk 288 0x8000000000000005be7776748000000000000003d2e1597f7fffffffffffffffb696af3b <|
  consChunk 288 0x8000000000000006229542b57ffffffffffffffeaf78611c8000000000000003efe0fc71 <|
  consChunk 288 0x80000000000000017a5ec96880000000000000009ed2e10a7ffffffffffffffc9ad758bb <|
  consChunk 288 0x7ffffffffffffffeda48ee878000000000000005b22c730d7ffffffffffffffcba876aff <|
  consChunk 288 0x8000000000fb92f667446a0980000000047b9e69c665e7537ffffffffffffffbd3f8ed76 <|
  consChunk 288 0x80000000001c7c0c9e2c08a18000000000d3407f9b6eec2a80000000006d46828d6aea48 <|
  consChunk 288 0x800000000005fb83a00fe719800000000054d24ac5ce72438000000000353e6d95fe1e16 <|
  consChunk 288 0x800000000025005eaeba7a8b800000000024b11bc83f077e800000000007d663324527e0 <|
  consChunk 288 0x80000000000c8237c5066857800000000003849c48cc4a57800000000008495791947c13 <|
  consChunk 288 0x800000000004bab25f8e540480000000000def6e63f010b7800000000017cbddfb791de4 <|
  consChunk 288 0x800000000003766b8a43b2d780000000000ceb49a6a42bea80000000001a27e9352d59c1 <|
  consChunk 288 0x800000000014b6b76736012c800000000009d9b5c3ecd068800000000006c7de2d639d39 <|
  consChunk 288 0x800000000000000049adf0a380000000000b4be17bcf3ab38000000000077b953d74359b <|
  0x8000000000007e8bd2006af98000000000007d7efd2f5701800000000000000003369f85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `401` pass. -/
theorem node0401_first : firstCheck 401 node0401 = true := by
  cega

/-- The fields `13` to `24` of the node `401` pass. -/
theorem node0401_second : fieldsCheck 13 12 401 node0401 = true := by
  cega

/-- The stored value of the node `402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0402 : ℕ :=
  consChunk 288 0x800000000000000d027c99db7ffffffffffffff2d391f9ae80000000000000221a0ec41c <|
  consChunk 288 0x7ffffffffffffff714529d4a7ffffffffffffffb5f928bcb7fffffffffffffef1c0cc496 <|
  consChunk 288 0x8000000000000000c82fa8317ffffffffffffffd973de2b7800000000000000a3c4c5f25 <|
  consChunk 288 0x80000000000000035355c5fc7ffffffffffffff8ca7d165c80000000000000084017c38e <|
  consChunk 288 0x8000000000000005fa6ec3fc8000000000000003d673265f7fffffffffffffff815ca17a <|
  consChunk 288 0x80000000000000062c8491677ffffffffffffffeb3eaea14800000000000000422fc629a <|
  consChunk 288 0x8000000000000001b696c0ac8000000000000000d385c0f37ffffffffffffffc988d1279 <|
  consChunk 288 0x7ffffffffffffffee4dd3f768000000000000005e0364d307ffffffffffffffc9fded3cd <|
  consChunk 288 0x8000000000f89c9398f65cda80000000047bde09bab054797ffffffffffffffbe14562c2 <|
  consChunk 288 0x80000000001b15916ec917c78000000000d2b2bf49fb514b80000000006fc003183e346d <|
  consChunk 288 0x800000000005d4a7fb081d548000000000542a26223a56c180000000003710afcb1f2502 <|
  consChunk 288 0x800000000024638d26d319b88000000000260eda660132e9800000000007352fe4537043 <|
  consChunk 288 0x80000000000c67402735a8aa800000000003691999ffda1a800000000007dc820ee99594 <|
  consChunk 288 0x800000000004b03f98fd200380000000000e226aaa735686800000000018a8706fe3b2b5 <|
  consChunk 288 0x800000000003858b8bd68c4480000000000cdaedb5fc0b3b80000000001946694b4e4003 <|
  consChunk 288 0x800000000014ddd17da02a3480000000000a0bcb68fb52ca8000000000070ce58a361196 <|
  consChunk 288 0x80000000000000004ab628a880000000000a9df5e6d47d938000000000077ed83b3a2b76 <|
  0x8000000000007ebefbed9c828000000000007dad08cb41ed80000000000000000335f3e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `402` pass. -/
theorem node0402_first : firstCheck 402 node0402 = true := by
  cega

/-- The fields `13` to `24` of the node `402` pass. -/
theorem node0402_second : fieldsCheck 13 12 402 node0402 = true := by
  cega

/-- The stored value of the node `403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0403 : ℕ :=
  consChunk 288 0x800000000000000d876a7a857ffffffffffffff25a26a5d78000000000000023689861d2 <|
  consChunk 288 0x7ffffffffffffff6b1af928e7ffffffffffffffb5bd60bc27fffffffffffffee95d22955 <|
  consChunk 288 0x80000000000000009f0b48c97ffffffffffffffd8ce3c291800000000000000a7d1fb250 <|
  consChunk 288 0x80000000000000035270908a7ffffffffffffff8ac76aa2980000000000000089738b06c <|
  consChunk 288 0x80000000000000063766dc398000000000000003d9a2a42f7fffffffffffffff48c57720 <|
  consChunk 288 0x800000000000000633c3b6cf7ffffffffffffffeb963a85d8000000000000004561b26d9 <|
  consChunk 288 0x8000000000000001f413067380000000000000010b0b33ac7ffffffffffffffc9725d00d <|
  consChunk 288 0x7ffffffffffffffef196deff80000000000000060ca0e2507ffffffffffffffc85996745 <|
  consChunk 288 0x8000000000f5a4ffad37e90080000000047c115dd85590c87ffffffffffffffbf1e17c75 <|
  consChunk 288 0x800000000019b9e87a9b5eb78000000000d21d7808f77006800000000072421503b735e4 <|
  consChunk 288 0x800000000005ad0601d65706800000000053722cd9b92713800000000038e34d61479c6c <|
  consChunk 288 0x800000000023bc69b26be32a8000000000276a24dfefe292800000000006a348cdaec258 <|
  consChunk 288 0x80000000000c4cdf2ace61878000000000035d78a4398c078000000000077087c43b91ed <|
  consChunk 288 0x800000000004a4b664508bb880000000000e5214c1b5ecfa8000000000197fa1ddbcb018 <|
  consChunk 288 0x800000000003a382b01fcc4a80000000000cc9c5abaa3d1c8000000000185c2817ddc74f <|
  consChunk 288 0x800000000014f73e693d4f3c80000000000a3b35a2caca8d800000000007578849341bec <|
  consChunk 288 0x80000000000000004bc4535a800000000009effebc6bbda680000000000781566d532085 <|
  0x8000000000007ef14c4791ac8000000000007dda30b18fc7800000000000000003353a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `403` pass. -/
theorem node0403_first : firstCheck 403 node0403 = true := by
  cega

/-- The fields `13` to `24` of the node `403` pass. -/
theorem node0403_second : fieldsCheck 13 12 403 node0403 = true := by
  cega

/-- The stored value of the node `404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0404 : ℕ :=
  consChunk 288 0x800000000000000e0e28592c7ffffffffffffff1e05de8378000000000000024bad485c7 <|
  consChunk 288 0x7ffffffffffffff64bb0a8887ffffffffffffffb5bcb3aa47fffffffffffffee105f0205 <|
  consChunk 288 0x8000000000000000733f670d7ffffffffffffffd830ac4cf800000000000000abdc480a2 <|
  consChunk 288 0x80000000000000034f56f5a17ffffffffffffff890c36e838000000000000008ef3535ae <|
  consChunk 288 0x800000000000000675519ab48000000000000003dc74f6167fffffffffffffff0cbf2d41 <|
  consChunk 288 0x800000000000000638402f597ffffffffffffffebfed6d3b8000000000000004892c9b7c <|
  consChunk 288 0x800000000000000232b71b4d800000000000000145506a3f7ffffffffffffffc96a59ddf <|
  consChunk 288 0x7fffffffffffffff008fdbb98000000000000006373e3ec27ffffffffffffffc6be20e04 <|
  consChunk 288 0x8000000000f2adeba2e395ed80000000047c3bd7a7d810bd7ffffffffffffffc05e19f64 <|
  consChunk 288 0x80000000001868d693688e6f8000000000d17f3da7b35075800000000074cb5eeb340814 <|
  consChunk 288 0x80000000000584c2737e8c41800000000052ab663c5805f780000000003ab66c67f74a34 <|
  consChunk 288 0x8000000000230b17d54c5b6e800000000028c1c2765216ef80000000000621291888a5b0 <|
  consChunk 288 0x80000000000c33143d339fbb80000000000361b0d0538f3580000000000705aa7a0dd3b2 <|
  consChunk 288 0x800000000004984dd96dc3c080000000000e7e32a3d7fa3880000000001a50be33c5bf5b <|
  consChunk 288 0x800000000003d0627e66e60380000000000cb7d4be99de578000000000176a55419753f8 <|
  consChunk 288 0x80000000001502c40441cf9c80000000000a677a4daa64ff800000000007a72e0756ba52 <|
  consChunk 288 0x80000000000000004cd88dfd80000000000942febd197c848000000000078378dd6c1dce <|
  0x8000000000007f230994fb4b8000000000007e06bb5cbd6380000000000000000334730a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `404` pass. -/
theorem node0404_first : firstCheck 404 node0404 = true := by
  cega

/-- The fields `13` to `24` of the node `404` pass. -/
theorem node0404_second : fieldsCheck 13 12 404 node0404 = true := by
  cega

/-- The stored value of the node `405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0405 : ℕ :=
  consChunk 288 0x800000000000000e96c5e14d7ffffffffffffff1664be35b800000000000002610b82f3f <|
  consChunk 288 0x7ffffffffffffff5e26436227ffffffffffffffb5f75b54e7fffffffffffffed8bb46d35 <|
  consChunk 288 0x800000000000000044be1f907ffffffffffffffd79bd0fd9800000000000000afe1e2883 <|
  consChunk 288 0x800000000000000349fd51ab7ffffffffffffff8777df18b800000000000000947fa2613 <|
  consChunk 288 0x8000000000000006b40d81cc8000000000000003deec075d7ffffffffffffffecd4df320 <|
  consChunk 288 0x800000000000000639dcfe8e7ffffffffffffffec79f81988000000000000004bc1b072d <|
  consChunk 288 0x80000000000000027268b0e78000000000000001824cf2d37ffffffffffffffc970c5ccb <|
  consChunk 288 0x7fffffffffffffff11d9c92080000000000000065fe4868f7ffffffffffffffc52daca88 <|
  consChunk 288 0x8000000000efb97e127106ec80000000047c621c745c64907ffffffffffffffc1d54f218 <|
  consChunk 288 0x800000000017220c130fbe8e8000000000d0d615a22c388880000000007759edcab035e5 <|
  consChunk 288 0x8000000000055c06873d03d1800000000051d7279d8703d380000000003c8a87039ed4d4 <|
  consChunk 288 0x8000000000224fa575f730f980000000002a144d39fc589f800000000005af4180586dcc <|
  consChunk 288 0x80000000000c19de3c5697f180000000000375af6f58eda98000000000069c288afdec82 <|
  consChunk 288 0x8000000000048b46db0468b780000000000ea6903964339480000000001b1b2ee1956f3f <|
  consChunk 288 0x8000000000040c1f050d0a3380000000000ca51eb47686a88000000000167232a0583df2 <|
  consChunk 288 0x8000000000150037ef797e1680000000000a9021b8c9d73e800000000007fb3665655576 <|
  consChunk 288 0x80000000000000004df2f65a80000000000897f4c89fa4b080000000000785a9dd132202 <|
  0x8000000000007f54925576738000000000007e33074036a5800000000000000003339fa5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `405` pass. -/
theorem node0405_first : firstCheck 405 node0405 = true := by
  cega

/-- The fields `13` to `24` of the node `405` pass. -/
theorem node0405_second : fieldsCheck 13 12 405 node0405 = true := by
  cega

/-- The stored value of the node `406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0406 : ℕ :=
  consChunk 288 0x800000000000000f2199c8857ffffffffffffff0ec4fa357800000000000002769f0db64 <|
  consChunk 288 0x7ffffffffffffff5760a05837ffffffffffffffb66a2c5d57fffffffffffffed07968373 <|
  consChunk 288 0x8000000000000000135516847ffffffffffffffd7113344f800000000000000b3de6674d <|
  consChunk 288 0x800000000000000342679c2c7ffffffffffffff860a813c08000000000000009a192fe83 <|
  consChunk 288 0x8000000000000006f36615f98000000000000003e106d3107ffffffffffffffe8a8bdcc3 <|
  consChunk 288 0x80000000000000063872d3327ffffffffffffffed09d3aa88000000000000004eecb8bc1 <|
  consChunk 288 0x8000000000000002b30fddff8000000000000001c20276467ffffffffffffffc985618ce <|
  consChunk 288 0x7fffffffffffffff257dfd898000000000000006866e30ab7ffffffffffffffc3a9d01a7 <|
  consChunk 288 0x8000000000ecc9db4474d0fe80000000047c88fe722aaa4a7ffffffffffffffc38452d92 <|
  consChunk 288 0x800000000015e5453f250a7f8000000000d01febfc6a90c3800000000079eb98cbefc607 <|
  consChunk 288 0x80000000000532faa7fcdb57800000000050f6d69a9e2cf080000000003e60354f6cab13 <|
  consChunk 288 0x8000000000218a25fd3e864c80000000002b60522379c24d8000000000054deb662d1231 <|
  consChunk 288 0x80000000000c013bb62b93ef800000000003995b414b15548000000000063443959cc810 <|
  consChunk 288 0x8000000000047de7e16b5fd880000000000ecafd3e142ad280000000001bde6ca9ed6a8b <|
  consChunk 288 0x800000000004568e1bbfc1f980000000000c91a7c3bc64d68000000000157506506b08ab <|
  consChunk 288 0x800000000014ef84ea20696780000000000ab4bab57a4ac180000000000852fab8443459 <|
  consChunk 288 0x80000000000000004f13aabd800000000007efdd0ea9245c800000000007885518904a92 <|
  0x8000000000007f863ed839f18000000000007e5f6c9efe9380000000000000000332c22f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `406` pass. -/
theorem node0406_first : firstCheck 406 node0406 = true := by
  cega

/-- The fields `13` to `24` of the node `406` pass. -/
theorem node0406_second : fieldsCheck 13 12 406 node0406 = true := by
  cega

/-- The stored value of the node `407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0407 : ℕ :=
  consChunk 288 0x800000000000000faf2feacb7ffffffffffffff073001e178000000000000028c5f6a1e2 <|
  consChunk 288 0x7ffffffffffffff507075ac67ffffffffffffffb70f6c4d57fffffffffffffec839b998b <|
  consChunk 288 0x7fffffffffffffffdeb65b187ffffffffffffffd6930b197800000000000000b7cb76122 <|
  consChunk 288 0x800000000000000338a5f12b7ffffffffffffff84c30c2088000000000000009fc227911 <|
  consChunk 288 0x80000000000000073318186c8000000000000003e2c257667ffffffffffffffe44a4252b <|
  consChunk 288 0x800000000000000633d2a0037ffffffffffffffedb12e91c8000000000000005211f1b38 <|
  consChunk 288 0x8000000000000002f4968ca180000000000000020479c76c7ffffffffffffffc9a7c2ccc <|
  consChunk 288 0x7fffffffffffffff3b7f42a38000000000000006aab95da27ffffffffffffffc233bcfaf <|
  consChunk 288 0x8000000000e9e0af3efdb31280000000047cb46c672e3f247ffffffffffffffc56b72a79 <|
  consChunk 288 0x800000000014b264ef97a0708000000000cf5b0ca259697080000000007c7e71ed658ff5 <|
  consChunk 288 0x80000000000509c19d35338e8000000000500ba9c8917a9580000000004037eef31428dc <|
  consChunk 288 0x800000000020bacd47b3a5c780000000002ca475c602cca6800000000004fd619c20d183 <|
  consChunk 288 0x80000000000be92b29ce5bd3800000000003cc94d5ca08e7800000000005ce45a6a15201 <|
  consChunk 288 0x80000000000470788e9f919680000000000eeb4b403cbd7480000000001c99eeb867c842 <|
  consChunk 288 0x800000000004af690765765980000000000c7d74689fb741800000000014740db2667010 <|
  consChunk 288 0x800000000014d0b01403225580000000000ad4df3d4e27db800000000008add06c632922 <|
  consChunk 288 0x8000000000000000503ac9fb8000000000074bb1917ea7728000000000078be79963b81c <|
  0x8000000000007fb85803a7508000000000007e8c34533a1280000000000000000331ddf5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `407` pass. -/
theorem node0407_first : firstCheck 407 node0407 = true := by
  cega

/-- The fields `13` to `24` of the node `407` pass. -/
theorem node0407_second : fieldsCheck 13 12 407 node0407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
