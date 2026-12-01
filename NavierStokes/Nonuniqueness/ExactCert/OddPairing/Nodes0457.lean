/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0445
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3656` to `3663` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3656` to `3663`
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

* `node3656` to `node3663`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3656_first`, `_second` to `node3663_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3656`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3656 : ℕ :=
  consChunk 288 0x8000000000000288aeb1188c80000000000002b3bc2dd66d7ffffffffffffd69ac2a3b09 <|
  consChunk 288 0x800000000000013f8048cd4b7ffffffffffffe6303d3ca6d7ffffffffffffdf4e6161a02 <|
  consChunk 288 0x7fffffffffffff4a89b35cfb800000000000004b2b6a3e5b7fffffffffffff198878e2d5 <|
  consChunk 288 0x800000000000003f8cd1ac2f7fffffffffffff94c1b062f8800000000000008ec447801a <|
  consChunk 288 0x7fffffffffffffb10e750b1d7fffffffffffffc82e9ea49380000000000000532662ee85 <|
  consChunk 288 0x7fffffffffffffe973bf8179800000000000004b33680261800000000000001532b60bdd <|
  consChunk 288 0x7ffffffffffffffa3811f806800000000000002846571fbc7fffffffffffffd09c757616 <|
  consChunk 288 0x7fffffffffffffe33658fe04800000000000000007e805897fffffffffffffda924d1a0d <|
  consChunk 288 0x800000062eb09879802e374280000006322b1744a35adb727fffffffffffffffdd40a2f8 <|
  consChunk 288 0x800000017eb930792faac52e80000002a0a91f6eb99217b080000004a9866a595c822e07 <|
  consChunk 288 0x800000000c8ca285befed22380000000744ec537cb21fa3b80000000ddc161cbce88f4dc <|
  consChunk 288 0x800000001de8b244af63440b80000000320197a3a228f1f1800000004c8e48e4bf59439f <|
  consChunk 288 0x80000000091907dfbcdafa9a8000000011e9cbe80a5c97048000000009aded40ddf41639 <|
  consChunk 288 0x800000000ae60752d3f0bda08000000000c60154381ffe4a800000000e51878ab4e34d3c <|
  consChunk 288 0x80000000032c8e24a10f654e80000000043ea7d15a6110b0800000000139c051c02eaa73 <|
  consChunk 288 0x8000000000232341fc76664a8000000003af6c68550814d4800000000039b54610f23845 <|
  consChunk 288 0x80000000000000002ebce90e800000000012b35a83de435f8000000002c30a55dd770500 <|
  0x80000000000bac6bdf2c081d80000000000bacc929923b6d800000000000000003251797

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3656` pass. -/
theorem node3656_first : firstCheck 3656 node3656 = true := by
  cega

/-- The fields `13` to `24` of the node `3656` pass. -/
theorem node3656_second : fieldsCheck 13 12 3656 node3656 = true := by
  cega

/-- The stored value of the node `3657`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3657 : ℕ :=
  consChunk 288 0x800000000000027cde40ca9e80000000000002a5739479c37ffffffffffffd7851b50447 <|
  consChunk 288 0x800000000000013b27cde7b87ffffffffffffe68eb6eea777ffffffffffffdfd3b94a065 <|
  consChunk 288 0x7fffffffffffff4d5c4ef8ff800000000000004a134f33fe7fffffffffffff1cbb8a0305 <|
  consChunk 288 0x800000000000003e8c4db6e87fffffffffffff96a7b88fb5800000000000008c59028ceb <|
  consChunk 288 0x7fffffffffffffb22a2803677fffffffffffffc94ce639f38000000000000051c567eec3 <|
  consChunk 288 0x7fffffffffffffe9c59cf04e800000000000004a5e53a604800000000000001501c003b4 <|
  consChunk 288 0x7ffffffffffffffa412d1bf98000000000000027cbb79c987fffffffffffffd0ff3460b4 <|
  consChunk 288 0x7fffffffffffffe3e922773a800000000000000011907aef7fffffffffffffdb30abfc32 <|
  consChunk 288 0x800000062d440bb43609349e8000000630368ee0817c4eb67fffffffffffffffcabbdcd1 <|
  consChunk 288 0x800000017fc30396df7bdd8380000002a18ad0c1fc1da0c980000004a9769ec78d439fa2 <|
  consChunk 288 0x800000000c919089ae993f5c800000007490c3a5af53361280000000de7cf54074d7e178 <|
  consChunk 288 0x800000001ddd0801b48092b08000000031e276de8b46a155800000004c8275d4d8ebb185 <|
  consChunk 288 0x8000000009160797f4592c618000000011f75c5c8429d6988000000009aeddeb48b181fe <|
  consChunk 288 0x800000000af7bb50aa93c0a88000000000c46741f5eecb5b800000000e67d1f638167f10 <|
  consChunk 288 0x80000000032f0b98a27da64a800000000446852d5d93705e80000000013d4e509186cb8f <|
  consChunk 288 0x800000000023688179d86bca8000000003aa14964d45ab8280000000003a2e688dff35a4 <|
  consChunk 288 0x80000000000000002e5c84b7800000000013206436c463458000000002bbe0d660ef2297 <|
  0x80000000000ba8182059878b80000000000ba8719f2ece3b80000000000000000323b590

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3657` pass. -/
theorem node3657_first : firstCheck 3657 node3657 = true := by
  cega

/-- The fields `13` to `24` of the node `3657` pass. -/
theorem node3657_second : fieldsCheck 13 12 3657 node3657 = true := by
  cega

/-- The stored value of the node `3658`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3658 : ℕ :=
  consChunk 288 0x80000000000002710edf1e41800000000000029730cdffeb7ffffffffffffd86ef3ae1c2 <|
  consChunk 288 0x8000000000000136cbe332757ffffffffffffe6ed785f3757ffffffffffffe059402aca1 <|
  consChunk 288 0x7fffffffffffff502cfa18328000000000000048fb64f9eb7fffffffffffff1fef54893b <|
  consChunk 288 0x800000000000003d8b51b0507fffffffffffff988cfab4ea8000000000000089f002a19a <|
  consChunk 288 0x7fffffffffffffb34882dfd17fffffffffffffca6b61e619800000000000005062e15580 <|
  consChunk 288 0x7fffffffffffffea1851d0e78000000000000049871125498000000000000014d0da518e <|
  consChunk 288 0x7ffffffffffffffa4a713b678000000000000027519a2ac77fffffffffffffd162640fe6 <|
  consChunk 288 0x7fffffffffffffe499b04f7a80000000000000001b9cf71a7fffffffffffffdbcc5b9b22 <|
  consChunk 288 0x800000062bd149f79cde5229800000062e3d2e071f7669c67fffffffffffffffb8110382 <|
  consChunk 288 0x8000000180cb0fcaf66e6a5f80000002a267fe44f7ef333180000004a9600bc69effddc6 <|
  consChunk 288 0x800000000c96a367df3f72fb8000000074d3d8bcc940d06580000000df38e76976e41570 <|
  consChunk 288 0x800000001dd0a26c20b7e0d98000000031c332fed1b18228800000004c77710a60597aa4 <|
  consChunk 288 0x800000000912fcb6f5ccd814800000001204431815f216738000000009af729c3bef6ae3 <|
  consChunk 288 0x800000000b0989a3d03a9fb08000000000c2c74d7153f92b800000000e7de6406de9b813 <|
  consChunk 288 0x800000000331e2876c04267a80000000044e6c713cd6dda9800000000141015d611d7294 <|
  consChunk 288 0x800000000023ae7d26344ac18000000003a5033a9a70901a80000000003aa7377e9115a5 <|
  consChunk 288 0x80000000000000002dfe97598000000000138d284a9a79938000000002b4a99985f3df4d <|
  0x80000000000ba3bdaaed044280000000000ba41367b6f42680000000000000000322499b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3658` pass. -/
theorem node3658_first : firstCheck 3658 node3658 = true := by
  cega

/-- The fields `13` to `24` of the node `3658` pass. -/
theorem node3658_second : fieldsCheck 13 12 3658 node3658 = true := by
  cega

/-- The stored value of the node `3659`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3659 : ℕ :=
  consChunk 288 0x8000000000000265412c09b18000000000000288f47f86e07ffffffffffffd95841daeea <|
  consChunk 288 0x80000000000001326ce3b8007ffffffffffffe74c7a4417b7ffffffffffffe0deed5ba2d <|
  consChunk 288 0x7fffffffffffff52fb7e51838000000000000047e3c03a957fffffffffffff2323994376 <|
  consChunk 288 0x800000000000003c8a088ea57fffffffffffff9a71384567800000000000008789837a8b <|
  consChunk 288 0x7fffffffffffffb4695b5bed7fffffffffffffcb8a07b989800000000000004eff0a52d4 <|
  consChunk 288 0x7fffffffffffffea6bdab00e8000000000000048adafe18580000000000000149ffee7d2 <|
  consChunk 288 0x7ffffffffffffffa53da3ce18000000000000026d7f51af47fffffffffffffd1c60345b7 <|
  consChunk 288 0x7fffffffffffffe547e4f8028000000000000000260fd7f57fffffffffffffdc655ba32d <|
  consChunk 288 0x800000062a57ed712954adc6800000062c3e918c3b1447087fffffffffffffffa533fb5f <|
  consChunk 288 0x8000000181d126f8d4221a8580000002a3406a64451f875580000004a9425ac3e1ccb7b8 <|
  consChunk 288 0x800000000c9bd968d69638b1800000007517f3b83c0cc3d280000000dff5185e468e0afa <|
  consChunk 288 0x800000001dc37f6d487e509a8000000031a3c9f35a5c3cca800000004c6d3262f51da05f <|
  consChunk 288 0x80000000090fe7d96ee23dd280000000121078d344f6ba858000000009afa974f4de98d8 <|
  consChunk 288 0x800000000b1b6e04a56eed178000000000c1224a1ed206cd800000000e93bbb0ce877727 <|
  consChunk 288 0x80000000033512428e4218628000000004565d0e5151d040800000000144d842a9196c58 <|
  consChunk 288 0x800000000023f52e158cc4bc8000000003a03a268d05b37d80000000003b1f70d723dd8d <|
  consChunk 288 0x80000000000000002da312f1800000000013f9bac584a9088000000002ad6802cab4c85e <|
  0x80000000000b9f5c228685a080000000000b9fae2687692580000000000000000320d3d4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3659` pass. -/
theorem node3659_first : firstCheck 3659 node3659 = true := by
  cega

/-- The fields `13` to `24` of the node `3659` pass. -/
theorem node3659_second : fieldsCheck 13 12 3659 node3659 = true := by
  cega

/-- The stored value of the node `3660`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3660 : ℕ :=
  consChunk 288 0x800000000000025975926fde800000000000027abf1634697ffffffffffffda40ff4fb1e <|
  consChunk 288 0x800000000000012e0b06c7b27ffffffffffffe7abb7d21177ffffffffffffe164bb0b0da <|
  consChunk 288 0x7fffffffffffff55c7c070ba8000000000000046cc6b28dc7fffffffffffff2658371180 <|
  consChunk 288 0x800000000000003b88923e137fffffffffffff9c5444fb71800000000000008525a9675c <|
  consChunk 288 0x7fffffffffffffb58c9336d07fffffffffffffcca8d05bb1800000000000004d9a0f90a9 <|
  consChunk 288 0x7fffffffffffffeac03b18f48000000000000047d237057680000000000000146f2a69c0 <|
  consChunk 288 0x7ffffffffffffffa5d618de080000000000000265eb61f617fffffffffffffd22a13ce55 <|
  consChunk 288 0x7fffffffffffffe5f3a9abec800000000000000030e7df7c7fffffffffffffdcfbb3fb91 <|
  consChunk 288 0x8000000628d78917dfdb26d3800000062a3a4fd15c7e1d017fffffffffffffff921bd522 <|
  consChunk 288 0x8000000182d517003b24c52780000002a413d26a56ffc5ee80000004a91d2e7c40ca87b6 <|
  consChunk 288 0x800000000ca130972632276a80000000755d01cf99e1919380000000e0b1651287959103 <|
  consChunk 288 0x800000001db59c871f21a25280000000318438beb89d8bb8800000004c63b04d1f37cad6 <|
  consChunk 288 0x80000000090cc99dad20a69b80000000121bf6084d95de538000000009af80796e521942 <|
  consChunk 288 0x800000000b2d63e4ce1fd6e38000000000bf7912a999d8ed800000000ea9493490bbaea8 <|
  consChunk 288 0x80000000033899f08699d9d680000000045e56740515000b800000000148d1ab3630da5c <|
  consChunk 288 0x8000000000243c87fea41cbe80000000039bbb04df1dd58e80000000003b96d9c41327b0 <|
  consChunk 288 0x80000000000000002d49e9b280000000001466312ce1876e8000000002a61f6c606319da <|
  0x80000000000b9af3176d1f1980000000000b9b416bf0b4ab8000000000000000031f5457

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3660` pass. -/
theorem node3660_first : firstCheck 3660 node3660 = true := by
  cega

/-- The fields `13` to `24` of the node `3660` pass. -/
theorem node3660_second : fieldsCheck 13 12 3660 node3660 = true := by
  cega

/-- The stored value of the node `3661`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3661 : ℕ :=
  consChunk 288 0x800000000000024dac39d3dc800000000000026c90b8198f7ffffffffffffdb2929c8222 <|
  consChunk 288 0x8000000000000129a656484d7ffffffffffffe80b2f696a67ffffffffffffe1eaa701fd3 <|
  consChunk 288 0x7fffffffffffff5891c7ac268000000000000045b562ad9f7fffffffffffff298d33037f <|
  consChunk 288 0x800000000000003a8700be1b7fffffffffffff9e360b92ef8000000000000082c47b39fb <|
  consChunk 288 0x7fffffffffffffb6b21ba8617fffffffffffffcdc7b7c34c800000000000004c340b4218 <|
  consChunk 288 0x7fffffffffffffeb157faa0f8000000000000046f4a3166980000000000000143e5cfe1e <|
  consChunk 288 0x7ffffffffffffffa66fd9f138000000000000025e5bff9e07fffffffffffffd28e9b5d55 <|
  consChunk 288 0x7fffffffffffffe69cefda1480000000000000003c1f8e797fffffffffffffdd8f76a5a4 <|
  consChunk 288 0x80000006274fc316990823aa8000000628301264e146ff517fffffffffffffff7ec35efb <|
  consChunk 288 0x8000000183d6b2e71dc2666f80000002a4e1fc527b653e7880000004a8f038be0635209d <|
  consChunk 288 0x800000000ca6a7363a21c0ee8000000075a2f238a5a8839980000000e16dadad35b20cb2 <|
  consChunk 288 0x800000001da6f84f6147622a8000000031647dc5448adcb6800000004c5ae2e7543f3df8 <|
  consChunk 288 0x800000000909a29ca341e4cb800000001226b3f5510394d78000000009aef618ccbbadbd <|
  consChunk 288 0x800000000b3f66c029b2be898000000000bdcc7b62f74fbc800000000ebe861ee8c2424d <|
  consChunk 288 0x80000000033c78bf941f28db800000000466580ce436dde880000000014cec4c04951ae4 <|
  consChunk 288 0x80000000002484730b547f3a800000000397877a081b8c1780000000003c0d372d22499c <|
  consChunk 288 0x80000000000000002cf30e02800000000014d29f1272b45f80000000029ed3340d7a2576 <|
  0x80000000000b968231670e5580000000000b96ccdfa945588000000000000000031dcb42

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3661` pass. -/
theorem node3661_first : firstCheck 3661 node3661 = true := by
  cega

/-- The fields `13` to `24` of the node `3661` pass. -/
theorem node3661_second : fieldsCheck 13 12 3661 node3661 = true := by
  cega

/-- The stored value of the node `3662`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3662 : ℕ :=
  consChunk 288 0x8000000000000241e506ab68800000000000025e694486917ffffffffffffdc10c33d82a <|
  consChunk 288 0x80000000000001253eaef2707ffffffffffffe86ae291f8e7ffffffffffffe270b29f6ec <|
  consChunk 288 0x7fffffffffffff5b59bd70e480000000000000449e9678f77fffffffffffff2cc2b82568 <|
  consChunk 288 0x80000000000000398558348c7fffffffffffffa0168da9ee800000000000008065e273da <|
  consChunk 288 0x7fffffffffffffb7d9f5503e7fffffffffffffcee6bd36fb800000000000004acd05386d <|
  consChunk 288 0x7fffffffffffffeb6bbdfe0d800000000000004614e600da80000000000000140d9a45c3 <|
  consChunk 288 0x7ffffffffffffffa70a1f9e180000000000000256cea9cf17fffffffffffffd2f3a38e23 <|
  consChunk 288 0x7fffffffffffffe743b12103800000000000000047ad38657fffffffffffffde20bfa4cd <|
  consChunk 288 0x8000000625c06b225e27454e80000006261fab87a1b2420e7fffffffffffffff6b291d6c <|
  consChunk 288 0x8000000184d5daf8d2a25c7880000002a5aac2d6171af00c80000004a8bb4d05023577f4 <|
  consChunk 288 0x800000000cac3c2c9da418d28000000075e9b9ba4163c6e780000000e229db35972c5353 <|
  consChunk 288 0x800000001d9793b765c1e39f8000000031449accbc2da2c8800000004c52c6bcb45ee602 <|
  consChunk 288 0x8000000009067363b72177ea800000001230ad8017590b208000000009ae09a4483dbe7b <|
  consChunk 288 0x800000000b51726831cd6fe08000000000bc1d45b5c4321a800000000ed36ad60a1931d2 <|
  consChunk 288 0x800000000340ae1423a5058f80000000046e613c00d9d8ae8000000001512709eccf6578 <|
  consChunk 288 0x800000000024ccc61d03cfa4800000000393a13ffb04af3880000000003c824686b48a53 <|
  consChunk 288 0x80000000000000002c9e727d8000000000153f12c9f0dc4480000000029786c56eb0cca0 <|
  0x80000000000b92093e17edbb80000000000b92504f45163d8000000000000000031c38b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3662` pass. -/
theorem node3662_first : firstCheck 3662 node3662 = true := by
  cega

/-- The fields `13` to `24` of the node `3662` pass. -/
theorem node3662_second : fieldsCheck 13 12 3662 node3662 = true := by
  cega

/-- The stored value of the node `3663`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3663 : ℕ :=
  consChunk 288 0x80000000000002361fa9335a80000000000002504863b1777ffffffffffffdcf7d0f663a <|
  consChunk 288 0x8000000000000120d3ca5d707ffffffffffffe8cad54844d7ffffffffffffe2f6e20d798 <|
  consChunk 288 0x7fffffffffffff5e1fe5d747800000000000004387ebf0f17fffffffffffff2ff90f09f7 <|
  consChunk 288 0x80000000000000388391edf97fffffffffffffa1f5ded39c800000000000007e09b1a1ca <|
  consChunk 288 0x7fffffffffffffb9042ca72f7fffffffffffffd005e295c7800000000000004964f6f31e <|
  consChunk 288 0x7fffffffffffffebc3126fdc800000000000004532e99b958000000000000013dce87a38 <|
  consChunk 288 0x7ffffffffffffffa7a3feb4a8000000000000024f405b9d27fffffffffffffd359390766 <|
  consChunk 288 0x7fffffffffffffe7e7eddea780000000000000005383ccd57fffffffffffffdeafb2f287 <|
  consChunk 288 0x80000006242987c6a605a5da80000006240922d25ea10ace7fffffffffffffff574eaf17 <|
  consChunk 288 0x8000000185d2820a9dcc6a5c80000002a66e1d040c7bab3180000004a87e6bccb138948d <|
  consChunk 288 0x800000000cb1ef4a28775d50800000007631550558ee0ee880000000e2e5e3521f53f0fd <|
  consChunk 288 0x800000001d8772d783f4a3c6800000003124963c1df9d652800000004c4b5e849643ced9 <|
  consChunk 288 0x8000000009033c70b4f38c48800000001239dfc8a6e709698000000009acbb99ff3bc540 <|
  consChunk 288 0x800000000b638338fd1d389d8000000000ba6c17511465d1800000000ee7f14678c98eb0 <|
  consChunk 288 0x80000000034539a88e2e310c800000000476715b41db937c8000000001558112765ed339 <|
  consChunk 288 0x8000000000251542ea13c4728000000003900a376cef56f280000000003cf5b8aac514d4 <|
  consChunk 288 0x80000000000000002c4c09f3800000000015ab92dcd4b0a08000000002903d9ed96ac9c3 <|
  0x80000000000b8d883a64ac6080000000000b8dcbb799a82d8000000000000000031a9cbe

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3663` pass. -/
theorem node3663_first : firstCheck 3663 node3663 = true := by
  cega

/-- The fields `13` to `24` of the node `3663` pass. -/
theorem node3663_second : fieldsCheck 13 12 3663 node3663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
