/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0431
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3544` to `3551` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3544` to `3551`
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

* `node3544` to `node3551`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3544_first`, `_second` to `node3551_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3544`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3544 : ℕ :=
  consChunk 288 0x80000000000007301c066cab80000000000008f22b8d34c37ffffffffffff6cb5cba944c <|
  consChunk 288 0x80000000000002c7b1ecee707ffffffffffffc90c4081ae37ffffffffffffb23dea717f4 <|
  consChunk 288 0x7ffffffffffffdff659203ce80000000000000d05db1e8ab7ffffffffffffdb2121e676d <|
  consChunk 288 0x80000000000000751104ab467fffffffffffff0c4e78383d8000000000000170f0bd95b4 <|
  consChunk 288 0x7fffffffffffff4b06a5495d7fffffffffffff653b1ccb1780000000000000b6689f7426 <|
  consChunk 288 0x7fffffffffffffa97aafa3d680000000000000a3dc0e4aa580000000000000077e9d6333 <|
  consChunk 288 0x7fffffffffffffdf6c7978468000000000000070fa3a10987fffffffffffff9d5e784898 <|
  consChunk 288 0x7fffffffffffffb55b2f68387fffffffffffffe094576c227fffffffffffff96a144e210 <|
  consChunk 288 0x800000060b2e4e8e2604fd8980000006670a96842f4e9d5480000000000000100734958d <|
  consChunk 288 0x80000000f71e5377a5eada9a80000001e1dd84e0e3fb247d80000003fba7594ddfd6900a <|
  consChunk 288 0x800000000be4e495e2202c89800000006831b776c309a02f800000009d440df6289c909c <|
  consChunk 288 0x8000000012f8082c846ac1898000000029bb83c1f0d9cc05800000004cda292b12b44981 <|
  consChunk 288 0x8000000007fee12b8b5339e9800000000a7178a430100eae80000000052b2f4a8b6e25b6 <|
  consChunk 288 0x8000000007aab4a1af59a0cf80000000005201f1f827f4e2800000000a405afbd568dd8e <|
  consChunk 288 0x80000000039a9437d69b72b5800000000287a0d6f57fb4e3800000000230503f8bf12af9 <|
  consChunk 288 0x800000000058a49c475a15628000000003ad9e8412800338800000000055aebe575fff4b <|
  consChunk 288 0x8000000000000000ef9841878000000000348dfa09d6ea1b80000000024eb8fd7c6ca42c <|
  0x80000000000cd27888f26c3b80000000000cd5b5392759848000000000000000067167dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3544` pass. -/
theorem node3544_first : firstCheck 3544 node3544 = true := by
  cega

/-- The fields `13` to `24` of the node `3544` pass. -/
theorem node3544_second : fieldsCheck 13 12 3544 node3544 = true := by
  cega

/-- The stored value of the node `3545`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3545 : ℕ :=
  consChunk 288 0x8000000000000727e75d56f980000000000008e4fa9589087ffffffffffff6d9d41fdc8c <|
  consChunk 288 0x80000000000002c4c74a7fb97ffffffffffffc92cadc58c07ffffffffffffb2758a182e8 <|
  consChunk 288 0x7ffffffffffffe01a93c11b380000000000000cf1f2d3d3a7ffffffffffffdb55bb9ba1a <|
  consChunk 288 0x8000000000000074f54236da7fffffffffffff0c8c03540f800000000000017065f6dc11 <|
  consChunk 288 0x7fffffffffffff4c605af43d7fffffffffffff65aea7227f80000000000000b54aeca8a6 <|
  consChunk 288 0x7fffffffffffffa9dadb301180000000000000a308906b4c80000000000000081475451b <|
  consChunk 288 0x7fffffffffffffe02d53614a8000000000000071221809037fffffffffffff9dfe876e5a <|
  consChunk 288 0x7fffffffffffffb5bfef59cd7fffffffffffffe0d5fc91557fffffffffffff969b854afb <|
  consChunk 288 0x800000060d5ae17c700bdbdb8000000668436859729e70aa80000000000000107eae75ae <|
  consChunk 288 0x80000000f84b70331463f5c680000001e4165dc7637b0bb180000003feae1cc4fb8a7cef <|
  consChunk 288 0x800000000be8a35ca4073c0d8000000068495a1b5ae9d304800000009dabfd4886fd65af <|
  consChunk 288 0x80000000131767780d9d4be48000000029ff3f14a1b93955800000004d1254e7e75947c0 <|
  consChunk 288 0x80000000080706fef3b9ba5b800000000a715ad2cc1a4437800000000531c74a6ed0b8a3 <|
  consChunk 288 0x8000000007b1476d9d3b5f1a800000000053292b26949a76800000000a3c039b98dee5c7 <|
  consChunk 288 0x8000000003a4f55dfba1557880000000028861a3cd2c55bb800000000231f8bb826907e2 <|
  consChunk 288 0x800000000057e69239bfc4658000000003b259c7c0e5cdcc8000000000541b1b2b8b642b <|
  consChunk 288 0x8000000000000000eb4af908800000000035ded74e757f3e80000000024e38f0148f8be7 <|
  0x80000000000cd1a9edd3538c80000000000cd4dc7494d23b80000000000000000660f2b1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3545` pass. -/
theorem node3545_first : firstCheck 3545 node3545 = true := by
  cega

/-- The fields `13` to `24` of the node `3545` pass. -/
theorem node3545_second : fieldsCheck 13 12 3545 node3545 = true := by
  cega

/-- The stored value of the node `3546`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3546 : ℕ :=
  consChunk 288 0x800000000000071fa0132b9e80000000000008d7beb30d7a7ffffffffffff6e8553184c4 <|
  consChunk 288 0x80000000000002c1dad373447ffffffffffffc94dd66bcc37ffffffffffffb2ae6641121 <|
  consChunk 288 0x7ffffffffffffe03f7514d3180000000000000cddf97911a7ffffffffffffdb8a74b3443 <|
  consChunk 288 0x8000000000000074dafa34d57fffffffffffff0ccbceaa85800000000000016fcfd82749 <|
  consChunk 288 0x7fffffffffffff4db8dbbef67fffffffffffff6624e8b58d80000000000000b432e8d323 <|
  consChunk 288 0x7fffffffffffffaa4339504080000000000000a2318f40b78000000000000008aa99aa25 <|
  consChunk 288 0x7fffffffffffffe0ede2eb2e800000000000007141728e1f7fffffffffffff9e9e0943c0 <|
  consChunk 288 0x7fffffffffffffb61f644d467fffffffffffffe11e5b8d0f7fffffffffffff9695e9f14a <|
  consChunk 288 0x800000060f7e77ba3d39101b80000006697369231a3a37d68000000000000010ef590aac <|
  consChunk 288 0x80000000f9793fcbb997337380000001e64e203330603d8b8000000401aeee15488016ff <|
  consChunk 288 0x800000000bec3bf1517e37fa8000000068604233d9c0266e800000009e14648a991b3dca <|
  consChunk 288 0x8000000013372f446d4adbee800000002a42b9f96b9ef666800000004d490e4ad9cdfe51 <|
  consChunk 288 0x80000000080f2031ea9d8527800000000a7190431edd30868000000005388cc4c7321276 <|
  consChunk 288 0x8000000007b79e06af32e60c8000000000545844014c96e1800000000a379142bb882c35 <|
  consChunk 288 0x8000000003af45ec4f79a4ad800000000289287c17830c1a8000000002335f5eb45e56bf <|
  consChunk 288 0x8000000000570fb72f7ffee88000000003b74a39aad9f9d48000000000528a5b6a2f9e0a <|
  consChunk 288 0x8000000000000000e712772c8000000000372ad32d52c22f80000000024dced4929e6a7c <|
  0x80000000000cd0d1e1c67be380000000000cd3fa54d1bef980000000000000000650999e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3546` pass. -/
theorem node3546_first : firstCheck 3546 node3546 = true := by
  cega

/-- The fields `13` to `24` of the node `3546` pass. -/
theorem node3546_second : fieldsCheck 13 12 3546 node3546 = true := by
  cega

/-- The stored value of the node `3547`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3547 : ℕ :=
  consChunk 288 0x8000000000000717463dce8e80000000000008ca77e808077ffffffffffff6f6dfe15a6d <|
  consChunk 288 0x80000000000002beec6d22bb7ffffffffffffc96fbb9bdf97ffffffffffffb2e87df4c79 <|
  consChunk 288 0x7ffffffffffffe064f9ee09e80000000000000cc9efc58d67ffffffffffffdbbf4be7bd4 <|
  consChunk 288 0x8000000000000074c20506557fffffffffffff0d0e14c6e9800000000000016f2e5c9a42 <|
  consChunk 288 0x7fffffffffffff4f0ff2fa587fffffffffffff669de4578380000000000000b3207e419d <|
  consChunk 288 0x7fffffffffffffaab38dc25880000000000000a15737f3f0800000000000000940dc3ac6 <|
  consChunk 288 0x7fffffffffffffe1ade8b88c8000000000000071582e6f977fffffffffffff9f3cf9557e <|
  consChunk 288 0x7fffffffffffffb6799f90c87fffffffffffffe16d31447a7fffffffffffff9690c54d58 <|
  consChunk 288 0x8000000611995f5be48bda4e800000066a9aecb8263e028b8000000000000011591dabbd <|
  consChunk 288 0x80000000faa7d51480ffb96e80000001e884e395009d14ab8000000404a9fe2710e41327 <|
  consChunk 288 0x800000000befb05c854a026d80000000687681609516841e800000009e7d575beac6372f <|
  consChunk 288 0x80000000135761530b6676d2800000002a85f420c6fa1dfa800000004d7e5d7456ad0a92 <|
  consChunk 288 0x8000000008172c1d62b81e4e800000000a721d0cfb88c26f80000000053f80e9fc258cae <|
  consChunk 288 0x8000000007bdb9e92c195a8f8000000000558f9a83c39e84800000000a3309e723288b6c <|
  consChunk 288 0x8000000003b982aa910b467f800000000289f59471cf38ff8000000002348428128432f4 <|
  consChunk 288 0x8000000000562055d0685eed8000000003bc6f2dd0b64a2f800000000050fd4fd8cd1092 <|
  consChunk 288 0x8000000000000000e2ee5e6b800000000038707c39380fb280000000024d7c2974c912f4 <|
  0x80000000000ccff0b855072e80000000000cd30f2d38d343800000000000000006405c7c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3547` pass. -/
theorem node3547_first : firstCheck 3547 node3547 = true := by
  cega

/-- The fields `13` to `24` of the node `3547` pass. -/
theorem node3547_second : fieldsCheck 13 12 3547 node3547 = true := by
  cega

/-- The stored value of the node `3548`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3548 : ℕ :=
  consChunk 288 0x800000000000070eda46c0be80000000000008bd268edd2d7ffffffffffff70573cdd2da <|
  consChunk 288 0x80000000000002bbfc3789587ffffffffffffc9925a6d98c7ffffffffffffb323cbb3b85 <|
  consChunk 288 0x7ffffffffffffe08b1c4e63480000000000000cb5d784daf7ffffffffffffdbf43ce143e <|
  consChunk 288 0x8000000000000074aa4d7bcc7fffffffffffff0d52f0f2e9800000000000016e81a79f1b <|
  consChunk 288 0x7fffffffffffff5065586fdf7fffffffffffff6719999a4180000000000000b213ae87f6 <|
  consChunk 288 0x7fffffffffffffab2b8c428480000000000000a079c62c5c8000000000000009d708c10e <|
  consChunk 288 0x7fffffffffffffe26d2c716080000000000000716643fc057fffffffffffff9fdb4fd6b2 <|
  consChunk 288 0x7fffffffffffffb6ceaf0a157fffffffffffffe1c23ea9887fffffffffffff968c5dc87f <|
  consChunk 288 0x8000000613abdfa7e17ca57d800000066bba3f63299dc2198000000000000011bbe577e4 <|
  consChunk 288 0x80000000fbd741faf6b652ca80000001eababdba9f5c197680000004079f79c31ea1a9c3 <|
  consChunk 288 0x800000000bf302959782470780000000688c289a434f2076800000009ee6e88f9f92bce2 <|
  consChunk 288 0x800000001377ff24cf50fa39800000002ac8ece5b2912689800000004db24a205db514e8 <|
  consChunk 288 0x80000000081f2a1b513f3996800000000a730516cea983d8800000000546a4dd03cab319 <|
  consChunk 288 0x8000000007c39ca39e69b204800000000056cf81da61462c800000000a2e736391da1773 <|
  consChunk 288 0x8000000003c3a84dfb48dabd80000000028ac9232976243d800000000235672edcd1ce08 <|
  consChunk 288 0x80000000005518d7e2d8cb448000000003c1c7d5cf9ca62580000000004f74c65b0cd429 <|
  consChunk 288 0x8000000000000000dede52e8800000000039ae5dd1788cd280000000024d425d10b6a139 <|
  0x80000000000ccf06b84e21ab80000000000cd21b446b3f55800000000000000006303b1e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3548` pass. -/
theorem node3548_first : firstCheck 3548 node3548 = true := by
  cega

/-- The fields `13` to `24` of the node `3548` pass. -/
theorem node3548_second : fieldsCheck 13 12 3548 node3548 = true := by
  cega

/-- The stored value of the node `3549`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3549 : ℕ :=
  consChunk 288 0x80000000000007065cdd325480000000000008afcb4bc17d7ffffffffffff714104fbe63 <|
  consChunk 288 0x80000000000002b90a82c9857ffffffffffffc9b5ac9d4f37ffffffffffffb360463b0e2 <|
  consChunk 288 0x7ffffffffffffe0b1d3ee69580000000000000ca1b362b947ffffffffffffdc2940c88a5 <|
  consChunk 288 0x800000000000007493cd2bda7fffffffffffff0d9a650b12800000000000016dc9fd7316 <|
  consChunk 288 0x7fffffffffffff51b8b4b1877fffffffffffff679804e65180000000000000b10c8d8a21 <|
  consChunk 288 0x7fffffffffffffabaadbc7c9800000000000009f9981745b800000000000000a6ce6f567 <|
  consChunk 288 0x7fffffffffffffe32b7b588480000000000000716bbc019d7fffffffffffffa07901c9dd <|
  consChunk 288 0x7fffffffffffffb71e9e19657fffffffffffffe21d4765237fffffffffffff9688ef56ed <|
  consChunk 288 0x8000000615b628fe747249a0800000066cd195e11a6f870c8000000000000012179a83c0 <|
  consChunk 288 0x80000000fd07931e6fe8c74080000001ecefbbd60827fe39800000040a8f7d6957e3e65d <|
  consChunk 288 0x800000000bf63432770d1cb58000000068a145a653473111800000009f5126cace9b0f00 <|
  consChunk 288 0x8000000013990944e1634137800000002b0ba1f178000dca800000004de4d987d4cd9837 <|
  consChunk 288 0x800000000827198aa3628962800000000a744ba73fde9d6b80000000054df97dbf9a5bf4 <|
  consChunk 288 0x8000000007c947a8dd2839038000000000581842b6bc0c16800000000a29d31862aaeff0 <|
  consChunk 288 0x8000000003cdb34f52e5ee7880000000028ba3620e01815f800000000236087c3a3579e0 <|
  consChunk 288 0x800000000053f9ce2806a0098000000003c75329e229c6eb80000000004df18fe526bd23 <|
  consChunk 288 0x8000000000000000dae1fa6f80000000003ae306b746e39080000000024d22c6746d6385 <|
  0x80000000000cce141c64cd7b80000000000cd11ed4ee847e80000000000000000620355d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3549` pass. -/
theorem node3549_first : firstCheck 3549 node3549 = true := by
  cega

/-- The fields `13` to `24` of the node `3549` pass. -/
theorem node3549_second : fieldsCheck 13 12 3549 node3549 = true := by
  cega

/-- The stored value of the node `3550`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3550 : ℕ :=
  consChunk 288 0x80000000000006fdced91a8b80000000000008a266ee9f697ffffffffffff722b496eed0 <|
  consChunk 288 0x80000000000002b617ba59577ffffffffffffc9d9a9f71407ffffffffffffb39de218355 <|
  consChunk 288 0x7ffffffffffffe0d9174304f80000000000000c8d8685f617ffffffffffffdc5e4f658f1 <|
  consChunk 288 0x80000000000000747e859b357fffffffffffff0de4648808800000000000016d07b506e9 <|
  consChunk 288 0x7fffffffffffff5309a932cc7fffffffffffff681920333f80000000000000b00b382eed <|
  consChunk 288 0x7fffffffffffffac311c29d8800000000000009eb6b80b32800000000000000b023d55cb <|
  consChunk 288 0x7fffffffffffffe3e8a6199b800000000000007168aa2ade7fffffffffffffa11601ec1f <|
  consChunk 288 0x7fffffffffffffb76977e0ed7fffffffffffffe27e0f9d377fffffffffffff9686af128d <|
  consChunk 288 0x8000000617b849b57dcc127b800000066de102782e9b9d2580000000000000126c29bfb4 <|
  consChunk 288 0x80000000fe38cc808b8a467080000001ef23dd53a6f9593a800000040d7a0ca6e31e5bd4 <|
  consChunk 288 0x800000000bf9462d5cf9c68c8000000068b5e13e3ae2b128800000009fbc1a04cff15c25 <|
  consChunk 288 0x8000000013ba7ec0b0f56cf5800000002b4e0e3808b2f660800000004e160cd66c66cacd <|
  consChunk 288 0x80000000082ef9d21475a906800000000a75f3150d1e06208000000005557f3fdf9e1a67 <|
  consChunk 288 0x8000000007cebc2dc3d8efa98000000000596a1d5b107476800000000a252da66f343ae0 <|
  consChunk 288 0x8000000003d79fcbed53171480000000028c848fa8dfecf180000000023667efe8950c64 <|
  consChunk 288 0x800000000052c3f53180e9688000000003cd0fd7b1e4af5f80000000004c74836f91a1cd <|
  consChunk 288 0x8000000000000000d6f8fc6880000000003c0d0ef86d302580000000024d1ea00618bd54 <|
  0x80000000000ccd190a574ad180000000000cd01a0453cbee800000000000000006104b10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3550` pass. -/
theorem node3550_first : firstCheck 3550 node3550 = true := by
  cega

/-- The fields `13` to `24` of the node `3550` pass. -/
theorem node3550_second : fieldsCheck 13 12 3550 node3550 = true := by
  cega

/-- The stored value of the node `3551`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3551 : ℕ :=
  consChunk 288 0x80000000000006f53115a11e8000000000000894fa4bbf747ffffffffffff7315fcf94bb <|
  consChunk 288 0x80000000000002b3244a609c7ffffffffffffc9fe4a29d2f7ffffffffffffb3dc93b301a <|
  consChunk 288 0x7ffffffffffffe100dcc799480000000000000c7954106327ffffffffffffdc93608c09b <|
  consChunk 288 0x80000000000000746a77b6a07fffffffffffff0e30e251e1800000000000016c3b2646cb <|
  consChunk 288 0x7fffffffffffff5457da67bb7fffffffffffff689ce438c280000000000000af0fc8c707 <|
  consChunk 288 0x7fffffffffffffacbdecfb9a800000000000009dd1b840f0800000000000000b96d46aba <|
  consChunk 288 0x7fffffffffffffe4a47e4e4680000000000000715d25efb17fffffffffffffa1b2422ffe <|
  consChunk 288 0x7fffffffffffffb7af4a6ac47fffffffffffffe2e4595dc67fffffffffffff9685d00503 <|
  consChunk 288 0x8000000619b22a6cbbe970dc800000066ee8719d10ca34e68000000000000012b985280c <|
  consChunk 288 0x80000000ff6ae80f9c51893680000001f15711acc05f88ec80000004105f0ee309fdd2bb <|
  consChunk 288 0x800000000bfc38cd6a60130e8000000068c9fe53b5a43ab580000000a027c2798c6a69e0 <|
  consChunk 288 0x8000000013dc5cec49e42ceb800000002b902988c6b45a7e800000004e45e08e65c6359a <|
  consChunk 288 0x800000000836ca61481b055b800000000a77fca700e3ebe380000000055d36179d8f2dad <|
  consChunk 288 0x8000000007d3fb1a30df8ac080000000005ac54cb71d2432800000000a2086d31a825ba6 <|
  consChunk 288 0x8000000003e1697993161d2b80000000028d6cef9477f412800000000236853658fd9eac <|
  consChunk 288 0x8000000000517835ea6e47968000000003d2fc3ada239c7780000000004afe7d2755a6ac <|
  consChunk 288 0x8000000000000000d32301cd80000000003d2b1c3a824bcf80000000024d37051ee81401 <|
  0x80000000000ccc15689e199680000000000ccf0cb8e6ee1c800000000000000006007c0d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3551` pass. -/
theorem node3551_first : firstCheck 3551 node3551 = true := by
  cega

/-- The fields `13` to `24` of the node `3551` pass. -/
theorem node3551_second : fieldsCheck 13 12 3551 node3551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
