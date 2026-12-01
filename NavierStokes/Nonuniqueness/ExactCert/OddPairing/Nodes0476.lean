/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0464
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3808` to `3815` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3808` to `3815`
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

* `node3808` to `node3815`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3808_first`, `_second` to `node3815_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3808`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3808 : ℕ :=
  consChunk 288 0x7ffffffffffffd1611b1622c7ffffffffffffc961c98a0e080000000000003750df9b925 <|
  consChunk 288 0x7ffffffffffffead4b6f216980000000000001ae955dbe89800000000000022f39b8e2b8 <|
  consChunk 288 0x80000000000000c1e78a376b7fffffffffffffadf3c3a31880000000000000f8249820c6 <|
  consChunk 288 0x7fffffffffffffca565d5576800000000000006764108fd47fffffffffffff707997b9c5 <|
  consChunk 288 0x8000000000000048f921672b800000000000004e6b4ca4507fffffffffffffb2ef5d7a8c <|
  consChunk 288 0x8000000000000013d4553a1b7fffffffffffffb7b175e4ba7fffffffffffffe859fc015e <|
  consChunk 288 0x80000000000000095088891c7fffffffffffffd778ef7774800000000000002edf7e2d45 <|
  consChunk 288 0x800000000000001ce2181e2e8000000000000002104a048680000000000000292572c30a <|
  consChunk 288 0x8000000488fed106dbdf5a4c800000046c119b189e407c8880000000000000018a6b39ec <|
  consChunk 288 0x80000001939dee64d2de8c088000000257f066566870113680000003aa029c3c02f66d59 <|
  consChunk 288 0x80000000122b8b34e546ab5a80000000a32aed2d2eafb1168000000115b73e1d16a63298 <|
  consChunk 288 0x800000001bdb813ce657156c8000000039a1e6a8b6e35f498000000067d68bef6eef7b56 <|
  consChunk 288 0x8000000006d61a890916eb9c800000000e04d99ccf7e904b80000000086b9302a7f6c705 <|
  consChunk 288 0x8000000009e653ae9428e7078000000000d4cac6f2533756800000000b094ce1d9696e8d <|
  consChunk 288 0x8000000003a96644bc2a49bd8000000005c2bd128a958c4c80000000010ac234274209da <|
  consChunk 288 0x8000000000559d16c674dbed8000000005489c709f376ad38000000000a2fd6e0728704f <|
  consChunk 288 0x80000000000000001c3f6b5280000000002e4c9beda8214b800000000372a32d7885b1d7 <|
  0x8000000000080ba9be2d7fe48000000000080aed2f43afba800000000000000001c4a7cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3808` pass. -/
theorem node3808_first : firstCheck 3808 node3808 = true := by
  cega

/-- The fields `13` to `24` of the node `3808` pass. -/
theorem node3808_second : fieldsCheck 13 12 3808 node3808 = true := by
  cega

/-- The stored value of the node `3809`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3809 : ℕ :=
  consChunk 288 0x7ffffffffffffd122530b0317ffffffffffffc9255d8b109800000000000037875b8b765 <|
  consChunk 288 0x7ffffffffffffeaa86dec16a80000000000001b1c4f118618000000000000232ca7bbe7c <|
  consChunk 288 0x80000000000000c3a69c8e197fffffffffffffad39e9f77480000000000000fa52afed14 <|
  consChunk 288 0x7fffffffffffffc9cee14304800000000000006849a11fff7fffffffffffff6f29e25c6d <|
  consChunk 288 0x800000000000004986d94246800000000000004eafaf8b247fffffffffffffb24f9c4bc4 <|
  consChunk 288 0x8000000000000013e4406abf7fffffffffffffb718f195de7fffffffffffffe82987f52c <|
  consChunk 288 0x8000000000000009ab58af1d7fffffffffffffd736737ef8800000000000002f7dedcd02 <|
  consChunk 288 0x800000000000001d194dd04880000000000000025de1a7148000000000000029870fdd2e <|
  consChunk 288 0x800000048552d13a11a0c3fe80000004685c84d5f08b1a33800000000000000152a3ebe3 <|
  consChunk 288 0x8000000192c7da61f4c18cf5800000025660825edbb2b18b80000003a73d3a529a01288a <|
  consChunk 288 0x80000000122dbee59668da4a80000000a326e2ad0554b46880000001155d6b9f55420487 <|
  consChunk 288 0x800000001bfab24176e288628000000039d14b2bdaff7b2a8000000067fe142796d37cb1 <|
  consChunk 288 0x8000000006d041b49cded158800000000e166cf4e7c4a1238000000008776f1c7e2418f9 <|
  consChunk 288 0x8000000009e283af02aa44ae8000000000d4cc67a24e4857800000000b1001d744927b1c <|
  consChunk 288 0x8000000003a394c7a246d9318000000005bec3d07d49aaa680000000010bd4e48e84c018 <|
  consChunk 288 0x800000000057310f7eb90a2280000000053d176b573527ef8000000000a4229d0794adfe <|
  consChunk 288 0x80000000000000001c22108c80000000002f7753ba2ddeb680000000036a5117e0ed0236 <|
  0x80000000000803a625a3a5d180000000000802e966fe9778800000000000000001c31927

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3809` pass. -/
theorem node3809_first : firstCheck 3809 node3809 = true := by
  cega

/-- The fields `13` to `24` of the node `3809` pass. -/
theorem node3809_second : fieldsCheck 13 12 3809 node3809 = true := by
  cega

/-- The stored value of the node `3810`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3810 : ℕ :=
  consChunk 288 0x7ffffffffffffd0e52ada94b7ffffffffffffc8eacb6518b800000000000037bbfff0761 <|
  consChunk 288 0x7ffffffffffffea7cdb7735880000000000001b4e56ad83b80000000000002364771b115 <|
  consChunk 288 0x80000000000000c56015fe4b7fffffffffffffac828e5a0780000000000000fc78efa289 <|
  consChunk 288 0x7fffffffffffffc9487ecee380000000000000692cc895e67fffffffffffff6dddeb4ba2 <|
  consChunk 288 0x800000000000004a131ac99e800000000000004ef0e637ce7fffffffffffffb1b14c7f16 <|
  consChunk 288 0x8000000000000013f4c5951f7fffffffffffffb682991bdc7fffffffffffffe7fb058abc <|
  consChunk 288 0x800000000000000a059bc91d7fffffffffffffd6f44b846980000000000000301a75d9f7 <|
  consChunk 288 0x800000000000001d5047a04d8000000000000002abd1d2598000000000000029e83b0099 <|
  consChunk 288 0x8000000481a2c68da462581b8000000464a390d793524071800000000000000119a95e61 <|
  consChunk 288 0x8000000191ee9f5acb88dc9d8000000254cd77c4818b4cc980000003a474364612581876 <|
  consChunk 288 0x80000000122fa7868efcc7f480000000a32066816d076b3280000001150070c4e6d53b1c <|
  consChunk 288 0x800000001c19dd176435e7ff8000000039fffc333f46e7d7800000006823eae20015068b <|
  consChunk 288 0x8000000006ca5c6dfe6a847c800000000e285735373f82a780000000088362030c5a02c4 <|
  consChunk 288 0x8000000009df0653f2c19faf8000000000d4c7bfd0efc0b3800000000b172791d0c565d0 <|
  consChunk 288 0x80000000039e23af96f8bffd8000000005bacc8e1d22b46880000000010d183e0c0a5f0f <|
  consChunk 288 0x800000000058c38c30e5840f800000000531c887d49514178000000000a53b5f03379ae1 <|
  consChunk 288 0x80000000000000001c04678d800000000030a6902b5476bc800000000361e5f885839e76 <|
  0x800000000007fb9abdc0e508800000000007faddd394c4a8800000000000000001c18710

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3810` pass. -/
theorem node3810_first : firstCheck 3810 node3810 = true := by
  cega

/-- The fields `13` to `24` of the node `3810` pass. -/
theorem node3810_second : fieldsCheck 13 12 3810 node3810 = true := by
  cega

/-- The stored value of the node `3811`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3811 : ℕ :=
  consChunk 288 0x7ffffffffffffd0a99d360b97ffffffffffffc8b20d0578f800000000000037eed2ebadc <|
  consChunk 288 0x7ffffffffffffea51fc9049e80000000000001b7f70210498000000000000239b0dd4044 <|
  consChunk 288 0x80000000000000c7141c5ad17fffffffffffffabcda2669f80000000000000fe97800375 <|
  consChunk 288 0x7fffffffffffffc8c3258f20800000000000006a0da1e5027fffffffffffff6c95916da9 <|
  consChunk 288 0x800000000000004a9dfc35e2800000000000004f2ef4ce317fffffffffffffb114563612 <|
  consChunk 288 0x800000000000001405fabac57fffffffffffffb5ee5ecdd97fffffffffffffe7ce7f2e02 <|
  consChunk 288 0x800000000000000a5f3c00ad7fffffffffffffd6b25e0c428000000000000030b511464e <|
  consChunk 288 0x800000000000001d871bf2f78000000000000002f9ff478c800000000000002a4908d9b3 <|
  consChunk 288 0x800000047def1911b3bf83e68000000460e71e82536c88cb8000000000000000df9418f5 <|
  consChunk 288 0x80000001911278220294906880000002533791eaa75af20a80000003a1a7f2e9300dc951 <|
  consChunk 288 0x800000001231478f2d451a8980000000a31790ab8845dc258000000114a078f618aecfa7 <|
  consChunk 288 0x800000001c3900dab12ffa99800000003a2dfb8292cb23318000000068481ad173af84fd <|
  consChunk 288 0x8000000006c46a822a380d19800000000e3a97796cf9735580000000088f6b2447ef1750 <|
  consChunk 288 0x8000000009dbdc21235adce78000000000d4bc760cc62c46800000000b1ebe0a1113f654 <|
  consChunk 288 0x800000000399147c55b1067e8000000005b6d7ac87bdcc0780000000010e8c2caa81a3a4 <|
  consChunk 288 0x80000000005a5372eb505988800000000526b4c7c33bd50d8000000000a646b54c5fbbb5 <|
  consChunk 288 0x80000000000000001be6705b800000000031d9ebf8c14dc280000000035967166829e28c <|
  0x800000000007f388236e5868800000000007f2cb11e90fab800000000000000001bff190

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3811` pass. -/
theorem node3811_first : firstCheck 3811 node3811 = true := by
  cega

/-- The fields `13` to `24` of the node `3811` pass. -/
theorem node3811_second : fieldsCheck 13 12 3811 node3811 = true := by
  cega

/-- The stored value of the node `3812`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3812 : ℕ :=
  consChunk 288 0x7ffffffffffffd06fa5013da7ffffffffffffc87b1c959868000000000000381fda61f78 <|
  consChunk 288 0x7ffffffffffffea27ce45a0f80000000000001baf9ec3291800000000000023d06fea614 <|
  consChunk 288 0x80000000000000c8c2d546f97fffffffffffffab1b17db2d8000000000000100ae89402e <|
  consChunk 288 0x7fffffffffffffc83ec4ec9b800000000000006aec482f3d7fffffffffffff6b50b38c40 <|
  consChunk 288 0x800000000000004b2793a839800000000000004f69dec4367fffffffffffffb078a16697 <|
  consChunk 288 0x800000000000001417f600e37fffffffffffffb55c35a1cf7fffffffffffffe7a3ffd3db <|
  consChunk 288 0x800000000000000ab822dbb27fffffffffffffd670920f0d80000000000000314dba187f <|
  consChunk 288 0x800000000000001dbde03f118000000000000003484e0e52800000000000002aa98d0c6c <|
  consChunk 288 0x800000047a384af489a36526800000045d27a56e161e4e548000000000000000a47d9865 <|
  consChunk 288 0x800000019033ad15431cfe1480000002519f2d848a866030800000039ed8ea9ae42b2243 <|
  consChunk 288 0x800000001232a25f892dea9680000000a30c80c55713517c80000001143dba88f1fa0e48 <|
  consChunk 288 0x800000001c581e908ed93b91800000003a5b4e862a48c40080000000686ab45eb9638146 <|
  consChunk 288 0x8000000006be6bb83b0968e5800000000e4d2de73b1f2d2780000000089b8a8ed46392f1 <|
  consChunk 288 0x8000000009d905f40bfc87258000000000d4aa1735d34135800000000b26c5f3b2f3ed6f <|
  consChunk 288 0x80000000039468d423f3c2fc8000000005b2e5803b3c58f780000000011030b878ba35fa <|
  consChunk 288 0x80000000005bdf87d5ff1b2c80000000051be1344b052f418000000000a74386697b10d9 <|
  consChunk 288 0x80000000000000001bc82afe80000000003310e5674bbec5800000000350d9c9a804fa92 <|
  0x800000000007eb6f1e389f65800000000007eab1e981e1b8800000000000000001be58b4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3812` pass. -/
theorem node3812_first : firstCheck 3812 node3812 = true := by
  cega

/-- The fields `13` to `24` of the node `3812` pass. -/
theorem node3812_second : fieldsCheck 13 12 3812 node3812 = true := by
  cega

/-- The stored value of the node `3813`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3813 : ℕ :=
  consChunk 288 0x7ffffffffffffd0373ed1cd37ffffffffffffc845f60da868000000000000384f1a780b1 <|
  consChunk 288 0x7ffffffffffffe9fe4ebd8c880000000000001bdee4adff4800000000000024049ff4873 <|
  consChunk 288 0x80000000000000ca6c59cf5b7fffffffffffffaa6ae56ba88000000000000102be251adb <|
  consChunk 288 0x7fffffffffffffc7bb51264a800000000000006bc8ce976e7fffffffffffff6a0f3ad310 <|
  consChunk 288 0x800000000000004baff138ab800000000000004fa1a5ce2c7fffffffffffffafde1ca7df <|
  consChunk 288 0x80000000000000142ac9f00f7fffffffffffffb4cc1546c17fffffffffffffe77b916513 <|
  consChunk 288 0x800000000000000b103a668a7fffffffffffffd62ed31d2f8000000000000031e46820c5 <|
  consChunk 288 0x800000000000001df4a6bd85800000000000000396a2d228800000000000002b09d6f8e3 <|
  consChunk 288 0x80000004767ed892b15bc49c800000045965978f573b049c8000000000000000687f2ecd <|
  consChunk 288 0x800000018f5284ed8a6bbabe800000025004a42dedf600ae800000039c0792a1ed546377 <|
  consChunk 288 0x800000001233bb6b3c987ec880000000a2ff56ba1082a1dc8000000113d86b5995a5ebe1 <|
  consChunk 288 0x800000001c7737a5f759d0f3800000003a87fb5b09817ac480000000688bc8a8903dffa3 <|
  consChunk 288 0x8000000006b85fda51de63eb800000000e601ae0530adf158000000008a7c076bcd0c12f <|
  consChunk 288 0x8000000009d6848f132739ab8000000000d4904e97cec3f3800000000b2f4010e2d1b7a6 <|
  consChunk 288 0x800000000390223f66121a4c8000000005aef658285a4ab880000000011205fe6fb03f8f <|
  consChunk 288 0x80000000005d667c66e2d34c80000000051152a5c91aa7698000000000a830bb5354ce91 <|
  consChunk 288 0x80000000000000001ba9978d8000000000344adfd9c0a6d780000000034843630b0d0171 <|
  0x800000000007e3506dec4753800000000007e2931a2590cd800000000000000001bcbc86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3813` pass. -/
theorem node3813_first : firstCheck 3813 node3813 = true := by
  cega

/-- The fields `13` to `24` of the node `3813` pass. -/
theorem node3813_second : fieldsCheck 13 12 3813 node3813 = true := by
  cega

/-- The stored value of the node `3814`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3814 : ℕ :=
  consChunk 288 0x7ffffffffffffd0006a0c4dc7ffffffffffffc812985e9aa8000000000000387c947413c <|
  consChunk 288 0x7ffffffffffffe9d57dfe67380000000000001c0d41e2959800000000000024379e25547 <|
  consChunk 288 0x80000000000000cc10accc997fffffffffffffa9bd0a7c0b8000000000000104c65440dc <|
  consChunk 288 0x7fffffffffffffc738c74820800000000000006ca339d3d87fffffffffffff68d12303d8 <|
  consChunk 288 0x800000000000004c371a49b1800000000000004fd64937dc7fffffffffffffaf44c293a5 <|
  consChunk 288 0x80000000000000143e82642f7fffffffffffffb43dfd3e7b7fffffffffffffe7553b52f9 <|
  consChunk 288 0x800000000000000b676e4f9b7fffffffffffffd5ed149e1d800000000000003279103009 <|
  consChunk 288 0x800000000000001e2b7cc6ae8000000000000003e4e4207e800000000000002b69ef5849 <|
  consChunk 288 0x8000000472c319c35585b56b8000000455a14498f8c3c26480000000000000002bb0fe0e <|
  consChunk 288 0x800000018e6f35dcfb36bae2800000024e68389e775159b38000000399343f94138ed8b0 <|
  consChunk 288 0x800000001234955fc231e47680000000a2f02b6af8a712ea800000011370b5755ee43cfb <|
  consChunk 288 0x800000001c964c5181a90b0a800000003ab405ac0af58d248000000068ab645b0ecfc078 <|
  consChunk 288 0x8000000006b246bda28a5906800000000e735e213ff129f98000000008b40caec4bf5ccd <|
  consChunk 288 0x8000000009d45825a59c5b068000000000d46f18a69f0ac9800000000b382c7e356dba6f <|
  consChunk 288 0x80000000038c41e576b149648000000005ab0a849dc61ff28000000001140c269d447144 <|
  consChunk 288 0x80000000005ee70333ba93be8000000005070d8bf03ca70d8000000000a90d5f96237516 <|
  consChunk 288 0x80000000000000001b8ab62880000000003587298078135880000000033fa9137a616231 <|
  0x800000000007db2ca2e1b04f800000000007da6f34263905800000000000000001bb1d11

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3814` pass. -/
theorem node3814_first : firstCheck 3814 node3814 = true := by
  cega

/-- The fields `13` to `24` of the node `3814` pass. -/
theorem node3814_second : fieldsCheck 13 12 3814 node3814 = true := by
  cega

/-- The stored value of the node `3815`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3815 : ℕ :=
  consChunk 288 0x7ffffffffffffcfcb2961e777ffffffffffffc7e105f31b7800000000000038a846427d5 <|
  consChunk 288 0x7ffffffffffffe9ad5e4ce6380000000000001c3ab3e3a0f8000000000000246967dd4c4 <|
  consChunk 288 0x80000000000000cdafb623617fffffffffffffa91190f28c8000000000000106c6f9264f <|
  consChunk 288 0x7fffffffffffffc6b72f3a0f800000000000006d7b7ce4487fffffffffffff67967e9aa4 <|
  consChunk 288 0x800000000000004cbd0723ae800000000000005007c5cded7fffffffffffffaeac9c917e <|
  consChunk 288 0x80000000000000145322d61e7fffffffffffffb3b1f64b657fffffffffffffe73101a460 <|
  consChunk 288 0x800000000000000bbdacb7d27fffffffffffffd5ab53783680000000000000330ba3fb92 <|
  consChunk 288 0x800000000000001e626a34f0800000000000000432fb446a800000000000002bc9d7347b <|
  consChunk 288 0x800000046f052b1ca38f6d7a8000000451dac4dc7a13229e7fffffffffffffffee294301 <|
  consChunk 288 0x800000018d89da40756d2a86800000024cca07d1c29c225980000003965f10d7ca1c3cd4 <|
  consChunk 288 0x800000001235317663cf5a5380000000a2df0adfab59b4a8800000011306ae5789cff9eb <|
  consChunk 288 0x800000001cb55a330ef3abd9800000003adf6c14c547841e8000000068c98b816bed8a5b <|
  consChunk 288 0x8000000006ac2047d8d1520e800000000e86f5fda3aacac18000000008c06e3399afde99 <|
  consChunk 288 0x8000000009d28002886c16e98000000000d446e4bc9255d5800000000b418a1db33e8259 <|
  consChunk 288 0x800000000388c859188cf3f08000000005a7225c71e01e4c8000000001164358d7c30388 <|
  consChunk 288 0x8000000000605fe3f819fd0b8000000004fd15c2350402948000000000a9d8bd0a3fcbba <|
  consChunk 288 0x80000000000000001b6b86fb800000000036c503d7dba0728000000003370fd810a0752b <|
  0x800000000007d303fe01a139800000000007d2467866494b800000000000000001b97a60

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3815` pass. -/
theorem node3815_first : firstCheck 3815 node3815 = true := by
  cega

/-- The fields `13` to `24` of the node `3815` pass. -/
theorem node3815_second : fieldsCheck 13 12 3815 node3815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
