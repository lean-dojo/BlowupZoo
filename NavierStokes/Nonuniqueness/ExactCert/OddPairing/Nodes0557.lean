/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0545
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4456` to `4463` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4456` to `4463`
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

* `node4456` to `node4463`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4456_first`, `_second` to `node4463_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4456`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4456 : ℕ :=
  consChunk 288 0x800000000000039c741b9ef880000000000004cac2f06bdc7ffffffffffffaa20338d210 <|
  consChunk 288 0x80000000000001cc683cfc107ffffffffffffde4ce777bd57ffffffffffffd6c0ac2920f <|
  consChunk 288 0x7fffffffffffff02c8f5a647800000000000006fb6ccd31b7ffffffffffffeac9d21868f <|
  consChunk 288 0x80000000000000524ba13d7f7fffffffffffff68b71f6fcf80000000000000bb1da50168 <|
  consChunk 288 0x7fffffffffffff9542aa053c7fffffffffffffb0d9684704800000000000007f4c989172 <|
  consChunk 288 0x7fffffffffffffe3629b11c98000000000000058a511c6a880000000000000083731ba59 <|
  consChunk 288 0x7fffffffffffffeced18e7fa80000000000000332bfbc1cb7fffffffffffffbfbb2a74e7 <|
  consChunk 288 0x7fffffffffffffce9f71be517ffffffffffffffd22f4e6797fffffffffffffc20890a88b <|
  consChunk 288 0x80000004a6d3f8eba03f17c9800000058db830839769ed8f7ffffffffffffffc10371c81 <|
  consChunk 288 0x80000000ba6cbe90ae9f60ca8000000152f1d50706092d6880000002c70c393f04ae422f <|
  consChunk 288 0x8000000008811bd43f5ab2f9800000004b4e9d3e9456907b800000007a4b84771ba092a9 <|
  consChunk 288 0x800000000f081e666764750e800000001dd652c89a1bf7368000000034b32c2aa1f61e3a <|
  consChunk 288 0x800000000565ffc57bceab0b80000000087f6a0fe174d74e800000000409c8b139e1a7d5 <|
  consChunk 288 0x8000000005055ee5b3a2aeba8000000000304ec932ad60f28000000006f16d8c6e2cb1c3 <|
  consChunk 288 0x8000000002ad84cd45ad9b96800000000219aebdeacee06b80000000014990b3452f6334 <|
  consChunk 288 0x80000000003f6221c686772b800000000358a0a350dcd8838000000000492b932d742bd3 <|
  consChunk 288 0x800000000000000087edeb6380000000002228b4fa1926538000000001c416692d95d0bf <|
  0x80000000000a0fd3fafe246880000000000a0fe3afcdfca6800000000000000004742a10

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4456` pass. -/
theorem node4456_first : firstCheck 4456 node4456 = true := by
  cega

/-- The fields `13` to `24` of the node `4456` pass. -/
theorem node4456_second : fieldsCheck 13 12 4456 node4456 = true := by
  cega

/-- The stored value of the node `4457`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4457 : ℕ :=
  consChunk 288 0x80000000000003938a93085c80000000000004c2039b50a97ffffffffffffaa8ce6fbca9 <|
  consChunk 288 0x80000000000001c94a6028fb7ffffffffffffde8e7792d037ffffffffffffd7270b37631 <|
  consChunk 288 0x7fffffffffffff0591b599f4800000000000006eaba29d147ffffffffffffeaf980e489c <|
  consChunk 288 0x8000000000000051dad881557fffffffffffff698fb534a180000000000000b952be0af2 <|
  consChunk 288 0x7fffffffffffff9656b8bd867fffffffffffffb1a415771f800000000000007e9a9de193 <|
  consChunk 288 0x7fffffffffffffe41cee20fb8000000000000057ba51d27480000000000000084acb36dc <|
  consChunk 288 0x7fffffffffffffed40bcaab48000000000000032a4646e3d7fffffffffffffc012c592e2 <|
  consChunk 288 0x7fffffffffffffceef2cb2537ffffffffffffffda279b5cb7fffffffffffffc26426eb50 <|
  consChunk 288 0x80000004a13235d837e5049a8000000587fd3593e53ca4227ffffffffffffffbdc00af81 <|
  consChunk 288 0x80000000b97619931816bfad800000015131b5c96bc2c20980000002c356406852c4df53 <|
  consChunk 288 0x8000000008774080d6eb0341800000004afb8fdc71f51a088000000079b62c2241fbaa94 <|
  consChunk 288 0x800000000ef0c518d2f109df800000001daa6d2ac57ccaa1800000003474fe53e2a3f92b <|
  consChunk 288 0x80000000055e2bc160a37acb8000000008756cd3b3ff01af800000000403f97c79ad9eb9 <|
  consChunk 288 0x8000000004fffe4690348edb80000000003017a172b66b708000000006e980136622b905 <|
  consChunk 288 0x8000000002aa3b4d42bf79cc8000000002186134a227dfc58000000001491a1192a7d409 <|
  consChunk 288 0x80000000003faf506de8cec080000000035444c3cbf869598000000000498fae3c887934 <|
  consChunk 288 0x80000000000000008a47771b800000000021c1a4d30928208000000001bfed54c930cd3a <|
  0x80000000000a12ff1a254f5d80000000000a13083aad7cd980000000000000000481c061

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4457` pass. -/
theorem node4457_first : firstCheck 4457 node4457 = true := by
  cega

/-- The fields `13` to `24` of the node `4457` pass. -/
theorem node4457_second : fieldsCheck 13 12 4457 node4457 = true := by
  cega

/-- The stored value of the node `4458`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4458 : ℕ :=
  consChunk 288 0x800000000000038a6a4a657b80000000000004b8fbc2a4027ffffffffffffaafe4345019 <|
  consChunk 288 0x80000000000001c616b4447f7ffffffffffffded1654b6687ffffffffffffd78f6c7a459 <|
  consChunk 288 0x7fffffffffffff0869612eeb800000000000006d998844d07ffffffffffffeb2a7c80d00 <|
  consChunk 288 0x800000000000005166cfaa057fffffffffffff6a6cdec18b80000000000000b78127f538 <|
  consChunk 288 0x7fffffffffffff9773a8a2677fffffffffffffb272c53723800000000000007de0812e6e <|
  consChunk 288 0x7fffffffffffffe4d92435388000000000000056cae2c835800000000000000860a393ad <|
  consChunk 288 0x7fffffffffffffed98f9592080000000000000321da741ee7fffffffffffffc06dd8d3c8 <|
  consChunk 288 0x7fffffffffffffcf4304063a7ffffffffffffffe234cbc9f7fffffffffffffc2c19dc100 <|
  consChunk 288 0x800000049b9306444ae401ed80000005823fb579adb113c77ffffffffffffffbab4b5c8b <|
  consChunk 288 0x80000000b881511bfad4654a800000014f75b4fa2502df0580000002bfa68b1d29bf7118 <|
  consChunk 288 0x80000000086d6fea11f617fd800000004aa8f0b9c04ab8668000000079219cccdb7f834b <|
  consChunk 288 0x800000000ed99fb6cfe3bf01800000001d7ebd8a8e5f6c4f80000000343713ce22f75301 <|
  consChunk 288 0x80000000055666fd8ca6e3d280000000086b79f5e18bd75d8000000003fe39b132f47d0d <|
  consChunk 288 0x8000000004fab0a3ea69d4ee80000000002fe3a6c05561ea8000000006e1a800f07b1bb4 <|
  consChunk 288 0x8000000002a6e10d785da00380000000021717d332472789800000000148a006a3be4190 <|
  consChunk 288 0x80000000003ffb7c761c1be980000000034fe6e0f97e1221800000000049f5c6615de7ab <|
  consChunk 288 0x80000000000000008cad32728000000000215467e28023288000000001bbcc0f8f40802e <|
  0x80000000000a16107b0479d380000000000a1612f02435988000000000000000048f7010

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4458` pass. -/
theorem node4458_first : firstCheck 4458 node4458 = true := by
  cega

/-- The fields `13` to `24` of the node `4458` pass. -/
theorem node4458_second : fieldsCheck 13 12 4458 node4458 = true := by
  cega

/-- The stored value of the node `4459`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4459 : ℕ :=
  consChunk 288 0x800000000000038113323d8480000000000004afab139b8b7ffffffffffffab744fdf2e5 <|
  consChunk 288 0x80000000000001c2cd0e82617ffffffffffffdf15b1566b57ffffffffffffd7f9cf25be2 <|
  consChunk 288 0x7fffffffffffff0b4fe62f04800000000000006c8079aa877ffffffffffffeb5cc69886f <|
  consChunk 288 0x8000000000000050ef7012337fffffffffffff6b4ead145f80000000000000b5a8f8abc0 <|
  consChunk 288 0x7fffffffffffff98998326fb7fffffffffffffb34575c617800000000000007d1e17e7b6 <|
  consChunk 288 0x7fffffffffffffe5971133318000000000000055d6d4445b800000000000000878b36d44 <|
  consChunk 288 0x7fffffffffffffedf5d064df800000000000003197dfc7b67fffffffffffffc0cc74e71c <|
  consChunk 288 0x7fffffffffffffcf9b1c134f7ffffffffffffffea53f66dd7fffffffffffffc32111e125 <|
  consChunk 288 0x8000000495f66dfadbbec953800000057c7fb36a759694d77ffffffffffffffb7e42664e <|
  consChunk 288 0x80000000b78e5804794862aa800000014dbdc14f4b49e0b180000002bbfd10313cefaf0e <|
  consChunk 288 0x800000000863a9ca067a348a800000004a56bd7bed3d7eaf80000000788dcfd535c7a633 <|
  consChunk 288 0x800000000ec2acc0c35b06f3800000001d53423c6fe97c6f8000000033f96a240d2125c4 <|
  consChunk 288 0x80000000054eb16bedd4c22880000000086190abee8ee9ea8000000003f8889c8cc1c27a <|
  consChunk 288 0x8000000004f57542959a9e4c80000000002fb2e569b7e72b8000000006d9e59c4afff1e4 <|
  consChunk 288 0x8000000002a375fac1462545800000000215d2763aee0be880000000014821a0a12f20c7 <|
  consChunk 288 0x80000000004046436c9d0cb180000000034b87563bcb50e780000000004a5e1830c7c5e0 <|
  consChunk 288 0x80000000000000008f1f55bf800000000020e1094740efb38000000001b7b26e72ed426d <|
  0x80000000000a1908040dc09c80000000000a1903b666c8628000000000000000049d3945

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4459` pass. -/
theorem node4459_first : firstCheck 4459 node4459 = true := by
  cega

/-- The fields `13` to `24` of the node `4459` pass. -/
theorem node4459_second : fieldsCheck 13 12 4459 node4459 = true := by
  cega

/-- The stored value of the node `4460`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4460 : ℕ :=
  consChunk 288 0x80000000000003778570d28f80000000000004a611748ba47ffffffffffffabef10e2506 <|
  consChunk 288 0x80000000000001bf6d6688207ffffffffffffdf5b59ff0817ffffffffffffd8662f9bb19 <|
  consChunk 288 0x7fffffffffffff0e45182068800000000000006b607cf4147ffffffffffffeb905efe9c8 <|
  consChunk 288 0x800000000000005074ac42c07fffffffffffff6c352208ab80000000000000b3ca5acad3 <|
  consChunk 288 0x7fffffffffffff99c84460167fffffffffffffb41c226367800000000000007c5344fc3a <|
  consChunk 288 0x7fffffffffffffe656813f028000000000000054de3f773c800000000000000892f0169e <|
  consChunk 288 0x7fffffffffffffee5742dd828000000000000031133058297fffffffffffffc12ea6d91e <|
  consChunk 288 0x7fffffffffffffcff7933ba47fffffffffffffff282399e27fffffffffffffc3829ab412 <|
  consChunk 288 0x80000004905cae88b1cf139a8000000576bd6f47e12c4f837ffffffffffffffb550e45a1 <|
  consChunk 288 0x80000000b69d32c10e411456800000014c09e585644a925780000002b859f6547e0daae3 <|
  consChunk 288 0x800000000859eefb1336cbde800000004a04fd21aa1f43388000000077facb7b2478cd6f <|
  consChunk 288 0x800000000eabed4e4daf50e9800000001d27fea9684152948000000033bc06a5aede771a <|
  consChunk 288 0x8000000005470b08ff2d3545800000000857b1af21cecd1d8000000003f2e65308da2a10 <|
  consChunk 288 0x8000000004f04c0633f2e4ce80000000002f85632e0a33f08000000006d23a628f1d5e8e <|
  consChunk 288 0x80000000029ffaba9dd2f572800000000214910794b34f128000000001479e6c178b0f0a <|
  consChunk 288 0x8000000000408f1cfa12805c80000000034726e40c09f8f380000000004ac8c9687075a8 <|
  consChunk 288 0x8000000000000000919e1a5d800000000020678c67439e6c8000000001b3a0764fc5d530 <|
  0x80000000000a1be59c00c1ae80000000000a1bda73f6b74b800000000000000004ab1c29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4460` pass. -/
theorem node4460_first : firstCheck 4460 node4460 = true := by
  cega

/-- The fields `13` to `24` of the node `4460` pass. -/
theorem node4460_second : fieldsCheck 13 12 4460 node4460 = true := by
  cega

/-- The stored value of the node `4461`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4461 : ℕ :=
  consChunk 288 0x800000000000036dc1615a78800000000000049c2f047ed57ffffffffffffac6e870b06c <|
  consChunk 288 0x80000000000001bbf7d4cab57ffffffffffffdfa25b3d0d57ffffffffffffd8d4877d684 <|
  consChunk 288 0x7fffffffffffff1148b232a5800000000000006a39a1e49d7ffffffffffffebc543c966f <|
  consChunk 288 0x800000000000004ff67ee21e7fffffffffffff6d2031faf880000000000000b1e58bb8ca <|
  consChunk 288 0x7fffffffffffff9affdc2daf7fffffffffffffb4f6c2b076800000000000007b7ff77090 <|
  consChunk 288 0x7fffffffffffffe7173a07b48000000000000053e146cfcb8000000000000008af4ca2f1 <|
  consChunk 288 0x7fffffffffffffeebd5064f780000000000000308fc136037fffffffffffffc19477626e <|
  consChunk 288 0x7fffffffffffffd0588181847fffffffffffffffabcad4e47fffffffffffffc3e64a57ad <|
  consChunk 288 0x800000048ac63f7d24a5353a8000000570f95d00d096ae0b7ffffffffffffffb2fd54ff1 <|
  consChunk 288 0x80000000b5adf5fb1c9e8203800000014a5a460f50ada3c980000002b4bd8f3c38fc7541 <|
  consChunk 288 0x8000000008504158eb96b4ab8000000049b3bf08a3debd27800000007768a1abae5a4aa1 <|
  consChunk 288 0x800000000e9564b511119bf2800000001cfcfab1cb5d469780000000337ef587aa1d2d4e <|
  consChunk 288 0x80000000053f73e2bfd6ddce80000000084ddf0abb82c7268000000003ed5397a8835651 <|
  consChunk 288 0x8000000004eb35690ee87da180000000002f5b2031464a208000000006caa8e4804d3a72 <|
  consChunk 288 0x80000000029c7097cba9e136800000000213538222b1a6658000000001471664e10a1a3e <|
  consChunk 288 0x800000000040d560290d1e98800000000342c6a37b68f31280000000004b35eb3fee2c1c <|
  consChunk 288 0x80000000000000009429baa780000000001fe7f0a8d211678000000001af965a2358abfb <|
  0x80000000000a1ea91d7f4c2980000000000a1e970336e91b800000000000000004b918e5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4461` pass. -/
theorem node4461_first : firstCheck 4461 node4461 = true := by
  cega

/-- The fields `13` to `24` of the node `4461` pass. -/
theorem node4461_second : fieldsCheck 13 12 4461 node4461 = true := by
  cega

/-- The stored value of the node `4462`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4462 : ℕ :=
  consChunk 288 0x8000000000000363c7881fd18000000000000492040edfc77ffffffffffffacf2b0738ed <|
  consChunk 288 0x80000000000001b86c89d1097ffffffffffffdfeaaf4c6037ffffffffffffd944ce529c2 <|
  consChunk 288 0x7fffffffffffff145a5e3f9780000000000000690bff330a7ffffffffffffebfb71cbdc8 <|
  consChunk 288 0x800000000000004f74e7be977fffffffffffff6e0fc89cfa80000000000000affad59201 <|
  consChunk 288 0x7fffffffffffff9c4031b4fc7fffffffffffffb5d54ad9d1800000000000007aa4265ca4 <|
  consChunk 288 0x7fffffffffffffe7d8fd53138000000000000052e013d4c58000000000000008cdbb3a7d <|
  consChunk 288 0x7fffffffffffffef27f60bd980000000000000300dbe0c4f7fffffffffffffc1fdeb202e <|
  consChunk 288 0x7fffffffffffffd0bdf95384800000000000000030051a557fffffffffffffc44c2f26bd <|
  consChunk 288 0x800000048533baf58521865d800000056b3410aa31a5abe57ffffffffffffffb0ebc8d9e <|
  consChunk 288 0x80000000b4c0c1abbc7f576f8000000148af193422bd890980000002b128497556ec7f72 <|
  consChunk 288 0x800000000846a369b31acad180000000496318227e01647a8000000076d76c4868ec350b <|
  consChunk 288 0x800000000e7f17b30b125141800000001cd241185b4a9c688000000033424781f6a9fb1e <|
  consChunk 288 0x800000000537ec1b94202fb58000000008441ba4d0df064d8000000003e7d19e3d18334b <|
  consChunk 288 0x8000000004e63251a111faaf80000000002f3418360968bc8000000006c3346806ef74c2 <|
  consChunk 288 0x800000000298d94e6bc2860180000000021219f1ea6e051f80000000014689ce513e970e <|
  consChunk 288 0x800000000041184ec6a7413f80000000033e67e47142d8fb80000000004ba580c6c7accf <|
  consChunk 288 0x800000000000000096c2720280000000001f6238640c81b88000000001ab9470c6e2d6cf <|
  0x80000000000a21526d37f9c280000000000a21394896853d800000000000000004c72fa2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4462` pass. -/
theorem node4462_first : firstCheck 4462 node4462 = true := by
  cega

/-- The fields `13` to `24` of the node `4462` pass. -/
theorem node4462_second : fieldsCheck 13 12 4462 node4462 = true := by
  cega

/-- The stored value of the node `4463`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4463 : ℕ :=
  consChunk 288 0x8000000000000359987e4578800000000000048790f60b097ffffffffffffad7b89d827a <|
  consChunk 288 0x80000000000001b4cbc05e7d7ffffffffffffe0344fa29df7ffffffffffffd9b6fa9fc2d <|
  consChunk 288 0x7fffffffffffff1779bf44228000000000000067d7ae7c837ffffffffffffec32e550497 <|
  consChunk 288 0x800000000000004eefe7a3847fffffffffffff6f03cfde1e80000000000000ae0a864bdc <|
  consChunk 288 0x7fffffffffffff9d89285c0c7fffffffffffffb6b7ac7f568000000000000079bfcb403e <|
  consChunk 288 0x7fffffffffffffe89b8c37628000000000000051dad3a99b8000000000000008ee2e6b85 <|
  consChunk 288 0x7fffffffffffffef972d582e800000000000002f8d525cde7fffffffffffffc26b03a7d0 <|
  consChunk 288 0x7fffffffffffffd1280958078000000000000000b49fe7ca7fffffffffffffc4b4566774 <|
  consChunk 288 0x800000047fa5c2c84e6dee8880000005656e23bc67f5ff297ffffffffffffffaf1e88762 <|
  consChunk 288 0x80000000b3d5b9d2ad73b1838000000147089b61811576c280000002ad9a9c0be5daeb1a <|
  consChunk 288 0x80000000083d17e2754affaa8000000049131ef7bf86d3e880000000764747bfb473d009 <|
  consChunk 288 0x800000000e690b4d211d8576800000001ca7dd51268d40fe8000000033060e761caff528 <|
  consChunk 288 0x80000000053073e87953861180000000083a6a9c4c33fa458000000003e261b6f45e3fc0 <|
  consChunk 288 0x8000000004e143cf44d98d3c80000000002f1043ab876d888000000006bbe061c9ed9ee9 <|
  consChunk 288 0x80000000029536c364c7628a800000000210e47079d1b793800000000145f8fb918da8a8 <|
  consChunk 288 0x80000000004157249585945080000000033a0bfe4def508f80000000004c1787fdcdcc09 <|
  consChunk 288 0x800000000000000099687cdc80000000001ed67171e239818000000001a79b24b52874ec <|
  0x80000000000a23e179dc651c80000000000a23c13286e8dd800000000000000004d5608c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4463` pass. -/
theorem node4463_first : firstCheck 4463 node4463 = true := by
  cega

/-- The fields `13` to `24` of the node `4463` pass. -/
theorem node4463_second : fieldsCheck 13 12 4463 node4463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
