/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0453
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3720` to `3727` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3720` to `3727`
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

* `node3720` to `node3727`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3720_first`, `_second` to `node3727_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3720`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3720 : ℕ :=
  consChunk 288 0x7fffffffffffffb3f2d4869c7fffffffffffff65af0fa72f80000000000000bef57322de <|
  consChunk 288 0x80000000000000154a1ae6ca7ffffffffffffff0904b6b77800000000000000cb889ffbc <|
  consChunk 288 0x7ffffffffffffff5f02df4058000000000000004dd389c927fffffffffffffee3796bad6 <|
  consChunk 288 0x8000000000000003a4cee64e8000000000000000a125d090800000000000000511076858 <|
  consChunk 288 0x8000000000000000b8371079800000000000000ed3f7dc0c7ffffffffffffffce6616e76 <|
  consChunk 288 0x80000000000000051486f07a8000000000000007ac9d3de180000000000000072794b9cc <|
  consChunk 288 0x7ffffffffffffff98950870c80000000000000022a32b0457fffffffffffffefedf246a8 <|
  consChunk 288 0x80000000000000001ebba52c7fffffffffffffff48702b4b7ffffffffffffffb0f29504a <|
  consChunk 288 0x80000005a554e58847fc25dc800000059136b0259d6524857ffffffffffffffd102a3f1c <|
  consChunk 288 0x80000001ac7218384e28485480000002b1b2b89037acc69f8000000470eb27886dfc2f57 <|
  consChunk 288 0x800000000ec91c079c1ff71c800000008b306cd3b0c4a2aa8000000109a2b1ac1545e98a <|
  consChunk 288 0x80000000185c12c788b03b63800000002cd325eb6618a18380000000513738e26f658bc8 <|
  consChunk 288 0x8000000008418166df1b0fce800000000fe191867812fa488000000007ee39fd779907db <|
  consChunk 288 0x800000000dcdbd0d30b7644780000000007e0cc9cd04b577800000000f72bc6a0bd23d7d <|
  consChunk 288 0x8000000005b98e4246846b7f80000000060eb44ca641ee378000000002525dfd827f8e01 <|
  consChunk 288 0x8000000000175c3d58d32ab3800000000516551e509a32c6800000000045d37185dc32ff <|
  consChunk 288 0x80000000000000002301fc79800000000015ab5d319ef5c68000000002212ddc4c0620c9 <|
  0x80000000000a5f88133d894380000000000a5f33a8d011408000000000000000028f29d0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3720` pass. -/
theorem node3720_first : firstCheck 3720 node3720 = true := by
  cega

/-- The fields `13` to `24` of the node `3720` pass. -/
theorem node3720_second : fieldsCheck 13 12 3720 node3720 = true := by
  cega

/-- The stored value of the node `3721`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3721 : ℕ :=
  consChunk 288 0x7fffffffffffffa99108945c7fffffffffffff59fd82bbf480000000000000ca8956f1ff <|
  consChunk 288 0x80000000000000107e993a2c7ffffffffffffff6c7acb7718000000000000014beaa55d9 <|
  consChunk 288 0x7ffffffffffffff887ad13a88000000000000003c1a5d9507ffffffffffffff1a11cf755 <|
  consChunk 288 0x8000000000000002d9c85f3a80000000000000020c554edc8000000000000003249eb88b <|
  consChunk 288 0x8000000000000001e1c2cd06800000000000000fddc879e77ffffffffffffffbc33f506c <|
  consChunk 288 0x80000000000000058338ec138000000000000006857840e98000000000000006d8b1081b <|
  consChunk 288 0x7ffffffffffffff97b85f2a180000000000000016fa121cc7ffffffffffffff08f0bf81a <|
  consChunk 288 0x800000000000000077a37b4f7fffffffffffffff25156b357ffffffffffffffba2345382 <|
  consChunk 288 0x80000005a292be510585e2fc800000058e3d0e34a8758c1b7ffffffffffffffd26a16e20 <|
  consChunk 288 0x80000001acc1efe38b4403c480000002b1560fc287cafde5800000046f496ee62c3383b4 <|
  consChunk 288 0x800000000ed562bb09cf0d44800000008b9b965da94c85dc800000010a2fc8ed3af92435 <|
  consChunk 288 0x80000000184a2c2c04b3454e800000002cd6851f1f92875480000000516c135c40484749 <|
  consChunk 288 0x80000000083e40ad6ba61131800000000fcb0e311d5e7d568000000007e507b7390970fd <|
  consChunk 288 0x800000000dcaddfb8783c75280000000007e312b353f2b6d800000000f618098a5b093fe <|
  consChunk 288 0x8000000005c3a45458bfe081800000000613501d455274dd8000000002525eeff22b3e1e <|
  consChunk 288 0x800000000016e8da24e938df80000000052581bc08c12d658000000000461ebaa4490151 <|
  consChunk 288 0x800000000000000022ef0f8b800000000014f344f83064cd800000000226e4aa20e66963 <|
  0x80000000000a59740d001a0680000000000a591dc6e6c5628000000000000000028c166e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3721` pass. -/
theorem node3721_first : firstCheck 3721 node3721 = true := by
  cega

/-- The fields `13` to `24` of the node `3721` pass. -/
theorem node3721_second : fieldsCheck 13 12 3721 node3721 = true := by
  cega

/-- The stored value of the node `3722`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3722 : ℕ :=
  consChunk 288 0x7fffffffffffff9f398adb1d7fffffffffffff4e5ac5c38e80000000000000d60cdd6763 <|
  consChunk 288 0x800000000000000bb35dd0917ffffffffffffffcfcfa8398800000000000001cbf779f93 <|
  consChunk 288 0x7ffffffffffffffb1f1b289c8000000000000002a5f7c56a7ffffffffffffff50b06ca60 <|
  consChunk 288 0x80000000000000020fcf35eb800000000000000375e76e9b80000000000000013919fdfc <|
  consChunk 288 0x8000000000000003096cf3a08000000000000010e69e25047ffffffffffffffaa239c832 <|
  consChunk 288 0x8000000000000005f0a77b5c80000000000000055ec1eb7d800000000000000688cfc00e <|
  consChunk 288 0x7ffffffffffffff96e1dd83b8000000000000000b509673f7ffffffffffffff1315e2e91 <|
  consChunk 288 0x8000000000000000d1163cb87fffffffffffffff00e6561f7ffffffffffffffc3655cfa8 <|
  consChunk 288 0x800000059fce03eaf930bf8a800000058b41cf607fc43cf37ffffffffffffffd3ead9e59 <|
  consChunk 288 0x80000001ad0eab7d4bf6b5de80000002b0f563de06ef23a2800000046da3c88cad543b0b <|
  consChunk 288 0x800000000ee1bd1e387446e8800000008c06f0d6dda86cda800000010abb6b190472fea7 <|
  consChunk 288 0x800000001838dfe85cdfff37800000002cdafb4ab3154dab8000000051a206ae5d34c79f <|
  consChunk 288 0x80000000083b0067d6403826800000000fb4935803c34c628000000007dbfdc1c5808ecc <|
  consChunk 288 0x800000000dc773aff353654c80000000007e6209f0bacf11800000000f4fd4dae5b15edd <|
  consChunk 288 0x8000000005cd5b8c73946e60800000000617c8f90c8544728000000002521de3ce26074e <|
  consChunk 288 0x8000000000167cfe3e336417800000000534c04609f8401e8000000000466f30ab63ae9e <|
  consChunk 288 0x800000000000000022dc73cb80000000001439b8c99f18d080000000022ce267024df847 <|
  0x80000000000a535a69fd403280000000000a53024e82df8280000000000000000288ff30

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3722` pass. -/
theorem node3722_first : firstCheck 3722 node3722 = true := by
  cega

/-- The fields `13` to `24` of the node `3722` pass. -/
theorem node3722_second : fieldsCheck 13 12 3722 node3722 = true := by
  cega

/-- The stored value of the node `3723`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3723 : ℕ :=
  consChunk 288 0x7fffffffffffff94eceee4a47fffffffffffff42c771c6b680000000000000e17f755d66 <|
  consChunk 288 0x8000000000000006e8c6be5180000000000000032fc67fed8000000000000024ba72e01b <|
  consChunk 288 0x7ffffffffffffffdb6431bd980000000000000018a45977a7ffffffffffffff8750ce6b6 <|
  consChunk 288 0x800000000000000146f35bc78000000000000004ddc279677fffffffffffffff4e9dce50 <|
  consChunk 288 0x80000000000000042f15ff8e8000000000000011ee6c073c7ffffffffffffff98369f29c <|
  consChunk 288 0x80000000000000065cb656a380000000000000043899ab97800000000000000637ecb233 <|
  consChunk 288 0x7ffffffffffffff9612acc7b7ffffffffffffffffa9228f77ffffffffffffff1d4e0064d <|
  consChunk 288 0x80000000000000012b0eee707ffffffffffffffedbf682cd7ffffffffffffffccb767205 <|
  consChunk 288 0x800000059d06b2a54d6c6317800000058844ed09f16fdd527ffffffffffffffd5845727c <|
  consChunk 288 0x80000001ad58458c1e3f727f80000002b090b4183ea3d898800000046bfa34881afccac8 <|
  consChunk 288 0x800000000eee2a66aa5002f7800000008c7274d83e3e257b800000010b458efc13074915 <|
  consChunk 288 0x8000000018283101cd606e29800000002ce0892d2f18b9c98000000051d90f7a80b4b7e7 <|
  consChunk 288 0x800000000837c06d0f71abe1800000000f9e26746d8b746a8000000007d31dfe7937a961 <|
  consChunk 288 0x800000000dc37f679221041280000000007e9f65249f4802800000000f3dbe6d47e31735 <|
  consChunk 288 0x8000000005d6af738ff1bb1e80000000061c1e794d233d3e8000000002519aa71ed23074 <|
  consChunk 288 0x8000000000161917161a1aef8000000005440bacc7f6d36b800000000046c4c8fd6b5304 <|
  consChunk 288 0x800000000000000022ca24c28000000000137f77537f825a800000000233262aaa53ab07 <|
  0x80000000000a4d7fb4899a3b80000000000a4d1ac085c44580000000000000000285e429

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3723` pass. -/
theorem node3723_first : firstCheck 3723 node3723 = true := by
  cega

/-- The fields `13` to `24` of the node `3723` pass. -/
theorem node3723_second : fieldsCheck 13 12 3723 node3723 = true := by
  cega

/-- The stored value of the node `3724`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3724 : ℕ :=
  consChunk 288 0x7fffffffffffff8aabe57fcc7fffffffffffff37443e70cf80000000000000ece0704e26 <|
  consChunk 288 0x80000000000000021f469fb880000000000000095f8bd4e9800000000000002caf03da34 <|
  consChunk 288 0x80000000000000004cdfefbf80000000000000006eacafcc7ffffffffffffffbded66d8f <|
  consChunk 288 0x80000000000000007f4af73b800000000000000643c26c647ffffffffffffffd655c3466 <|
  consChunk 288 0x8000000000000005529786158000000000000012f52413967ffffffffffffff866f11a80 <|
  consChunk 288 0x8000000000000006c744e37d80000000000000031323adc58000000000000005e601e427 <|
  consChunk 288 0x7ffffffffffffff954c11e907fffffffffffffff406735c87ffffffffffffff27987054f <|
  consChunk 288 0x80000000000000018584fd0f7ffffffffffffffeb65c0c827ffffffffffffffd617a557f <|
  consChunk 288 0x800000059a3c8922f913f30680000005854625d9ae31354c7ffffffffffffffd735d11e3 <|
  consChunk 288 0x80000001ad9e9fb23fb072dc80000002b027dc13808b5f50800000046a4c7df64dd0c865 <|
  consChunk 288 0x800000000efaa888482d8871800000008cde0ff2ec2acee5800000010bce199de3b24b6b <|
  consChunk 288 0x8000000018181f5775e5ed5b800000002ce72a68c1484f11800000005211229c1aa2c1b6 <|
  consChunk 288 0x80000000083480a2fea35b94800000000f87cabd3044f0fb8000000007ca69284e901b09 <|
  consChunk 288 0x800000000dbf0190b81e0c8f80000000007ee9604758529a800000000f2b40b841fcb646 <|
  consChunk 288 0x8000000005df9aec8252cf7c8000000006205045d9e1c4d6800000000250d48e61d2ac10 <|
  consChunk 288 0x800000000015bd8e79a1a4448000000005535e660d0aac4b8000000000471f7b7bb4ac3c <|
  consChunk 288 0x800000000000000022b81e15800000000012c54a4a0cf245800000000239aed1c030c3db <|
  0x80000000000a47f8669c665080000000000a4791719c981280000000000000000282c570

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3724` pass. -/
theorem node3724_first : firstCheck 3724 node3724 = true := by
  cega

/-- The fields `13` to `24` of the node `3724` pass. -/
theorem node3724_second : fieldsCheck 13 12 3724 node3724 = true := by
  cega

/-- The stored value of the node `3725`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3725 : ℕ :=
  consChunk 288 0x7fffffffffffff80772037b77fffffffffffff2bd1e3e25180000000000000f82f1f5d67 <|
  consChunk 288 0x7ffffffffffffffd575178a7800000000000000f8bc4812480000000000000349c9160d7 <|
  consChunk 288 0x8000000000000002e2aaf29a7fffffffffffffff534b0c537fffffffffffffff4808f1d2 <|
  consChunk 288 0x7fffffffffffffffb8ecc9d28000000000000007a7c22e057ffffffffffffffb7d88caeb <|
  consChunk 288 0x800000000000000673cae8b68000000000000013fab889b97ffffffffffffff74cf11dc2 <|
  consChunk 288 0x8000000000000007303246228000000000000001ee840a49800000000000000593091314 <|
  consChunk 288 0x7ffffffffffffff948f5d0c37ffffffffffffffe86b4cdb77ffffffffffffff31f48eaab <|
  consChunk 288 0x8000000000000001e06f16f07ffffffffffffffe902e4af17ffffffffffffffdf844e5f9 <|
  consChunk 288 0x80000005976f19258bc65a9f8000000582450dfa4b3561ab7ffffffffffffffd8fe73105 <|
  consChunk 288 0x80000001ade188af79155c4e80000002afba9cedf0e092ac80000004689a4921537eadf7 <|
  consChunk 288 0x800000000f0734770bc67730800000008d49a70aeddd82ac800000010c54e2469dcd875f <|
  consChunk 288 0x800000001808a85b4ea17e95800000002ceed69c1982bbcf80000000524a2ec808879364 <|
  consChunk 288 0x80000000083140fa260229c9800000000f7181b3b1ae7a048000000007c1df1978e6c146 <|
  consChunk 288 0x800000000db9fa03b9541db480000000007f403bb93a1016800000000f185dcc89b20b78 <|
  consChunk 288 0x8000000005e8186165ebecbd8000000006245e1395697dd580000000024fca9eeffebf37 <|
  consChunk 288 0x8000000000156ac856d248f2800000000562b27eaf885c308000000000477f44a40aa2bf <|
  consChunk 288 0x800000000000000022a65b7e8000000000120c01ca1a8a288000000002407b00ca9361b6 <|
  0x80000000000a426954c43bcb80000000000a420065b854588000000000000000027fa319

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3725` pass. -/
theorem node3725_first : firstCheck 3725 node3725 = true := by
  cega

/-- The fields `13` to `24` of the node `3725` pass. -/
theorem node3725_second : fieldsCheck 13 12 3725 node3725 = true := by
  cega

/-- The stored value of the node `3726`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3726 : ℕ :=
  consChunk 288 0x7fffffffffffff764f34b9ee7fffffffffffff2070fc81ab80000000000001036af0605c <|
  consChunk 288 0x7ffffffffffffff891495dbb8000000000000015b3fee323800000000000003c8299c6be <|
  consChunk 288 0x8000000000000005776a32b17ffffffffffffffe3839a4a38000000000000002b058b6fc <|
  consChunk 288 0x7ffffffffffffffef3ea703d800000000000000909a4fc247ffffffffffffff9974c94f4 <|
  consChunk 288 0x8000000000000007929030678000000000000014ff1d64727ffffffffffffff635849e87 <|
  consChunk 288 0x800000000000000797619cb78000000000000000cad9e82980000000000000053efd5a7f <|
  consChunk 288 0x7ffffffffffffff93ddd6ddf7ffffffffffffffdcda2d1df7ffffffffffffff3c61d65b1 <|
  consChunk 288 0x80000000000000023bc5fb677ffffffffffffffe6984691e7ffffffffffffffe8fbcc34b <|
  consChunk 288 0x80000005949de249542bcf15800000057f4128b762f7517b7ffffffffffffffdadd634a9 <|
  consChunk 288 0x80000001ae20c6a68cc3e9fc80000002af48ac43e26891fc8000000466e32a3f63e8ec41 <|
  consChunk 288 0x800000000f13caa11c4cd0ad800000008db51a9f6212fd5c800000010cd9b99dc5aab662 <|
  consChunk 288 0x8000000017f9c84c4a827742800000002cf78356c8bf3dc58000000052841f82be1b5984 <|
  consChunk 288 0x80000000082e016689262436800000000f5b4c0d079dffcb8000000007b97f3f4f148bcf <|
  consChunk 288 0x800000000db4686754969cef80000000007fa445dfb156a5800000000f051731007e4ef2 <|
  consChunk 288 0x8000000005f02215fe65920a80000000062847a1552ff3fa80000000024e7bd3317245ab <|
  consChunk 288 0x80000000001521201605329f80000000057201be216a1248800000000047e4264349ef3f <|
  consChunk 288 0x80000000000000002294d8cb800000000011546eafeecac8800000000247892c74de8382 <|
  0x80000000000a3cd1f726496680000000000a3c6714f362c38000000000000000027c7d38

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3726` pass. -/
theorem node3726_first : firstCheck 3726 node3726 = true := by
  cega

/-- The fields `13` to `24` of the node `3726` pass. -/
theorem node3726_second : fieldsCheck 13 12 3726 node3726 = true := by
  cega

/-- The stored value of the node `3727`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3727 : ℕ :=
  consChunk 288 0x7fffffffffffff6c34865c747fffffffffffff1521ed53c4800000000000010e93849a07 <|
  consChunk 288 0x7ffffffffffffff3cd6f1589800000000000001bd7eec643800000000000004460c622e4 <|
  consChunk 288 0x80000000000000080afc14387ffffffffffffffd1d87e62880000000000000061795a8d4 <|
  consChunk 288 0x7ffffffffffffffe304bbaa7800000000000000a695e08517ffffffffffffff7b2bc3535 <|
  consChunk 288 0x8000000000000008aed3967b8000000000000016024963717ffffffffffffff520b8b107 <|
  consChunk 288 0x8000000000000007fcbd7c287fffffffffffffffa83ba3018000000000000004e9dca4ff <|
  consChunk 288 0x7ffffffffffffff9338af95a7ffffffffffffffd1550e1267ffffffffffffff46dff5516 <|
  consChunk 288 0x80000000000000029786a3177ffffffffffffffe427426a77fffffffffffffff27cece6b <|
  consChunk 288 0x8000000591c870d497014e48800000057c3a05e17220d4ca7ffffffffffffffdcd1d3201 <|
  consChunk 288 0x80000001ae5c2368465fd5bb80000002aed1c5dc9552a0d5800000046526bfdb4e033443 <|
  consChunk 288 0x800000000f206786e0b91ecc800000008e204c1240fdde4d800000010d5c725539481277 <|
  consChunk 288 0x8000000017eb7bac90406f7d800000002d01267b5caf48c78000000052bee0c823275564 <|
  consChunk 288 0x80000000082ac1d76a16189a800000000f452ac3404d53758000000007b14922e20af881 <|
  consChunk 288 0x800000000dae4caa8e8f0d6680000000008015c7db9cee97800000000ef16ed427e51d4f <|
  consChunk 288 0x8000000005f7b28dd0707e1b80000000062c0cb3c7df7e8b80000000024ce769774744d0 <|
  consChunk 288 0x800000000014e0e62462992780000000058145d4cda1bd1c8000000000484e26a3a4e35a <|
  consChunk 288 0x8000000000000000228391db8000000000109f5d04292ca780000000024ed7a527b422fd <|
  0x80000000000a3731d16b018180000000000a36c502eb8cae8000000000000000027953e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3727` pass. -/
theorem node3727_first : firstCheck 3727 node3727 = true := by
  cega

/-- The fields `13` to `24` of the node `3727` pass. -/
theorem node3727_second : fieldsCheck 13 12 3727 node3727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
