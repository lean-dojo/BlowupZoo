/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0398
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `3280` to `3287` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `3280` to `3287`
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

* `node3280` to `node3287`: the stored value of a node, `54` signed slots of
  width `96`.
* `node3280_first`, `_second` to `node3287_first`, `_second`: the two tests of a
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

/-- The stored value of the node `3280`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3280 : ℕ :=
  consChunk 288 0x80000000000001eca8915ff380000000000012afab0f1ab87fffffffffffedc8950a2de7 <|
  consChunk 288 0x80000000000001532d93d1837ffffffffffffa8f73f3dca07ffffffffffffff607b96e8f <|
  consChunk 288 0x7ffffffffffffd119c2ca0c5800000000000011dd56032eb8000000000000067d8c692df <|
  consChunk 288 0x80000000000000874171fd23800000000000001710dfd4c78000000000000039847d8524 <|
  consChunk 288 0x7fffffffffffff45486da62d7fffffffffffffbd5f3a7e40800000000000013bc4a40456 <|
  consChunk 288 0x800000000000002320a8595c7fffffffffffff9deff2b0f580000000000000a41b324732 <|
  consChunk 288 0x7ffffffffffffff6a6ddc75d80000000000000e6fab08fd47fffffffffffffce71482607 <|
  consChunk 288 0x800000000000006239ae64977fffffffffffffce90a6ff0e7fffffffffffff9ecc2f3c03 <|
  consChunk 288 0x80000002939292a3ef94b74b800000029a2f8799dfd90cf480000000000000376d31e0f5 <|
  consChunk 288 0x80000000439237ea14c0faf28000000054135e509cbcde2480000000cbba969de0dbc3ab <|
  consChunk 288 0x8000000002f92c28f87808188000000014539d7408d0c92a800000002e005763294cfc5f <|
  consChunk 288 0x8000000003f5b6178c47181b800000000af4e1b7e95f4fc180000000102cc476eb582cff <|
  consChunk 288 0x80000000018c2deec3f408238000000003d774b4589999b58000000000e665ca29b75247 <|
  consChunk 288 0x8000000001c14cf290e0020c80000000003b13fa71f8a6b280000000023ead6f8938fa3b <|
  consChunk 288 0x8000000000eac8d502f162dc800000000163ed3343f6f7af80000000004dd5f4b8b0c187 <|
  consChunk 288 0x800000000035921751863cc88000000000c9cf4fdf751fe680000000001d71b44c1e7549 <|
  consChunk 288 0x80000000000000d320773d4080000000003418cbdd5f4a0280000000009798fbbe3867f6 <|
  0x80000000000910bf91f3f5b280000000000937616a65d115800000000000000087722513

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3280` pass. -/
theorem node3280_first : firstCheck 3280 node3280 = true := by
  cega

/-- The fields `13` to `24` of the node `3280` pass. -/
theorem node3280_second : fieldsCheck 13 12 3280 node3280 = true := by
  cega

/-- The stored value of the node `3281`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3281 : ℕ :=
  consChunk 288 0x8000000000000219d02d87c5800000000000131b97fbdc6f7fffffffffffed8ea7fcb7a3 <|
  consChunk 288 0x800000000000016ccda417797ffffffffffffa6d815f10a27fffffffffffffe1e716134d <|
  consChunk 288 0x7ffffffffffffd02c2dd03c28000000000000124c6893a90800000000000006091d63667 <|
  consChunk 288 0x8000000000000084de59c88e8000000000000014dda90bc1800000000000004941027c21 <|
  consChunk 288 0x7fffffffffffff3c53a4d8827fffffffffffffbb7702af4180000000000001443fd6844f <|
  consChunk 288 0x80000000000000274d53aa007fffffffffffffa55878768b80000000000000a4be4dfd24 <|
  consChunk 288 0x7ffffffffffffff8ceaf29ee80000000000000e72eb5b57b7fffffffffffffd00730aa60 <|
  consChunk 288 0x80000000000000631ec188e47fffffffffffffcc431554317fffffffffffff948c4f46c9 <|
  consChunk 288 0x8000000292c29dbb05614b0f800000029bbb1dce7202ca86800000000000003814bb472e <|
  consChunk 288 0x800000004383e229f6648ef48000000053f6099d68cea99880000000cb52e88d32b34f89 <|
  consChunk 288 0x8000000002f4aef77f95810d80000000145a6f86d1e349ba800000002de3cc6ac2c1cb3f <|
  consChunk 288 0x8000000003fa208bb852cf54800000000ae832fb3d60db5c8000000010268cf45c814eda <|
  consChunk 288 0x80000000018c05a06b20303f8000000003d32428c227b2488000000000e6b16950fc7b10 <|
  consChunk 288 0x8000000001c1da5e8974d8b480000000003a946635cf34fa80000000023cfc079a7c6938 <|
  consChunk 288 0x8000000000e88648ae0830b6800000000162fb933ae3537980000000004f9c981f7b8fa6 <|
  consChunk 288 0x800000000034f74f77ea9cb38000000000ca4d0ced40159880000000001cecf76426dcb0 <|
  consChunk 288 0x80000000000000cd8dd9fb71800000000032f7aff8f54a618000000000975c6e1bb2bd81 <|
  0x80000000000919297cacdb448000000000093fba7578ed6980000000000000008517ba16

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3281` pass. -/
theorem node3281_first : firstCheck 3281 node3281 = true := by
  cega

/-- The fields `13` to `24` of the node `3281` pass. -/
theorem node3281_second : fieldsCheck 13 12 3281 node3281 = true := by
  cega

/-- The stored value of the node `3282`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3282 : ℕ :=
  consChunk 288 0x800000000000024681a3966580000000000013826f0f5cf47fffffffffffed579f1a7937 <|
  consChunk 288 0x8000000000000186706bf4237ffffffffffffa4d404a65927fffffffffffffce315aa9fd <|
  consChunk 288 0x7ffffffffffffcf4c7ee5b40800000000000012b454f8cd5800000000000005990f10640 <|
  consChunk 288 0x8000000000000082411775ac8000000000000012dbddf222800000000000005936268b14 <|
  consChunk 288 0x7fffffffffffff334adb26f77fffffffffffffb99b3a1907800000000000014c3ccb6c31 <|
  consChunk 288 0x800000000000002b8033a95f7fffffffffffffacb4e1965680000000000000a50e61ae58 <|
  consChunk 288 0x7ffffffffffffffb125b3d1580000000000000e6f9f9f9777fffffffffffffd178db7f33 <|
  consChunk 288 0x8000000000000063d1f7a7827fffffffffffffca463780437fffffffffffff8a67619c26 <|
  consChunk 288 0x800000029206e9bdfdaec8d9800000029d56b978b050dc9d8000000000000038ec79f67c <|
  consChunk 288 0x80000000437859fbd6d7044a8000000053e0a143e2aff43380000000cb02acd56f54d742 <|
  consChunk 288 0x8000000002f0599f44059929800000001462d6f076bf295a800000002dccfb6dca93d2e9 <|
  consChunk 288 0x8000000003fee474db5a0a2f800000000add0b1df8498eb9800000001020e448b09a8b84 <|
  consChunk 288 0x80000000018c04e88e1e191f8000000003cee31a8c30cca38000000000e718d92e82a9a3 <|
  consChunk 288 0x8000000001c28f278344179780000000003a08f750fa8ba780000000023b9f2a90e07b4d <|
  consChunk 288 0x8000000000e6360e1430fbf080000000016229a09f9443718000000000517143128a013a <|
  consChunk 288 0x8000000000344cbeeec3198a8000000000cadf859a4ef40880000000001c745e89eb7203 <|
  consChunk 288 0x80000000000000c82426b3ed800000000031e20a4134c1ad8000000000973c3cb8251d96 <|
  0x800000000009218a6521e9bd80000000000947ffccece3cd800000000000000082c37a90

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3282` pass. -/
theorem node3282_first : firstCheck 3282 node3282 = true := by
  cega

/-- The fields `13` to `24` of the node `3282` pass. -/
theorem node3282_second : fieldsCheck 13 12 3282 node3282 = true := by
  cega

/-- The stored value of the node `3283`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3283 : ℕ :=
  consChunk 288 0x8000000000000272a534983380000000000013e435f747f17fffffffffffed23713ec8b6 <|
  consChunk 288 0x80000000000001a006b7294e7ffffffffffffa2eafb797b07fffffffffffffbaeeffdb31 <|
  consChunk 288 0x7ffffffffffffce7ad455be4800000000000013152c6459f8000000000000052d3a4f3c1 <|
  consChunk 288 0x800000000000007f6c2d0063800000000000001104f0818980000000000000695a152db1 <|
  consChunk 288 0x7fffffffffffff2a34171dc67fffffffffffffb7cd09d3398000000000000153b7e8eb84 <|
  consChunk 288 0x800000000000002fb28f0baf7fffffffffffffb4069a384480000000000000a50cbcd74e <|
  consChunk 288 0x7ffffffffffffffd6c7eac3980000000000000e65be2469c7fffffffffffffd2c8b58a5a <|
  consChunk 288 0x8000000000000064515e9c577fffffffffffffc89ae97e697fffffffffffff806190b66a <|
  consChunk 288 0x80000002915e90379158371f800000029f02194631ff97e98000000000000039ede9d8e5 <|
  consChunk 288 0x80000000436f78b7e0d402d78000000053d2cdfeb6fda9fb80000000cac8d8c6bfd8d0b2 <|
  consChunk 288 0x8000000002ec2a5c8c71eeea80000000146cc623da9d0eb9800000002dbba4c232fb27e3 <|
  consChunk 288 0x800000000403ffadf917638b800000000ad35d4c5649a12180000000101bbd9d65e3bef8 <|
  consChunk 288 0x80000000018c2a2a055d61088000000003caac51c00ba8d98000000000e79be4a27cb96f <|
  consChunk 288 0x8000000001c369cb966653b280000000003972af1bb2ecb280000000023a94e0da16b637 <|
  consChunk 288 0x8000000000e3d8bbe618fb348000000001617617925969c3800000000053525c5636fb16 <|
  consChunk 288 0x800000000033933f5d7ce3478000000000cb86171ec1754d80000000001c07699990c3f1 <|
  consChunk 288 0x80000000000000c2e22b3185800000000030d7b1b30e346280000000009736b2016736b2 <|
  0x80000000000929ebde51a197800000000009503cf299d0878000000000000000807579aa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3283` pass. -/
theorem node3283_first : firstCheck 3283 node3283 = true := by
  cega

/-- The fields `13` to `24` of the node `3283` pass. -/
theorem node3283_second : fieldsCheck 13 12 3283 node3283 = true := by
  cega

/-- The stored value of the node `3284`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3284 : ℕ :=
  consChunk 288 0x800000000000029e24cc93918000000000001440f4eedce27fffffffffffecf214fc4493 <|
  consChunk 288 0x80000000000001b981aab2647ffffffffffffa11ce5c943e7fffffffffffffa8281e5563 <|
  consChunk 288 0x7ffffffffffffcdb74ba0b938000000000000136f00b4c6b800000000000004c58171187 <|
  consChunk 288 0x800000000000007c61f53fea800000000000000f531664888000000000000079a2b22493 <|
  consChunk 288 0x7fffffffffffff2115b7a0237fffffffffffffb60d56b79b800000000000015aadc44b26 <|
  consChunk 288 0x8000000000000033de3a44a37fffffffffffffbb4ec653b680000000000000a4bb273803 <|
  consChunk 288 0x7fffffffffffffffd7a8439780000000000000e55424c7507fffffffffffffd3f8f921ec <|
  consChunk 288 0x80000000000000649b19c51e7fffffffffffffc74150d8237fffffffffffff767f35d48b <|
  consChunk 288 0x8000000290c8c4f67c09fe6880000002a0bcfdc10944eeac800000000000003b12c3ea97 <|
  consChunk 288 0x8000000043691bf12216c9d88000000053cc3f029002233c80000000caa473575434d0f3 <|
  consChunk 288 0x8000000002e81fb461c4507080000000147830aec059aa2c800000002daf8c54aec3c65b <|
  consChunk 288 0x800000000409701b510a233c800000000acb1d2a8a3e209e8000000010170da3d79e13f2 <|
  consChunk 288 0x80000000018c73e4ff5865e48000000003c67b3dbcc238258000000000e83a7102dfe8f4 <|
  consChunk 288 0x8000000001c468e15357dec5800000000038d2968aa97bcd800000000239db1512f4a9de <|
  consChunk 288 0x8000000000e16f441d4eb398800000000160dfc3268e59798000000000553e38994f85a1 <|
  consChunk 288 0x800000000032cbcd78c3c4fa8000000000cc40038e578b9480000000001ba5834108d65c <|
  consChunk 288 0x80000000000000bdc6bd578080000000002fd85da93f03ae8000000000974a1ddc546b2e <|
  0x800000000009323cfe0272c98000000000095869eea471fc80000000000000007e2de8a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3284` pass. -/
theorem node3284_first : firstCheck 3284 node3284 = true := by
  cega

/-- The fields `13` to `24` of the node `3284` pass. -/
theorem node3284_second : fieldsCheck 13 12 3284 node3284 = true := by
  cega

/-- The stored value of the node `3285`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3285 : ℕ :=
  consChunk 288 0x80000000000002c8ebad0f3e8000000000001498b63f96037fffffffffffecc380e39385 <|
  consChunk 288 0x80000000000001d2d297af927ffffffffffff9f69adc0fce7fffffffffffff95e4a9c281 <|
  consChunk 288 0x7ffffffffffffcd0203b7634800000000000013c1e353a9280000000000000461d2387fc <|
  consChunk 288 0x80000000000000792492f60f800000000000000dc15a2d5c800000000000008a05838964 <|
  consChunk 288 0x7fffffffffffff17f679be087fffffffffffffb45cc71e5080000000000001611b0cb1f6 <|
  consChunk 288 0x8000000000000037fda425507fffffffffffffc28e3862de80000000000000a41be00cf4 <|
  consChunk 288 0x80000000000000024e5ac1dd80000000000000e3e2b9bb3d7fffffffffffffd50bb0eae4 <|
  consChunk 288 0x8000000000000064ad6d001d7fffffffffffffc638df82817fffffffffffff6cc4d6710a <|
  consChunk 288 0x800000029044cfda79c4165080000002a28725cd85a02dc3800000000000003c550808ca <|
  consChunk 288 0x800000004365243758d416588000000053cca8f1bd93320980000000ca9492bfe2528fe2 <|
  consChunk 288 0x8000000002e4385e8c209b3b8000000014850aee957d1e2f800000002da878e82ac95a80 <|
  consChunk 288 0x80000000040f33954758c00f800000000ac43e9e1bfba894800000001012ca24d1ac757b <|
  consChunk 288 0x80000000018ce0b52775c8ca8000000003c24bd2ec1e89ff8000000000e8f476888b5583 <|
  consChunk 288 0x8000000001c58b0fde2c80e980000000003829bccd836f4c8000000002396f862201ccf8 <|
  consChunk 288 0x8000000000defae602e050a5800000000160657c427af979800000000057331efe6e41ae <|
  consChunk 288 0x800000000031f785cf35b5cc8000000000cd0c6e2f9ededd80000000001b4e02ccad4b8c <|
  consChunk 288 0x80000000000000b8d0baff9480000000002ee3a9c302316c80000000009774d625090f30 <|
  0x8000000000093a74be4086fd8000000000096079b883bc6c80000000000000007beccdb3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3285` pass. -/
theorem node3285_first : firstCheck 3285 node3285 = true := by
  cega

/-- The fields `13` to `24` of the node `3285` pass. -/
theorem node3285_second : fieldsCheck 13 12 3285 node3285 = true := by
  cega

/-- The stored value of the node `3286`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3286 : ℕ :=
  consChunk 288 0x80000000000002f2e67bec4c80000000000014eb86274f557fffffffffffec97ab67a0ab <|
  consChunk 288 0x80000000000001ebeb1b114f7ffffffffffff9dd13ac05a47fffffffffffff842c546883 <|
  consChunk 288 0x7ffffffffffffcc5b1b3b7bb8000000000000140de5a12778000000000000040223a10c4 <|
  consChunk 288 0x8000000000000075b5fd3b60800000000000000c4b7fe1f9800000000000009a77d38338 <|
  consChunk 288 0x7fffffffffffff0edd5e8b077fffffffffffffb2bbc93ce88000000000000166fc9c1dcf <|
  consChunk 288 0x800000000000003c0bc93b427fffffffffffffc9c57ab1ee80000000000000a3318e4470 <|
  consChunk 288 0x8000000000000004cb1b305c80000000000000e207e225857fffffffffffffd602bb5187 <|
  consChunk 288 0x800000000000006486c0e10e7fffffffffffffc580644e167fffffffffffff633715c205 <|
  consChunk 288 0x800000028fd208711333493480000002a4604cedf99b2538800000000000003daefc2681 <|
  consChunk 288 0x800000004363742da5749b728000000053d3c4ec2553ea3880000000ca985a8420cce23e <|
  consChunk 288 0x8000000002e07335abf8e35880000000149349cd7b4c6585800000002da6338221eff8fa <|
  consChunk 288 0x80000000041547d9402b3538800000000abeb5a2d8d6d8bc80000000100ee9b0721f3d6f <|
  consChunk 288 0x80000000018d6f4fdaa7b3f28000000003be1a72cfc278a18000000000e9c9f848c750d0 <|
  consChunk 288 0x8000000001c6cf09152f03598000000000377935bb9a60828000000002394fbd763d2ee8 <|
  consChunk 288 0x8000000000dc7d22a376a485800000000160062886af2b948000000000592f4c374639c3 <|
  consChunk 288 0x80000000003117a0dc08d0b38000000000cdea5942e714a380000000001b002ed987ab0f <|
  consChunk 288 0x80000000000000b3ff09d6fc80000000002df9194918da90800000000097b5378ec8f07c <|
  0x800000000009429fe35f325e800000000009687b5e0b6f2a800000000000000079b245ef

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3286` pass. -/
theorem node3286_first : firstCheck 3286 node3286 = true := by
  cega

/-- The fields `13` to `24` of the node `3286` pass. -/
theorem node3286_second : fieldsCheck 13 12 3286 node3286 = true := by
  cega

/-- The stored value of the node `3287`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node3287 : ℕ :=
  consChunk 288 0x800000000000031c03a22f618000000000001539731053067fffffffffffec6e8a742c31 <|
  consChunk 288 0x8000000000000204bd7aa1637ffffffffffff9c536bab6bc7fffffffffffff73062cdbd4 <|
  consChunk 288 0x7ffffffffffffcbc2ab944bd800000000000014531aa1c99800000000000003a6704850e <|
  consChunk 288 0x800000000000007218237aee800000000000000aedc6027b80000000000000aaeefeada2 <|
  consChunk 288 0x7fffffffffffff05d1777d057fffffffffffffb12a9a0a77800000000000016c4fa71cd0 <|
  consChunk 288 0x80000000000000400412da557fffffffffffffd0f4e77b7e80000000000000a1ff24bbba <|
  consChunk 288 0x80000000000000074889220680000000000000dfc44011017fffffffffffffd6dfce90b4 <|
  consChunk 288 0x800000000000006425a144db7fffffffffffffc51626443c7fffffffffffff59da9cf6bb <|
  consChunk 288 0x800000028f6fd3d1807b2bd880000002a6482b8b84490f6d800000000000003f1b22e3ba <|
  consChunk 288 0x800000004363f015cd94ed958000000053e14fdc5658722c80000000caaefa1ebc5b04b3 <|
  consChunk 288 0x8000000002dccf2f646d32ba8000000014a2e2930cc24aa2800000002da8871b0b984984 <|
  consChunk 288 0x80000000041baa83dcd0f854800000000aba763454e578ba80000000100b6379a79f2b87 <|
  consChunk 288 0x80000000018e1e825c14ec058000000003b9e3e1ecf5058e8000000000eabafc8bf973e3 <|
  consChunk 288 0x8000000001c83386d9549ea9800000000036c2181bbda648800000000239790bf39ac7d1 <|
  consChunk 288 0x8000000000d9f7b47979cdde80000000015fc0b94e6b880880000000005b30f44b866e53 <|
  consChunk 288 0x8000000000302d6e7e22f2148000000000ced8a5d986346980000000001abb40e694ff61 <|
  consChunk 288 0x80000000000000af50973abe80000000002d1819d4946bb480000000009809a7097152aa <|
  0x8000000000094aaba97ff602800000000009705b6fb5763e8000000000000000777e85f0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `3287` pass. -/
theorem node3287_first : firstCheck 3287 node3287 = true := by
  cega

/-- The fields `13` to `24` of the node `3287` pass. -/
theorem node3287_second : fieldsCheck 13 12 3287 node3287 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
