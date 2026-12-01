/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0657
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5352` to `5359` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5352` to `5359`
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

* `node5352` to `node5359`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5352_first`, `_second` to `node5359_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5352`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5352 : ℕ :=
  consChunk 288 0x8000000000000003a0bcc2cc800000000000000e8d6771be7fffffffffffffdf03c3303d <|
  consChunk 288 0x80000000000000025dde0a397ffffffffffffffc5ab987d37ffffffffffffffba16ec54c <|
  consChunk 288 0x7ffffffffffffffea9fc6a048000000000000001b0ef2c357ffffffffffffffe0d396340 <|
  consChunk 288 0x8000000000000000b5815ff57fffffffffffffff52618c0180000000000000017132f4e7 <|
  consChunk 288 0x7fffffffffffffff74a56d1e7fffffffffffffff7700e8ba8000000000000000b22cd762 <|
  consChunk 288 0x7fffffffffffffffd5377b7a8000000000000000a4057dd1800000000000000001a87eaf <|
  consChunk 288 0x7fffffffffffffffe6a173a6800000000000000060683b2d7fffffffffffffffb0b74ee4 <|
  consChunk 288 0x7fffffffffffffffbace97cf7fffffffffffffffebd76d907fffffffffffffff9823beff <|
  consChunk 288 0x800000000006148b19eb79ba8000000000ee646a11867b2d7ffffffffffffffffba10477 <|
  consChunk 288 0x80000000000004faa8e04f398000000000002ca7b8c9c7718000000000002f8a390c4793 <|
  consChunk 288 0x80000000000012753d7a8ec68000000000000122eaf8374480000000000008ad03f27579 <|
  consChunk 288 0x800000000000012682138c4380000000000000459d8321af800000000000047cb75f1bc9 <|
  consChunk 288 0x8000000000000011df6f6f1c800000000000000b41ab3c3780000000000000053dd51c7b <|
  consChunk 288 0x8000000000000008516e520d80000000000000024730f274800000000000003bf65c5357 <|
  consChunk 288 0x8000000000000008c04f4ffc800000000000002588c5e953800000000000000178d00490 <|
  consChunk 288 0x8000000000000004dbfe0476800000000000000479da2a53800000000000000c46c8c922 <|
  consChunk 288 0x8000000000000001ca9b0c968000000000000002a13c589f800000000000001184dcf7f7 <|
  0x800000000000a6b7647be0388000000000003c0e0dac212e80000000000000002e2fc1c4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5352` pass. -/
theorem node5352_first : firstCheck 5352 node5352 = true := by
  cega

/-- The fields `13` to `24` of the node `5352` pass. -/
theorem node5352_second : fieldsCheck 13 12 5352 node5352 = true := by
  cega

/-- The stored value of the node `5353`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5353 : ℕ :=
  consChunk 288 0x800000000000000393f2c5c2800000000000000e52a6b13c7fffffffffffffdf75d715b7 <|
  consChunk 288 0x80000000000000025526c4d97ffffffffffffffc682746047ffffffffffffffbb2250c3a <|
  consChunk 288 0x7ffffffffffffffeaebe70b78000000000000001aac401527ffffffffffffffe144c3c05 <|
  consChunk 288 0x8000000000000000b2fa0a817fffffffffffffff54aab79f80000000000000016c113c30 <|
  consChunk 288 0x7fffffffffffffff767ecbf47fffffffffffffff791fcf028000000000000000afcb536a <|
  consChunk 288 0x7fffffffffffffffd5a5a1c28000000000000000a1aaf59880000000000000000181788e <|
  consChunk 288 0x7fffffffffffffffe7201ca280000000000000005f2139cb7fffffffffffffffb1f56a8f <|
  consChunk 288 0x7fffffffffffffffbbd3e37c7fffffffffffffffec47cb8c7fffffffffffffff999f10f9 <|
  consChunk 288 0x8000000000060871ca48f3c98000000000ece3869636ddad7ffffffffffffffffb9762fe <|
  consChunk 288 0x80000000000004f8354782b28000000000002c2b24935ddf8000000000002f68b70bfafc <|
  consChunk 288 0x800000000000125caf79018d800000000000011d17fb69bf800000000000088eef8b0ade <|
  consChunk 288 0x80000000000001226289c99180000000000000454996b2d7800000000000046e6f80ccea <|
  consChunk 288 0x800000000000001183a911b3800000000000000af978c6f680000000000000052b196965 <|
  consChunk 288 0x800000000000000818a29fe3800000000000000243d19496800000000000003add87feb7 <|
  consChunk 288 0x8000000000000008882bf72180000000000000250c5f37a880000000000000016c02a4c4 <|
  consChunk 288 0x8000000000000004d25054cb80000000000000045b5431db800000000000000c3689d909 <|
  consChunk 288 0x8000000000000001c38416ce80000000000000029d2fa68b80000000000000114232932c <|
  0x800000000000a66a2904d12f8000000000003bcffe1f073380000000000000002e00fcd9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5353` pass. -/
theorem node5353_first : firstCheck 5353 node5353 = true := by
  cega

/-- The fields `13` to `24` of the node `5353` pass. -/
theorem node5353_second : fieldsCheck 13 12 5353 node5353 = true := by
  cega

/-- The stored value of the node `5354`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5354 : ℕ :=
  consChunk 288 0x800000000000000387cc69ac800000000000000e195a28b37fffffffffffffdfe5e6acc9 <|
  consChunk 288 0x80000000000000024cede1bf7ffffffffffffffc74ff114a7ffffffffffffffbc22db1a1 <|
  consChunk 288 0x7ffffffffffffffeb321e3ee8000000000000001a4cdb0757ffffffffffffffe1af1d437 <|
  consChunk 288 0x8000000000000000b09dff107fffffffffffffff56b5048d80000000000000016746b1c0 <|
  consChunk 288 0x7fffffffffffffff782999a57fffffffffffffff7b37a6628000000000000000ada14fb7 <|
  consChunk 288 0x7fffffffffffffffd5f4cc3480000000000000009f6f88d6800000000000000001499b90 <|
  consChunk 288 0x7fffffffffffffffe7ac38e480000000000000005dfa30a87fffffffffffffffb32fd121 <|
  consChunk 288 0x7fffffffffffffffbcce10477fffffffffffffffecc5f18a7fffffffffffffff9b05b96a <|
  consChunk 288 0x800000000005fc63860014728000000000eb65a8c06439e17ffffffffffffffffb80fc59 <|
  consChunk 288 0x80000000000004f5fabff86f8000000000002bad0f5b6ffe8000000000002f48b31ed1ee <|
  consChunk 288 0x80000000000012449fe670818000000000000116e74d69ec800000000000086ffd911763 <|
  consChunk 288 0x800000000000011e08eba4f78000000000000044f1cef3a9800000000000045f98d668d1 <|
  consChunk 288 0x80000000000000112abd52d6800000000000000aa741e7bc80000000000000051601d30c <|
  consChunk 288 0x8000000000000007dbb611f7800000000000000240054e1c8000000000000039af156d9f <|
  consChunk 288 0x800000000000000849cd50b780000000000000249309a6f580000000000000015c998737 <|
  consChunk 288 0x8000000000000004cb46aaf280000000000000043ae9fd39800000000000000c2416a132 <|
  consChunk 288 0x8000000000000001bc8acc6480000000000000029a9beea98000000000000010fe8a087f <|
  0x800000000000a61d09c860068000000000003b9232ec752580000000000000002dd28073

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5354` pass. -/
theorem node5354_first : firstCheck 5354 node5354 = true := by
  cega

/-- The fields `13` to `24` of the node `5354` pass. -/
theorem node5354_second : fieldsCheck 13 12 5354 node5354 = true := by
  cega

/-- The stored value of the node `5355`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5355 : ℕ :=
  consChunk 288 0x80000000000000037bfe6250800000000000000de13186b97fffffffffffffe0543f01ee <|
  consChunk 288 0x800000000000000244f7bc097ffffffffffffffc81803ade7ffffffffffffffbd1cceb8a <|
  consChunk 288 0x7ffffffffffffffeb7587bb180000000000000019ef9634e7ffffffffffffffe215f0f9a <|
  consChunk 288 0x8000000000000000ae571d2d7fffffffffffffff58a3f1a5800000000000000162a7adf2 <|
  consChunk 288 0x7fffffffffffffff79bfad817fffffffffffffff7d474ef28000000000000000ab90b638 <|
  consChunk 288 0x7fffffffffffffffd6385e8380000000000000009d44ffcb8000000000000000010cbae1 <|
  consChunk 288 0x7fffffffffffffffe83b59e380000000000000005ce188667fffffffffffffffb4657c96 <|
  consChunk 288 0x7fffffffffffffffbdc1859f7fffffffffffffffed476c717fffffffffffffff9c61599e <|
  consChunk 288 0x800000000005f0689c6207e28000000000e9ea9ed8ca5ea97ffffffffffffffffb66759c <|
  consChunk 288 0x80000000000004f3cff95ab48000000000002b2ed71e650f8000000000002f293aad25d6 <|
  consChunk 288 0x800000000000122ce317953f80000000000001108debb9e98000000000000850bfaa4d96 <|
  consChunk 288 0x800000000000011997c4300a800000000000004499dde0e980000000000004508aeb7417 <|
  consChunk 288 0x8000000000000010d444fffb800000000000000a518b129a800000000000000500961dfe <|
  consChunk 288 0x80000000000000079cc9c7a280000000000000023cbaf8678000000000000038778ddee2 <|
  consChunk 288 0x800000000000000808d0fdf280000000000000241c63e09280000000000000014d0a10da <|
  consChunk 288 0x8000000000000004c66e4210800000000000000419839812800000000000000c1101bb73 <|
  consChunk 288 0x8000000000000001b5aea66480000000000000029940a0c58000000000000010ba975328 <|
  0x800000000000a5cff78be1118000000000003b54a142578b80000000000000002da453d2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5355` pass. -/
theorem node5355_first : firstCheck 5355 node5355 = true := by
  cega

/-- The fields `13` to `24` of the node `5355` pass. -/
theorem node5355_second : fieldsCheck 13 12 5355 node5355 = true := by
  cega

/-- The stored value of the node `5356`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5356 : ℕ :=
  consChunk 288 0x80000000000000037036cead800000000000000da9d55c127fffffffffffffe0c1335ba2 <|
  consChunk 288 0x80000000000000023d03736d7ffffffffffffffc8def9ee37ffffffffffffffbe14d1453 <|
  consChunk 288 0x7ffffffffffffffebb982dd6800000000000000199328c797ffffffffffffffe27cd7d6c <|
  consChunk 288 0x8000000000000000ac0d72477fffffffffffffff5a9e044580000000000000015e04a6a3 <|
  consChunk 288 0x7fffffffffffffff7b5d18e17fffffffffffffff7f4d951f8000000000000000a978bfcc <|
  consChunk 288 0x7fffffffffffffffd68567bc80000000000000009b1be595800000000000000000d7968c <|
  consChunk 288 0x7fffffffffffffffe8c23e2380000000000000005bc418eb7fffffffffffffffb59557b7 <|
  consChunk 288 0x7fffffffffffffffbeb31c2f7fffffffffffffffedc0eb817fffffffffffffff9dbc6cbd <|
  consChunk 288 0x800000000005e48b10d1a99c8000000000e8722b874735e87ffffffffffffffffb512cf6 <|
  consChunk 288 0x80000000000004f17c2de4b98000000000002ab221c0d9bd8000000000002f0929576e30 <|
  consChunk 288 0x800000000000121541304a42800000000000010a44bfdf2f8000000000000831e10499bd <|
  consChunk 288 0x800000000000011534ecef8580000000000000443f5a6ec38000000000000441a9a62100 <|
  consChunk 288 0x80000000000000107fbaeec88000000000000009fcb28c0c8000000000000004eb56e1bc <|
  consChunk 288 0x80000000000000075dfdbb1880000000000000023a48eb93800000000000003743e25b3a <|
  consChunk 288 0x8000000000000007c87cb8a18000000000000023a7e482fe80000000000000013e84bce9 <|
  consChunk 288 0x8000000000000004c2836cb98000000000000003f815659f800000000000000bfe9ceb61 <|
  consChunk 288 0x8000000000000001aeef208a8000000000000002985ac93380000000000000107747c40c <|
  0x800000000000a582ee70ca148000000000003b17468e03a780000000000000002d7677fa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5356` pass. -/
theorem node5356_first : firstCheck 5356 node5356 = true := by
  cega

/-- The fields `13` to `24` of the node `5356` pass. -/
theorem node5356_second : fieldsCheck 13 12 5356 node5356 = true := by
  cega

/-- The stored value of the node `5357`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5357 : ℕ :=
  consChunk 288 0x8000000000000003642ec521800000000000000d72f90ea57fffffffffffffe12d0c834a <|
  consChunk 288 0x800000000000000234d8d4dd7ffffffffffffffc9a88ef697ffffffffffffffbf0eed545 <|
  consChunk 288 0x7ffffffffffffffec00f933c8000000000000001936744c67ffffffffffffffe2e6efdd6 <|
  consChunk 288 0x8000000000000000a9ac5e7a7fffffffffffffff5cc47af98000000000000001593466c2 <|
  consChunk 288 0x7fffffffffffffff7d1a1b0d7fffffffffffffff81497c9a8000000000000000a73d043e <|
  consChunk 288 0x7fffffffffffffffd6ee14c7800000000000000098e6d79e800000000000000000b518c9 <|
  consChunk 288 0x7fffffffffffffffe937429080000000000000005a914a4d7fffffffffffffffb6be7f08 <|
  consChunk 288 0x7fffffffffffffffbfa7151a7fffffffffffffffee28b51d7fffffffffffffff9f2008a8 <|
  consChunk 288 0x800000000005d8d4700d3db38000000000e6fc121524d9a97ffffffffffffffffb49326a <|
  consChunk 288 0x80000000000004eecd4a407f8000000000002a388ce7d4228000000000002ee77a6e3f70 <|
  consChunk 288 0x80000000000011fd82eaf7488000000000000104418f3bfb800000000000081408780394 <|
  consChunk 288 0x800000000000011102ffa9c58000000000000043dd2b02ed80000000000004335391742d <|
  consChunk 288 0x80000000000000102ca9a3ed8000000000000009ab264c698000000000000004d5c4d0a5 <|
  consChunk 288 0x8000000000000007217afca380000000000000023865aba780000000000000361f7f146b <|
  consChunk 288 0x80000000000000078b77627e800000000000002335104d9180000000000000013103b351 <|
  consChunk 288 0x8000000000000004bdbf587a8000000000000003d7c1624f800000000000000bedb56124 <|
  consChunk 288 0x8000000000000001a84bb931800000000000000296d4bdc2800000000000001035bfe50b <|
  0x800000000000a535f821fd528000000000003ada2e0b963780000000000000002d48e340

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5357` pass. -/
theorem node5357_first : firstCheck 5357 node5357 = true := by
  cega

/-- The fields `13` to `24` of the node `5357` pass. -/
theorem node5357_second : fieldsCheck 13 12 5357 node5357 = true := by
  cega

/-- The stored value of the node `5358`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5358 : ℕ :=
  consChunk 288 0x800000000000000357b9492c800000000000000d3c6a40367fffffffffffffe197fa8299 <|
  consChunk 288 0x80000000000000022c54370a7ffffffffffffffca77228f07ffffffffffffffc00db9b04 <|
  consChunk 288 0x7ffffffffffffffec4dc096380000000000000018d8c08407ffffffffffffffe356337c5 <|
  consChunk 288 0x8000000000000000a726f1427fffffffffffffff5f2c3eb88000000000000001541cc704 <|
  consChunk 288 0x7fffffffffffffff7f05fbd57fffffffffffffff833a7e3d8000000000000000a4cb81d4 <|
  consChunk 288 0x7fffffffffffffffd77dd0f98000000000000000969d57dd800000000000000000ac01ae <|
  consChunk 288 0x7fffffffffffffffe994725c8000000000000000593e9ab27fffffffffffffffb7e07606 <|
  consChunk 288 0x7fffffffffffffffc0a035217fffffffffffffffee78bbac7fffffffffffffffa091f340 <|
  consChunk 288 0x800000000005cd4bc64e4e168000000000e5882260ad47867ffffffffffffffffb538f42 <|
  consChunk 288 0x80000000000004ebae96d08f80000000000029c3623db5348000000000002ec3921740ea <|
  consChunk 288 0x80000000000011e57e792cb380000000000000feb3c5fa0180000000000007f7bf29ad66 <|
  consChunk 288 0x800000000000010d1da3f0fe80000000000000437251c2218000000000000425d4e08ea5 <|
  consChunk 288 0x800000000000000fdac444bb80000000000000095f95b4388000000000000004bfeff737 <|
  consChunk 288 0x8000000000000006e997481d800000000000000236a095c9800000000000003513d3cf67 <|
  consChunk 288 0x8000000000000007542505738000000000000022c394c59a8000000000000001246bcb38 <|
  consChunk 288 0x8000000000000004b68c2cc38000000000000003b9e0b431800000000000000bdeb96caf <|
  consChunk 288 0x8000000000000001a1c3f144800000000000000293ba54eb800000000000000ff72d4d3e <|
  0x800000000000a4e92a44b0d18000000000003a9d7bb231be80000000000000002d1b78f4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5358` pass. -/
theorem node5358_first : firstCheck 5358 node5358 = true := by
  cega

/-- The fields `13` to `24` of the node `5358` pass. -/
theorem node5358_second : fieldsCheck 13 12 5358 node5358 = true := by
  cega

/-- The stored value of the node `5359`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5359 : ℕ :=
  consChunk 288 0x80000000000000034acc7964800000000000000d061a5e907fffffffffffffe2020be0aa <|
  consChunk 288 0x8000000000000002236dc2977ffffffffffffffcb4b3dde67ffffffffffffffc111d3860 <|
  consChunk 288 0x7ffffffffffffffeca03ab7d8000000000000001879e06947ffffffffffffffe3cb11f24 <|
  consChunk 288 0x8000000000000000a47a8fcb7fffffffffffffff61d9943780000000000000014eb80b17 <|
  consChunk 288 0x7fffffffffffffff8123e6107fffffffffffffff8520abab8000000000000000a22052fc <|
  consChunk 288 0x7fffffffffffffffd836e8638000000000000000943d87dc800000000000000000bd8068 <|
  consChunk 288 0x7fffffffffffffffe9d8c4e2800000000000000057c9c8a97fffffffffffffffb8fb455d <|
  consChunk 288 0x7fffffffffffffffc19f34b07fffffffffffffffeeafe0de7fffffffffffffffa21374d2 <|
  consChunk 288 0x800000000005c1f416b16a3f8000000000e41641e669e6467ffffffffffffffffb713a54 <|
  consChunk 288 0x80000000000004e8312d2dc7800000000000295354c9d26b8000000000002e9d60415faa <|
  consChunk 288 0x80000000000011cd20dff0af80000000000000f9bee3d30d80000000000007dd5848c970 <|
  consChunk 288 0x8000000000000109966b7d37800000000000004305f24d9980000000000004195bd9fbe1 <|
  consChunk 288 0x800000000000000f89e431db80000000000000091e69dae88000000000000004ab86f9fa <|
  consChunk 288 0x8000000000000006b88aab18800000000000000234ea4af1800000000000003427c6f0f4 <|
  consChunk 288 0x800000000000000724cdf2238000000000000022534060fe800000000000000119954a74 <|
  consChunk 288 0x8000000000000004ac34fa7180000000000000039fb82a1a800000000000000bd1fc4175 <|
  consChunk 288 0x80000000000000019b574c2f80000000000000028eaa1b1c800000000000000fbc680d10 <|
  0x800000000000a49cbc75e5178000000000003a6136feef6080000000000000002cee3258

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5359` pass. -/
theorem node5359_first : firstCheck 5359 node5359 = true := by
  cega

/-- The fields `13` to `24` of the node `5359` pass. -/
theorem node5359_second : fieldsCheck 13 12 5359 node5359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
