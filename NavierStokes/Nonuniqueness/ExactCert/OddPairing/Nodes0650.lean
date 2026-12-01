/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0638
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5200` to `5207` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5200` to `5207`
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

* `node5200` to `node5207`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5200_first`, `_second` to `node5207_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5200`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5200 : ℕ :=
  consChunk 288 0x800000000000003027fe6e4980000000000000ddf25c021b7ffffffffffffebbf953b5c3 <|
  consChunk 288 0x800000000000001ffd8f698d7fffffffffffffcc653170a17fffffffffffffc23799b82a <|
  consChunk 288 0x7fffffffffffffedebf132d780000000000000125fddaa867fffffffffffffe1b92b1cc9 <|
  consChunk 288 0x800000000000000a27d43ed57ffffffffffffff8796c475c8000000000000015d8efb047 <|
  consChunk 288 0x7ffffffffffffffb1cfdddb77ffffffffffffff833beeb22800000000000000c17f82f2e <|
  consChunk 288 0x7ffffffffffffffc0c2adb37800000000000000a6c66666d7fffffffffffffffb813d8b2 <|
  consChunk 288 0x8000000000000000023ef5c88000000000000002e04d05f27ffffffffffffffb15ef9640 <|
  consChunk 288 0x7ffffffffffffffd992570347ffffffffffffffea283fa4a7ffffffffffffff8a87dbe8f <|
  consChunk 288 0x8000000000178bd25d33e02480000000028ec04d7f3725a98000000000000000c1fc3850 <|
  consChunk 288 0x8000000000002375bb5384b880000000000134005f8be51280000000000071761a6c81d3 <|
  consChunk 288 0x8000000000002e31d7b4461580000000000023df5ec4a6b98000000000005524010a3d9f <|
  consChunk 288 0x8000000000000beda316eb5b80000000000009c00388b3d9800000000000242e88723e20 <|
  consChunk 288 0x80000000000001eaf254818e800000000000087741940943800000000000011561cd9046 <|
  consChunk 288 0x80000000000003d53bf083bb8000000000000010a8a446f980000000000007b4e71c98dd <|
  consChunk 288 0x80000000000004d9eed0549880000000000001eb6060e4158000000000000312a48d2a27 <|
  consChunk 288 0x8000000000000023ce87b11e80000000000003e11fa31f70800000000000013336a050b1 <|
  consChunk 288 0x80000000000000196000c900800000000000011eaff091b280000000000002242737b559 <|
  0x800000000000debcbcdb2858800000000000788e984de01380000000000000005d8851e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5200` pass. -/
theorem node5200_first : firstCheck 5200 node5200 = true := by
  cega

/-- The fields `13` to `24` of the node `5200` pass. -/
theorem node5200_second : fieldsCheck 13 12 5200 node5200 = true := by
  cega

/-- The stored value of the node `5201`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5201 : ℕ :=
  consChunk 288 0x800000000000002f110dedc180000000000000d9939e8fcb7ffffffffffffec1d22d2c64 <|
  consChunk 288 0x800000000000001f6fe863077fffffffffffffcd8a4aac0f7fffffffffffffc35dd94c21 <|
  consChunk 288 0x7fffffffffffffee3989be3580000000000000122176ead87fffffffffffffe277fc22b1 <|
  consChunk 288 0x8000000000000009ecc434a27ffffffffffffff885181e4c80000000000000154ec2359e <|
  consChunk 288 0x7ffffffffffffffb16eb4d217ffffffffffffff85f630598800000000000000bbdbd3b79 <|
  consChunk 288 0x7ffffffffffffffc326d52e8800000000000000a25220deb7fffffffffffffffbe209cd7 <|
  consChunk 288 0x7ffffffffffffffff45be3f58000000000000002ead5c1e47ffffffffffffffb33c93eba <|
  consChunk 288 0x7ffffffffffffffd95e846e87ffffffffffffffeabbacd587ffffffffffffff8e0ecb284 <|
  consChunk 288 0x800000000017544cea790a2b80000000028a4eaf2f174aa38000000000000000b5503ac6 <|
  consChunk 288 0x800000000000222407472e39800000000001303de323e5938000000000006f07d1684224 <|
  consChunk 288 0x8000000000002d63a150f2b98000000000002270c4c62bbb8000000000005400e774adf1 <|
  consChunk 288 0x8000000000000ba78d9cd71880000000000009368ca86fa480000000000023c14818455a <|
  consChunk 288 0x80000000000001dc659959f580000000000007e65586e7428000000000000106ede0f4bd <|
  consChunk 288 0x8000000000000399d0b0f8aa800000000000000f0721436080000000000007440126e6bc <|
  consChunk 288 0x800000000000047e7e7a919880000000000001dd0814c59780000000000002d7b76302d2 <|
  consChunk 288 0x8000000000000021d4dc0008800000000000039d1f33fa52800000000000011c09f4b31b <|
  consChunk 288 0x8000000000000018ddf60d0a80000000000001088f20bc5780000000000002027eaaba1f <|
  0x800000000000de404913bf1380000000000077df1b7a682f80000000000000005d08d82e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5201` pass. -/
theorem node5201_first : firstCheck 5201 node5201 = true := by
  cega

/-- The fields `13` to `24` of the node `5201` pass. -/
theorem node5201_second : fieldsCheck 13 12 5201 node5201 = true := by
  cega

/-- The stored value of the node `5202`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5202 : ℕ :=
  consChunk 288 0x800000000000002e01d9f17a80000000000000d54cfb6a447ffffffffffffec789fbb04e <|
  consChunk 288 0x800000000000001ee4e9190a7fffffffffffffcea7a5a7fa7fffffffffffffc47e1846b6 <|
  consChunk 288 0x7fffffffffffffee85c0af1d8000000000000011e3fa699e7fffffffffffffe331619465 <|
  consChunk 288 0x8000000000000009b3879e6d7ffffffffffffff8913dc5f68000000000000014c89a5004 <|
  consChunk 288 0x7ffffffffffffffb11a595d97ffffffffffffff889ee08ec800000000000000b663f7036 <|
  consChunk 288 0x7ffffffffffffffc576f72858000000000000009dff930e07fffffffffffffffc3d318b7 <|
  consChunk 288 0x7fffffffffffffffe70e00908000000000000002f4b116577ffffffffffffffb50ec55ec <|
  consChunk 288 0x7ffffffffffffffd9309fec87ffffffffffffffeb4ba12067ffffffffffffff917acf5b2 <|
  consChunk 288 0x8000000000171d2010189831800000000285e36b3cf6608d8000000000000000a8fc35dd <|
  consChunk 288 0x80000000000020e44bf5d9818000000000012c853b8a8fe08000000000006cbb7d99ac99 <|
  consChunk 288 0x8000000000002c9e0ec7481080000000000021143601063680000000000052e234f507cc <|
  consChunk 288 0x8000000000000b655324a57680000000000008b53f09f6ab8000000000002355a2e7bfc4 <|
  consChunk 288 0x80000000000001ce639c85ab800000000000075d8791d93180000000000000f9cc387e01 <|
  consChunk 288 0x8000000000000361ba4223da800000000000000d91b790c580000000000006da1ed20026 <|
  consChunk 288 0x80000000000004288a3332f580000000000001cf23a27d1880000000000002a02074da73 <|
  consChunk 288 0x800000000000001fffb9962d800000000000035cc61eb52980000000000001061853e02b <|
  consChunk 288 0x80000000000000185eda469780000000000000f3aa6505f080000000000001e2c5299bdf <|
  0x800000000000ddc3f59789c180000000000077317615299f80000000000000005c8a34c1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5202` pass. -/
theorem node5202_first : firstCheck 5202 node5202 = true := by
  cega

/-- The fields `13` to `24` of the node `5202` pass. -/
theorem node5202_second : fieldsCheck 13 12 5202 node5202 = true := by
  cega

/-- The stored value of the node `5203`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5203 : ℕ :=
  consChunk 288 0x800000000000002cfaff74ce80000000000000d11e8f44857ffffffffffffecd20b8e6d5 <|
  consChunk 288 0x800000000000001e5d140a587fffffffffffffcfbcc6edd27fffffffffffffc597d4baef <|
  consChunk 288 0x7fffffffffffffeed0223e988000000000000011a78825387fffffffffffffe3e4e94058 <|
  consChunk 288 0x80000000000000097c4d03e37ffffffffffffff89d85beee800000000000001446d7e615 <|
  consChunk 288 0x7ffffffffffffffb0cef8e6b7ffffffffffffff8b368f390800000000000000b11c5b542 <|
  consChunk 288 0x7ffffffffffffffc7b009b0e80000000000000099d0a55b07fffffffffffffffc90c6f13 <|
  consChunk 288 0x7fffffffffffffffda73ca3b8000000000000002fe0721ca7ffffffffffffffb6d5e268c <|
  consChunk 288 0x7ffffffffffffffd9082fca27ffffffffffffffebd9bd5007ffffffffffffff94ca88cb7 <|
  consChunk 288 0x800000000016e625bd1870e48000000002817f1d0f4b5c5280000000000000009ceaa3ed <|
  consChunk 288 0x8000000000001fb25b63484080000000000128cd3e02af4c8000000000006a8a66f69a7d <|
  consChunk 288 0x8000000000002be1828cf1d18000000000001fc61dfb53ed80000000000051c38425f44d <|
  consChunk 288 0x8000000000000b26180c401b800000000000083a74522b0880000000000022e953cedba1 <|
  consChunk 288 0x80000000000001c0ec3456a080000000000006dbda86da9380000000000000eda69ff47b <|
  consChunk 288 0x800000000000032c9e64798a800000000000000c436250498000000000000676db819a59 <|
  consChunk 288 0x80000000000003d7ebb69b2e80000000000001c1b5dbbb43800000000000026b879f7948 <|
  consChunk 288 0x800000000000001e53f778d5800000000000031fd59fe66880000000000000f14fb723ea <|
  consChunk 288 0x8000000000000017e29a632780000000000000e00401770380000000000001c4e9d8678e <|
  0x800000000000dd497a0fc2e28000000000007686c686a87280000000000000005c0b8206

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5203` pass. -/
theorem node5203_first : firstCheck 5203 node5203 = true := by
  cega

/-- The fields `13` to `24` of the node `5203` pass. -/
theorem node5203_second : fieldsCheck 13 12 5203 node5203 = true := by
  cega

/-- The stored value of the node `5204`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5204 : ℕ :=
  consChunk 288 0x800000000000002bfcd780ea80000000000000cd083e82ff7ffffffffffffed2969f0c8e <|
  consChunk 288 0x800000000000001dd8b976ea7fffffffffffffd0c96ade047fffffffffffffc6aac3fa74 <|
  consChunk 288 0x7fffffffffffffef1865bb7080000000000000116c314b697fffffffffffffe4924fbb5a <|
  consChunk 288 0x8000000000000009472e64827ffffffffffffff8a9b6c6ef8000000000000013c9b48dfa <|
  consChunk 288 0x7ffffffffffffffb08a18f197ffffffffffffff8dbdbad4e800000000000000ac07c7600 <|
  consChunk 288 0x7ffffffffffffffc9d0192ba80000000000000095c66b62b7fffffffffffffffcdb92998 <|
  consChunk 288 0x7fffffffffffffffcea1a443800000000000000306f1c40e7ffffffffffffffb8922e139 <|
  consChunk 288 0x7ffffffffffffffd8e4e872e7ffffffffffffffec670ea1d7ffffffffffffff97fd2b250 <|
  consChunk 288 0x800000000016af40ceef4c7280000000027d223cd87ad2288000000000000000910d7b69 <|
  consChunk 288 0x8000000000001e8ae21340ed800000000001250e77e69dc6800000000000686f04701301 <|
  consChunk 288 0x8000000000002b2e27232f5e8000000000001e83b6c5f5da80000000000050a11f1b3ebf <|
  consChunk 288 0x8000000000000ae90090fe9d80000000000007c4e70d2b6b800000000000227a6cb6b9b0 <|
  consChunk 288 0x80000000000001b3fea80d3380000000000006608cf4ba2a80000000000000e236e6b87e <|
  consChunk 288 0x80000000000002fa3674ab1b800000000000000b1880e9068000000000000619ba342fb7 <|
  consChunk 288 0x800000000000038c6855e1a480000000000001b4c138646a8000000000000239a919daf5 <|
  consChunk 288 0x800000000000001cd422960580000000000002e61ba56d7c80000000000000dda2e8f807 <|
  consChunk 288 0x80000000000000176923dabf80000000000000cd98342d0d80000000000001a8d89ae167 <|
  0x800000000000dccef8db744580000000000075de1fa9d6cb80000000000000005b8d70f2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5204` pass. -/
theorem node5204_first : firstCheck 5204 node5204 = true := by
  cega

/-- The fields `13` to `24` of the node `5204` pass. -/
theorem node5204_second : fieldsCheck 13 12 5204 node5204 = true := by
  cega

/-- The stored value of the node `5205`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5205 : ℕ :=
  consChunk 288 0x800000000000002b075c8d6280000000000000c90998d1997ffffffffffffed7ec4239b4 <|
  consChunk 288 0x800000000000001d57e24da57fffffffffffffd1cd9c48b27fffffffffffffc7b6eb090f <|
  consChunk 288 0x7fffffffffffffef5e7ee7ff800000000000001131f15f827fffffffffffffe53993729b <|
  consChunk 288 0x80000000000000091429b09e7ffffffffffffff8b5c2568c80000000000000135133bd09 <|
  consChunk 288 0x7ffffffffffffffb04b28d067ffffffffffffff9034c9853800000000000000a726aa56a <|
  consChunk 288 0x7ffffffffffffffcbd6b6ca080000000000000091e0d242b7fffffffffffffffd1d53f81 <|
  consChunk 288 0x7fffffffffffffffc39e2d6a80000000000000030f765a747ffffffffffffffba43d3945 <|
  consChunk 288 0x7ffffffffffffffd8c6c53f27ffffffffffffffecf3d55d87ffffffffffffff9b12b5d22 <|
  consChunk 288 0x80000000001678635064ce04800000000278cd0644d2ec64800000000000000085614115 <|
  consChunk 288 0x8000000000001d6be9f2ab828000000000012144c725d4ab8000000000006665c04ed5b9 <|
  consChunk 288 0x8000000000002a83e21af1688000000000001d4b76c3c2e28000000000004f78cf5bb258 <|
  consChunk 288 0x8000000000000aad5ebc8ddc8000000000000753e252b6588000000000002207c6dadb57 <|
  consChunk 288 0x80000000000001a798cf287a80000000000005eb3115d16980000000000000d7503fd6b9 <|
  consChunk 288 0x80000000000002ca56dcac74800000000000000a0f0b1c0080000000000005c23959d45a <|
  consChunk 288 0x8000000000000345b7e70b5780000000000001a846f0cfee800000000000020a5d3b6007 <|
  consChunk 288 0x800000000000001b803743b180000000000002af768a3dcc80000000000000cb0acf668b <|
  consChunk 288 0x8000000000000016f264ab8f80000000000000bc5cc092d4800000000000018e7b60c5e1 <|
  0x800000000000dc546f3052c78000000000007536a5335a0880000000000000005b10a5b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5205` pass. -/
theorem node5205_first : firstCheck 5205 node5205 = true := by
  cega

/-- The fields `13` to `24` of the node `5205` pass. -/
theorem node5205_second : fieldsCheck 13 12 5205 node5205 = true := by
  cega

/-- The stored value of the node `5206`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5206 : ℕ :=
  consChunk 288 0x800000000000002a1a2471cd80000000000000c521d0c4677ffffffffffffedd2295bdcc <|
  consChunk 288 0x800000000000001cda4afbaa7fffffffffffffd2c9b9df5b7fffffffffffffc8bca52973 <|
  consChunk 288 0x7fffffffffffffefa2a1f0ee8000000000000010f8ac439a7fffffffffffffe5daf969f3 <|
  consChunk 288 0x8000000000000008e31f3e9f7ffffffffffffff8c1c7882b8000000000000012dd1eb678 <|
  consChunk 288 0x7ffffffffffffffb013a562b7ffffffffffffff929c079a3800000000000000a276ee82b <|
  consChunk 288 0x7ffffffffffffffcdc5121338000000000000008e1e8de2b7fffffffffffffffd56cd88b <|
  consChunk 288 0x7fffffffffffffffb961847480000000000000031784102c7ffffffffffffffbbeae5014 <|
  consChunk 288 0x7ffffffffffffffd8ae10ed57ffffffffffffffed7f78e367ffffffffffffff9e0c005e2 <|
  consChunk 288 0x80000000001641915edd53458000000002747f6cd6fa346e800000000000000079edd2b1 <|
  consChunk 288 0x8000000000001c55071c6e488000000000011d702de19efd800000000000646d40e84f9c <|
  consChunk 288 0x80000000000029e25510cd438000000000001c1d3206ce048000000000004e4a51ce5e31 <|
  consChunk 288 0x8000000000000a72d3f53b2380000000000006e74d59eb2f8000000000002191421cb391 <|
  consChunk 288 0x800000000000019bb6845c0b800000000000057bb009a85780000000000000cce2609550 <|
  consChunk 288 0x800000000000029ceffc5bf880000000000000092635306d800000000000056fe684c6ba <|
  consChunk 288 0x80000000000003038e3146f6800000000000019c465f7a7080000000000001dd99283872 <|
  consChunk 288 0x800000000000001a55baadbb800000000000027bd4ea8c5280000000000000b985fa4506 <|
  consChunk 288 0x80000000000000167e4b55c680000000000000ac41ded7c58000000000000175bbdad009 <|
  0x800000000000dbda60ed39128000000000007490c45922f280000000000000005a94c4a6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5206` pass. -/
theorem node5206_first : firstCheck 5206 node5206 = true := by
  cega

/-- The fields `13` to `24` of the node `5206` pass. -/
theorem node5206_second : fieldsCheck 13 12 5206 node5206 = true := by
  cega

/-- The stored value of the node `5207`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5207 : ℕ :=
  consChunk 288 0x8000000000000029346febd680000000000000c14fc9092d7ffffffffffffee23adcb900 <|
  consChunk 288 0x800000000000001c5f6f075c7fffffffffffffd3be6991b57fffffffffffffc9bc975563 <|
  consChunk 288 0x7fffffffffffffefe5394f888000000000000010c031873c7fffffffffffffe67702d612 <|
  consChunk 288 0x8000000000000008b3d67f4b7ffffffffffffff8ce0be79f80000000000000126d0cefea <|
  consChunk 288 0x7ffffffffffffffafe6c85a47ffffffffffffff94f3abd678000000000000009df456107 <|
  consChunk 288 0x7ffffffffffffffcf9db95018000000000000008a7d484937fffffffffffffffd899ad70 <|
  consChunk 288 0x7fffffffffffffffafd7955380000000000000031ef715cd7ffffffffffffffbd875f45c <|
  consChunk 288 0x7ffffffffffffffd89b5bf8b7ffffffffffffffee08ab41d7ffffffffffffffa0ea99058 <|
  consChunk 288 0x8000000000160ae02a4eddfd8000000002703920535fd74580000000000000006ec4c443 <|
  consChunk 288 0x8000000000001b472c52d0618000000000011994ba015a9c8000000000006286366f215c <|
  consChunk 288 0x8000000000002948eb9ade848000000000001af9ec2f858c8000000000004d17571130fe <|
  consChunk 288 0x8000000000000a395d51b10f800000000000067f9206c31b8000000000002117c525c7a8 <|
  consChunk 288 0x80000000000001905198cd3c80000000000005123887cfa280000000000000c2f5c035c6 <|
  consChunk 288 0x800000000000027208f440be80000000000000085d6ddb4d80000000000005226c587617 <|
  consChunk 288 0x80000000000002c5a40587ff8000000000000190bce1017280000000000001b368597e88 <|
  consChunk 288 0x80000000000000194fef1af4800000000000024b321437ca80000000000000a9168c21bd <|
  consChunk 288 0x80000000000000160cc6d78e800000000000009d3417e0c8800000000000015e854b1247 <|
  0x800000000000db5fffd6d08b80000000000073ebfcd4299a80000000000000005a1a2aca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5207` pass. -/
theorem node5207_first : firstCheck 5207 node5207 = true := by
  cega

/-- The fields `13` to `24` of the node `5207` pass. -/
theorem node5207_second : fieldsCheck 13 12 5207 node5207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
