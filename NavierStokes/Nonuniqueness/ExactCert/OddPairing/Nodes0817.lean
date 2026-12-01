/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0805
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6536` to `6543` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6536` to `6543`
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

* `node6536` to `node6543`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6536_first`, `_second` to `node6543_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6536`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6536 : ℕ :=
  consChunk 288 0x7ffffffffffffff821e549457ffffffffffffff14923971b8000000000000002aedbba5e <|
  consChunk 288 0x7ffffffffffffffbbbad62b780000000000000048abc949e8000000000000006a3d82a0b <|
  consChunk 288 0x8000000000000002918004437ffffffffffffffea231b6f08000000000000002acaca1bc <|
  consChunk 288 0x7fffffffffffffff5b1040bd80000000000000018bf092637ffffffffffffffe4da80c88 <|
  consChunk 288 0x80000000000000010b43048a8000000000000000bc383f557fffffffffffffff10782ad6 <|
  consChunk 288 0x80000000000000004afa5bc97fffffffffffffff3dc0477d7fffffffffffffffe05d305b <|
  consChunk 288 0x8000000000000000262ac3457fffffffffffffff63a2b02380000000000000008a405190 <|
  consChunk 288 0x800000000000000073f83d44800000000000000013aea94f800000000000000089fc4207 <|
  consChunk 288 0x80000000001b411c6775aca9800000000001b20509e272977ffffffffffffffffcb979ed <|
  consChunk 288 0x8000000000027d33a1a0a026800000000005319e4888243d8000000000070bfe24cfba7b <|
  consChunk 288 0x800000000000390f6018ee47800000000000de8b319bd972800000000002194a88d1dd50 <|
  consChunk 288 0x80000000000045670815a7eb80000000000059f7e603f85d800000000000c293dd68734b <|
  consChunk 288 0x80000000000010787ffeab778000000000001bb1387055c48000000000000cfcb747c70c <|
  consChunk 288 0x80000000000011fae1973c7e8000000000000071227b31ef8000000000001f84ca8d02a3 <|
  consChunk 288 0x8000000000000ad80cd481eb80000000000008d2b050ec4080000000000002c72ab52e2a <|
  consChunk 288 0x8000000000000031bcb43f178000000000000911b7011f3580000000000000a017733d22 <|
  consChunk 288 0x8000000000000000290fe392800000000000000240c6bcda800000000000060953fd3fea <|
  0x80000000000069be2832468d80000000000013f23fdecdd7800000000000000028fce817

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6536` pass. -/
theorem node6536_first : firstCheck 6536 node6536 = true := by
  cega

/-- The fields `13` to `24` of the node `6536` pass. -/
theorem node6536_second : fieldsCheck 13 12 6536 node6536 = true := by
  cega

/-- The stored value of the node `6537`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6537 : ℕ :=
  consChunk 288 0x7ffffffffffffff804e250d47ffffffffffffff112a299498000000000000002b9c6cc8b <|
  consChunk 288 0x7ffffffffffffffbabd4cbb080000000000000049b7a954c8000000000000006bc76fd4f <|
  consChunk 288 0x80000000000000029b0712487ffffffffffffffe9d0385c38000000000000002b67d9f36 <|
  consChunk 288 0x7fffffffffffffff58a3901d800000000000000191af8ae37ffffffffffffffe47669eac <|
  consChunk 288 0x80000000000000010f2b02488000000000000000beef71587fffffffffffffff0d0d9875 <|
  consChunk 288 0x80000000000000004c0892aa7fffffffffffffff3af3e4717fffffffffffffffdfec35b3 <|
  consChunk 288 0x800000000000000026baaefe7fffffffffffffff6156b98280000000000000008c3bfbe9 <|
  consChunk 288 0x800000000000000075a88aa3800000000000000013f5dc6380000000000000008bf6350a <|
  consChunk 288 0x80000000001ba4dd3afff77a800000000001b910179d1d987ffffffffffffffffcb083a5 <|
  consChunk 288 0x8000000000028658a91faada80000000000544afe9a513c680000000000725e0029795f9 <|
  consChunk 288 0x80000000000039e580880f2c800000000000e1bc19a00c6780000000000221030b269ddc <|
  consChunk 288 0x8000000000004666e6b508cd8000000000005b434142fec9800000000000c55fef35772f <|
  consChunk 288 0x80000000000010b4c35ab5608000000000001c173a0561928000000000000d2d241a45a8 <|
  consChunk 288 0x800000000000123cf7e49be08000000000000072b8398ae38000000000001ff9871d9679 <|
  consChunk 288 0x8000000000000b0065a0c67080000000000008f2e2ca293b80000000000002d18952c1fe <|
  consChunk 288 0x80000000000000326bbdb8b08000000000000933014d6bbc80000000000000a265d08d38 <|
  consChunk 288 0x800000000000000029b0adf580000000000000024a560702800000000000061f90ba215c <|
  0x8000000000006a206592466880000000000014175d85154080000000000000002900c662

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6537` pass. -/
theorem node6537_first : firstCheck 6537 node6537 = true := by
  cega

/-- The fields `13` to `24` of the node `6537` pass. -/
theorem node6537_second : fieldsCheck 13 12 6537 node6537 = true := by
  cega

/-- The stored value of the node `6538`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6538 : ℕ :=
  consChunk 288 0x7ffffffffffffff7e7b88aa07ffffffffffffff0dba377888000000000000002c4a1beff <|
  consChunk 288 0x7ffffffffffffffb9bf51c768000000000000004ac3f66f68000000000000006d5346867 <|
  consChunk 288 0x8000000000000002a48747cd7ffffffffffffffe97d1b72b8000000000000002c0459cf8 <|
  consChunk 288 0x7fffffffffffffff563ff1cc800000000000000197660e307ffffffffffffffe4132ceec <|
  consChunk 288 0x8000000000000001130c054e8000000000000000c1b0e3f27fffffffffffffff09afbd83 <|
  consChunk 288 0x80000000000000004d0aa4a97fffffffffffffff38293c247fffffffffffffffdf70617b <|
  consChunk 288 0x80000000000000002754f0117fffffffffffffff5f10c68980000000000000008e3f2b55 <|
  consChunk 288 0x8000000000000000775b1b7580000000000000001446640080000000000000008def35dd <|
  consChunk 288 0x80000000001c09185e35775e800000000001c00557a72e097ffffffffffffffffca0976a <|
  consChunk 288 0x8000000000028f676ac9ffc980000000000557af6cc14b658000000000073fae1505a0ae <|
  consChunk 288 0x8000000000003ab9ec6e83ec800000000000e4dd5907776a80000000000228a7a6d92e94 <|
  consChunk 288 0x800000000000476057f1a38d8000000000005c851aecf792800000000000c81e6415afb9 <|
  consChunk 288 0x80000000000010f1f86014268000000000001c793d4e75918000000000000d5b9684b6e8 <|
  consChunk 288 0x800000000000127dec3b16b1800000000000007495e05679800000000000206b04296433 <|
  consChunk 288 0x8000000000000b275ced55458000000000000913986f0db180000000000002daf39bc710 <|
  consChunk 288 0x80000000000000334402704f8000000000000953c4e2255680000000000000a50063a689 <|
  consChunk 288 0x80000000000000002a53d5fe800000000000000259a9b3e28000000000000635b9447f4f <|
  0x8000000000006a82ff189f70800000000000143cc1e0782880000000000000002904975b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6538` pass. -/
theorem node6538_first : firstCheck 6538 node6538 = true := by
  cega

/-- The fields `13` to `24` of the node `6538` pass. -/
theorem node6538_second : fieldsCheck 13 12 6538 node6538 = true := by
  cega

/-- The stored value of the node `6539`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6539 : ℕ :=
  consChunk 288 0x7ffffffffffffff7ca5cc6b37ffffffffffffff0a419b7998000000000000002cf76c30d <|
  consChunk 288 0x7ffffffffffffffb8c05c6668000000000000004bd1405db8000000000000006ee1a6fed <|
  consChunk 288 0x8000000000000002ae0798e77ffffffffffffffe92999a8a8000000000000002ca0bf17e <|
  consChunk 288 0x7fffffffffffffff53e25cdf80000000000000019d1900407ffffffffffffffe3b069dda <|
  consChunk 288 0x800000000000000116e99e528000000000000000c47c92597fffffffffffffff065a8319 <|
  consChunk 288 0x80000000000000004e0328247fffffffffffffff355e54b67fffffffffffffffdeeb3b13 <|
  consChunk 288 0x800000000000000027f832a07fffffffffffffff5cce698180000000000000009049d980 <|
  consChunk 288 0x80000000000000007910a21f8000000000000000149ee36580000000000000008fe899a9 <|
  consChunk 288 0x80000000001c6df271f3a687800000000001c6eeeadbaaef7ffffffffffffffffc8ad325 <|
  consChunk 288 0x800000000002986873ce6a808000000000056aaa4b1270c48000000000075979ea002ccf <|
  consChunk 288 0x8000000000003b8d690fdb41800000000000e7f31df1e1bc800000000002303fcd29f1c4 <|
  consChunk 288 0x8000000000004854ec4165218000000000005dbfa63e7f3a800000000000cad2ed3408ad <|
  consChunk 288 0x80000000000011301b3ccc198000000000001cd818b83fb18000000000000d887b6351ed <|
  consChunk 288 0x80000000000012be102270478000000000000076b1a5a1bb80000000000020da06ed9d17 <|
  consChunk 288 0x8000000000000b4d41e73d498000000000000934ce981aef80000000000002e395225a7c <|
  consChunk 288 0x80000000000000343fc526aa8000000000000974287ec38980000000000000a7dcb6f191 <|
  consChunk 288 0x80000000000000002af964a780000000000000026e2da203800000000000064bdd5150f9 <|
  0x8000000000006ae5d02c34c480000000000014625ddf1b3f800000000000000029087aa9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6539` pass. -/
theorem node6539_first : firstCheck 6539 node6539 = true := by
  cega

/-- The fields `13` to `24` of the node `6539` pass. -/
theorem node6539_second : fieldsCheck 13 12 6539 node6539 = true := by
  cega

/-- The stored value of the node `6540`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6540 : ℕ :=
  consChunk 288 0x7ffffffffffffff7acb8cada7ffffffffffffff06bed8a558000000000000002da5a8076 <|
  consChunk 288 0x7ffffffffffffffb7bf573928000000000000004ce0aae678000000000000007073d164c <|
  consChunk 288 0x8000000000000002b7964b9a7ffffffffffffffe8d55c1cb8000000000000002d3dfbc04 <|
  consChunk 288 0x7fffffffffffffff518487cd8000000000000001a2d27f047ffffffffffffffe34d59967 <|
  consChunk 288 0x80000000000000011acb2d758000000000000000c75248a07fffffffffffffff03055c81 <|
  consChunk 288 0x80000000000000004ef794dd7fffffffffffffff328f20277fffffffffffffffde600882 <|
  consChunk 288 0x800000000000000028a197507fffffffffffffff5a8a99cf8000000000000000925bd886 <|
  consChunk 288 0x80000000000000007aca7a18800000000000000014fc6fd1800000000000000091e51d1d <|
  consChunk 288 0x80000000001cd3b8195816ba800000000001cddfc16d37a57ffffffffffffffffc719ccb <|
  consChunk 288 0x800000000002a16e480162258000000000057dbd72bc2c508000000000077369194b1f74 <|
  consChunk 288 0x8000000000003c61984f02f0800000000000eb068d1d50c680000000000237db8f4d5cf1 <|
  consChunk 288 0x80000000000049480b99b0c68000000000005ef7b252d5e3800000000000cd858ff006d0 <|
  consChunk 288 0x800000000000116f20d4f4b38000000000001d35a4116cad8000000000000db4bdeefabd <|
  consChunk 288 0x80000000000012fe15a2284f8000000000000078f56390f380000000000021483b5e7a5b <|
  consChunk 288 0x8000000000000b72c01c236d80000000000009567e5d5c8d80000000000002ebce73143f <|
  consChunk 288 0x800000000000003552131a608000000000000994818418dd80000000000000aae3b130b3 <|
  consChunk 288 0x80000000000000002ba1630b8000000000000002864bfe4e80000000000006621ea890fb <|
  0x8000000000006b48c75d233a80000000000014882a9d7df58000000000000000290c7eb9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6540` pass. -/
theorem node6540_first : firstCheck 6540 node6540 = true := by
  cega

/-- The fields `13` to `24` of the node `6540` pass. -/
theorem node6540_second : fieldsCheck 13 12 6540 node6540 = true := by
  cega

/-- The stored value of the node `6541`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6541 : ℕ :=
  consChunk 288 0x7ffffffffffffff78eafc53b7ffffffffffffff03300539c8000000000000002e567d270 <|
  consChunk 288 0x7ffffffffffffffb6bad8cea8000000000000004df3b26c4800000000000000720b65980 <|
  consChunk 288 0x8000000000000002c14608727ffffffffffffffe87ff1a5b8000000000000002ddd4c68b <|
  consChunk 288 0x7fffffffffffffff4f1e37578000000000000001a89fcb887ffffffffffffffe2e8f7183 <|
  consChunk 288 0x80000000000000011eba5bf68000000000000000ca31b5157ffffffffffffffeffa50f7b <|
  consChunk 288 0x80000000000000004fef1d847fffffffffffffff2fb651cb7fffffffffffffffddd31c0c <|
  consChunk 288 0x8000000000000000294d508e7fffffffffffffff583ebf2580000000000000009474e123 <|
  consChunk 288 0x80000000000000007c8a625f8000000000000000155b2f57800000000000000093e85471 <|
  consChunk 288 0x80000000001d3ace9223d570800000000001d4ef98d41ea37ffffffffffffffffc58206d <|
  consChunk 288 0x800000000002aa917e9a0b97800000000005910f43c833888000000000078dad77942fa4 <|
  consChunk 288 0x8000000000003d38a120fcaf800000000000ee23d0c8a3c18000000000023f903e007d23 <|
  consChunk 288 0x8000000000004a3e3b33b74a8000000000006033a2694b8f800000000000d040f1c14ec5 <|
  consChunk 288 0x80000000000011aef9a089c78000000000001d9452b53aae8000000000000de194d0fffd <|
  consChunk 288 0x800000000000133ee9826a75800000000000007b42da8b3e80000000000021b7d881fe7c <|
  consChunk 288 0x8000000000000b98ba88add480000000000009789e50f59580000000000002f41f8dbf47 <|
  consChunk 288 0x8000000000000036692a541680000000000009b541dff35380000000000000adf627bbe6 <|
  consChunk 288 0x80000000000000002c4bda6380000000000000029f8755928000000000000678aa1c68df <|
  0x8000000000006babe47c4e4d80000000000014ae28218ebf80000000000000002910a3bd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6541` pass. -/
theorem node6541_first : firstCheck 6541 node6541 = true := by
  cega

/-- The fields `13` to `24` of the node `6541` pass. -/
theorem node6541_second : fieldsCheck 13 12 6541 node6541 = true := by
  cega

/-- The stored value of the node `6542`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6542 : ℕ :=
  consChunk 288 0x7ffffffffffffff7702441187fffffffffffffeff932bfa28000000000000002f0ba18ba <|
  consChunk 288 0x7ffffffffffffffb5b16f4488000000000000004f0bdc3ce80000000000000073aa0d282 <|
  consChunk 288 0x8000000000000002cb29ea0a7ffffffffffffffe828e66548000000000000002e7ff5637 <|
  consChunk 288 0x7fffffffffffffff4ca6ff848000000000000001ae8e7b307ffffffffffffffe28236f7e <|
  consChunk 288 0x800000000000000122c10fe38000000000000000cd1a80797ffffffffffffffefc2e1985 <|
  consChunk 288 0x800000000000000050f123c67fffffffffffffff2cce7cb57fffffffffffffffdd48e440 <|
  consChunk 288 0x800000000000000029f776647fffffffffffffff55e4184180000000000000009694a6c1 <|
  consChunk 288 0x80000000000000007e522122800000000000000015b72e8e800000000000000095f5ea04 <|
  consChunk 288 0x80000000001da39ea909e56f800000000001dc35d43d155d7ffffffffffffffffc41a0d3 <|
  consChunk 288 0x800000000002b3eb79ca7c21800000000005a4c7618b780f800000000007a87a77d471ed <|
  consChunk 288 0x8000000000003e14b99969cb800000000000f15776faafee8000000000024773d5700c85 <|
  consChunk 288 0x8000000000004b3c22c154e4800000000000617a0a9235a4800000000000d3100b1969c4 <|
  consChunk 288 0x80000000000011ef957fb9108000000000001df6aab910108000000000000e103e40b844 <|
  consChunk 288 0x800000000000138180099ff3800000000000007d7a01c98f800000000000222b25590df7 <|
  consChunk 288 0x8000000000000bc01a210f20800000000000099b24ba377280000000000002fd0b8fb464 <|
  consChunk 288 0x80000000000000377223c5ff80000000000009d6df526d2580000000000000b0f374e01c <|
  consChunk 288 0x80000000000000002cf8d4068000000000000002b6e60cca800000000000068fadd969ea <|
  0x8000000000006c0f2dd8871980000000000014d4591c744c80000000000000002914e4e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6542` pass. -/
theorem node6542_first : firstCheck 6542 node6542 = true := by
  cega

/-- The fields `13` to `24` of the node `6542` pass. -/
theorem node6542_second : fieldsCheck 13 12 6542 node6542 = true := by
  cega

/-- The stored value of the node `6543`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6543 : ℕ :=
  consChunk 288 0x7ffffffffffffff750fe54847fffffffffffffefbe6b15668000000000000002fc675701 <|
  consChunk 288 0x7ffffffffffffffb4a1eed2a800000000000000502a63cd0800000000000000755121f7b <|
  consChunk 288 0x8000000000000002d551653b7ffffffffffffffe7cfdc45f8000000000000002f26fd177 <|
  consChunk 288 0x7fffffffffffffff4a1815a68000000000000001b4a98c2f7ffffffffffffffe21841095 <|
  consChunk 288 0x800000000000000126e74af78000000000000000d00c67e87ffffffffffffffef8972dcf <|
  consChunk 288 0x800000000000000052039c507fffffffffffffff29d33d487fffffffffffffffdcc4f262 <|
  consChunk 288 0x80000000000000002a9ce3347fffffffffffffff53752fce800000000000000098baed04 <|
  consChunk 288 0x8000000000000000802324818000000000000000160d3ee980000000000000009810d566 <|
  consChunk 288 0x80000000001e0e7eaa3ceb13800000000001e3c4616059de7ffffffffffffffffc30c0a0 <|
  consChunk 288 0x800000000002bd90e904d53e800000000005b9062b77f158800000000007c3fa19cdcf86 <|
  consChunk 288 0x8000000000003ef7ace94192800000000000f4abb7cdf4c88000000000024f983c5007bc <|
  consChunk 288 0x8000000000004c4589e8bc0880000000000062d041cdf4da800000000000d5fbc6591c12 <|
  consChunk 288 0x8000000000001230e7c0909b8000000000001e5eb88cc7e28000000000000e41badb8fe3 <|
  consChunk 288 0x80000000000013c69fe26ce4800000000000007f8039d46c80000000000022a3fa581378 <|
  consChunk 288 0x8000000000000be99b30c94080000000000009be09e99ced8000000000000306fc56f4c7 <|
  consChunk 288 0x80000000000000385d3bcb6980000000000009f9b9bef13180000000000000b3c0c97c2e <|
  consChunk 288 0x80000000000000002da8596d8000000000000002c9b1067b80000000000006a74f53be83 <|
  0x8000000000006c72c2e1815480000000000014facbc8059a80000000000000002919269d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6543` pass. -/
theorem node6543_first : firstCheck 6543 node6543 = true := by
  cega

/-- The fields `13` to `24` of the node `6543` pass. -/
theorem node6543_second : fieldsCheck 13 12 6543 node6543 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
