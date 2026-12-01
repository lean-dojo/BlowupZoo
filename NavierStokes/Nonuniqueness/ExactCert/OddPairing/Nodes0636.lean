/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0624
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `5088` to `5095` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `5088` to `5095`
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

* `node5088` to `node5095`: the stored value of a node, `54` signed slots of
  width `96`.
* `node5088_first`, `_second` to `node5095_first`, `_second`: the two tests of a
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

/-- The stored value of the node `5088`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5088 : ℕ :=
  consChunk 288 0x800000000000035ab685e4748000000000000da4d41987de7ffffffffffff0da7b1ac6f6 <|
  consChunk 288 0x80000000000001ab9b12b78d7ffffffffffffc7c6a3880ca7ffffffffffffc821f07fecc <|
  consChunk 288 0x7fffffffffffff1250ea495980000000000000ba42dc33a47ffffffffffffdba0828473b <|
  consChunk 288 0x800000000000008cb13dbfc97fffffffffffffc0ff7f251b80000000000001973eeb2e0f <|
  consChunk 288 0x7ffffffffffffff106f7a38c7fffffffffffff83aeffdb428000000000000109ce0e39f2 <|
  consChunk 288 0x7fffffffffffff8d3c73546380000000000000b7142dc8fc800000000000000d103a856b <|
  consChunk 288 0x8000000000000004b53223f87fffffffffffffff92c74fff7fffffffffffffa9a31ac321 <|
  consChunk 288 0x7ffffffffffffff017e1a7017ffffffffffffff7c8e198237fffffffffffff70f54cb5bb <|
  consChunk 288 0x800000000039aaeab693548d800000000535d52f711e65a4800000000000001aa1a62e5c <|
  consChunk 288 0x80000000000ab21fad78168c800000000004a9e7e5b722bb8000000000171b7128aca723 <|
  consChunk 288 0x80000000000314ddaa4e6da5800000000008f5634b32324d800000000002124f8fe753e6 <|
  consChunk 288 0x8000000000018df92f7a05248000000000041c07b07b692e800000000000d23ca859a699 <|
  consChunk 288 0x8000000000002f7c4da704a0800000000003f34b96332b348000000000011f9be9806803 <|
  consChunk 288 0x800000000000d3145de59a668000000000004dc1d8eeb6128000000000021bc5d73f2289 <|
  consChunk 288 0x80000000000174b14f2b977480000000000023e30f82496b800000000001d32b45297917 <|
  consChunk 288 0x8000000000005cf07add5c4f800000000000fdf77656f7d5800000000000319393d1e6e3 <|
  consChunk 288 0x800000000000018b48f10dac800000000000cd82c01023e2800000000000757847830b2c <|
  0x8000000000011b68bc8d2f888000000000010c0e95fb3a958000000000000000cea257d8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5088` pass. -/
theorem node5088_first : firstCheck 5088 node5088 = true := by
  cega

/-- The fields `13` to `24` of the node `5088` pass. -/
theorem node5088_second : fieldsCheck 13 12 5088 node5088 = true := by
  cega

/-- The stored value of the node `5089`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5089 : ℕ :=
  consChunk 288 0x8000000000000340b46793368000000000000d3985e31d6d7ffffffffffff14530bcd063 <|
  consChunk 288 0x800000000000019e695890b57ffffffffffffc97a0bb5ba17ffffffffffffc9d704fd7f6 <|
  consChunk 288 0x7fffffffffffff19d545403480000000000000b49ca450887ffffffffffffdcb84af1ef4 <|
  consChunk 288 0x80000000000000893672c90d7fffffffffffffc3c2dbc897800000000000018b5185af10 <|
  consChunk 288 0x7ffffffffffffff25461ae9e7fffffffffffff87447c63d380000000000001020a285b64 <|
  consChunk 288 0x7fffffffffffff908783a67a80000000000000b22e8ae5bc800000000000000c33cfa56e <|
  consChunk 288 0x80000000000000052bd385f37ffffffffffffffecf1fe97c7fffffffffffffac28c7b1e3 <|
  consChunk 288 0x7ffffffffffffff1339aca067ffffffffffffff7bd0003aa7fffffffffffff74a6701750 <|
  consChunk 288 0x8000000000395f8c184687ef80000000052e5a354ff25710800000000000001a12f1b29b <|
  consChunk 288 0x80000000000a4b36e5ac5a658000000000049a037c5c26ee800000000016391ed960e33f <|
  consChunk 288 0x800000000002fd3d26233eef800000000008a4257f86f6d680000000000205bfa204bf41 <|
  consChunk 288 0x800000000001830a11cb2ae3800000000003f80bb353f9b0800000000000cd210e2ed389 <|
  consChunk 288 0x8000000000002e5a97aa2c89800000000003cff57eceb9ec8000000000011523f3cb296d <|
  consChunk 288 0x800000000000cf15d0d732f880000000000049bacd22258b8000000000020e39d78011c8 <|
  consChunk 288 0x8000000000016d011b328264800000000000230a9b806771800000000001c2dbcb2564fa <|
  consChunk 288 0x80000000000057ca30e6385e800000000000f8ea97fed894800000000000305f6e8df5dd <|
  consChunk 288 0x800000000000017f63bd742f800000000000c5b071134cb180000000000073d7091a62b8 <|
  0x8000000000011ad4af92a062800000000001097910feaeed8000000000000000cb05294d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5089` pass. -/
theorem node5089_first : firstCheck 5089 node5089 = true := by
  cega

/-- The fields `13` to `24` of the node `5089` pass. -/
theorem node5089_second : fieldsCheck 13 12 5089 node5089 = true := by
  cega

/-- The stored value of the node `5090`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5090 : ℕ :=
  consChunk 288 0x800000000000032797ff52f98000000000000cd2079062117ffffffffffff1ac654cae75 <|
  consChunk 288 0x8000000000000191afa5dfb97ffffffffffffcb1e67a85927ffffffffffffcb7caa3f2be <|
  consChunk 288 0x7fffffffffffff211455a48c80000000000000af2c21baca7ffffffffffffddc69a7643c <|
  consChunk 288 0x8000000000000085d43a05667fffffffffffffc665d6b0f1800000000000017fc89c96a5 <|
  consChunk 288 0x7ffffffffffffff38d2e822b7fffffffffffff8abb248d2080000000000000fa858130cf <|
  consChunk 288 0x7fffffffffffff93ba9a85c280000000000000ad6e304d2b800000000000000b62946f34 <|
  consChunk 288 0x8000000000000005985c74af7ffffffffffffffe1b4be4ce7fffffffffffffae991e0c10 <|
  consChunk 288 0x7ffffffffffffff23e4f14d17ffffffffffffff7b26d7aa27fffffffffffff783e17f580 <|
  consChunk 288 0x80000000003912f35f456f44800000000526df4a0221e6f88000000000000019860d0512 <|
  consChunk 288 0x800000000009e8c81cb2da338000000000048a7d5a397b0180000000001560963a1f2df4 <|
  consChunk 288 0x800000000002e668cc1601fc800000000008564841de8432800000000001f9a17d2d97f0 <|
  consChunk 288 0x8000000000017853b8887879800000000003d575101dc435800000000000c82f71a4a305 <|
  consChunk 288 0x8000000000002d3e8bbdc3f2800000000003adfe926cb29d8000000000010b13c1763772 <|
  consChunk 288 0x800000000000cb205bbae4eb80000000000045eb9f9df2c380000000000200e97bb2daf8 <|
  consChunk 288 0x8000000000016558bcfc1b938000000000002237429f1b6f800000000001b32230d333ea <|
  consChunk 288 0x80000000000052eb73333a22800000000000f3e79c885cfd8000000000002f3dabd45236 <|
  consChunk 288 0x8000000000000173e9043dcd800000000000be26a9736258800000000000722ab9ded573 <|
  0x8000000000011a40aa9c72c580000000000106ef4a1f567f8000000000000000c77d2e6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5090` pass. -/
theorem node5090_first : firstCheck 5090 node5090 = true := by
  cega

/-- The fields `13` to `24` of the node `5090` pass. -/
theorem node5090_second : fieldsCheck 13 12 5090 node5090 = true := by
  cega

/-- The stored value of the node `5091`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5091 : ℕ :=
  consChunk 288 0x800000000000030f57cb47538000000000000c6e310a09d77ffffffffffff2103ba58414 <|
  consChunk 288 0x800000000000018568ca71df7ffffffffffffccb456786fb7ffffffffffffcd138694443 <|
  consChunk 288 0x7fffffffffffff28112eddab80000000000000a9eedcecee7ffffffffffffdecbd4d45f5 <|
  consChunk 288 0x800000000000008289a133827fffffffffffffc8ea29bb688000000000000174a01362f5 <|
  consChunk 288 0x7ffffffffffffff4b2afcd727fffffffffffff8e142b1bd580000000000000f33da6452f <|
  consChunk 288 0x7fffffffffffff96d679d6fc80000000000000a8d1bcb9ac800000000000000a9c1bb958 <|
  consChunk 288 0x8000000000000005fb48014f7ffffffffffffffd762e8f417fffffffffffffb0f4e78dbd <|
  consChunk 288 0x7ffffffffffffff338f43fcc7ffffffffffffff7a924af1e7fffffffffffff7bbd123b2e <|
  consChunk 288 0x800000000038c54cd527ac6180000000051f64705c10cc338000000000000018fb2011c7 <|
  consChunk 288 0x8000000000098ab7979ffe7b8000000000047b545509a23580000000001491928cbc3754 <|
  consChunk 288 0x800000000002d055f85a7fa78000000000080bb6fb607437800000000001ededcb4a82d0 <|
  consChunk 288 0x8000000000016dd017b36f72800000000003b4410adb7920800000000000c363d51f2abc <|
  consChunk 288 0x8000000000002c28033d9a4d8000000000038d5e7be1ff3e8000000000010168e4a1d1a7 <|
  consChunk 288 0x800000000000c73651bbc71f80000000000042514cc389c8800000000001f3d108bb05c5 <|
  consChunk 288 0x8000000000015db8389e5fbb8000000000002168d0180aee800000000001a3fb8d7bab3e <|
  consChunk 288 0x8000000000004e508d04e616800000000000eef06937610f8000000000002e2d11406613 <|
  consChunk 288 0x8000000000000168d48193c1800000000000b6e28d45dac3800000000000707431852f67 <|
  0x80000000000119acbb49bf51800000000001047107352d048000000000000000c409ccca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5091` pass. -/
theorem node5091_first : firstCheck 5091 node5091 = true := by
  cega

/-- The fields `13` to `24` of the node `5091` pass. -/
theorem node5091_second : fieldsCheck 13 12 5091 node5091 = true := by
  cega

/-- The stored value of the node `5092`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5092 : ℕ :=
  consChunk 288 0x80000000000002f7eb995fcc8000000000000c0ddccc90327ffffffffffff270d434d0b0 <|
  consChunk 288 0x80000000000001799077f6717ffffffffffffce3c649db2e7ffffffffffffce9c2d90058 <|
  consChunk 288 0x7fffffffffffff2ece305fe280000000000000a4e2b2848d7ffffffffffffdfc85040b0e <|
  consChunk 288 0x800000000000007f560148ab7fffffffffffffcb510fcec48000000000000169d4703297 <|
  consChunk 288 0x7ffffffffffffff5c5dac8ef7fffffffffffff9150b828ba80000000000000ec308d9c0e <|
  consChunk 288 0x7fffffffffffff99dba8e7e380000000000000a458081e528000000000000009dfd81489 <|
  consChunk 288 0x8000000000000006552b51dd7ffffffffffffffcdee9936b7fffffffffffffb33ce882cb <|
  consChunk 288 0x7ffffffffffffff4246a66397ffffffffffffff7a13cc3427fffffffffffff7f2406ef5c <|
  consChunk 288 0x80000000003876b783b8ef8b800000000517ea0c4b0a6a968000000000000018723acc85 <|
  consChunk 288 0x80000000000930d494fd594c8000000000046c894b2fcbd1800000000013cbaad3fc7052 <|
  consChunk 288 0x800000000002bafceebcce97800000000007c44d2a752e59800000000001e2a1b8dc692f <|
  consChunk 288 0x800000000001637e795eaaac8000000000039462f60471ab800000000000bebd7e024231 <|
  consChunk 288 0x8000000000002b16e414f4508000000000036e078e5feab4800000000000f81fa9c6d612 <|
  consChunk 288 0x800000000000c35879068c568000000000003ee8f7c42b48800000000001e6f077e50c16 <|
  consChunk 288 0x800000000001562150a4ce4d800000000000209f1b470df38000000000019562fed35dfd <|
  consChunk 288 0x80000000000049f5ec85caad800000000000ea05dd0586d68000000000002d2c32906a41 <|
  consChunk 288 0x800000000000015e2223088e800000000000afe1aa42552f8000000000006eb47d0e02f0 <|
  0x8000000000011918db39a8a480000000000101fdf4684c3b8000000000000000c0aa6f37

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5092` pass. -/
theorem node5092_first : firstCheck 5092 node5092 = true := by
  cega

/-- The fields `13` to `24` of the node `5092` pass. -/
theorem node5092_second : fieldsCheck 13 12 5092 node5092 = true := by
  cega

/-- The stored value of the node `5093`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5093 : ℕ :=
  consChunk 288 0x80000000000002e14c5168108000000000000bb0e7b995c07ffffffffffff2ce4d45180a <|
  consChunk 288 0x800000000000016e231fa81b7ffffffffffffcfb70e792b97ffffffffffffd0172232161 <|
  consChunk 288 0x7fffffffffffff354d254bbc80000000000000a005c9ca347ffffffffffffe0bc572905f <|
  consChunk 288 0x800000000000007c38ef59d77fffffffffffffcd9b5ad6da800000000000015f62c709c1 <|
  consChunk 288 0x7ffffffffffffff6c7565a9c7fffffffffffff9471e9b46080000000000000e55c87f0d3 <|
  consChunk 288 0x7fffffffffffff9cca7f30dc80000000000000a0001a283380000000000000092d23e886 <|
  consChunk 288 0x8000000000000006a6af2ae67ffffffffffffffc54d5a71e7fffffffffffffb571e04529 <|
  consChunk 288 0x7ffffffffffffff5017d5e0f7ffffffffffffff79ae2a5947fffffffffffff82737f586e <|
  consChunk 288 0x8000000000382740695b14b680000000051070e2636e32308000000000000017eb57879d <|
  consChunk 288 0x800000000008dada67c233488000000000045e1ccecb6d6f8000000000130e536890f479 <|
  consChunk 288 0x800000000002a65879336adc8000000000077fd769a8a24e800000000001d7bd79ab7d3c <|
  consChunk 288 0x8000000000015962f9f4096e80000000000375c4b9523af7800000000000ba3e39199b03 <|
  consChunk 288 0x8000000000002a0b22a139ed8000000000034fe725d8a3c9800000000000ef3302caba01 <|
  consChunk 288 0x800000000000bf8615a14a978000000000003bafdfbf7cb6800000000001da4b1c8ed40a <|
  consChunk 288 0x8000000000014e975cc2aff48000000000001fda07b0113c8000000000018751cc3fdaf0 <|
  consChunk 288 0x80000000000045d82575512d800000000000e527dd1e21c98000000000002c39701ea595 <|
  consChunk 288 0x8000000000000153ce051972800000000000a921efaa07c08000000000006cecdb2d27ca <|
  0x800000000001188507a50b05800000000000ff95bc2f250b8000000000000000bdad418e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5093` pass. -/
theorem node5093_first : firstCheck 5093 node5093 = true := by
  cega

/-- The fields `13` to `24` of the node `5093` pass. -/
theorem node5093_second : fieldsCheck 13 12 5093 node5093 = true := by
  cega

/-- The stored value of the node `5094`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5094 : ℕ :=
  consChunk 288 0x80000000000002cb739ad1298000000000000b5730c58b8a7ffffffffffff328c36a5350 <|
  consChunk 288 0x80000000000001631db41e1a7ffffffffffffd124c4cbd4f7ffffffffffffd184db0ad86 <|
  consChunk 288 0x7fffffffffffff3b8f7b7e74800000000000009b56819d897ffffffffffffe1a82b95b60 <|
  consChunk 288 0x80000000000000793223705a7fffffffffffffcfc99b3277800000000000015548902b92 <|
  consChunk 288 0x7ffffffffffffff7b795fce97fffffffffffff9778d378ff80000000000000dec024b5cb <|
  consChunk 288 0x7fffffffffffff9fa337fd08800000000000009bc919d7918000000000000008834f48c1 <|
  consChunk 288 0x8000000000000006f08440a47ffffffffffffffbd772a7ce7fffffffffffffb79488ef9d <|
  consChunk 288 0x7ffffffffffffff5d0e7c8127ffffffffffffff7964db9407fffffffffffff85abf20362 <|
  consChunk 288 0x800000000037d6e212f906ff800000000508fa014d898bbe8000000000000017666170b6 <|
  consChunk 288 0x80000000000888765334194d800000000004500d3033a1cb80000000001258e81b965194 <|
  consChunk 288 0x80000000000292651b858ad88000000000073e17f9b74758800000000001cd425b8e3daa <|
  consChunk 288 0x8000000000014f85014dba7180000000000358496fb107b0800000000000b5e926515597 <|
  consChunk 288 0x8000000000002904c058665d80000000000332e7320349ba800000000000e69ccb27b97c <|
  consChunk 288 0x800000000000bbbd443f8f8c80000000000038a3593367ed800000000001cde692f6ee86 <|
  consChunk 288 0x800000000001471ec4adf6248000000000001f1982d7eda980000000000179bff55530d6 <|
  consChunk 288 0x80000000000041f3f4f3dc9a800000000000e0559309dea68000000000002b530651380c <|
  consChunk 288 0x8000000000000149d470d350800000000000a2a197a8b4488000000000006b1eab99633e <|
  0x80000000000117f14f4f4fbd800000000000fd38231046c98000000000000000bc30d294

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5094` pass. -/
theorem node5094_first : firstCheck 5094 node5094 = true := by
  cega

/-- The fields `13` to `24` of the node `5094` pass. -/
theorem node5094_second : fieldsCheck 13 12 5094 node5094 = true := by
  cega

/-- The stored value of the node `5095`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node5095 : ℕ :=
  consChunk 288 0x80000000000002b65b70bfcf8000000000000b00988ee1eb7ffffffffffff38051fca0a7 <|
  consChunk 288 0x80000000000001587d5c2e857ffffffffffffd285f23270a7ffffffffffffd2e5c787b87 <|
  consChunk 288 0x7fffffffffffff4196867ae68000000000000096d357a0ce7ffffffffffffe28c0b71921 <|
  consChunk 288 0x8000000000000076415a9e5a7fffffffffffffd1dc5033a8800000000000014b837238ca <|
  consChunk 288 0x7ffffffffffffff896fbb6787fffffffffffff9a667e2c9e80000000000000d85a0dbb0c <|
  consChunk 288 0x7fffffffffffffa2660abe708000000000000097b2399c918000000000000007e1b0752b <|
  consChunk 288 0x80000000000000073354f1c77ffffffffffffffb66527a737fffffffffffffb9a5966f2d <|
  consChunk 288 0x7ffffffffffffff6935751767ffffffffffffff793b23ef17fffffffffffff88cdd11fef <|
  consChunk 288 0x8000000000378588c064592b800000000501869a05137b558000000000000016e33dc5e4 <|
  consChunk 288 0x8000000000083950ae8309018000000000044255628e1805800000000011aabc4b7c680c <|
  consChunk 288 0x8000000000027f200a9a2d82800000000006fecdafdbef44800000000001c330e14707fe <|
  consChunk 288 0x80000000000145ed1a2e38208000000000033bd179c01929800000000000b1c15aca3e92 <|
  consChunk 288 0x8000000000002803c788387e80000000000316f08b335501800000000000de56545d4bd3 <|
  consChunk 288 0x800000000000b7fb8fa119d180000000000035c0cd293d27800000000001c1c93b0f1d55 <|
  consChunk 288 0x8000000000013fbc3f9b22d38000000000001e5d806282e38000000000016ca508b21839 <|
  consChunk 288 0x8000000000003e4644cecbb4800000000000db8dcdeac2b88000000000002a772a7c7666 <|
  consChunk 288 0x800000000000014031d998e98000000000009c5f070f922b800000000000694b5539c0f8 <|
  0x800000000001175dbc762825800000000000fae4e8c8f03b8000000000000000bab84135

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `5095` pass. -/
theorem node5095_first : firstCheck 5095 node5095 = true := by
  cega

/-- The fields `13` to `24` of the node `5095` pass. -/
theorem node5095_second : fieldsCheck 13 12 5095 node5095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
