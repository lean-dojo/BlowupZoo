/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0567
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4632` to `4639` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4632` to `4639`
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

* `node4632` to `node4639`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4632_first`, `_second` to `node4639_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4632`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4632 : ℕ :=
  consChunk 288 0x7ffffffffffff945957dcbcb7ffffffffffff349fba3499e8000000000000e48ca0e4a4d <|
  consChunk 288 0x7ffffffffffffc91e0050fcf80000000000002aae29197b780000000000002a86479df05 <|
  consChunk 288 0x80000000000000f38449d3427fffffffffffff6e5ce11fd0800000000000021aa814e0e7 <|
  consChunk 288 0x7fffffffffffff8d734d67ec8000000000000154ebfb7d6c7ffffffffffffebade1ab3f4 <|
  consChunk 288 0x8000000000000031232f177a80000000000000978f97a9a77fffffffffffff68e2cd607e <|
  consChunk 288 0x80000000000000583a95b1807fffffffffffff77ac2fd708800000000000001f40f1e253 <|
  consChunk 288 0x8000000000000019294807ee7fffffffffffff675fdcb52a80000000000000a402a610b0 <|
  consChunk 288 0x800000000000002191cbe96c8000000000000001832202b68000000000000010cb1e351b <|
  consChunk 288 0x800000030e5413f3266acebb80000002ab2159b2dfe0bce7800000000000000129a6e2db <|
  consChunk 288 0x80000000876336d536667e4e8000000109015dca2c2b87878000000245ea4ecf5a60e7bb <|
  consChunk 288 0x800000000672e787494d4c9d800000004438a5a4168ea70e80000000696116ef5efedb39 <|
  consChunk 288 0x800000000d2352400df48d46800000001536d9e604bb2ecc8000000023980b8efc728a32 <|
  consChunk 288 0x80000000041facf3e99f5ec4800000000724e79b2027f8568000000004a5d0b5dd5cd8ee <|
  consChunk 288 0x8000000003c9c7d475ce1c6680000000002cd006210453d18000000004f077f211b1a325 <|
  consChunk 288 0x800000000294363c135cc864800000000224af19b5ff30c88000000000ec293430aeccab <|
  consChunk 288 0x800000000021d3a60041f8768000000002565a48ba76408580000000002d4449ba257285 <|
  consChunk 288 0x800000000000000db423269280000000000496de4f6bf9758000000000d859f8670c3a74 <|
  0x80000000000b1419afaf7a4980000000000b1f6ab17e200280000000000000001d7b0da9

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4632` pass. -/
theorem node4632_first : firstCheck 4632 node4632 = true := by
  cega

/-- The fields `13` to `24` of the node `4632` pass. -/
theorem node4632_second : fieldsCheck 13 12 4632 node4632 = true := by
  cega

/-- The stored value of the node `4633`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4633 : ℕ :=
  consChunk 288 0x7ffffffffffff9450a8049327ffffffffffff32e5d6b9a828000000000000e711d288672 <|
  consChunk 288 0x7ffffffffffffc8ce7052f2980000000000002ae09a9103a80000000000002a38bbd65b0 <|
  consChunk 288 0x80000000000000f2288d68e27fffffffffffff6f45a29a978000000000000218624d4fd9 <|
  consChunk 288 0x7fffffffffffff8f67f9c7ae80000000000001565d97de9b7ffffffffffffeb702da4e8f <|
  consChunk 288 0x8000000000000030ddbfb1d78000000000000097d65e2dfc7fffffffffffff6af84a4b49 <|
  consChunk 288 0x8000000000000059e008f1197fffffffffffff7540e2b9198000000000000020ed748d92 <|
  consChunk 288 0x8000000000000019959877837fffffffffffff685d6f092580000000000000a51f813b8e <|
  consChunk 288 0x80000000000000240ed7bbe080000000000000011e38e9b1800000000000000e1bbc585b <|
  consChunk 288 0x8000000310db723c588f37ee80000002aa6e80bb47cb63cc8000000000000001d03241a9 <|
  consChunk 288 0x8000000087be26cef0f16582800000010970660d6f606a4d8000000247cc4b361540f0dd <|
  consChunk 288 0x800000000673e8c1dcd7ea4a80000000445e6b2628159c918000000069d6cf6a810d14b8 <|
  consChunk 288 0x800000000d323ec927049f84800000001555146115adc49980000000239ea1b9dd4cbbd6 <|
  consChunk 288 0x8000000004233aa18a2525b98000000007223f152cc6393a8000000004a7c98d6b583c49 <|
  consChunk 288 0x8000000003cf99534fd43ebf80000000002c4b1efbaa1bb78000000004f154dc5f50d55c <|
  consChunk 288 0x8000000002952b67e2f54c9e800000000226a9b27b5fd90f8000000000eff3b6b108000d <|
  consChunk 288 0x800000000021cdc329981c95800000000254a74b8b42ee4180000000002e16b95cb2d676 <|
  consChunk 288 0x800000000000000df9f4337e8000000000047ebba1c9d1988000000000d94e20627a4f4e <|
  0x80000000000b23ba743fa9b480000000000b2f2b7fc2a05780000000000000001dcec0a1

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4633` pass. -/
theorem node4633_first : firstCheck 4633 node4633 = true := by
  cega

/-- The fields `13` to `24` of the node `4633` pass. -/
theorem node4633_second : fieldsCheck 13 12 4633 node4633 = true := by
  cega

/-- The stored value of the node `4634`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4634 : ℕ :=
  consChunk 288 0x7ffffffffffff944ec276a497ffffffffffff312d3633b8c8000000000000e997730dde8 <|
  consChunk 288 0x7ffffffffffffc881030253a80000000000002b115529541800000000000029e66fbef6d <|
  consChunk 288 0x80000000000000f0becd38737fffffffffffff703b77e1da8000000000000215e866bc91 <|
  consChunk 288 0x7fffffffffffff917676806d8000000000000157b23e1a747ffffffffffffeb32859e1ed <|
  consChunk 288 0x8000000000000030a289d7f18000000000000098136383d57fffffffffffff6d1bae15f5 <|
  consChunk 288 0x800000000000005b7b0701e27fffffffffffff72d2ec4a568000000000000022a5f8f827 <|
  consChunk 288 0x8000000000000019ff25328c7fffffffffffff697aef164180000000000000a63737a0ae <|
  consChunk 288 0x80000000000000269fc1bd7f8000000000000000a9f79184800000000000000b6c0a88a9 <|
  consChunk 288 0x8000000313717ca2ef256cce80000002a9c876fa34b6e77a800000000000000278acf073 <|
  consChunk 288 0x80000000881a9d66a809617d8000000109dfc18cafb40b018000000249b1317fccbf5217 <|
  consChunk 288 0x800000000674e78b519306ea800000004483f588eb43f569800000006a4d7595411f5a90 <|
  consChunk 288 0x800000000d40fce78e452515800000001573e325bc73bff78000000023a58d52e710755f <|
  consChunk 288 0x800000000426ccfecf003aa380000000071f953f6b7c11c88000000004a9a24afb887164 <|
  consChunk 288 0x8000000003d58f910752d78f80000000002bc52016bc23268000000004f25ce5a6fe9782 <|
  consChunk 288 0x800000000295ecdcda64df77800000000228abd1a5df42618000000000f3c1f19ece7c22 <|
  consChunk 288 0x800000000021bd6e80b3c5f4800000000252fd99bfffd4f280000000002ef2a4e36a0581 <|
  consChunk 288 0x800000000000000e414760fd8000000000046c66b09f38818000000000da61d24a5b040c <|
  0x80000000000b3364cc1e488280000000000b3ef631c459c680000000000000001e232908

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4634` pass. -/
theorem node4634_first : firstCheck 4634 node4634 = true := by
  cega

/-- The fields `13` to `24` of the node `4634` pass. -/
theorem node4634_second : fieldsCheck 13 12 4634 node4634 = true := by
  cega

/-- The stored value of the node `4635`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4635 : ℕ :=
  consChunk 288 0x7ffffffffffff9453a95ccf87ffffffffffff2f75bd541e48000000000000ec1d8f9a61c <|
  consChunk 288 0x7ffffffffffffc835b5bb33480000000000002b40629be908000000000000298f65c1444 <|
  consChunk 288 0x80000000000000ef47b1f8c57fffffffffffff713e2e24c480000000000002133a54a56d <|
  consChunk 288 0x7fffffffffffff939ed0e6858000000000000158e9959afb7ffffffffffffeaf4e697439 <|
  consChunk 288 0x8000000000000030721f6dee8000000000000098468a2bac7fffffffffffff6f4c49e32c <|
  consChunk 288 0x800000000000005d0ae98f267fffffffffffff70627f294580000000000000246a840e3e <|
  consChunk 288 0x800000000000001a655aee7f7fffffffffffff6ab86e77ac80000000000000a749b399ac <|
  consChunk 288 0x8000000000000029444a296c800000000000000025f9ba938000000000000008bce844e2 <|
  consChunk 288 0x80000003161649807730b80a80000002a92f5b151b8cfa018000000000000003228baa0e <|
  consChunk 288 0x8000000088789e23d7855f9c800000010a4f6d704e63c1fe800000024b98f4541f867250 <|
  consChunk 288 0x800000000675e4225a8b1a448000000044a94564c3044282800000006ac5091aec6c2105 <|
  consChunk 288 0x800000000d4f8b819060e0718000000015934645abf6f1a28000000023acd0e3ff78313f <|
  consChunk 288 0x80000000042a63b1b894b74480000000071cebbe7f4e9ba88000000004ab5b74952bf988 <|
  consChunk 288 0x8000000003dba9f51ce782d380000000002b3e70505d6b878000000004f391521f7e745a <|
  consChunk 288 0x8000000002967b8a6cc851d480000000022ab571cc5904678000000000f79236f0a0b1dd <|
  consChunk 288 0x800000000021a298757b624a8000000002515dbe4d2c140380000000002fd7ab2ea5025d <|
  consChunk 288 0x800000000000000e8a2608ad800000000004600444e33d498000000000db95d6dd7a28e4 <|
  0x80000000000b4318b577ec9c80000000000b4ecac5ce795180000000000000001e7846d5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4635` pass. -/
theorem node4635_first : firstCheck 4635 node4635 = true := by
  cega

/-- The fields `13` to `24` of the node `4635` pass. -/
theorem node4635_second : fieldsCheck 13 12 4635 node4635 = true := by
  cega

/-- The stored value of the node `4636`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4636 : ℕ :=
  consChunk 288 0x7ffffffffffff945f59c40bb7ffffffffffff2dbf4abe7e68000000000000eea43a554e2 <|
  consChunk 288 0x7ffffffffffffc7ec81e3f2480000000000002b6dd1014b780000000000002933a4b80f0 <|
  consChunk 288 0x80000000000000edc41b903d7fffffffffffff724d7c872b8000000000000210584144ea <|
  consChunk 288 0x7fffffffffffff95e0fd8388800000000000015a036ac2ff7ffffffffffffeab74abbe14 <|
  consChunk 288 0x80000000000000304d2c616e80000000000000986fb2b9fd7fffffffffffff71894a8354 <|
  consChunk 288 0x800000000000005e8f1cc9ee7fffffffffffff6defc1e40980000000000000263b2572a0 <|
  consChunk 288 0x800000000000001ac796be1d7fffffffffffff6c15e5d8eb80000000000000a856dd08ba <|
  consChunk 288 0x800000000000002bfc2d703f7fffffffffffffff91d3a50680000000000000060f40538f <|
  consChunk 288 0x8000000318c9f90dcbce03d380000002a8a351805d6a0ec08000000000000003cd470640 <|
  consChunk 288 0x8000000088d8300104288a73800000010abf6c7c3c1302fd800000024d838fc0a1cd6ea1 <|
  consChunk 288 0x800000000676def5b1aafdcf8000000044ce5d2201a4e9ad800000006b3d8c4ab60e4729 <|
  consChunk 288 0x800000000d5dea03322812be8000000015b33e8a5ca8e0e08000000023b4701b5ad3f5cb <|
  consChunk 288 0x80000000042dfe6b713b43b980000000071a446c344118a08000000004acf5c3ba9d0fd5 <|
  consChunk 288 0x8000000003e1e7f94cea6e2280000000002ab772c28f59648000000004f4f39d29a4c34d <|
  consChunk 288 0x800000000296d897a65bf78380000000022cc6964efb3d518000000000fb62e79f675ec0 <|
  consChunk 288 0x8000000000217d3bfd3b9f4180000000024fc851a5dfa058800000000030c55d3cf62cb0 <|
  consChunk 288 0x800000000000000ed499c52c80000000000459ae48e5e2a08000000000dceaef23420e33 <|
  0x80000000000b52d630615f8880000000000b5ea93c0cd65480000000000000001ed95468

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4636` pass. -/
theorem node4636_first : firstCheck 4636 node4636 = true := by
  cega

/-- The fields `13` to `24` of the node `4636` pass. -/
theorem node4636_second : fieldsCheck 13 12 4636 node4636 = true := by
  cega

/-- The stored value of the node `4637`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4637 : ℕ :=
  consChunk 288 0x7ffffffffffff9471cdcdd387ffffffffffff2c09b91cb088000000000000f12b8840059 <|
  consChunk 288 0x7ffffffffffffc7a55ebc52580000000000002b99b0eef43800000000000028d335f718f <|
  consChunk 288 0x80000000000000ec3508546b7fffffffffffff73690da436800000000000020d4273812d <|
  consChunk 288 0x7fffffffffffff983ce3c611800000000000015aff9cfc527ffffffffffffea79aac7079 <|
  consChunk 288 0x80000000000000303469807280000000000000988ebd1f607fffffffffffff73d1c7efbe <|
  consChunk 288 0x8000000000000060071509967fffffffffffff6b7ad5ca75800000000000002817f096a7 <|
  consChunk 288 0x800000000000001b252c3b857fffffffffffff6d933dced380000000000000a95e9a8e11 <|
  consChunk 288 0x800000000000002ec72272287ffffffffffffffeed183a4e800000000000000364045435 <|
  consChunk 288 0x800000031b8cab4839f8cddb80000002a82479b75c76bc1d80000000000000047856b902 <|
  consChunk 288 0x8000000089395b68b7db0037800000010b2fc484e24e7920800000024f71038839709b80 <|
  consChunk 288 0x800000000677d888cf70040c8000000044f33fcc71125481800000006bb7020bca2703ac <|
  consChunk 288 0x800000000d6c17f2f461f7b08000000015d3cce8485f19e38000000023bc6f378a0de92a <|
  consChunk 288 0x8000000004319ce572eff2de800000000717a1295e3aac418000000004ae7209a6dae849 <|
  consChunk 288 0x8000000003e849144c0e39d280000000002a3085646aa61a8000000004f68565e88db706 <|
  consChunk 288 0x800000000297054967f4676a80000000022edf4907e644d48000000000ff3266fd5b3999 <|
  consChunk 288 0x8000000000214d5f7e5593ff80000000024e3df47673e4d2800000000031bb3ea52a862a <|
  consChunk 288 0x800000000000000f20ac740a80000000000459745a4ad4f48000000000de61cecdf01773 <|
  0x80000000000b629d3ef3fc7180000000000b6e9196a7f78280000000000000001f408ed7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4637` pass. -/
theorem node4637_first : firstCheck 4637 node4637 = true := by
  cega

/-- The fields `13` to `24` of the node `4637` pass. -/
theorem node4637_second : fieldsCheck 13 12 4637 node4637 = true := by
  cega

/-- The stored value of the node `4638`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4638 : ℕ :=
  consChunk 288 0x7ffffffffffff948aff760c27ffffffffffff2a54e1c5ae88000000000000f3b38e81dd0 <|
  consChunk 288 0x7ffffffffffffc76043a545580000000000002bc41315e2c8000000000000286e22cdcb8 <|
  consChunk 288 0x80000000000000ea9b75cd597fffffffffffff74908b81e68000000000000209f92e1a7e <|
  consChunk 288 0x7fffffffffffff9ab26c97cc800000000000015bde08010b7ffffffffffffea3bffc2251 <|
  consChunk 288 0x8000000000000030288be2ee8000000000000098a38a4a047fffffffffffff7624d8bc67 <|
  consChunk 288 0x80000000000000617241c0ac7fffffffffffff6903df9037800000000000002a00f418d6 <|
  consChunk 288 0x800000000000001b7d6d407c7fffffffffffff6f3059fcc780000000000000aa60d3112a <|
  consChunk 288 0x8000000000000031a4d84f7a7ffffffffffffffe3760c0828000000000000000bc271604 <|
  consChunk 288 0x800000031e5e7603a0aa44ea80000002a7b2e48be2baa3cf8000000000000005232b8fd2 <|
  consChunk 288 0x80000000899c27eb960caafe800000010ba07b4fb838ea3f8000000251614cc5981e466f <|
  consChunk 288 0x800000000678d1556f70ac0a800000004517efcf2f3bd62f800000006c316bb5dec46bb9 <|
  consChunk 288 0x800000000d7a1486784be1538000000015f4f1e3944be2088000000023c4d259db9510ed <|
  consChunk 288 0x8000000004353edcfcfbf47980000000071503affd2b49188000000004afd1116c1945f1 <|
  consChunk 288 0x8000000003eecca185f05c2e800000000029aa00709b000c8000000004f84854d6066936 <|
  consChunk 288 0x80000000029702e9a1966818800000000230ff96676b12d4800000000102ff0c199e96c1 <|
  consChunk 288 0x80000000002113167fa082f880000000024cbf480eeeb761800000000032b8c6ec63ec2e <|
  consChunk 288 0x800000000000000f6e6837d28000000000045f5bfe3a6f898000000000dffb15132cf987 <|
  0x80000000000b726de512a72480000000000b7e83d989ade280000000000000001fa8d053

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4638` pass. -/
theorem node4638_first : firstCheck 4638 node4638 = true := by
  cega

/-- The fields `13` to `24` of the node `4638` pass. -/
theorem node4638_second : fieldsCheck 13 12 4638 node4638 = true := by
  cega

/-- The stored value of the node `4639`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4639 : ℕ :=
  consChunk 288 0x7ffffffffffff94aaeb4e57a7ffffffffffff28a09f5d1198000000000000f63c5fc2cb2 <|
  consChunk 288 0x7ffffffffffffc71d2a5f8d580000000000002bed05ea27b800000000000028047213448 <|
  consChunk 288 0x80000000000000e8f841f12a7fffffffffffff75c3ab48fc80000000000002067c8f60f6 <|
  consChunk 288 0x7fffffffffffff9d41909c55800000000000015c9e6d66947ffffffffffffe9fe44bb526 <|
  consChunk 288 0x80000000000000302a3490408000000000000098adfdc8707fffffffffffff7881a52d3e <|
  consChunk 288 0x8000000000000062d000aae17fffffffffffff668b0fd359800000000000002bf6314e74 <|
  consChunk 288 0x800000000000001bcfb17bf77fffffffffffff70ed2407ba80000000000000ab5d6f48e6 <|
  consChunk 288 0x800000000000003494f44c467ffffffffffffffd70546ea37ffffffffffffffe1896ef25 <|
  consChunk 288 0x80000003213f5d4a7021fce180000002a74e8d9f86fc71498000000000000005cd2982a3 <|
  consChunk 288 0x800000008a009a2cc92e135b800000010c119389a02b0e97800000025354603c159607dd <|
  consChunk 288 0x800000000679c9b040e0408880000000453c6ddd482bd5f9800000006cacc7442372d0f3 <|
  consChunk 288 0x800000000d87de4e1ff83827800000001616ad078de95d928000000023cd9ce368048391 <|
  consChunk 288 0x800000000438e40ddfdaa9518000000007126d6f00c3b0e88000000004b1138623aab728 <|
  consChunk 288 0x8000000003f571cb2f9d1afc8000000000292436a01ada638000000004fa3dff94cbfe8f <|
  consChunk 288 0x800000000296d2b488c6bbd48000000002332788d6f4035e800000000106c714ca4c8a0b <|
  consChunk 288 0x800000000020ce83af83b28580000000024b4ce626dd1894800000000033bd63808006d7 <|
  consChunk 288 0x800000000000000fbdd77a168000000000046b6059aaa2e88000000000e1b745397d9841 <|
  0x80000000000b824827e3792680000000000b8e8009d6629c800000000000000020121a40

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4639` pass. -/
theorem node4639_first : firstCheck 4639 node4639 = true := by
  cega

/-- The fields `13` to `24` of the node `4639` pass. -/
theorem node4639_second : fieldsCheck 13 12 4639 node4639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
