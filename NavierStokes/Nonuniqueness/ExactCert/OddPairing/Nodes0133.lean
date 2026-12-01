/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0121
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `1064` to `1071` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `1064` to `1071`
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

* `node1064` to `node1071`: the stored value of a node, `54` signed slots of
  width `96`.
* `node1064_first`, `_second` to `node1071_first`, `_second`: the two tests of a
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

/-- The stored value of the node `1064`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1064 : ℕ :=
  consChunk 288 0x800000000000048aaa73c866800000000000118b5e769e787fffffffffffecd742f6c164 <|
  consChunk 288 0x800000000000021f40ede55c7ffffffffffffb5672c3ffbb7ffffffffffffb88b4237e8f <|
  consChunk 288 0x7ffffffffffffed2c1d0522280000000000000e8e5349ebc7ffffffffffffcf766632314 <|
  consChunk 288 0x80000000000000b175dd44b97fffffffffffffb2dc3a08f1800000000000021cf5bb2251 <|
  consChunk 288 0x7fffffffffffffee3177c72f7fffffffffffff5edb4a6da480000000000001633a54668c <|
  consChunk 288 0x7fffffffffffff651ec0419c80000000000000ebbf96195d800000000000001752c1c902 <|
  consChunk 288 0x7fffffffffffffff6cb2fa5280000000000000017090762f7fffffffffffff8fdb3b091d <|
  consChunk 288 0x7fffffffffffffe81b51a5c67ffffffffffffffab711928b7fffffffffffff4838c6885d <|
  consChunk 288 0x80000000000d37f35d7f94278000000000163413c58f7fd080000000000000214b79e820 <|
  consChunk 288 0x8000000000032868897a8339800000000003e7aa56ce3d9a8000000000058fc103737b70 <|
  consChunk 288 0x800000000002c9d915d347108000000000037097e5728780800000000002a5bae02ee16f <|
  consChunk 288 0x8000000000017b056f536bea8000000000018587de47c31280000000000120823e7f1126 <|
  consChunk 288 0x80000000000009fe2dd54ecc800000000002b31d5a301ab7800000000001497483a4c83c <|
  consChunk 288 0x800000000000375d983387ca80000000000075f7f0f0ce3b800000000001dd5bd249762a <|
  consChunk 288 0x8000000000014cdd991319848000000000000da1a591069e8000000000019ea9d3b9b910 <|
  consChunk 288 0x80000000000091232faf4bd780000000000083601b978bea80000000000038da521e01db <|
  consChunk 288 0x80000000000001fbb406f6f380000000000108964fb5f55380000000000067bb372606b5 <|
  0x8000000000001bb8d526fbef80000000000098d42369fa9b8000000000000000edc06adb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1064` pass. -/
theorem node1064_first : firstCheck 1064 node1064 = true := by
  cega

/-- The fields `13` to `24` of the node `1064` pass. -/
theorem node1064_second : fieldsCheck 13 12 1064 node1064 = true := by
  cega

/-- The stored value of the node `1065`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1065 : ℕ :=
  consChunk 288 0x80000000000004660b5cda1b80000000000010fe3c0d23fa7fffffffffffed7061031f30 <|
  consChunk 288 0x800000000000020e155bb25c7ffffffffffffb7bf64990087ffffffffffffbac73ab125d <|
  consChunk 288 0x7ffffffffffffedc8f06828f80000000000000e1455fec457ffffffffffffd0f796aeab6 <|
  consChunk 288 0x80000000000000ad1e3327da7fffffffffffffb697dca748800000000000020c9fb61b89 <|
  consChunk 288 0x7ffffffffffffff01e5ec2dc7fffffffffffff6398aa707380000000000001589523f8d0 <|
  consChunk 288 0x7fffffffffffff699e779c1a80000000000000e565a7c54b8000000000000015e57eedc5 <|
  consChunk 288 0x80000000000000005ffe1c2a80000000000000001ccc0a7c7fffffffffffff932ffe801e <|
  consChunk 288 0x7fffffffffffffe9dd74d8b07ffffffffffffffa71a4a17c7fffffffffffff4cee416dca <|
  consChunk 288 0x80000000000cc9c90ba08be280000000001587283dafe3b58000000000000020ad3dc57c <|
  consChunk 288 0x8000000000030d1f84cbf2d7800000000003c4b4f7bdfbc78000000000055f6429891913 <|
  consChunk 288 0x800000000002b4823a01c95f80000000000355c33d6ce5948000000000028f80cf25a6f6 <|
  consChunk 288 0x80000000000174f1f351ba9b8000000000017c2a2d7d199a8000000000011842a880f99d <|
  consChunk 288 0x800000000000098d4db8366a8000000000029f0c2f3f3bf58000000000013aaab5d41df1 <|
  consChunk 288 0x80000000000037b3216960818000000000006ff19ad79708800000000001d5e1176931a5 <|
  consChunk 288 0x80000000000148de17c2084f8000000000000d5bcb6d6cd1800000000001929f95407aa2 <|
  consChunk 288 0x80000000000089591f28c5ff80000000000082a80624d867800000000000369ad6b444d2 <|
  consChunk 288 0x80000000000001ebc697f00b800000000000fe8b07efb684800000000000675a99cb3f25 <|
  0x8000000000001b3b23d507248000000000009605693510c98000000000000000e9649bdc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1065` pass. -/
theorem node1065_first : firstCheck 1065 node1065 = true := by
  cega

/-- The fields `13` to `24` of the node `1065` pass. -/
theorem node1065_second : fieldsCheck 13 12 1065 node1065 = true := by
  cega

/-- The stored value of the node `1066`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1066 : ℕ :=
  consChunk 288 0x8000000000000442c37ae538800000000000107649d13a1e7fffffffffffee03f1527a9e <|
  consChunk 288 0x80000000000001fd8f6c71947ffffffffffffba01aa503f27ffffffffffffbcee2002d15 <|
  consChunk 288 0x7ffffffffffffee5f9f7301f80000000000000d9f33806d27ffffffffffffd26afa3ced2 <|
  consChunk 288 0x80000000000000a8e5cb2c0a7fffffffffffffba20df82ff80000000000001fcdb323e9c <|
  consChunk 288 0x7ffffffffffffff1e8ad3e967fffffffffffff682c8078fd800000000000014e4bab6928 <|
  consChunk 288 0x7fffffffffffff6dfb5910a180000000000000df3d9fba3480000000000000148977ffc7 <|
  consChunk 288 0x800000000000000142e066057ffffffffffffffee505268d7fffffffffffff9667f66697 <|
  consChunk 288 0x7fffffffffffffeb83d9e5337ffffffffffffffa30f6b49e7fffffffffffff5183043e0d <|
  consChunk 288 0x80000000000c5f9c65e645bb800000000014dfaa3e21477d80000000000000200f65f32a <|
  consChunk 288 0x800000000002f2cd8eea5f7a800000000003a326a88ea6fa80000000000530bf33a00016 <|
  consChunk 288 0x8000000000029fd11ad03b198000000000033bc061747ce58000000000027a1b5c04fe13 <|
  consChunk 288 0x8000000000016ee2b1a41af980000000000172f7cb0f73b680000000000110450f8587ff <|
  consChunk 288 0x8000000000000922c065ce7d8000000000028b80ba3de8238000000000012c96b016b460 <|
  consChunk 288 0x80000000000037fa9e7fa1058000000000006a39a244aad2800000000001ce5fdd8d0dff <|
  consChunk 288 0x80000000000144c198e1d1588000000000000d17983e4a7f80000000000186db20a358ea <|
  consChunk 288 0x80000000000081f4ee8561ba80000000000081d871570e4f800000000000348381247776 <|
  consChunk 288 0x80000000000001dc6e154b82800000000000f4dec6e9e4dd80000000000066e4e471cf07 <|
  0x8000000000001ac00c41ebc48000000000009347c120dfaa8000000000000000e523a01b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1066` pass. -/
theorem node1066_first : firstCheck 1066 node1066 = true := by
  cega

/-- The fields `13` to `24` of the node `1066` pass. -/
theorem node1066_second : fieldsCheck 13 12 1066 node1066 = true := by
  cega

/-- The stored value of the node `1067`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1067 : ℕ :=
  consChunk 288 0x8000000000000420c5a881ec8000000000000ff351276f0d7fffffffffffee922dfb8e98 <|
  consChunk 288 0x80000000000001eda8fecac77ffffffffffffbc2ed800c807ffffffffffffbf00c3b40fa <|
  consChunk 288 0x7ffffffffffffeef062ab18680000000000000d2eb90f6cd7ffffffffffffd3d11411588 <|
  consChunk 288 0x80000000000000a4cbeedf9d7fffffffffffffbd7951033580000000000001eda3167e7c <|
  consChunk 288 0x7ffffffffffffff39200f6a87fffffffffffff6c987c782f80000000000001445aecc0ed <|
  consChunk 288 0x7fffffffffffff72362b935280000000000000d945edd4e180000000000000133db81502 <|
  consChunk 288 0x8000000000000002166b2fca7ffffffffffffffdc7c5b43b7fffffffffffff9984458262 <|
  consChunk 288 0x7fffffffffffffed100353077ffffffffffffff9f50310557fffffffffffff55f7d8797f <|
  consChunk 288 0x80000000000bf9564b3c2dd48000000000143d4fc2d5f9a3800000000000001f71f95945 <|
  consChunk 288 0x800000000002d960e03fb85a80000000000382f89df1c59c80000000000503b40a8ac213 <|
  consChunk 288 0x8000000000028bc21c1bd20180000000000322811810bc7080000000000265883d9a405f <|
  consChunk 288 0x80000000000168dbd65ac9d080000000000169ec524d5a49800000000001088ac50f9b70 <|
  consChunk 288 0x80000000000008be25f1e5b38000000000027875180b99388000000000011f2ec6d1b21d <|
  consChunk 288 0x8000000000003833d1e544dd80000000000064cc0bd21fb7800000000001c6dcefbbbea4 <|
  consChunk 288 0x800000000001408c0a12a4138000000000000cd4f3640dfa8000000000017b5aa40a91fd <|
  consChunk 288 0x8000000000007af19eacebd580000000000080f2520674ec8000000000003290ff6748fd <|
  consChunk 288 0x80000000000001cda4425514800000000000eb8df379204d800000000000665b4e4e25e6 <|
  0x8000000000001a478e4a03b0800000000000909ab2decb7c8000000000000000e0fcaaa4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1067` pass. -/
theorem node1067_first : firstCheck 1067 node1067 = true := by
  cega

/-- The fields `13` to `24` of the node `1067` pass. -/
theorem node1067_second : fieldsCheck 13 12 1067 node1067 = true := by
  cega

/-- The stored value of the node `1068`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1068 : ℕ :=
  consChunk 288 0x800000000000040004816d858000000000000f751d6f13847fffffffffffef1b4f4530ad <|
  consChunk 288 0x80000000000001de5ba2e1cc7ffffffffffffbe47c8b3b907ffffffffffffc0fff733583 <|
  consChunk 288 0x7ffffffffffffef7b7868e2880000000000000cc2b389ae27ffffffffffffd52a698e313 <|
  consChunk 288 0x80000000000000a0cfaedb657fffffffffffffc0a38554eb80000000000001def21d27e1 <|
  consChunk 288 0x7ffffffffffffff51c2291dd7fffffffffffff70de385438800000000000013abfc464a9 <|
  consChunk 288 0x7fffffffffffff764fe23f3680000000000000d37cea06e38000000000000012017a1855 <|
  consChunk 288 0x8000000000000002db81483f7ffffffffffffffcc38678dc7fffffffffffff9c86002e7b <|
  consChunk 288 0x7fffffffffffffee83643cc67ffffffffffffff9bda831cd7fffffffffffff5a4da06efe <|
  consChunk 288 0x80000000000b96d31cd4b4d78000000000139fddc5648651800000000000001ed50f21c4 <|
  consChunk 288 0x800000000002c0cd2089904b800000000003641e57b6ef3c800000000004d82d1138c0a1 <|
  consChunk 288 0x800000000002785091b99ac580000000000309fbeffde24780000000000251c1413a3dbe <|
  consChunk 288 0x80000000000162df7fe649448000000000016105db423f078000000000010112f3e4445c <|
  consChunk 288 0x800000000000085f244fb32c80000000000265e54c846f2f8000000000011269e8c33121 <|
  consChunk 288 0x800000000000385ed5d0e7d88000000000005fa515eb0299800000000001bf5b74c6ef08 <|
  consChunk 288 0x8000000000013c4076065ed18000000000000c93c2f7878d800000000001701cf63cfdba <|
  consChunk 288 0x800000000000744a749010448000000000007ff6ccb718ef80000000000030c05cfce731 <|
  consChunk 288 0x80000000000001bf632ddffd800000000000e29511c722fd80000000000065bef1027884 <|
  0x80000000000019d192c2d0078000000000008dfdbf43ac228000000000000000dceef5d3

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1068` pass. -/
theorem node1068_first : firstCheck 1068 node1068 = true := by
  cega

/-- The fields `13` to `24` of the node `1068` pass. -/
theorem node1068_second : fieldsCheck 13 12 1068 node1068 = true := by
  cega

/-- The stored value of the node `1069`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1069 : ℕ :=
  consChunk 288 0x80000000000003e0725629818000000000000efb7bc7fac87fffffffffffef9f8bc720a1 <|
  consChunk 288 0x80000000000001cfa08f2dc07ffffffffffffc04d58f1bf57ffffffffffffc2ec8d38a74 <|
  consChunk 288 0x7fffffffffffff0012535d0c80000000000000c5aeef462e7ffffffffffffd67783322ff <|
  consChunk 288 0x800000000000009cefe2339e7fffffffffffffc3a21be6df80000000000001d0c2c76b07 <|
  consChunk 288 0x7ffffffffffffff6890b83ca7fffffffffffff74ff382dc0800000000000013176e1329f <|
  consChunk 288 0x7fffffffffffff7a499e592780000000000000cde0d2685f8000000000000010d4285d78 <|
  consChunk 288 0x800000000000000392d721dd7ffffffffffffffbd6a8f6e27fffffffffffff9f6e2bf722 <|
  consChunk 288 0x7fffffffffffffefdf630a457ffffffffffffff98aa7a4187fffffffffffff5e8557a944 <|
  consChunk 288 0x80000000000b37e2b2a0660f8000000000130729017db4a0800000000000001e38d19ccd <|
  consChunk 288 0x800000000002a90b7db482de80000000000346857c019fb2800000000004ae1d4e9c289d <|
  consChunk 288 0x8000000000026576b89dbe44800000000002f22c683e46bc8000000000023ebc1b51cd89 <|
  consChunk 288 0x8000000000015ced9cc108cb80000000000158452383ed88800000000000f9da828fb2e5 <|
  consChunk 288 0x800000000000080565f869a180000000000253cf609f10ad800000000001063fa0229faf <|
  consChunk 288 0x800000000000387c24c9dd5b8000000000005ac139b091b3800000000001b7dcd46123c3 <|
  consChunk 288 0x80000000000137e0f44216228000000000000c53eb5414e88000000000016521a8b3dc0b <|
  consChunk 288 0x8000000000006dfaf319207d8000000000007ee73af0e96d8000000000002f0f070a559a <|
  consChunk 288 0x80000000000001b1a52e4eb5800000000000d9f0bd6583708000000000006510c44f1891 <|
  0x800000000000195de8bfa3818000000000008b704d38d8628000000000000000d8f9c304

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1069` pass. -/
theorem node1069_first : firstCheck 1069 node1069 = true := by
  cega

/-- The fields `13` to `24` of the node `1069` pass. -/
theorem node1069_second : fieldsCheck 13 12 1069 node1069 = true := by
  cega

/-- The stored value of the node `1070`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1070 : ℕ :=
  consChunk 288 0x80000000000003c2015216f58000000000000e863b03427a7ffffffffffff01f1855aca7 <|
  consChunk 288 0x80000000000001c170b968087ffffffffffffc2406546c447ffffffffffffc4c758b7d37 <|
  consChunk 288 0x7fffffffffffff081b232d9880000000000000bf736c59317ffffffffffffd7b8eb8308c <|
  consChunk 288 0x80000000000000992b3405167fffffffffffffc677edd26c80000000000001c30f6a8b65 <|
  consChunk 288 0x7ffffffffffffff7dadba7677fffffffffffff78fceb4ae580000000000001287ccdf017 <|
  consChunk 288 0x7fffffffffffff7e24a5cb2880000000000000c86fd29d56800000000000000fb554302e <|
  consChunk 288 0x80000000000000043cfa0d5a7ffffffffffffffaff7b856b7fffffffffffffa23dbfe161 <|
  consChunk 288 0x7ffffffffffffff1255a40d17ffffffffffffff95bac49c87fffffffffffff62a00c95aa <|
  consChunk 288 0x80000000000adc4b5ea9581d8000000000127313d9d076a3800000000000001d9d7ca752 <|
  consChunk 288 0x8000000000029219aeab09f38000000000032a1716359bc8800000000004857ef04db717 <|
  consChunk 288 0x800000000002532df576211b800000000002db12172080828000000000022c6b2873b10a <|
  consChunk 288 0x80000000000157043cd720538000000000014fad21428f53800000000000f2dc71bf03b6 <|
  consChunk 288 0x80000000000007b098f09ac5800000000002423312a03af1800000000000faa80c5cba93 <|
  consChunk 288 0x800000000000388c8df9b4e1800000000000561d2930fc35800000000001b060f5141073 <|
  consChunk 288 0x800000000001336ec7f138cb8000000000000c154fad0ded8000000000015a68ef8e33ed <|
  consChunk 288 0x80000000000067fed5bda1cb8000000000007dc52315b9108000000000002d7ac59ee1bb <|
  consChunk 288 0x80000000000001a464ddd4ab800000000000d19da8d4be4f8000000000006451a0656d1a <|
  0x80000000000018ec7b10dcc980000000000088f1e2b695d68000000000000000d51c5a4b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1070` pass. -/
theorem node1070_first : firstCheck 1070 node1070 = true := by
  cega

/-- The fields `13` to `24` of the node `1070` pass. -/
theorem node1070_second : fieldsCheck 13 12 1070 node1070 = true := by
  cega

/-- The stored value of the node `1071`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node1071 : ℕ :=
  consChunk 288 0x80000000000003a4a3c955d28000000000000e152bbae1417ffffffffffff09a27c50d28 <|
  consChunk 288 0x80000000000001b3c50cf2357ffffffffffffc421c6afe5e7ffffffffffffc69129bef7f <|
  consChunk 288 0x7fffffffffffff0fd69ee96080000000000000b9756d33a07ffffffffffffd8ef2c46ddb <|
  consChunk 288 0x8000000000000095803bf1fe7fffffffffffffc927e9ac1c80000000000001b5d252f516 <|
  consChunk 288 0x7ffffffffffffff913c1552b7fffffffffffff7cd8ada930800000000000011fce097a4d <|
  consChunk 288 0x7fffffffffffff81e25053b980000000000000c32812a88b800000000000000ea4a72ed5 <|
  consChunk 288 0x8000000000000004da5d0a487ffffffffffffffa3c4657297fffffffffffffa4f5a56b41 <|
  consChunk 288 0x7ffffffffffffff2569781b47ffffffffffffff93055a4967fffffffffffff669ed4e65a <|
  consChunk 288 0x80000000000a83cf3c02d07d800000000011e389e9813f1b800000000000001d0357f199 <|
  consChunk 288 0x8000000000027bf8236686988000000000030eb9e7c505198000000000045e508aabd1b1 <|
  consChunk 288 0x800000000002416f4842bad1800000000002c4af07d75b6f8000000000021abeec724333 <|
  consChunk 288 0x800000000001512041ed6a6780000000000147421cb11c10800000000000ec129df22a8e <|
  consChunk 288 0x80000000000007606e567ca180000000000231112c8c01ae800000000000ef9bd3c1849d <|
  consChunk 288 0x8000000000003891180d0e9080000000000051b5ca8a1a9d800000000001a8e6c38b0289 <|
  consChunk 288 0x8000000000012eeaa6377dc08000000000000bd7d3883de38000000000014ff36567c7c3 <|
  consChunk 288 0x80000000000062520bd7d46d8000000000007c9224b800a38000000000002c01aadeb34b <|
  consChunk 288 0x80000000000001979d16ee82800000000000c998a1fbd359800000000000638246622c17 <|
  0x800000000000187d4d02215f80000000000086821fc681568000000000000000d1560a2c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `1071` pass. -/
theorem node1071_first : firstCheck 1071 node1071 = true := by
  cega

/-- The fields `13` to `24` of the node `1071` pass. -/
theorem node1071_second : fieldsCheck 13 12 1071 node1071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
